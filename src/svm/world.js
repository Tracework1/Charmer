// What a program asks the runtime for, beyond its own memory: hashes, program addresses, the clock,
// rent, and calls to the system program. Charmer's machine plays these so that a program which creates
// and keeps an account can be run whole. Checked against the real VM in test/real.test.js.
import crypto from 'node:crypto'; import { serialize, readBack } from './input.js'; import { run } from './vm.js';
const P = (1n << 255n) - 19n, mod = x => ((x % P) + P) % P, pow = (b, e) => { let r = 1n; b = mod(b); while (e) { if (e & 1n) r = (r * b) % P; b = (b * b) % P; e >>= 1n; } return r; }, D = mod(-121665n * pow(121666n, P - 2n));
const le = b => BigInt('0x' + Buffer.from(b).reverse().toString('hex'));
/** Is this 32 bytes a point on ed25519? A program address must not be one, so that no key can sign for it. */
export function onCurve(b) { const c = Buffer.from(b); c[31] &= 127; const y = mod(le(c)), y2 = (y * y) % P, u = mod(y2 - 1n), v = mod(D * y2 + 1n), w = (u * pow(v, P - 2n)) % P; return w === 0n || pow(w, (P - 1n) / 2n) === 1n; }
export const sha256 = (...b) => { const h = crypto.createHash('sha256'); for (const x of b) h.update(x); return h.digest(); };
const MARK = Buffer.from('ProgramDerivedAddress');
/** The program's address for these seeds, bump included, or null when it lands on the curve. */
export function addressOf(seeds, program) { if (seeds.length > 16 || seeds.some(s => s.length > 32)) return null; const a = sha256(...seeds, program, MARK); return onCurve(a) ? null : a; }
export function findAddress(seeds, program) { for (let bump = 255; bump >= 0; bump--) { const a = addressOf([...seeds, Buffer.from([bump])], program); if (a) return { address: a, bump }; } return null; }
export const SYSTEM = Buffer.alloc(32), rentMinimum = len => 6960n * BigInt(len + 128);
const u64 = (b, o) => b.readBigUInt64LE(o);
/** Plays one syscall. m: { bytes(addr, len, write), u(addr), fault(why) }. Gives r0, or { stop } to end the run. */
export function play(name, [a, b, c, d, e], m, w) {
  const seedsAt = (at, n) => { const out = []; if (n > 16n) return null; const t = m.bytes(at, 16n * n); if (!t) return null; for (let i = 0; i < Number(n); i++) { const s = m.bytes(u64(t, 16 * i), u64(t, 16 * i + 8)); if (!s || s.length > 32) return null; out.push(Buffer.from(s)); } return out; };
  const bad = why => ({ stop: 'fault', why });
  if (name === 'sol_sha256') { const t = m.bytes(a, 16n * b), to = m.bytes(c, 32n, true); if (!t || !to) return bad('it hashed bytes that are not mapped'); const parts = []; for (let i = 0; i < Number(b); i++) { const s = m.bytes(u64(t, 16 * i), u64(t, 16 * i + 8)); if (!s) return bad('it hashed bytes that are not mapped'); parts.push(Buffer.from(s)); } sha256(...parts).copy(to); return 0n; }
  if (name === 'sol_get_clock_sysvar') { const to = m.bytes(a, 40n, true); if (!to) return bad('it put the clock where it cannot write'); to.fill(0); to.writeBigUInt64LE(BigInt(w.slot ?? 0), 0); to.writeBigInt64LE(BigInt(w.time ?? 0), 32); return 0n; }
  if (name === 'sol_get_rent_sysvar') { const to = m.bytes(a, 17n, true); if (!to) return bad('it put the rent where it cannot write'); to.fill(0); to.writeBigUInt64LE(w.rent?.perByteYear ?? 3480n, 0); to.writeDoubleLE(w.rent?.threshold ?? 2, 8); to[16] = 50; return 0n; }
  if (name === 'sol_create_program_address' || name === 'sol_try_find_program_address') { const s = seedsAt(a, b), p = m.bytes(c, 32n); if (!s || !p) return s ? bad('it derived an address from bytes that are not mapped') : 1n; const to = m.bytes(d, 32n, true); if (!to) return bad('it put an address where it cannot write');
    if (name === 'sol_create_program_address') { const x = addressOf(s, Buffer.from(p)); if (!x) return 1n; x.copy(to); return 0n; } const f = findAddress(s, Buffer.from(p)), bump = m.bytes(e, 1n, true); if (!f) return 1n; if (!bump) return bad('it put a bump where it cannot write'); f.address.copy(to); bump[0] = f.bump; return 0n; }
  if (name === 'sol_invoke_signed_c') return invoke(a, b, c, d, e, m, w, seedsAt, bad);
  return null;
}
/** A call to the system program, in the C layout. Any other program is not here to be called. */
function invoke(ixAt, infosAt, nInfos, signersAt, nSigners, m, w, seedsAt, bad) {
  const ix = m.bytes(ixAt, 40n); if (!ix) return bad('it called with an instruction that is not mapped'); const prog = m.bytes(u64(ix, 0), 32n), metas = m.bytes(u64(ix, 8), 16n * u64(ix, 16)), data = m.bytes(u64(ix, 24), u64(ix, 32)), infos = m.bytes(infosAt, 56n * nInfos); if (!prog || !metas || !data || !infos) return bad('it called with bytes that are not mapped');
  if (!Buffer.from(prog).equals(SYSTEM)) return { stop: 'blind', why: 'it calls a program other than the system program, which Charmer\'s machine does not play' };
  const signed = []; const t = m.bytes(signersAt, 16n * nSigners); if (nSigners && !t) return bad('it signed with seeds that are not mapped'); for (let i = 0; i < Number(nSigners); i++) { const s = seedsAt(u64(t, 16 * i), u64(t, 16 * i + 8)), x = s && addressOf(s, w.program); if (!x) return bad('it signed with seeds that give no address'); signed.push(x); }
  const accounts = []; for (let i = 0; i < metas.length / 16; i++) { const k = Buffer.from(m.bytes(u64(metas, 16 * i), 32n) ?? []), writable = metas[16 * i + 8] === 1, signer = metas[16 * i + 9] === 1; let info = null; for (let j = 0; j < Number(nInfos) && !info; j++) { const kk = m.bytes(u64(infos, 56 * j), 32n); if (kk && Buffer.from(kk).equals(k)) info = 56 * j; if (info === 0) break; } if (info === null) return bad('it called without passing an account the instruction names');
    const was = w.given.find(x => x.key.equals(k)); if (!was) return bad('it called with an account the transaction did not name'); if (signer && !was.signer && !signed.some(s => s.equals(k))) return bad('a call asked for a signature the program could not give'); if (writable && !was.writable) return bad('a call asked to write an account passed read-only');
    const o = info, lam = m.bytes(u64(infos, o + 8), 8n, true), dataAt = u64(infos, o + 24), len = m.bytes(dataAt - 8n, 8n, true), owner = m.bytes(u64(infos, o + 32), 32n, true); if (!lam || !len || !owner) return bad('it passed an account that is not mapped'); accounts.push({ k, lam, len, owner, dataAt, signer, writable }); }
  const op = data.length >= 4 ? data.readUInt32LE(0) : -1, no = (code, why) => ({ stop: 'fault', why: `the system program refused: ${why}`, code });
  const fresh = (x, space, owner) => { if (!x.signer) return no(0, 'the new account did not sign'); if (u64(x.len, 0) !== 0n || !Buffer.from(x.owner).equals(SYSTEM)) return no(0, 'the account is already in use'); if (space > 10240n) return no(3, 'more space than one call may take'); const body = m.bytes(x.dataAt, space, true); if (!body) return bad('the new space is not mapped'); body.fill(0); x.len.writeBigUInt64LE(space, 0); if (owner) owner.copy(x.owner); return 0n; };
  const move = (from, to, n) => { if (!from.signer) return no(0, 'the payer did not sign'); if (u64(from.len, 0) !== 0n) return no(0, 'the payer carries data'); if (u64(from.lam, 0) < n) return no(1, 'the payer has too little'); from.lam.writeBigUInt64LE(u64(from.lam, 0) - n, 0); to.lam.writeBigUInt64LE(u64(to.lam, 0) + n, 0); return 0n; };
  if (op === 0 && accounts.length >= 2 && data.length >= 52) { if (u64(accounts[1].lam, 0) > 0n) return no(0, 'the account already has lamports'); const r = fresh(accounts[1], u64(data, 12), Buffer.from(data.subarray(20, 52))); return r === 0n ? move(accounts[0], accounts[1], u64(data, 4)) : r; }
  if (op === 2 && accounts.length >= 2) return move(accounts[0], accounts[1], u64(data, 4)); if (op === 8 && accounts.length) return fresh(accounts[0], u64(data, 4), null);
  if (op === 1 && accounts.length) { if (!accounts[0].signer) return no(0, 'the account did not sign'); Buffer.from(data.subarray(4, 36)).copy(accounts[0].owner); return 0n; }
  return { stop: 'blind', why: `it asks the system program for instruction ${op}, which Charmer's machine does not play` };
}
/** A small bank: accounts that live between transactions, and the runtime's rules about who may change what. */
export class Bank {
  constructor(o = {}) { this.accounts = new Map(); this.slot = o.slot ?? 1; }
  get(k) { return this.accounts.get(k.toString('hex')) ?? { key: k, owner: SYSTEM, lamports: 0n, data: Buffer.alloc(0), executable: false }; }
  set(a) { this.accounts.set(a.key.toString('hex'), { executable: false, data: Buffer.alloc(0), owner: SYSTEM, ...a, lamports: BigInt(a.lamports) }); }
  /** metas: [{ key, signer, writable }]. Nothing changes unless the program ends with 0 and breaks no rule. */
  send(prog, programId, data, metas, o = {}) {
    const given = metas.map((x, i) => { const first = metas.findIndex(y => y.key.equals(x.key)); return first < i ? { dup: first } : { ...this.get(x.key), ...x }; }), x = run(prog, { input: serialize(given, data, programId), budget: o.budget ?? 400000, cover: o.cover, swap: o.swap, world: { slot: this.slot, program: programId, given: given.filter(g => g.dup === undefined) } });
    const fail = why => ({ ok: false, why, code: x.status === 'exit' ? x.r0 : null, run: x }); if (x.status !== 'exit') return fail(x.why); if (x.r0) return fail(`error ${x.r0}`);
    const after = readBack(x.input, given.map(g => g.data?.length)), total = (l, f) => l.reduce((n, g, i) => (given[i].dup === undefined ? n + f(g) : n), 0n); if (total(after, g => g.lamports) !== total(given, g => g.lamports)) return fail('lamports were made or lost');
    for (let i = 0; i < given.length; i++) { const g = given[i], h = after[i]; if (g.dup !== undefined) continue; const mine = g.owner.equals(programId) || h.owner.equals(programId), changed = !h.data.equals(g.data) || !h.owner.equals(g.owner); if (!g.writable && (changed || h.lamports !== g.lamports)) return fail('a read-only account was changed'); if (changed && !mine) return fail('it changed an account it does not own'); if (h.data.length && h.lamports > 0n && h.lamports < rentMinimum(h.data.length) && h.lamports !== g.lamports) return fail('an account was left below the rent minimum'); }
    after.forEach((h, i) => { if (given[i].dup === undefined) this.set({ key: given[i].key, owner: h.owner, lamports: h.lamports, data: h.data, executable: given[i].executable }); }); return { ok: true, run: x, logs: x.logs };
  }
}
