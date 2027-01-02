// The docket, from outside the chain: plan a study so that its promise is exact, seal the calls and
// the labels, write the instructions, rehearse the whole life of it, and read and audit the record.
// No key is ever held here. Instructions come out as data for a wallet to sign.
import crypto from 'node:crypto'; import fs from 'node:fs'; import { fileURLToPath } from 'node:url';
import { Z2, atLeast, atMost } from '../bio/prereg.js'; import { Bank, findAddress, SYSTEM } from '../svm/world.js'; import { Program } from '../svm/vm.js'; import { readElf } from '../svm/elf.js'; import { rng } from '../svm/bytes.js';
export const SOURCE = fileURLToPath(new URL('./docket.rt', import.meta.url)), FILE = fileURLToPath(new URL('./docket.so', import.meta.url));
export const ITEMS = 3000, LOOKS = 4, STATES = { 1: 'open', 2: 'committed', 3: 'passed', 4: 'failed', 5: 'lapsed' }, ERRORS = { 6000: 'SamePerson', 6001: 'BadRule', 6002: 'BadPlan', 6003: 'WrongState', 6004: 'Overdue', 6005: 'NotYet', 6006: 'SameHash', 6007: 'WrongOpening', 6008: 'WrongSize', 6009: 'WrongMix' };
const sha = (...b) => { const h = crypto.createHash('sha256'); for (const x of b) h.update(x); return h.digest(); }, u64 = v => { const b = Buffer.alloc(8); b.writeBigUInt64LE(BigInt(v)); return b; }, u32 = v => { const b = Buffer.alloc(4); b.writeUInt32LE(v); return b; };
// ---- the statistic, worked out for these looks and no others
const lf = [0]; const lg = n => { while (lf.length <= n) lf.push(lf.at(-1) + Math.log(lf.length)); return lf[n]; };
const binom = (n, p) => Float64Array.from({ length: n + 1 }, (_, k) => (p <= 0 ? +(k === 0) : p >= 1 ? +(k === n) : Math.exp(lg(n) - lg(k) - lg(n - k) + k * Math.log(p) + (n - k) * Math.log1p(-p))));
/** The exact chance that one half of the rule is met at some planned look, when the true rate is p. sizes: the new cases at each look. */
export function everPasses(side, bar, z2, sizes, p) {
  const ok = side === 'recall' ? atLeast : atMost, f = BigInt(bar), z = BigInt(z2); let alive = Float64Array.of(1), total = 0, out = 0;
  for (const n of sizes) { const b = binom(n, p), next = new Float64Array(alive.length + n); for (let i = 0; i < alive.length; i++) { if (alive[i] < 1e-300) continue; for (let k = 0; k <= n; k++) next[i + k] += alive[i] * b[k]; } total += n; for (let k = 0; k <= total; k++) if (ok(BigInt(k), BigInt(total), f, z)) { out += next[k]; next[k] = 0; } alive = next; }
  return out;
}
/** The least z squared (in steps of 0.01) at which a study sitting on either threshold meets that half at most alpha of the time, over all its looks. */
export function calibrate(recall, stray, confidence, looks) {
  const alpha = (100 - confidence) / 200, pos = looks.map(l => l.positives), neg = looks.map(l => l.negatives), at = z2 => ({ recall: everPasses('recall', recall, z2, pos, recall / 10000), stray: everPasses('stray', stray, z2, neg, stray / 10000) }), fine = x => x.recall <= alpha && x.stray <= alpha;
  const textbook = at(Z2[confidence]); let lo = Math.ceil(Z2[confidence] / 100), hi = lo; if (fine(at(lo * 100))) hi = lo; else { while (!fine(at(hi * 100))) { lo = hi; hi = Math.ceil(hi * 1.3) + 1; if (hi > 10000) throw new Error('no statistic in range keeps that promise for these looks'); } while (hi - lo > 1) { const mid = (lo + hi) >> 1; if (fine(at(mid * 100))) hi = mid; else lo = mid; } }
  const z2 = fine(textbook) ? Z2[confidence] : hi * 100; return { z2, alpha, textbook, exact: at(z2) };
}
/** How often a study with these true rates passes, and at which look. Simulated. */
export function power(rule, looks, truth, runs = 20000, seed = 5) {
  const r = rng(seed), draw = (n, p) => { const b = binom(n, p); let c = 0; const cdf = b.map(x => (c += x)); return () => { const u = r() * c; let lo = 0, hi = n; while (lo < hi) { const m = (lo + hi) >> 1; if (cdf[m] >= u) hi = m; else lo = m + 1; } return lo; }; };
  const P = looks.map(l => draw(l.positives, truth.recall)), N = looks.map(l => draw(l.negatives, truth.stray)), at = looks.map(() => 0);
  for (let i = 0; i < runs; i++) { let h = 0, s = 0, p = 0, n = 0; for (let k = 0; k < looks.length; k++) { h += P[k](); s += N[k](); p += looks[k].positives; n += looks[k].negatives; if (atLeast(BigInt(h), BigInt(p), BigInt(rule.recall), BigInt(rule.z2)) && atMost(BigInt(s), BigInt(n), BigInt(rule.stray), BigInt(rule.z2))) { at[k]++; break; } } }
  return { passes: at.reduce((a, b) => a + b, 0) / runs, byLook: at.map(x => x / runs) };
}
const rate = (v, what) => { const n = Number(v), b = Math.round(n * 10000); if (!(n > 0 && n < 1) || Math.abs(b - n * 10000) > 1e-6) throw new Error(`${what} is a rate above 0 and below 1, with at most four decimal places. Got ${v}`); return b; };
/** o: { recall, stray, confidence, looks: ['100/200', …] or [{ positives, negatives }] }. */
export function plan(o) {
  const confidence = Number(o.confidence ?? 95); if (!Z2[confidence]) throw new Error('confidence is 90, 95 or 99'); const recall = rate(o.recall ?? 0.9, 'recall'), stray = rate(o.stray ?? 0.05, 'stray');
  const looks = (o.looks ?? []).map(l => { if (typeof l !== 'string') return l; const m = /^(\d+)\/(\d+)$/.exec(l); if (!m) throw new Error(`a look is POSITIVES/NEGATIVES, such as 150/300. Got ${l}`); return { positives: Number(m[1]), negatives: Number(m[2]) }; });
  if (!looks.length || looks.length > LOOKS) throw new Error(`a study has one to ${LOOKS} planned looks. Give each as --look POSITIVES/NEGATIVES, counting only its new cases`); for (const l of looks) if (!l.positives || !l.negatives || l.positives + l.negatives > ITEMS) throw new Error(`a look has at least one case of each kind and at most ${ITEMS} in all`);
  return { recall, stray, confidence, looks, ...calibrate(recall, stray, confidence, looks) };
}
// ---- sealing
const TAG = { calls: 67, labels: 76 };
/** Seals yes/no answers, one per item in order. Keep `opening` secret until both hashes are on chain. */
export function seal(kind, answers, salt = crypto.randomBytes(31)) {
  if (!TAG[kind]) throw new Error('seal calls or labels'); if (!answers.length || answers.length > ITEMS) throw new Error(`a look holds 1 to ${ITEMS} items`); const bits = Buffer.alloc(Math.ceil(answers.length / 8)); answers.forEach((x, i) => { if (x) bits[i >> 3] |= 1 << (i & 7); });
  const opening = Buffer.concat([Buffer.from([TAG[kind]]), salt, bits]); return { kind, items: answers.length, yes: answers.filter(Boolean).length, hash: sha(opening).toString('hex'), opening: opening.toString('hex') };
}
/** Reads a list of items and the ones answered yes, in the order the items are given. */
export function answers(items, yes) { const list = t => t.split(/\r?\n/).map(l => l.trim()).filter(l => l && !l.startsWith('#')), all = list(items), set = new Set(list(yes)), seen = new Set(); for (const i of all) { if (seen.has(i)) throw new Error(`the item ${i} is listed twice`); seen.add(i); } for (const y of set) if (!seen.has(y)) throw new Error(`${y} is answered yes and is not one of the items`); return all.map(i => set.has(i)); }
// ---- instructions
export const studyAddress = (program, sponsor, protocol) => findAddress([Buffer.from('study'), sponsor, protocol], program).address;
const bytes = b => Buffer.concat([u32(b.length), b]), hex32 = (h, what) => { const b = Buffer.from(h, 'hex'); if (b.length !== 32) throw new Error(`${what} is 32 bytes in hex`); return b; };
export const instruction = {
  open: (program, sponsor, assessor, protocol, r, due) => ({ program, data: Buffer.concat([Buffer.from([0]), protocol, u64(r.recall), u64(r.stray), u64(r.z2), u64(due), u32(2 * r.looks.length), ...r.looks.flatMap(l => [u64(l.positives), u64(l.negatives)])]), metas: [{ key: sponsor, signer: true, writable: true }, { key: assessor, signer: true, writable: false }, { key: studyAddress(program, sponsor, protocol), signer: false, writable: true }, { key: SYSTEM, signer: false, writable: false }] }),
  commit: (program, sponsor, assessor, study, calls, labels) => ({ program, data: Buffer.concat([Buffer.from([1]), hex32(calls, 'the hash of the calls'), hex32(labels, 'the hash of the labels')]), metas: [{ key: sponsor, signer: true, writable: false }, { key: assessor, signer: true, writable: false }, { key: study, signer: false, writable: true }] }),
  judge: (program, study, calls, labels) => ({ program, data: Buffer.concat([Buffer.from([2]), bytes(Buffer.from(calls, 'hex')), bytes(Buffer.from(labels, 'hex'))]), metas: [{ key: study, signer: false, writable: true }] }),
  lapse: (program, study) => ({ program, data: Buffer.from([3]), metas: [{ key: study, signer: false, writable: true }] }),
};
// ---- the record
export const MARK = sha(Buffer.from('account:Study')).subarray(0, 8), SIZE = 8 + 160 + 6 * 8 + 8 * 8 + 8 * 8;
export function decode(d) {
  if (d.length < SIZE || !d.subarray(0, 8).equals(MARK)) throw new Error('that account is not a study on the docket'); const k = i => Buffer.from(d.subarray(8 + 32 * i, 40 + 32 * i)), n = i => Number(d.readBigUInt64LE(168 + 8 * i)), looks = n(4);
  return { sponsor: k(0), assessor: k(1), protocol: k(2), calls: k(3), labels: k(4), state: STATES[n(0)] ?? `unknown (${n(0)})`, recall: n(1), stray: n(2), z2: n(3), look: n(5), looks: Array.from({ length: looks }, (_, i) => ({ positives: n(6 + i), negatives: n(10 + i) })), hits: n(14), misses: n(15), strays: n(16), clean: n(17), openedAt: n(18), due: n(19), committedAt: n(20), settledAt: n(21) };
}
/** What the registered statistic really promises, worked out again from the record alone. */
export function audit(s) { const r = everPasses('recall', s.recall, s.z2, s.looks.map(l => l.positives), s.recall / 10000), t = everPasses('stray', s.stray, s.z2, s.looks.map(l => l.negatives), s.stray / 10000), worst = Math.max(r, t); return { recall: r, stray: t, worst, confidence: [99, 95, 90].find(c => worst <= (100 - c) / 200 + 1e-12) ?? null }; }
const pct = (x, d = 1) => `${(100 * x).toFixed(d).replace(/\.?0+$/, '')}%`;
export function renderPlan(p) {
  const P = p.looks.reduce((a, l) => a + l.positives, 0), N = p.looks.reduce((a, l) => a + l.negatives, 0), good = { recall: (p.recall + 10000) / 20000, stray: p.stray / 20000 }, w = power(p, p.looks, good), t = Math.max(p.textbook.recall, p.textbook.stray);
  return [`THE RULE  recall at least ${pct(p.recall / 10000, 2)} and strays at most ${pct(p.stray / 10000, 2)}, at ${p.confidence}% confidence`, '', ...p.looks.map((l, i) => `  look ${i + 1}   ${l.positives} new positives, ${l.negatives} new negatives${w.byLook[i] >= 0.0005 ? `. A good screen stops here ${pct(w.byLook[i])} of the time` : ''}`), '',
    `  on the threshold   a screen exactly at ${pct(p.recall / 10000, 2)} recall meets that half at some look ${pct(p.exact.recall, 2)} of the time, and one exactly at ${pct(p.stray / 10000, 2)} strays ${pct(p.exact.stray, 2)}. The promise is ${pct(p.alpha, 2)}. Worked out exactly for these looks.`,
    ...(t > p.alpha ? [`                     The textbook statistic would have let ${pct(t, 2)} through, so z squared is ${(p.z2 / 10000).toFixed(4)} and not ${(Z2[p.confidence] / 10000).toFixed(4)}.`] : []),
    `  a good screen      half way between the bar and perfect (${pct(good.recall, 2)} recall, ${pct(good.stray, 2)} strays), it passes ${pct(w.passes)} of the time with ${P} positives and ${N} negatives in all. Simulated.`].join('\n');
}
export function render(s, name = k => k.toString('hex'), now = null) {
  const a = audit(s), np = s.hits + s.misses, nn = s.strays + s.clean, head = { open: 'OPEN', committed: 'COMMITTED', passed: 'PASSED', failed: 'FAILED', lapsed: 'LAPSED' }[s.state] ?? s.state, over = now !== null && now > s.due && ['open', 'committed'].includes(s.state);
  return [`${head}  ${s.look} of ${s.looks.length} planned looks taken${over ? '. Its deadline has passed, so anyone may mark it lapsed' : ''}`, '', `  rule       recall at least ${pct(s.recall / 10000, 2)}, strays at most ${pct(s.stray / 10000, 2)}, z squared ${(s.z2 / 10000).toFixed(4)}`, `  looks      ${s.looks.map(l => `${l.positives}/${l.negatives}`).join(', ')} new positives/negatives`,
    ...(np ? [`  found      ${s.hits} of ${np} caught (${pct(s.hits / np)}), ${s.strays} of ${nn} flagged wrongly (${pct(s.strays / nn)}), counted by the program`] : ['  found      nothing judged yet']), `  sponsor    ${name(s.sponsor)}`, `  assessor   ${name(s.assessor)}`, `  protocol   sha256 ${s.protocol.toString('hex')}`, `  slots      opened ${s.openedAt}, due ${s.due}${s.committedAt ? `, last sealed ${s.committedAt}` : ''}${s.settledAt ? `, last judged ${s.settledAt}` : ''}`, '',
    a.confidence ? `  audit      a screen on the threshold would pass ${pct(a.worst, 2)} of the time over these looks: the ${a.confidence}% promise holds` : `  audit      a screen on the threshold would pass ${pct(a.worst, 2)} of the time over these looks. That is weaker than 90% confidence`].join('\n');
}
/** A study's whole life in Charmer's machine. bank: a Bank; so: the program file. */
export class Rehearsal {
  constructor(so = fs.readFileSync(FILE), bank = new Bank({ slot: 100 })) { this.program = Buffer.alloc(32, 0x0d); this.prog = new Program(readElf(so)); this.bank = bank; this.sponsor = Buffer.alloc(32, 0xa1); this.assessor = Buffer.alloc(32, 0xb2); for (const key of [this.sponsor, this.assessor]) bank.set({ key, lamports: 10n ** 10n }); bank.set({ key: SYSTEM, lamports: 1n, executable: true }); }
  send(ix, o) { const r = this.bank.send(this.prog, ix.program, ix.data, ix.metas, o); return { ...r, error: r.ok ? null : ERRORS[Number(r.code)] ?? r.why }; }
  study(protocol) { return studyAddress(this.program, this.sponsor, protocol); } read(protocol) { return decode(this.bank.get(this.study(protocol)).data); }
}
export { sha };
