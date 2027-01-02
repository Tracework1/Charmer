// The real VM, when it is here: LiteSVM (the Agave runtime as a library) through the Python package
// solders. Charmer itself depends on neither. This is how its own machine is checked against Solana's.
import { spawnSync } from 'node:child_process'; import { fileURLToPath } from 'node:url';
import { decodeAll, verify, murmur3 } from './isa.js'; import { Program, run } from './vm.js'; import { program, listing } from './duel.js'; import { rng } from './bytes.js'; import { serialize } from './input.js';
const SCRIPT = fileURLToPath(new URL('./agave.py', import.meta.url)), b64 = x => Buffer.from(x).toString('base64');
export const HOW = `this needs the real Solana VM, which is not part of Charmer:\n\n  python3 -m venv .svm && .svm/bin/pip install solders\n  export SVM_PYTHON=$PWD/.svm/bin/python`;
export function findVm(given) { for (const p of [given, process.env.SVM_PYTHON, 'python3'].filter(Boolean)) { const r = spawnSync(p, ['-c', 'import solders.litesvm,importlib.metadata as m;print(m.version("solders"))'], { encoding: 'utf8', timeout: 60000 }); if (r.status === 0) return { python: p, version: r.stdout.trim() }; } return null; }
/** Sends commands to the real VM, in order, and gives an answer for each. */
export function ask(vm, commands) {
  const r = spawnSync(vm.python, [SCRIPT], { input: commands.map(c => JSON.stringify(c)).join('\n') + '\n', encoding: 'utf8', maxBuffer: 1 << 29, timeout: 900000 }); if (r.error) throw new Error(`the Solana VM didn't run: ${r.error.message}`);
  const out = r.stdout.trim().split('\n').filter(Boolean).map(l => JSON.parse(l)); if (out.length !== commands.length) throw new Error(`the Solana VM stopped after ${out.length} of ${commands.length} commands: ${r.stderr.trim().split('\n').slice(-3).join(' ')}`); return out;
}
export const key = b64;
/** A program file around bare code: the smallest ELF the strict v3 loader takes. Read-only data first at 0, code at 2^32. */
export function wrap(text, entry = 0) {
  const h = Buffer.alloc(64 + 56), n = text.length; h.writeUInt32BE(0x7f454c46, 0); h[4] = 2; h[5] = 1; h[6] = 1; h.writeUInt16LE(3, 16); h.writeUInt16LE(247, 18); h.writeUInt32LE(1, 20); h.writeBigUInt64LE((1n << 32n) + 8n * BigInt(entry), 24); h.writeBigUInt64LE(64n, 32); h.writeUInt32LE(3, 48); h.writeUInt16LE(64, 52); h.writeUInt16LE(56, 54); h.writeUInt16LE(1, 56); h.writeUInt16LE(64, 58);
  h.writeUInt32LE(1, 64); h.writeUInt32LE(1, 68); h.writeBigUInt64LE(120n, 72); h.writeBigUInt64LE(1n << 32n, 80); h.writeBigUInt64LE(1n << 32n, 88); h.writeBigUInt64LE(BigInt(n), 96); h.writeBigUInt64LE(BigInt(n), 104); h.writeBigUInt64LE(8n, 112); return Buffer.concat([h, text]);
}
/** Charmer's machine against the real one on random programs. o: { programs, seed, batch }. The compute meter must agree to the unit. */
export function duel(vm, o = {}) {
  const r = rng(o.seed ?? 1), want = o.programs ?? 2000, size = o.batch ?? 500, out = { programs: 0, steps: 0, agreed: 0, halted: 0, faulted: 0, found: [], version: vm.version, why: {} }, t0 = Date.now();
  while (out.programs < want && out.found.length < (o.stop ?? 5)) {
    const batch = []; while (batch.length < Math.min(size, want - out.programs)) { const g = program(r, { say: true }), code = decodeAll(g.bytes); if (verify(code).length) continue; const p = Object.create(Program.prototype); p.code = code; p.rodata = Buffer.alloc(0); p.entry = 0; p.functions = []; const id = Buffer.alloc(32, 7); id.writeUInt32LE(batch.length + 1, 0); const x = run(p, { input: serialize([], g.input, id), budget: 20000 }); if (x.status === 'budget' || x.status === 'blind') continue; batch.push({ g, x, id }); }
    const cmds = [{ op: 'reset' }]; batch.forEach((b, i) => { const id = b.id; cmds.push({ op: 'program', id: b64(id), elf: b64(wrap(b.g.bytes)) }, { op: 'tx', id: b64(id), data: b64(b.g.input), metas: [] }); });
    const a = ask(vm, cmds);
    batch.forEach((b, i) => { const load = a[1 + 2 * i], t = a[2 + 2 * i]; out.programs++; out.steps += b.x.steps; const ended = b.x.status === 'exit'; out[ended ? 'halted' : 'faulted']++; let why = null, theirs = null;
      if (!load.ok) why = `the real loader refused it: ${load.why}`; else if (!t.ok) why = t.why; else { const log = t.logs.find(l => l.startsWith('Program log: 0x')); theirs = { ended: !t.err, r0: log ? BigInt(log.slice(13).split(',')[0]) : null, cu: t.cu, err: t.err, last: t.logs.at(-1) }; const mine = b.x.logs[0]?.split(' ')[0];
        if (theirs.ended !== ended) why = 'one ended and the other did not'; else if (ended && String(theirs.r0) !== mine) why = 'different r0'; else if (ended && t.cu !== b.x.steps + 100) why = 'different compute'; }
      if (why) { const k = why.replace(/\d+/g, 'N'); out.why[k] = (out.why[k] ?? 0) + 1; if (out.found.length < (o.stop ?? 5)) out.found.push({ why, listing: listing(b.g), bytes: b.g.bytes.toString('hex'), input: [...b.g.input], charmer: { status: b.x.status, r0: b.x.logs[0]?.split(' ')[0] ?? null, steps: b.x.steps, why: b.x.why }, real: theirs && { ...theirs, r0: theirs.r0 === null ? null : String(theirs.r0) } }); } else out.agreed++; });
    o.onBatch?.(out);
  }
  out.seconds = (Date.now() - t0) / 1000; return out;
}
/** The same transactions through Charmer's bank and the real runtime. steps: [{ slot?, ix }]. Every account named must match, byte for byte, after every step. */
export function mirror(vm, bank, prog, elf, programId, steps, start) {
  const cmds = [{ op: 'reset' }, { op: 'program', id: b64(programId), elf: b64(elf) }, { op: 'slot', slot: bank.slot }, ...start.map(a => ({ op: 'set', key: b64(a.key), lamports: String(a.lamports), data: b64(a.data ?? Buffer.alloc(0)), owner: b64(a.owner ?? Buffer.alloc(32)) }))], marks = [], head = cmds.length; for (const a of start) bank.set(a);
  const keys = new Map(); for (const s of steps) { if (s.slot) { cmds.push({ op: 'slot', slot: s.slot }); } for (const m of s.ix.metas) if (!m.key.equals(Buffer.alloc(32))) keys.set(m.key.toString('hex'), m.key); marks.push(cmds.length); cmds.push({ op: 'tx', id: b64(programId), data: b64(s.ix.data), metas: s.ix.metas.map(m => ({ key: b64(m.key), signer: m.signer, writable: m.writable })) }, { op: 'get', keys: [...keys.values()].map(b64) }); s.keys = [...keys.values()]; }
  const a = ask(vm, cmds), out = { steps: 0, passed: 0, refused: 0, differ: [], codes: {} }; for (let i = 0; i < head; i++) if (!a[i].ok) throw new Error(`the real VM would not set up: ${a[i].why}`);
  steps.forEach((s, i) => { if (s.slot) bank.slot = s.slot; const mine = bank.send(prog, programId, s.ix.data, s.ix.metas), t = a[marks[i]], g = a[marks[i] + 1]; out.steps++; let why = null; if (!t.ok) why = `the real VM could not take it: ${t.why}`; else { const ok = !t.err, code = /Custom\((?:InstructionErrorCustom\()?(\d+)|InstructionErrorCustom\((\d+)\)|custom program error: 0x([0-9a-f]+)/.exec(`${t.err} ${t.logs.join(' ')}`), n = code ? (code[3] ? parseInt(code[3], 16) : Number(code[1] ?? code[2])) : null; const key = ok ? 'passed' : n !== null ? `error ${n}` : 'stopped'; out.codes[key] = (out.codes[key] ?? 0) + 1; ok ? out.passed++ : out.refused++;
      if (ok !== mine.ok) why = `the real VM ${ok ? 'took' : 'refused'} it and Charmer's ${mine.ok ? 'took' : 'refused'} it`; else if (!ok && n !== null && mine.code !== null && BigInt(n) !== mine.code) why = 'different errors';
      else s.keys.forEach((k, j) => { const x = g.accounts[j], y = bank.get(k); if (why) return; const d = x ? Buffer.from(x.data, 'base64') : Buffer.alloc(0); if (!d.equals(y.data) || (x ? BigInt(x.lamports) : 0n) !== y.lamports || (x ? !Buffer.from(x.owner, 'base64').equals(y.owner) : false)) why = `account ${j} differs afterwards`; }); }
    if (why) out.differ.push({ step: i, why, real: { err: t.err, logs: t.logs?.slice(-4) }, mine: { ok: mine.ok, why: mine.why, code: mine.code === null || mine.code === undefined ? null : String(mine.code) } }); });
  out.compute = steps.map((s, i) => a[marks[i]].cu); out.errors = steps.map((s, i) => a[marks[i]].err); return out;
}
export function render(r) { const n = x => x.toLocaleString('en-US'), out = [`${n(r.programs)} random sBPF programs, ${n(r.steps)} machine steps, run on Charmer's machine and on the real Solana VM (solders ${r.version}). ${n(r.halted)} ended, ${n(r.faulted)} faulted.`, '']; if (r.agreed === r.programs) out.push(`AGREED   on all ${n(r.programs)}: the same end, the same r0, and the same compute units.`); else { out.push(`DISAGREE on ${r.programs - r.agreed} of ${n(r.programs)}. The real VM is right by definition, so Charmer is wrong about these:`); for (const f of r.found) out.push('', `  ${f.why}`, f.listing, `  Charmer: ${f.charmer.status}, r0 ${f.charmer.r0}, ${f.charmer.steps} steps`, `  Solana:  ${f.real ? `${f.real.ended ? 'exit' : 'failed'}, r0 ${f.real.r0}, ${f.real.cu} compute units` : 'refused to load it'}`); } out.push('', `${r.seconds.toFixed(1)} s. Evidence from random programs, not a proof.`); return out.join('\n'); }
