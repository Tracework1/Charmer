// The duel. Every proof about a Solana program in aeyakovenko/svm-antt rests on one thing taken on
// trust: its model of the sBPF machine (src/sBPF/Isa.antt). Charmer has a second machine, written
// apart from it. This makes random programs, aimed at the places where two readings of a machine
// come apart (shifts, 32-bit sign extension, division by zero, signed compares, the edges of memory,
// calls), runs each on both, and has AnTT's kernel say whether they agree, to the step.
// A disagreement is a bug in one of the two machines. Which one is for a person to decide.
import fs from 'node:fs'; import os from 'node:os'; import path from 'node:path'; import { spawnSync } from 'node:child_process';
import { decodeAll, show, verify, murmur3 } from './isa.js'; import { Program, run } from './vm.js'; import { toIsa } from './reach.js'; import { rng } from './bytes.js';
const ins = (opc, dst = 0, src = 0, off = 0, imm = 0) => { const b = Buffer.alloc(8); b[0] = opc; b[1] = (src << 4) | dst; b.writeInt16LE(off, 2); b.writeInt32LE(imm | 0, 4); return b; };
const lddw = (d, v) => [ins(0x18, d, 0, 0, Number(v & 0xffffffffn)), ins(0, 0, 0, 0, Number((v >> 32n) & 0xffffffffn))];
const U = (1n << 64n) - 1n, STACK = 1n << 33n, HEAP = 3n << 32n, INPUT = 1n << 34n;
const EDGE = [0n, 1n, 2n, 3n, 7n, 31n, 32n, 33n, 63n, 64n, 65n, 255n, 0x7fffn, 0x8000n, 0xffffn, 0x7fffffffn, 0x80000000n, 0xffffffffn, 0x100000000n, 0x100000001n, 0x7fffffffffffffffn, 0x8000000000000000n, U, U - 1n, 0xfffffffffffffff8n, 0xffffffff80000000n, 0xffffffff7fffffffn];
const IMM = [0, 1, 2, -1, -2, 7, 31, 32, 33, 63, 64, 65, 127, 128, 255, 256, 0x7fff, 0x8000, 0xffff, 0x7fffffff, -0x80000000, -0x7fffffff, 0x10000];
const ALUOPS = [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12], JOPS = [1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13], LDX = [0x71, 0x69, 0x61, 0x79], STX = [0x73, 0x6b, 0x63, 0x7b], ST = [0x72, 0x6a, 0x62, 0x7a];
/** One random program: { bytes, input }. Jumps only go forward and loops count down, so every program ends. */
export function program(r, o = {}) {
  const body = [], val = () => { const t = r(); return t < .5 ? r.pick(EDGE) : t < .75 ? r.big(64) : t < .9 ? r.big(1 + r.int(64)) : (U - r.big(1 + r.int(40))) & U; }, imm = () => (r() < .7 ? r.pick(IMM) : (r.int(0x7fffffff) - 0x40000000) | 0), reg = () => r.int(10), input = r() < .4 ? Buffer.from(Array.from({ length: 8 * r.int(5) }, () => r.int(256))) : Buffer.alloc(0);
  const push = (...b) => body.push(...b.flat());
  for (const k of [0, 2, 3, 4, 5, 6, 7, 8, 9]) push(lddw(k, val())); // every register starts with something worth computing on
  if (r() < .5) push(lddw(6 + r.int(3), r.pick([STACK, STACK + 4096n, STACK + 262144n - 8n, STACK + 262144n, HEAP, HEAP + 32760n, HEAP + 32768n, INPUT, INPUT + 8n, 0n, 1n << 32n, 5n << 32n]) + BigInt(r.int(3) * 8 - 8) & U));
  const n = 4 + r.int(18), slots = []; // filled below, then jumps are pointed at real instruction starts
  for (let k = 0; k < n; k++) { const t = r();
    if (t < .46) { const op = r.pick(ALUOPS), c = r() < .5 ? 7 : 4; slots.push(r() < .5 ? [ins((op << 4) | c | 8, reg(), reg())] : [ins((op << 4) | c, reg(), 0, 0, imm())]); }
    else if (t < .49) slots.push([ins(r() < .5 ? 0x87 : 0x84, reg())]);
    else if (t < .53) slots.push(lddw(reg(), val()));
    else if (t < .70) { const base = r() < .7 ? 10 : 6 + r.int(3), off = base === 10 ? (r() < .85 ? -8 * (1 + r.int(12)) + r.pick([0, 0, 0, 1, 3]) : r.pick([-4096, -4097, 0, 8, 4088, 32767, -32768])) : r.pick([0, 0, 8, -8, 1, 7, -1, 16]); const w = r.int(4);
      slots.push([r() < .45 ? ins(LDX[w], reg(), base, off) : r() < .7 ? ins(STX[w], base, reg(), off) : ins(ST[w], base, 0, off, imm())]); }
    else if (t < .9) slots.push([{ jump: true, op: r.pick(JOPS), c: r() < .7 ? 5 : 6, regsrc: r() < .5, d: reg(), s: reg(), imm: imm() }]);
    else if (t < .94) slots.push([{ ja: true }]);
    else slots.push([{ call: true, x: r() < .25 }]);
  }
  const loop = r() < .25 ? 1 + r.int(5) : 0; // a short countdown on r9
  // lay it out: prologue, [loop head], slots, [loop tail], fold, exit, callee
  const out = [...body]; if (loop) out.push(...lddw(9, BigInt(loop)));
  const head = out.length, starts = []; let at = head; for (const s of slots) { starts.push(at); at += s.length === 2 && Buffer.isBuffer(s[0]) ? 2 : 1; if (s[0].call && s[0].x) at += 2; }
  const tail = at, after = tail + (loop ? 2 : 0), fold = o.say ? 16 : 9, exitAt = after + fold, callee = exitAt + 1; let pc = head;
  for (let k = 0; k < slots.length; k++) { const s = slots[k][0];
    if (Buffer.isBuffer(s)) { out.push(...slots[k]); pc += slots[k].length; continue; }
    const targets = [...starts.slice(k + 1), tail], to = r.pick(targets);
    if (s.jump) { out.push(ins((s.op << 4) | s.c | (s.regsrc ? 8 : 0), s.d, s.regsrc ? s.s : 0, to - pc - 1, s.regsrc ? 0 : s.imm)); pc++; }
    else if (s.ja) { out.push(ins(0x05, 0, 0, to - pc - 1)); pc++; }
    else if (s.x) { const t8 = (1n << 32n) + 8n * BigInt(callee) + (r() < .1 ? 8n * 4000n : 0n); out.push(...lddw(5, t8), ins(0x8d, 5)); pc += 3; }
    else { out.push(ins(0x85, 0, 1, 0, callee - pc - 1)); pc++; }
  }
  if (loop) out.push(ins(0x17, 9, 0, 0, 1), ins(0x55, 9, 0, head - (tail + 1) - 1, 0));
  for (let k = 1; k <= 9; k++) out.push(ins(0xaf, 0, k));
  if (o.say) out.push(ins(0xbf, 1, 0), ...[2, 3, 4, 5].map(k => ins(0xb7, k)), ins(0x85, 0, 0, 0, murmur3('sol_log_64_') | 0), ins(0xb7, 0)); // the real VM shows r0 only as a log
  out.push(ins(0x95));
  // the callee: a little work, sometimes one more call down, then back
  out.push(ins(0x07, 6, 0, 0, imm()), ins(0x7b, 10, 6, -8), ins(0x79, 7, 10, -8), ins(r.pick([0x0f, 0x2f, 0xaf, 0x1f]), 0, 7)); if (r() < .04) out.push(ins(0x85, 0, 1, 0, -5)); out.push(ins(0x95));
  return { bytes: Buffer.concat(out), input };
}
const asProgram = bytes => { const p = Object.create(Program.prototype); p.code = decodeAll(bytes); p.rodata = Buffer.alloc(0); p.entry = 0; p.functions = []; return p; };
/** What Charmer's machine says of one program: { stat: halted|faulted, r0, steps }, or null if it didn't end in the budget. */
export function mine(g) { const x = run(asProgram(g.bytes), { input: g.input, budget: 6000 }); if (x.status === 'budget') return null; if (x.status === 'blind') return null; return { stat: x.status === 'exit' ? 'halted' : 'faulted', r0: x.r0, steps: x.steps + (x.status === 'exit' ? 0 : 0), why: x.why }; }
const HEAD = ['from Prim.Native.Nat use ℕ', 'from std.Bool use true', 'from std.List use List, [], ◌∷◌', 'from std.Path use refl, ◌≡◌'];
const USE = 'from svm.sBPF.Isa use Insn, reg, imm, alu64, alu32, lddw, lddw2, ldx, stx, st, ja, jmp, jmp32, call, syscall, callx, exit, aadd, asub, amul, adiv, aor, aand, alsh, ashr, aneg, amod, axor, amov, asar, jeq, jgt, jge, jset, jne, jsgt, jsge, jlt, jle, jslt, jsle, Cfg, St, Stat, halted, faulted, running, Mem, SysRes, sysErr, run, start, One';
const DEFS = ['abbrev noHost : ℕ → (ℕ → ℕ) → Mem → One → SysRes One', 'noHost h rs m u = sysErr 0', '', 'abbrev cfg : List Insn → Cfg', 'cfg code = record { code = code; ro = []; inOk = λ u o w s. true; host = noHost; faultCode = λ u a w s. 0; tick = λ u. std.Option.some u }', '', 'abbrev outcome : St → Stat × ℕ', 'outcome s = (s.stat, s.regs 0)', ''];
const UNFOLD = 'unfolding run svm.sBPF.Isa.step start svm.sBPF.Isa.fetch svm.sBPF.Isa.exec svm.sBPF.Isa.setOpt svm.sBPF.Isa.setOptE svm.sBPF.Isa.memOptE svm.sBPF.Isa.alu svm.sBPF.Isa.branch svm.sBPF.Isa.cnd svm.sBPF.Isa.setR svm.sBPF.Isa.wsub svm.sBPF.Isa.operand svm.sBPF.Isa.sext32 svm.sBPF.Isa.goto svm.sBPF.Isa.jtgt svm.sBPF.Isa.ret svm.sBPF.Isa.wadd native.List.replicate svm.Bytes.byte svm.Bytes.rd svm.Bytes.wr svm.sBPF.Isa.alu32f svm.sBPF.Isa.arsh64 svm.sBPF.Isa.callTo svm.sBPF.Isa.ctgt svm.sBPF.Isa.xtgt svm.sBPF.Isa.fault svm.sBPF.Isa.inside svm.sBPF.Isa.load svm.sBPF.Isa.memOpt svm.sBPF.Isa.neg64 svm.sBPF.Isa.regs0 svm.sBPF.Isa.sext16 svm.sBPF.Isa.sext32of svm.sBPF.Isa.slt64 svm.sBPF.Isa.store svm.sBPF.Isa.sysRet svm.sBPF.Isa.wmul';
// A planted mistake, for testing the duel itself: hand svm-antt's machine a logical shift where the program has an arithmetic one.
let PLANT = false; export const plant = on => { PLANT = !!on; };
export const isaCode = bytes => { const c = decodeAll(bytes); return `[ ${c.map((i, pc) => { const t = toIsa(i, c[pc + 1]); return PLANT ? t.replace(' asar ', ' ashr ') : t; }).join(', ')} ]`; };
const claim = (name, g, m) => [`${name} : outcome (run (cfg ${isaCode(g.bytes)}) ${m.steps} (start [ ${[...g.input].join(', ')} ])) ≡ (${m.stat}, ${m.r0})`.replace('(start [  ])', '(start [])'), UNFOLD, `${name} = refl`, ''];
function antt(bin, args, o = {}) { const r = spawnSync(bin, args, { encoding: 'utf8', maxBuffer: 1 << 28, timeout: o.timeout ?? 1200000, env: { ...process.env, TERM: 'dumb' } }); if (r.error) throw new Error(r.error.code === 'ETIMEDOUT' ? 'antt took too long' : `antt didn't run: ${r.error.message}`); return `${r.stdout}\n${r.stderr}`; }
function project(dir, a, svm, text) { fs.mkdirSync(path.join(dir, 'src'), { recursive: true }); fs.writeFileSync(path.join(dir, 'src', 'Duel.antt'), text); fs.writeFileSync(path.join(dir, 'src', 'Lib.antt'), 'pub mod Duel\n'); fs.writeFileSync(path.join(dir, 'antt-project.json'), JSON.stringify({ name: 'duel', mounts: { std: a.lib, native: path.join(a.lib, 'native'), svm: path.resolve(svm) }, 'native-extensions': ['nat'] })); }
/** Has the kernel judge a batch. Gives the indexes it refused. */
export function judge(batch, a, svm, dir, cache = false) {
  const lines = [...HEAD, USE, '', ...DEFS]; batch.forEach((b, i) => lines.push(...claim(`d-${i}`, b.g, b.m))); project(dir, a, svm, lines.join('\n'));
  const said = antt(a.bin, ['check', ...(cache ? [] : ['--no-cache']), '-j', '1', path.join(dir, 'src')]), sum = /Duel\.antt: (\d+) declaration\(s\) admitted, (\d+) rejected/.exec(said); if (!sum) throw new Error(`antt gave no verdict:\n${said.trim().split('\n').slice(-6).join('\n')}`);
  const bad = new Set(), big = new Set(); for (const e of said.matchAll(/Duel\.antt:(\d+):\d+: (?!warning)([^\n]*)/g)) { for (let k = Number(e[1]) - 1; k >= 0; k--) { const n = /^d-(\d+) : outcome/.exec(lines[k]); if (n) { (/ResourceLimit|step limit|memory limit|arena/i.test(e[2]) ? big : bad).add(Number(n[1])); break; } } } for (const i of big) bad.delete(i);
  if (Number(sum[2]) !== bad.size + big.size || Number(sum[1]) !== 3 + batch.length - bad.size - big.size) { if (!bad.size && !big.size) throw new Error(`antt refused something Charmer can't place:\n${said.trim().split('\n').filter(l => !/warning/.test(l)).slice(0, 8).join('\n')}`); }
  return { bad: [...bad], big: [...big] };
}
/** What svm-antt's machine itself says of a program, by normalising the run. "(halted, 5)" or the like. */
export function theirs(g, steps, a, svm, dir) {
  project(dir, a, svm, [...HEAD, USE, '', ...DEFS, 'abbrev v : Stat × ℕ', `v = outcome (run (cfg ${isaCode(g.bytes)}) ${steps} (start [ ${[...g.input].join(', ')} ]))`.replace('(start [  ])', '(start [])'), ''].join('\n'));
  const said = antt(a.bin, ['nf', '--no-cache', path.join(dir, 'src', 'Duel.antt'), 'v']); const m = /\(?\s*(halted|faulted|running)\s*,\s*(\d+)\s*\)?/.exec(said); return m ? { stat: m[1], r0: BigInt(m[2]) } : { raw: said.trim().split('\n').slice(-3).join(' ').slice(0, 300) };
}
/** Cuts a disagreeing program down while the two machines still disagree. */
export function shrink(g, a, svm, dir) {
  const differs = h => { const m = mine(h); if (!m) return false; if (verify(decodeAll(h.bytes)).length) return false; try { return judge([{ g: h, m }], a, svm, dir, true).bad.length === 1; } catch { return false; } };
  let cur = g, n = cur.bytes.length / 8; const nop = ins(0xb7, 4, 0, 0, 0); // overwrite, never delete: the jumps keep their targets
  for (let i = 0; i < n; i++) { const c = decodeAll(cur.bytes)[i]; if (['lddw2', 'exit'].includes(c.k) || (c.k === 'alu64' && c.op === 'mov' && c.dst === 4 && !c.reg && !c.imm)) continue; const b = Buffer.from(cur.bytes); nop.copy(b, i * 8); if (c.k === 'lddw') nop.copy(b, (i + 1) * 8); const h = { bytes: b, input: cur.input }; if (differs(h)) cur = h; }
  return cur;
}
export const listing = g => decodeAll(g.bytes).map((i, pc) => `  ${String(pc).padStart(3)}  ${show(i)}`).filter(l => !/mov64 r4, 0$/.test(l)).join('\n');
/** o: { programs, seed, batch, onBatch }. Gives { programs, steps, agreed, found: [{ listing, input, charmer, svmAntt }], seconds }. */
export function duel(a, svm, o = {}) {
  plant(o.plant); const r = rng(o.seed ?? 1), want = o.programs ?? 2000, size = o.batch ?? 400, dir = fs.mkdtempSync(path.join(os.tmpdir(), 'charmer-duel-')), t0 = Date.now(), out = { programs: 0, steps: 0, agreed: 0, halted: 0, faulted: 0, tooBig: 0, found: [] };
  try { while (out.programs < want && out.found.length < (o.stop ?? 5)) { const batch = []; while (batch.length < Math.min(size, want - out.programs)) { const g = program(r); if (verify(decodeAll(g.bytes)).length) continue; const m = mine(g); if (!m || m.steps > (o.maxSteps ?? 90)) continue; batch.push({ g, m }); }
      const v = judge(batch, a, svm, dir), bad = v.bad, skip = new Set(v.big); out.tooBig += skip.size; const judged = batch.filter((_, i) => !skip.has(i)); out.programs += judged.length; out.agreed += judged.length - bad.length; for (const b of judged) { out.steps += b.m.steps; out[b.m.stat]++; }
      for (const i of bad.slice(0, 3)) { let s = o.shrink === false ? batch[i].g : shrink(batch[i].g, a, svm, dir); if (judge([{ g: s, m: mine(s) }], a, svm, dir).bad.length !== 1) s = batch[i].g; const m = mine(s); out.found.push({ listing: listing(s), input: [...s.input], charmer: { stat: m.stat, r0: String(m.r0), steps: m.steps, why: m.why }, svmAntt: (t => (t.raw ? t : { stat: t.stat, r0: String(t.r0) }))(theirs(s, m.steps, a, svm, dir)), bytes: s.bytes.toString('hex') }); }
      o.onBatch?.(out); } } finally { plant(false); fs.rmSync(dir, { recursive: true, force: true }); }
  out.seconds = (Date.now() - t0) / 1000; return out;
}
export function render(r) {
  const n = x => x.toLocaleString('en-US'), out = [`${n(r.programs)} random sBPF programs, ${n(r.steps)} machine steps, run on both machines. ${n(r.halted)} ended, ${n(r.faulted)} faulted.`, ''];
  if (!r.found.length) out.push(`AGREED   on all ${n(r.programs)}: the same end, the same r0, in the same number of steps. AnTT's kernel checked each one.`);
  else { out.push(`DISAGREE on ${r.programs - r.agreed} of ${n(r.programs)}. One of the two machines is wrong about these:`); for (const f of r.found) out.push('', f.listing, f.input.length ? `  input bytes: ${f.input.join(' ')}` : '  no input', `  Charmer's machine: ${f.charmer.stat}, r0 = ${f.charmer.r0}, after ${f.charmer.steps} steps${f.charmer.why ? ` (${f.charmer.why})` : ''}`, `  svm-antt's machine: ${f.svmAntt.raw ?? `${f.svmAntt.stat}, r0 = ${f.svmAntt.r0}, after the same ${f.charmer.steps} steps`}`); }
  if (r.tooBig) out.push('', `${r.tooBig} more were too long for the kernel to run inside its step limit, and are not counted.`); out.push('', `${r.seconds.toFixed(0)} s. Random programs find what they happen to hit. Agreement here is evidence, not a proof that the machines are the same.`); return out.join('\n');
}
