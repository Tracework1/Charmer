// "Nothing here reaches SBF." That is what the README of Anatoly Yakovenko's Percolator port says of
// its own proofs, and it names what would: an sBPF machine in AnTT and the deployed bytes run on it.
// He wrote that machine (aeyakovenko/svm-antt, src/sBPF/Isa.antt). This takes a Rattle program all
// the way to it. The compiled bytes are written out as a value of that machine's own instruction
// type, each contract function is called on it through a small stub, and AnTT's kernel is asked to
// run the machine and agree, by `refl`, with what Charmer's machine returned.
// So for each run it is the proof checker, not Charmer, that says what those bytes compute.
import fs from 'node:fs'; import os from 'node:os'; import path from 'node:path'; import { spawnSync } from 'node:child_process';
import { readElf } from './elf.js'; import { Program, run } from './vm.js'; import { contracts, rangeOf, wordsOf } from './contract.js'; import { inputs, allowed, broken, words, resultOf, showCall, rng } from './bytes.js';
const A = { add: 'aadd', sub: 'asub', mul: 'amul', div: 'adiv', or: 'aor', and: 'aand', lsh: 'alsh', rsh: 'ashr', neg: 'aneg', mod: 'amod', xor: 'axor', mov: 'amov', arsh: 'asar' };
const NAMES = ['Insn', 'reg', 'imm', 'alu64', 'alu32', 'lddw', 'lddw2', 'ldx', 'stx', 'st', 'ja', 'jmp', 'jmp32', 'call', 'syscall', 'callx', 'exit', ...Object.values(A), 'jeq', 'jgt', 'jge', 'jset', 'jne', 'jsgt', 'jsge', 'jlt', 'jle', 'jslt', 'jsle', 'Cfg', 'St', 'Stat', 'halted', 'Mem', 'SysRes', 'sysErr', 'run', 'start', 'One'];
// the definitions `refl` has to see through: svm-antt's own list, from its machine tests
const UNFOLD = 'unfolding run svm.sBPF.Isa.step start svm.sBPF.Isa.fetch svm.sBPF.Isa.exec svm.sBPF.Isa.setOpt svm.sBPF.Isa.setOptE svm.sBPF.Isa.memOptE svm.sBPF.Isa.alu svm.sBPF.Isa.branch svm.sBPF.Isa.cnd svm.sBPF.Isa.setR svm.sBPF.Isa.wsub svm.sBPF.Isa.operand svm.sBPF.Isa.sext32 svm.sBPF.Isa.goto svm.sBPF.Isa.jtgt svm.sBPF.Isa.ret svm.sBPF.Isa.wadd native.List.replicate svm.Bytes.byte svm.Bytes.rd svm.Bytes.wr svm.sBPF.Isa.alu32f svm.sBPF.Isa.arsh64 svm.sBPF.Isa.callTo svm.sBPF.Isa.ctgt svm.sBPF.Isa.fault svm.sBPF.Isa.inside svm.sBPF.Isa.load svm.sBPF.Isa.memOpt svm.sBPF.Isa.neg64 svm.sBPF.Isa.regs0 svm.sBPF.Isa.sext16 svm.sBPF.Isa.sext32of svm.sBPF.Isa.slt64 svm.sBPF.Isa.store svm.sBPF.Isa.sysRet svm.sBPF.Isa.wmul';
/** One decoded instruction as a value of svm-antt's Insn. `next` is the slot after it, for lddw's high word. */
export function toIsa(i, next) {
  const u32 = i.imm >>> 0, u16 = i.off & 0xffff, src = i.reg ? `(reg ${i.src})` : `(imm ${u32})`;
  switch (i.k) {
    case 'alu64': case 'alu32': return `${i.k} ${A[i.op]} ${i.dst} ${src}`; case 'lddw': return `lddw ${i.dst} ${BigInt(u32) | (BigInt((next?.imm ?? 0) >>> 0) << 32n)}`; case 'lddw2': return `lddw2 ${u32}`;
    case 'ldx': return `ldx ${i.w} ${i.dst} ${i.src} ${u16}`; case 'stx': return `stx ${i.w} ${i.dst} ${i.src} ${u16}`; case 'st': return `st ${i.w} ${i.dst} ${u16} ${u32}`;
    case 'ja': return `ja ${u16}`; case 'jmp': case 'jmp32': return `${i.k} ${i.op} ${i.dst} ${src} ${u16}`; case 'call': return `call ${u32}`; case 'syscall': return `syscall ${i.hash}`; case 'callx': return `callx ${i.dst}`; case 'exit': return 'exit';
  }
  throw new Error(`instruction ${i.opc} has no place in svm-antt's machine`);
}
const safe = s => s.replace(/[^A-Za-z0-9]/g, '-');
/** Writes the AnTT module. g: { source, plain }. Gives { text, cases: [{ name, fn, call, gives, steps }], left: [{ fn, why }] }. */
export function module_(g, o = {}) {
  const { fns, consts } = contracts(g.source), prog = new Program(readElf(g.plain)), r = rng(o.seed), cases = [], left = [], per = o.per ?? 8;
  if (prog.code.some(i => i.k === 'bad')) throw new Error('the program has a byte that is no sBPF v3 instruction');
  const out = ['-- Written by Charmer. Each theorem says: svm-antt\'s sBPF machine, run by AnTT\'s kernel on these', '-- compiled bytes, halts with this value in r0. The value is what Charmer\'s own machine returned.', 'from Prim.Native.Nat use ℕ', 'from std.Bool use true', 'from std.List use List, [], ◌∷◌', 'from std.Path use refl, ◌≡◌', `from svm.sBPF.Isa use ${NAMES.join(', ')}`, '',
    'abbrev noHost : ℕ → (ℕ → ℕ) → Mem → One → SysRes One', 'noHost h rs m u = sysErr 0', '', 'abbrev cfg : List Insn → Cfg', 'cfg code = record { code = code; ro = []; inOk = λ u o w s. true; host = noHost; faultCode = λ u a w s. 0; tick = λ u. std.Option.some u }', '', 'abbrev outcome : St → Stat × ℕ', 'outcome s = (s.stat, s.regs 0)', '',
    `-- the program: ${prog.code.length} instruction slots, as the loader reads them`, 'abbrev body : List Insn', `body = [ ${prog.code.map((i, pc) => toIsa(i, prog.code[pc + 1])).join(', ')} ]`, ''];
  for (const f of fns) {
    const pc = prog.at(f.name); if (f.name === 'entrypoint') continue; if (pc === undefined) { left.push({ fn: f.name, why: 'the program file has no function of this name' }); continue; }
    if (f.params.some(p => !rangeOf(p.type)) || !f.ret || !rangeOf(f.ret) || f.ret === 'u128' || f.params.reduce((n, p) => n + wordsOf(p.type), 0) > 5) { left.push({ fn: f.name, why: 'it does not take and return whole numbers in registers' }); continue; }
    const picked = []; let all; try { all = inputs(f, consts, r, 400).filter(a => allowed(f, consts, a)); } catch (e) { left.push({ fn: f.name, why: e.message }); continue; }
    const runs = all.map(a => ({ a, x: run(prog, { pc, regs: [0n, ...words(f.params, a)], budget: 20000 }) })).filter(z => z.x.status === 'exit' && !z.x.syscalls);
    runs.sort((p, q) => q.x.steps - p.x.steps); for (let k = 0; k < runs.length && picked.length < per; k += Math.max(1, Math.floor(runs.length / per))) picked.push(runs[k]);
    if (!picked.length) { left.push({ fn: f.name, why: 'no run of it ends without a syscall, and this host plays none' }); continue; }
    picked.forEach(({ a, x }, k) => { const w = words(f.params, a), name = `${safe(f.name)}-${k + 1}`, stub = w.map((v, j) => `lddw ${j + 1} ${v} ∷ lddw2 ${v >> 32n}`).concat([`call ${1 + pc}`, 'exit']).join(' ∷ '), steps = x.steps + w.length + 2, bad = broken(f, consts, a, resultOf(f.ret, x));
      out.push(`-- ${showCall(f, a)} = ${resultOf(f.ret, x)}${bad ? `, which breaks ${bad.label ?? 'an ensures'}` : ''}`, `${name} : outcome (run (cfg (${stub} ∷ body)) ${steps + 4} (start [])) ≡ (halted, ${x.r0})`, UNFOLD, `${name} = refl`, ''); cases.push({ name, fn: f.name, call: showCall(f, a), gives: String(resultOf(f.ret, x)), steps, breaks: bad?.label ?? null }); });
  }
  return { text: out.join('\n'), cases, left, instructions: prog.code.length };
}
export const HOW = `charmer reach needs two things that are not part of Charmer:

  1. antt, Anthropic's proof checker. charmer prove says how to build it. Point to it with --antt or ANTT.
  2. svm-antt, Anatoly Yakovenko's model of the Solana machine, laid out as its README says:
       git clone https://github.com/aeyakovenko/svm-antt
       ln -s /path/to/rattle-checkout-parent rattle-src     (so that ../rattle-src/rattle/antt/lib exists beside it)
     Point to it with --svm or SVM_ANTT.

Without them, charmer reach --out DIR still writes the AnTT module, for you to check where they are.`;
/** Has AnTT check the module against svm-antt. antt: { bin, lib }. Gives { ok, admitted, rejected: [name], seconds, said }. */
export function check(m, antt, svm, o = {}) {
  const dir = o.out ?? fs.mkdtempSync(path.join(os.tmpdir(), 'charmer-reach-')); try {
    fs.mkdirSync(path.join(dir, 'src'), { recursive: true }); fs.writeFileSync(path.join(dir, 'src', 'Reach.antt'), m.text); fs.writeFileSync(path.join(dir, 'src', 'Lib.antt'), 'pub mod Reach\n');
    fs.writeFileSync(path.join(dir, 'antt-project.json'), JSON.stringify({ name: 'reach', mounts: { std: antt.lib, native: path.join(antt.lib, 'native'), svm: path.resolve(svm) }, 'native-extensions': ['nat'] }));
    const t = Date.now(), r = spawnSync(antt.bin, ['check', '--no-cache', path.join(dir, 'src')], { encoding: 'utf8', maxBuffer: 1 << 28, timeout: o.timeout ?? 900000, env: { ...process.env, TERM: 'dumb' } }); if (r.error) throw new Error(r.error.code === 'ETIMEDOUT' ? 'antt took too long' : `antt didn't run: ${r.error.message}`);
    const said = `${r.stdout}\n${r.stderr}`, sum = /Reach\.antt: (\d+) declaration\(s\) admitted, (\d+) rejected/.exec(said), lines = m.text.split('\n'), rejected = new Set();
    for (const e of said.matchAll(/Reach\.antt:(\d+):\d+: (?!warning)/g)) { for (let k = Number(e[1]) - 1; k >= 0; k--) { const n = /^([A-Za-z0-9-]+) : outcome/.exec(lines[k]); if (n) { rejected.add(n[1]); break; } } }
    const fixed = 4, admitted = sum ? Number(sum[1]) : 0; return { ok: r.status === 0 && !!sum && Number(sum[2]) === 0 && admitted === fixed + m.cases.length, admitted: Math.max(0, admitted - fixed), rejected: [...rejected], seconds: (Date.now() - t) / 1000, said: said.trim().split('\n').filter(l => !/warning/.test(l)).slice(-6).join('\n') };
  } finally { if (!o.out) fs.rmSync(dir, { recursive: true, force: true }); }
}
export function render(m, v, file) {
  const out = [`${file}: ${m.instructions.toLocaleString('en-US')} instruction slots written as a value of svm-antt's machine, ${m.cases.length} runs stated as theorems`, ''], by = new Map(); for (const c of m.cases) by.set(c.fn, [...(by.get(c.fn) ?? []), c]);
  for (const [fn, cs] of by) { const bad = v ? cs.filter(c => v.rejected.includes(c.name)) : [];
    out.push(!v ? `WRITTEN  ${fn}  ${cs.length} runs, not checked here` : bad.length || !v.ok && !v.rejected.length ? `REFUSED  ${fn}  AnTT does not agree${bad.length ? ` on ${bad.length} of ${cs.length} runs` : ''}` : `REACHED  ${fn}  ${cs.length} of ${cs.length} runs: AnTT's kernel ran the bytes on svm-antt's machine and got what Charmer's machine got`);
    for (const c of (bad.length ? bad : cs).slice(0, bad.length ? 6 : 3)) out.push(`         ${c.call} = ${c.gives}, in ${c.steps} machine steps${c.breaks ? ` (this breaks \`${c.breaks}\`, and the machines agree that it does)` : ''}`); }
  for (const l of m.left) out.push(`LEFT     ${l.fn}  ${l.why}`);
  if (v && !v.ok) out.push('', 'antt said:', v.said); if (v) out.push('', `Checked in ${v.seconds.toFixed(1)} s, with no cache.`);
  out.push('', 'Each theorem is one run, closed by refl. Together they say that two machines written apart agree on these', 'bytes for these inputs. They do not say it for every input: that theorem is still to be proved.'); return out.join('\n');
}
