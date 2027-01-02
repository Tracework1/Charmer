// Holds a Rattle contract against the bytes that ship. Compilers to Solana set contracts aside, and
// a source proof says nothing about the emitted code, so this runs the compiled program itself, in
// Charmer's own sBPF machine, and asks three things of it:
//   1. does every ensures hold for what the bytes return, on inputs the requires allows?
//   2. if one instruction of those bytes were wrong, would the contract notice?
//   3. does the optimised build that ships behave as the plain build does, through the real entrypoint?
// It runs the bytes. It does not prove them.
import fs from 'node:fs'; import os from 'node:os'; import path from 'node:path'; import { spawnSync } from 'node:child_process';
import { readElf } from './elf.js'; import { Program, run } from './vm.js'; import { verify, show, decode } from './isa.js'; import { contracts, value, rangeOf, wordsOf, Blind } from './contract.js'; import { serialize, readBack } from './input.js';
export const rng = seed => { let a = (seed ?? 7) >>> 0; const r = () => { a = (a + 0x6d2b79f5) | 0; let t = Math.imul(a ^ (a >>> 15), 1 | a); t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t; return ((t ^ (t >>> 14)) >>> 0) / 4294967296; }; r.int = n => Math.floor(r() * n); r.pick = xs => xs[r.int(xs.length)]; r.big = bits => { let v = 0n; for (let i = 0; i < bits; i += 30) v = (v << 30n) | BigInt(r.int(1 << 30)); return v & ((1n << BigInt(bits)) - 1n); }; return r; };
const M64 = (1n << 64n) - 1n;
/** Values worth trying for a type: its edges, the edges of narrower types, and the file's own constants with their neighbours. */
function edges(type, consts) {
  const [lo, hi] = rangeOf(type); const s = new Set(); const add = v => { if (v >= lo && v <= hi) s.add(v); };
  for (const v of [lo, lo + 1n, 0n, 1n, 2n, 3n, 7n, 10n, 100n, hi, hi - 1n, hi / 2n, hi / 2n + 1n, 255n, 256n, 65535n, 65536n, (1n << 32n) - 1n, 1n << 32n, (1n << 32n) + 1n, (1n << 63n) - 1n, 1n << 63n, M64, M64 + 1n]) add(v);
  for (const c of Object.values(consts)) for (const d of [-1n, 0n, 1n]) { add(c + d); add(c * 2n + d); } return [...s];
}
const randomOf = (type, r) => { const [lo, hi] = rangeOf(type); const bits = hi.toString(2).length; const v = r.big(1 + r.int(bits)); return lo < 0n ? (r() < .5 ? -v - 1n : v) : v > hi ? hi : v; };
const words = (params, args) => params.flatMap((p, i) => (p.type === 'u128' ? [args[i] & M64, args[i] >> 64n] : [BigInt.asUintN(64, args[i])]));
const resultOf = (ret, x) => { if (!ret) return 0n; if (ret === 'u128') return x.r0 | (x.r1 << 64n); const [lo] = rangeOf(ret); return lo < 0n ? BigInt.asIntN(64, x.r0) : x.r0; };
const call = (f, args) => `${f.name}(${args.map((a, i) => (f.params[i].type === 'bool' ? (a ? 'true' : 'false') : String(a))).join(', ')})`;
const envOf = (f, consts, args, result) => { const e = { ...consts }; f.params.forEach((p, i) => { e[p.name] = args[i]; }); if (result !== undefined) e.result = result; return e; };
/** 1 the requires holds, 0 it doesn't. Throws Blind if a requires can't be worked out. */
const allowed = (f, consts, args) => { const e = envOf(f, consts, args); for (const c of f.requires) { if (c.blind) throw new Blind(c.blind); if (!value(c.tree, e)) return 0; } return 1; };
/** The first ensures that is false of this result, or null. Clauses that can't be worked out for this input are counted in `blind`. */
const broken = (f, consts, args, result, blind, judged) => { const e = envOf(f, consts, args, result); for (const c of f.ensures) { if (c.blind) { blind?.add(c.blind); continue; } let v; try { v = value(c.tree, e); } catch (x) { if (!(x instanceof Blind)) throw x; blind?.add(x.message); continue; } if (judged) judged.n++; if (!v) return c; } return null; };
function inputs(f, consts, r, want) {
  const sets = f.params.map(p => edges(p.type, consts)); const out = [], seen = new Set(); const push = a => { const k = a.join(','); if (!seen.has(k)) { seen.add(k); out.push(a); } };
  const total = sets.reduce((n, s) => n * s.length, 1);
  if (total <= want) { const go = (i, acc) => { if (i === sets.length) return push(acc); for (const v of sets[i]) go(i + 1, [...acc, v]); }; go(0, []); } else for (let k = 0; k < want; k++) push(sets.map(s => r.pick(s)));
  for (let k = 0; k < want / 2; k++) { const a = f.params.map((p, i) => (r() < .4 ? r.pick(sets[i]) : randomOf(p.type, r))); if (a.length > 1 && r() < .35) { const i = r.int(a.length), j = r.int(a.length), [lo, hi] = rangeOf(f.params[i].type), v = a[j] + BigInt(r.int(3) - 1); if (i !== j && v >= lo && v <= hi) a[i] = v; } push(a); }
  if (f.requires.length) for (let k = 0, ok = 0; k < want * 6 && ok < want / 2; k++) { const a = f.params.map((p, i) => (r() < .5 ? r.pick(sets[i]) : randomOf(p.type, r))); try { if (allowed(f, consts, a)) { ok++; push(a); } } catch { break; } }
  return out;
}
const SWAP = { jeq: 'jne', jne: 'jeq', jgt: 'jge', jge: 'jgt', jlt: 'jle', jle: 'jlt', jsgt: 'jsge', jsge: 'jsgt', jslt: 'jsle', jsle: 'jslt' };
/** One-instruction changes to a function's bytes: the mistakes a compiler or a hand could make. */
export function mutants(code, from, to) {
  const out = []; for (let pc = from; pc < to; pc++) { const i = code[pc];
    if ((i.k === 'jmp' || i.k === 'jmp32') && SWAP[i.op]) out.push({ pc, now: { ...i, op: SWAP[i.op] } });
    if ((i.k === 'alu64' || i.k === 'alu32') && (i.op === 'add' || i.op === 'sub') && i.dst !== 10) out.push({ pc, now: { ...i, op: i.op === 'add' ? 'sub' : 'add' } });
    if (!i.reg && ((i.k === 'alu64' || i.k === 'alu32') && ['add', 'sub', 'mov', 'mul', 'div', 'mod', 'lsh', 'rsh'].includes(i.op) || i.k === 'jmp' || i.k === 'jmp32') && i.imm < 0x7fffffff) out.push({ pc, now: { ...i, imm: i.imm + 1 } });
  } return out;
}
export { inputs, allowed, broken, words, resultOf, call as showCall };
/** Checks one contract against the function's bytes. */
export function checkFunction(prog, f, consts, o = {}) {
  const out = { name: f.name, line: f.line, status: 'blind', runs: 0, found: [], aborts: null, outside: null, blind: [], wrong: null }; const r = rng(o.seed);
  const pc = prog.at(f.name); if (pc === undefined) return { ...out, status: 'missing', why: 'the program file has no function of this name. An optimising build folds small functions into their callers' };
  if (!f.ensures.length) return { ...out, why: 'it has no ensures, so there is nothing to hold the bytes to' };
  if (f.params.some(p => !rangeOf(p.type)) || f.ret && !rangeOf(f.ret)) return { ...out, why: `it takes or returns ${[...f.params.map(p => p.type), f.ret].find(t => t && !rangeOf(t))}, and Charmer calls bytes with whole numbers only` };
  if (f.params.reduce((n, p) => n + wordsOf(p.type), 0) > 5) return { ...out, why: 'it takes more than five words of arguments' };
  const go = (args, swap, budget) => run(prog, { pc, regs: [0n, ...words(f.params, args)], swap, budget: budget ?? o.budget ?? 100000 });
  const blind = new Set(), valid = [], base = [], fails = new Map(), judged = { n: 0 }; let all;
  try { all = inputs(f, consts, r, o.inputs ?? 3000); for (const a of all) { if (!allowed(f, consts, a)) { if (!out.outside && f.requires.length) { const x = go(a); const c = x.status === 'exit' ? broken(f, consts, a, resultOf(f.ret, x)) : null; if (x.status !== 'exit' || c) out.outside = { call: call(f, a), gives: x.status === 'exit' ? String(resultOf(f.ret, x)) : null, why: x.status === 'exit' ? null : x.why, breaks: c?.label ?? c?.text ?? null }; } continue; }
    const x = go(a); out.runs++; valid.push(a); base.push(x.status === 'exit' ? resultOf(f.ret, x) : x.status);
    if (x.status !== 'exit') { if (x.status === 'blind') return { ...out, why: x.why }; out.aborts ??= { call: call(f, a), why: x.why }; continue; }
    const c = broken(f, consts, a, resultOf(f.ret, x), blind, judged); if (c && !fails.has(c)) fails.set(c, a); } } catch (e) { if (e instanceof Blind) return { ...out, why: `a requires Charmer can't work out: ${e.message}` }; throw e; }
  out.blind = [...blind]; if (!out.runs) return { ...out, why: 'none of the inputs tried meets its requires' }; if (!judged.n && !fails.size) return { ...out, why: out.aborts ? `the bytes stop for every input tried, such as ${out.aborts.call}: ${out.aborts.why}` : `Charmer can't work out its ensures: ${out.blind[0] ?? 'no clause could be judged'}` };
  for (const [c, a0] of fails) { // make the example as small as it will go
    let a = a0; const still = b => { try { if (!allowed(f, consts, b)) return false; const x = go(b); return x.status === 'exit' && broken(f, consts, b, resultOf(f.ret, x)) === c; } catch { return false; } };
    const mag = v => (v < 0n ? -v : v); for (let again = true, n = 0; again && n < 600;) { again = false; for (let i = 0; i < a.length && !again; i++) for (const v of [0n, 1n, 2n, 3n, a[i] / 2n, a[i] - 1n]) { if (mag(v) >= mag(a[i]) || v < rangeOf(f.params[i].type)[0]) continue; n++; const b = a.map((x, j) => (j === i ? v : x)); if (still(b)) { a = b; again = true; break; } } }
    const x = go(a); out.found.push({ call: call(f, a), gives: String(resultOf(f.ret, x)), label: c.label, says: c.text, line: c.line });
  }
  out.status = out.found.length ? 'broken' : 'holds';
  if (out.status === 'holds' && o.wrong !== false) { // would the contract notice wrong bytes?
    const end = prog.functions.find(g => g.pc > pc)?.pc ?? prog.code.length, ms = mutants(prog.code, pc, end), until = Date.now() + (o.ms ?? 4000), pick = valid.length > 160 ? valid.filter((_, i) => i % Math.ceil(valid.length / 160) === 0) : valid, at = pick.map(a => base[valid.indexOf(a)]);
    const w = { tried: 0, of: ms.length, caught: 0, crashed: 0, same: 0, silent: [] }; let steps = 0; for (const a of pick.slice(0, 20)) steps = Math.max(steps, go(a).steps);
    for (const m of ms) { if (Date.now() > until) break; w.tried++; const swap = new Map([[m.pc, m.now]]); let kind = 'same', ex = null;
      for (let k = 0; k < pick.length; k++) { const x = go(pick[k], swap, steps * 20 + 2000); if (x.status !== 'exit') { if (at[k] === x.status) continue; kind = 'crashed'; break; } const v = resultOf(f.ret, x); if (v === at[k]) continue; if (broken(f, consts, pick[k], v)) { kind = 'caught'; break; } kind = 'silent'; ex ??= { call: call(f, pick[k]), had: String(at[k]), got: String(v) }; }
      if (kind === 'silent') w.silent.push({ pc: m.pc, was: show(prog.code[m.pc]), now: show(m.now), ...ex }); else w[kind]++; }
    out.wrong = w;
  }
  return out;
}
// ---- the whole program, through its entrypoint
const ARG = { u8: 1, u16: 2, u32: 4, u64: 8, u128: 16, i8: 1, i16: 2, i32: 4, i64: 8, bool: 1, pubkey: 32, Pubkey: 32 };
function transaction(idl, r, pool, programId) {
  const ix = r.pick(idl.instructions), parts = [Buffer.from([ix.discriminator & 255])];
  for (const a of ix.args ?? []) { const n = ARG[a.type]; if (!n) { parts.push(Buffer.from(Array.from({ length: r.int(40) }, () => r.int(256)))); continue; } const b = Buffer.alloc(n); if (a.type === 'bool') b[0] = r.int(2); else if (n === 32) r.pick(pool).copy(b); else { const v = r() < .5 ? r.pick(edges(n === 16 ? 'u128' : `u${n * 8}`, {})) : r.big(1 + r.int(n * 8)); for (let i = 0; i < n; i++) b[i] = Number((v >> BigInt(8 * i)) & 255n); } parts.push(b); }
  let data = Buffer.concat(parts); if (r() < .06) data = data.subarray(0, r.int(data.length + 1)); else if (r() < .04) data = Buffer.concat([data, Buffer.from([r.int(256)])]);
  const accounts = (ix.accounts ?? []).map(a => { const len = r.pick([0, 0, 8, 16, 40, 64, 128, 165, 200]), d = Buffer.alloc(len); if (r() < .6) for (let i = 0; i < len; i++) d[i] = r() < .5 ? r.int(256) : r.int(3);
    return { name: a.name, key: r.pick(pool), owner: r() < .6 ? programId : r() < .5 ? Buffer.alloc(32) : r.pick(pool), lamports: r() < .3 ? 0n : r.big(1 + r.int(50)), data: d, signer: r() < .88 ? !!a.signer : !a.signer, writable: r() < .88 ? !!a.writable : !a.writable, executable: r() < .03 }; });
  if (accounts.length && r() < .05) accounts.pop(); if (accounts.length > 1 && r() < .06) accounts[accounts.length - 1] = { dup: r.int(accounts.length - 1) }; return { ix: ix.name, data, accounts };
}
const twist = (t, r) => { const c = { ix: t.ix, data: Buffer.from(t.data), accounts: t.accounts.map(a => (a.dup !== undefined ? { ...a } : { ...a, data: Buffer.from(a.data) })) }; const k = r.int(4), a = c.accounts.length ? r.pick(c.accounts) : null;
  if (k === 0 && c.data.length > 1) c.data[1 + r.int(c.data.length - 1)] = r.int(256); else if (k === 1 && a?.data?.length) a.data[r.int(a.data.length)] = r.int(256); else if (k === 2 && a && a.dup === undefined) a[r.pick(['signer', 'writable'])] = r() < .5; else if (a && a.dup === undefined) a.lamports = r.big(1 + r.int(60)); return c; };
const outcome = x => (x.status === 'exit' ? `returns ${x.r0}` : x.status === 'blind' ? x.why : `${x.status}: ${x.why}`);
/** Runs the same transactions through two builds of one program. They must agree on everything a transaction can see. */
export function compare(shipped, ref, idl, o = {}) {
  const r = rng(o.seed), programId = Buffer.alloc(32, 7), pool = Array.from({ length: 6 }, (_, i) => Buffer.alloc(32, 0x10 + i)); pool.push(programId, Buffer.alloc(32));
  const out = { runs: 0, differ: [], results: {}, blind: [], reached: 0, of: shipped.code.filter(i => i.k !== 'lddw2').length }; if (!idl?.instructions?.length) return { ...out, why: 'the program declares no instructions to call' };
  const seen = new Uint8Array(shipped.code.length), corpus = [], until = Date.now() + (o.ms ?? 4000), names = new Map((idl.errors ?? []).map(e => [String(e.code), e.name])), blind = new Set();
  for (let n = 0; n < (o.runs ?? 3000) && Date.now() < until; n++) {
    const t = corpus.length && r() < .5 ? twist(r.pick(corpus), r) : transaction(idl, r, pool, programId); const input = serialize(t.accounts, t.data, programId);
    const world = { slot: 100, program: programId, given: t.accounts.filter(x => x.dup === undefined) }, a = run(shipped, { input, cover: true, budget: 200000, world }), b = run(ref, { input, budget: 400000, world }); out.runs++;
    let fresh = false; for (let i = 0; i < seen.length; i++) if (a.pcs[i] && !seen[i]) { seen[i] = 1; fresh = true; } if (fresh) corpus.push(t);
    const key = a.status === 'exit' ? (a.r0 === 0n ? 'ok' : names.get(String(a.r0)) ?? `error ${a.r0}`) : a.status; out.results[key] = (out.results[key] ?? 0) + 1; if (a.status === 'blind') blind.add(a.why);
    let what = null; if (a.status !== b.status || a.status === 'exit' && a.r0 !== b.r0) what = 'the outcome'; else if (a.logs.join('\n') !== b.logs.join('\n')) what = 'the log'; else if (a.status === 'exit' && a.r0 === 0n) { const x = readBack(a.input), y = readBack(b.input); if (x.some((p, i) => p.dup === undefined && (p.lamports !== y[i].lamports || !p.owner.equals(y[i].owner) || !p.data.equals(y[i].data)))) what = 'the accounts afterwards'; }
    if (what && out.differ.length < 5) out.differ.push({ instruction: t.ix, what, shipped: what === 'the log' ? a.logs.join(' | ').slice(0, 160) : outcome(a), plain: what === 'the log' ? b.logs.join(' | ').slice(0, 160) : outcome(b), data: t.data.toString('hex'), accounts: t.accounts.map(c => (c.dup !== undefined ? `repeat of ${c.dup}` : `${c.name}${c.signer ? ' signer' : ''}${c.writable ? ' writable' : ''} ${c.data.length} bytes`)) });
  }
  out.reached = shipped.code.reduce((n, i, pc) => n + (i.k !== 'lddw2' && seen[pc] ? 1 : 0), 0); out.blind = [...blind]; return out;
}
// ---- the compiler, when it is here
export function findRattlec(given) { const names = [given, process.env.RATTLEC, ...(process.env.PATH ?? '').split(path.delimiter).filter(Boolean).map(d => path.join(d, 'rattlec'))].filter(Boolean); return names.find(f => { try { return fs.statSync(f).isFile(); } catch { return false; } }) ?? null; }
export const HOW = `charmer bytes needs a compiled program. Either give it one:

  charmer bytes src/lib.rt --so program.so --plain program-noopt.so

or let it compile the source itself with rattlec, the Rattle compiler for Solana:

  git clone https://github.com/RattleSolana/rattlec && cd rattlec && cargo build --release
  export RATTLEC=$PWD/target/release/rattlec`;
/** Compiles a source file twice: as it ships, and plain (no optimiser), where every function keeps its own bytes. */
export function build(file, rattlec) {
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), 'charmer-svm-')); try { const one = (name, extra) => { const so = path.join(dir, name), r = spawnSync(rattlec, ['build', file, '-o', so, '--idl', `${so}.json`, ...extra], { encoding: 'utf8', timeout: 120000 }); if (r.status !== 0 || !fs.existsSync(so)) throw new Error(`rattlec could not compile ${file}:\n${(r.stderr || r.stdout || String(r.error ?? '')).trim().split('\n').slice(0, 12).join('\n')}`); return { so: fs.readFileSync(so), idl: JSON.parse(fs.readFileSync(`${so}.json`, 'utf8')) }; };
    const a = one('shipped.so', []), b = one('plain.so', ['--no-opt']); return { shipped: a.so, plain: b.so, idl: a.idl }; } finally { fs.rmSync(dir, { recursive: true, force: true }); }
}
/** Everything, for one program. g: { source, shipped, plain, idl, given } as text and buffers. */
export function check(g, o = {}) {
  const { fns, consts } = contracts(g.source); const se = readElf(g.shipped), shipped = new Program(se), plain = g.plain ? new Program(readElf(g.plain)) : null;
  const out = { bytes: se.size, instructions: shipped.code.length, version: se.version, notes: se.notes, refused: verify(shipped.code), same: g.given ? g.given.equals(g.shipped) : null, functions: [], entry: null };
  for (const f of fns) { if (o.only && f.name !== o.only) continue; if (f.name === 'entrypoint') continue; // A function is held to its contract on the plain build. An optimiser may keep a function's name in the shipped build and still
    // specialise its body to the only values its callers pass, so calling it there with other arguments proves nothing.
    const where = plain ?? shipped; const r = checkFunction(where, f, consts, o); r.build = where === shipped ? 'shipped' : 'plain'; out.functions.push(r); }
  if (plain && g.idl && o.entry !== false) out.entry = compare(shipped, plain, g.idl, o);
  out.ok = !out.refused.length && out.same !== false && !out.functions.some(f => f.status === 'broken') && !(out.entry?.differ.length); return out;
}
const n = x => x.toLocaleString('en-US');
export function render(r, file, o = {}) {
  const out = [`${file}: ${n(r.bytes)} bytes of sBPF v${r.version}, ${n(r.instructions)} instructions`]; for (const x of r.notes) out.push(`  note: ${x}`);
  if (r.refused.length) { out.push('', `REFUSED  a loader would not take this file:`); for (const b of r.refused.slice(0, 6)) out.push(`         instruction ${b.pc}: ${b.why}`); }
  if (r.same === false) out.push('', 'DIFFERS  the program file you gave is not what this source compiles to. Everything below is about the source\'s own build.'); else if (r.same) out.push('  the program file you gave is byte for byte what this source compiles to');
  out.push('');
  for (const f of r.functions) {
    const tag = { holds: 'HOLDS  ', broken: 'BROKEN ', blind: 'BLIND  ', missing: 'MISSING' }[f.status]; const on = f.build === 'plain' ? ' (plain build)' : ' (shipped build, which an optimiser may have specialised: give --plain to be sure)';
    if (f.status === 'holds') { out.push(`${tag}  ${f.name}  line ${f.line}  every ensures held on the bytes, for ${n(f.runs)} inputs${on}`); const w = f.wrong; if (w) { const judged = w.caught + w.silent.length; out.push(`         wrong bytes: of ${judged + w.crashed} one-instruction changes that alter what it does, the contract catches ${w.caught}${w.crashed ? `, ${w.crashed} crash` : ''}${w.silent.length ? ` and ${w.silent.length} pass unnoticed` : ''}${w.tried < w.of ? ` (${w.tried} of ${w.of} tried before time ran out)` : ''}`); for (const s of w.silent.slice(0, o.short ? 1 : 3)) out.push(`         it would still accept instruction ${s.pc} as \`${s.now}\` in place of \`${s.was}\`: ${s.call} would give ${s.got} and not ${s.had}`); } if (f.aborts) out.push(`         inside its requires, the bytes stop for ${f.aborts.call}: ${f.aborts.why}`); }
    else if (f.status === 'broken') for (const x of f.found) out.push(`${tag}  ${f.name}  line ${x.line}  the bytes break ${x.label ? `\`${x.label}\`` : 'an ensures'}: ${x.call} returns ${x.gives}`, `         it promises { ${x.says} }${on}`);
    else out.push(`${tag}  ${f.name}  line ${f.line}  ${f.why}`);
    if (f.outside && !o.short) out.push(`         outside its requires nothing is promised: ${f.outside.call} ${f.outside.gives !== null ? `returns ${f.outside.gives}${f.outside.breaks ? `, which breaks \`${f.outside.breaks}\`` : ''}` : `stops (${f.outside.why})`}. Every caller has to check first, because the compiler doesn't.`);
    if (f.blind?.length && f.status !== 'blind') out.push(`         not judged: ${f.blind[0]}`);
  }
  const e = r.entry; if (e) { out.push(''); if (e.why) out.push(`ENTRY    ${e.why}`); else { out.push(e.differ.length ? `DIFFER   the shipped build and the plain build disagree on ${e.differ.length === 5 ? 'at least 5' : e.differ.length} of ${n(e.runs)} transactions` : `SAME     the shipped build and the plain build agree on ${n(e.runs)} transactions through the entrypoint`); for (const d of e.differ.slice(0, 3)) out.push(`         ${d.instruction} (data ${d.data}): ${d.what}. Shipped: ${d.shipped}. Plain: ${d.plain}`); out.push(`         reached ${Math.round(100 * e.reached / e.of)}% of the shipped instructions. Outcomes: ${Object.entries(e.results).sort((a, b) => b[1] - a[1]).slice(0, 6).map(([k, v]) => `${k} ${n(v)}`).join(', ')}`); for (const b of e.blind.slice(0, 2)) out.push(`         stops where ${b}`); } }
  out.push('', 'This runs the bytes in Charmer\'s own sBPF machine. It is a test of the compiled program, not a proof of it.'); return out.join('\n');
}
void decode;
