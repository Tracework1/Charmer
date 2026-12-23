// Proves a crate's functions with Anthropic's own proof checker, AnTT. Charmer writes the lemmas, and AnTT decides.
import fs from 'node:fs'; import os from 'node:os'; import path from 'node:path'; import { spawnSync } from 'node:child_process';
import { load, where } from './engine/load.js'; import { hunt, nameOf, promises } from './engine/hunt.js'; import { project } from './engine/prove.js';
const isFile = f => { try { return fs.statSync(f).isFile(); } catch { return false; } };
/** Where antt and its library are: { bin, lib } or { why }. */
export function findAntt(given) {
  const names = [given, process.env.ANTT, ...(process.env.PATH ?? '').split(path.delimiter).filter(Boolean).map(d => path.join(d, 'antt'))].filter(Boolean); const bin = given ? isFile(given) && given : names.find(isFile);
  if (!bin) return { why: given ? `there is no file ${given}` : 'no antt here' }; const real = fs.realpathSync(bin); const has = d => isFile(path.join(d, 'native', 'src', 'Nat.antt')) && isFile(path.join(d, 'src', 'List.antt'));
  if (process.env.ANTT_LIB) return has(process.env.ANTT_LIB) ? { bin: real, lib: path.resolve(process.env.ANTT_LIB) } : { why: `ANTT_LIB is ${process.env.ANTT_LIB}, which isn't antt's lib folder` };
  for (let d = path.dirname(real); ; d = path.dirname(d)) { for (const x of [path.join(d, 'lib'), path.join(d, 'antt', 'lib'), path.join(d, 'rattle', 'antt', 'lib')]) if (has(x)) return { bin: real, lib: x }; if (path.dirname(d) === d) return { why: 'antt is here, but not its library. Set ANTT_LIB to the antt/lib folder of your copy of anthropics/rattle' }; }
}
export const HOW = `charmer prove needs Anthropic's proof checker, antt. Build it once, on Linux, with Rust installed:

  git clone https://github.com/anthropics/rattle
  cd rattle/antt && cargo build --release -p antt
  export ANTT=$PWD/target/release/antt

If it runs out of memory, this uses about 5 GB in place of 9:

  CARGO_PROFILE_RELEASE_LTO=off CARGO_PROFILE_RELEASE_OPT_LEVEL=1 CARGO_PROFILE_RELEASE_CODEGEN_UNITS=16 cargo build --release -j1 -p antt`;
const hintsOf = files => [...(files['src/Hints.antt'] ?? '').matchAll(/^pub ([^\s:]+) :/gm)].map(m => m[1]);
/** Checks an AnTT project: { byName: Map(name → { ok, why }), broken: [message] }. */
export function check(files, antt, o = {}) {
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), 'charmer-')); try {
    for (const [f, t] of Object.entries(files)) { fs.mkdirSync(path.dirname(path.join(dir, f)), { recursive: true }); fs.writeFileSync(path.join(dir, f), t); } fs.writeFileSync(path.join(dir, 'antt-project.json'), JSON.stringify({ name: 'charmer', mounts: { std: antt.lib, native: path.join(antt.lib, 'native') }, 'native-extensions': ['nat'] }));
    const r = spawnSync(antt.bin, ['report', path.join(dir, 'src', 'Proofs.antt')], { encoding: 'utf8', maxBuffer: 1 << 30, timeout: o.timeout ?? 300000 }); if (r.error) throw new Error(r.error.code === 'ETIMEDOUT' ? 'antt took too long' : `antt didn't run: ${r.error.message}`);
    let j; try { j = JSON.parse(r.stdout); } catch { throw new Error(`antt gave no report: ${(r.stderr || r.stdout).trim().slice(0, 400)}`); }
    const byName = new Map(), broken = [], refused = []; for (const d of j.declarations ?? []) { const e = d.errors?.[0]; byName.set(d.name, { ok: d.status === 'admitted' && !d.assumed && !d.depends_on_holes?.length && !d.depends_on_unadmitted?.length, status: d.status, why: e?.finding ?? e?.message ?? d.obligations?.[0]?.origin?.describe ?? null }); }
    for (const m of j.modules ?? []) if (/^charmer\./.test(m.name) && m.name !== 'charmer.Proofs' && !/^accepted$/.test(m.verdict)) { const bad = m.declaration_reports?.filter(d => d.status !== 'admitted') ?? []; const what = m.name === 'charmer.Hints' ? 'proofs/Charmer.antt' : m.name === 'charmer.Specs' ? 'specs/Lib.antt' : `specs/${m.name.slice(14).replace(/\./g, '/')}.antt`; if (m.name === 'charmer.Hints') refused.push(...(bad.length ? bad.map(d => d.name) : hintsOf(files))); for (const d of bad.length ? bad : [{}]) { const caught = j.caught?.some(c => c.declaration === d.name && c.module === m.name); broken.push(`${what}${d.name ? `, ${d.name}` : ''}: ${d.errors?.[0]?.message?.split('\n')[0] ?? m.stopped?.message ?? (caught ? 'refused' : m.verdict)}`); } }
    if (!byName.size) { const s = j.stopped; broken.push(typeof s === 'string' ? s : s?.message ?? JSON.stringify(s ?? j.verdict)); } return { byName, broken, refused, verdict: j.verdict, version: j.antt?.kernel_build };
  } finally { fs.rmSync(dir, { recursive: true, force: true }); }
}
/** Builds a proof project and has antt check it, again without any helper that antt refuses. make({ without }) builds it. */
export function prover(make, antt, o = {}) {
  const without = [], notes = []; let ext = null; for (let k = 0; ; k++) { const project = make({ without, ext }); const v = project.goals.length ? check(project.files, antt, o) : { byName: new Map(), broken: [], refused: [] }; notes.push(...v.broken.filter(b => !notes.includes(b))); const bad = [...project.helpers.filter(h => !v.byName.get(h)?.ok), ...project.hints.filter(h => v.refused.includes(h))]; if (!bad.length && !ext) { const open = project.goals.filter(g => g.kind === 'pin' && !v.byName.get(g.name)?.ok).map(g => g.name); if (open.length) { ext = new Set(open); continue; } } if (!bad.length || k > 5 || !project.goals.length) return { project, broken: notes, ok: n => !!v.byName.get(n)?.ok, about: n => v.byName.get(n), version: v.version }; without.push(...bad); }
}
/** Proves the functions of a crate. status: proved, open (a lemma isn't proved), broken (a real input breaks it), left (Charmer can't put it into lemmas). */
export function prove(files, main, antt, o = {}) {
  const p = load(files, main); const fns = p.targets.filter(f => !o.only || nameOf(f) === o.only || f.name === o.only); const out = [], go = [];
  for (const f of fns) { if (f.name === 'main') continue; const h = hunt(p, f, { ms: 400, runs: 250, seed: o.seed }); const base = { name: nameOf(f), line: where(p, f, f).line, total: promises(p, f).total, ensures: f.clauses.filter(c => c.k === 'ensures').length }; if (h.status === 'broken') { out.push({ ...base, status: 'broken', input: h.found[0].call, msg: h.found[0].msg, at: h.found[0].where.line }); continue; } go.push(f); out.push(base); }
  const v = prover(w => project(p, go, w), antt, o), r = v.project;
  for (const x of out) { if (x.status) continue; const l = r.left.find(y => y.fn === x.name); if (l) { x.status = 'left'; x.why = l.why; continue; } x.lemmas = r.goals.filter(g => g.fn === x.name).map(g => { const d = v.about(g.name); return { name: g.name, kind: g.kind, line: g.line, claim: g.claim, text: g.text, proved: !!d?.ok, why: d?.ok ? null : d?.why ?? 'antt gave no verdict' }; }); x.status = x.lemmas.every(y => y.proved) ? 'proved' : 'open'; }
  return { functions: out, broken: v.broken, files: r.files, antt: v.version };
}
const KIND = { init: 'the invariant holds at the start', preserved: 'one turn of the loop keeps the invariant', smaller: 'the measure gets smaller', in_bounds: 'the index is in bounds', overflow: 'the number fits', cast: 'the cast fits', nonzero: 'no division by zero', requires: 'the call meets its requires', returns: 'the result meets ensures', keeps: 'the struct keeps its own invariant', shift: 'the shift is small enough', allowed: 'the panic is never reached' };
export function render(r, o = {}) {
  const out = []; const n = s => r.functions.filter(f => f.status === s).length; for (const b of r.broken) out.push(`antt refused ${b}`); if (r.broken.length) out.push('');
  for (const f of r.functions) {
    if (f.status === 'proved') out.push(`PROVED   ${f.name}  line ${f.line}  ${f.lemmas.length ? `${f.lemmas.length} lemma${f.lemmas.length > 1 ? 's' : ''}` : 'nothing to show'}${f.ensures ? '' : ', but it has no ensures, so only its safety'}`);
    else if (f.status === 'broken') out.push(`BROKEN   ${f.name}  line ${f.at}  ${f.input} breaks it: ${f.msg}`);
    else if (f.status === 'left') out.push(`LEFT     ${f.name}  line ${f.line}  can't be put into lemmas yet: ${f.why}`);
    else { const bad = f.lemmas.filter(x => !x.proved); out.push(`OPEN     ${f.name}  line ${f.line}  ${f.lemmas.length - bad.length} of ${f.lemmas.length} lemmas proved`); for (const b of bad) { out.push(`         line ${b.line ?? f.line}: ${KIND[b.kind] ?? b.kind}`); if (!o.short) out.push(b.text.split('\n').slice(0, -2).map(l => `           ${l}`).join('\n'), `           antt: ${b.why.split('\n')[0].slice(0, 400)}`); } }
    if (o.lemmas && f.lemmas) for (const x of f.lemmas) if (x.proved) out.push(`         ok  line ${x.line ?? f.line}: ${KIND[x.kind] ?? x.kind}`);
  }
  if (n('open')) out.push('', 'An open lemma isn\'t false, as far as Charmer can see. antt\'s automation just didn\'t find the proof. Write the missing fact in', 'proofs/Charmer.antt as `pub NAME : ...` with its proof, and run this again. Charmer hands every such lemma to antt.');
  if (n('proved')) out.push('', `antt's kernel checked the maths of ${n('proved')} function${n('proved') > 1 ? 's' : ''}. How the code was read into that maths is Charmer's work, so this isn't`, 'the theorem that the Rattle compiler proves about the machine code.'); return out.join('\n');
}
