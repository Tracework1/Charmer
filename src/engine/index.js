// The engine's front door: everything it can say about one file, as data and as text.
import { load, where } from './load.js'; import { hunt, nameOf } from './hunt.js'; import { invariants, paste, strength, suggestRequires, trace, nodes } from './think.js'; import { show } from './gen.js'; import { review } from './allow.js';
export { review, load, hunt, invariants, paste, strength, suggestRequires, trace };
/** opts: { only, ms, crate, deep }. files maps paths such as src/lib.rt and specs/Lib.antt to their text. */
export function audit(files, main, o = {}) {
  const p = load(files, main); const out = { file: p.main, dialect: p.rust ? 'Rust' : 'Rattle', functions: [], skipped: p.skipped.filter(s => s.name).map(s => ({ name: s.name, line: where(p, s).line, why: s.why })) };
  const found = [];
  for (const f of p.targets) {
    const name = nameOf(f); if (o.only && !name.startsWith(o.only) && f.name !== o.only) continue; if (f.name === 'main' && !f.clauses.length && !o.only) continue; const h = hunt(p, f, { ms: o.ms ?? 500, runs: o.runs ?? 400, seed: o.seed }); o.onFunction?.(name); const r = { name, line: h.line, status: h.status, runs: h.runs, why: h.why ?? null, blind: h.blind, endless: h.endless, promises: f.clauses.some(c => c.k === 'ensures'), at: f.span ? f.span[0] : null, found: [] };
    for (const x of h.found) { const fix = x.kind === 'goal' ? suggestRequires(p, f, x) : null; const t = o.deep === false ? null : trace(p, f, x.input, { case: h.case }); r.found.push({ kind: x.kind, goal: x.goal, says: x.msg, label: x.label, line: x.where.line, column: x.where.column, code: x.where.code, text: x.where.text, call: x.call, result: x.result, after: x.after, inside: x.inside, requires: fix?.text ?? null, trace: t && t.steps.map(s => ({ line: s.line, code: s.code, left: s.left, changed: s.changed })) }); }
    if (h.status === 'clean' && o.deep !== false && !o.shallow) {
      if (r.promises) { const w = review(p, f, { ms: 600, inputs: 80, seed: o.seed }); if (w.status === 'loose' || w.status === 'tight') r.allows = w.status === 'loose' ? { call: w.call, own: w.own, other: w.other, sure: w.sure } : { tried: w.tried }; const s = strength(p, f, { ms: o.ms ? o.ms * 3 : 2000 }); r.contract = s.why ? { why: s.why } : { caught: s.caught, missed: s.missed.map(m => ({ says: m.say, line: m.where.line, code: m.where.code, call: m.call, was: m.was, now: m.now })), score: s.score, partly: s.blind, ideas: s.ideas }; }
      if (f.body && !p.rust && [...nodes(f.body)].some(e => ['while', 'loop', 'for'].includes(e.k))) { const v = invariants(p, f, {}); r.loops = v.loops.map(l => ({ name: l.name, line: l.line, why: l.why ?? null, invariant: l.invariant ?? [], measure: l.measure ?? null, enough: !!l.enough, states: l.states ?? 0, stuck: l.stuck ? { says: l.stuck.msg, line: l.stuck.where.line } : null })); found.push({ f, res: v }); }
    }
    delete h.case; out.functions.push(r);
  }
  out.invariants = found.length ? paste(p, found, o.crate) : null; return out;
}
const SAY = { overflow: 'the number doesn\'t fit', nonzero: 'it divides by zero', cast: 'the number doesn\'t fit the new type', in_bounds: 'the index is out of range', requires: 'it breaks what the function it calls asks for', invariant_of: 'it breaks the type\'s own promise', prove: 'the prove! is false', not_nan: 'the result is NaN', allowed: 'it panics, and it promised not to', returns: 'the result breaks its ensures' };
export function report(a, o = {}) {
  const out = [`${a.file} (${a.dialect} dialect)`, '']; const w = s => out.push(s); let bad = 0, ok = 0, no = 0;
  for (const f of a.functions) {
    if (f.status === 'broken') { bad++; w(`✗ ${f.name}  line ${f.line}: found ${f.found.length === 1 ? 'an input' : `${f.found.length} inputs`} that break${f.found.length === 1 ? 's' : ''} it`); for (const x of f.found) { w(`    ${x.call}${x.result && x.kind === 'ensures' ? ` gives ${x.result}` : ''}${x.after && x.kind === 'ensures' ? `, leaving ${x.after.join(', ')}` : ''}`); w(`    line ${x.line}: ${SAY[x.goal] ?? x.goal}. ${x.kind === 'ensures' ? `It promises${x.label ? ` ${x.label}` : ''}: ${x.says}` : x.says}${x.inside ? ` (inside ${x.inside})` : ''}`); if (x.kind !== 'ensures' && x.goal !== 'invariant_of') w(`      ${x.code}`); if (x.requires) w(`    This rules it out: requires { ${x.requires} }`); if (o.trace && x.trace?.length) { w('    How it got there:'); for (const s of x.trace.slice(0, 25)) w(`      line ${String(s.line).padEnd(4)} ${(s.changed.map(([k, v]) => `${k} = ${v}`).join(', ') || (s.left !== undefined ? `left to do: ${s.left}` : '')).slice(0, 90)}`); } } }
    else if (f.status === 'clean') {
      ok++; w(`✓ ${f.name}  line ${f.line}: held up in ${f.runs} run${f.runs === 1 ? '' : 's'}${f.blind.length ? `, except for what I can't evaluate (${f.blind[0]})` : ''}`); if (!f.promises && a.dialect === 'Rattle') w('    It has no ensures, so this says only that it is safe.');
      if (f.endless) w(`    ${f.endless} runs hadn't finished after thousands of steps, and it promises to finish.`);
      if (f.allows) w(f.allows.call ? `    Contract: for ${f.allows.call} it accepts ${f.allows.own}, and also ${f.allows.other}.` : `    Contract: ${f.allows.tried} other answers tried, and it accepted none.`); const c = f.contract; if (c?.score !== undefined && c?.score !== null) { w(`    Broken versions: caught ${c.caught} of ${c.caught + c.missed.length} wrong version${c.caught + c.missed.length === 1 ? '' : 's'}${c.missed.length ? '. It would still accept:' : '.'}`); for (const m of c.missed.slice(0, 3)) w(`      ${/^the body/.test(m.says) ? '' : `line ${m.line}, `}${m.says}: ${m.call} would give ${m.now} and not ${m.was}`); for (const i of c.ideas.slice(0, 2)) w(`      To say more: ensures { ${i} }`); }
      for (const l of f.loops ?? []) { if (l.why) { w(`    Loop at line ${l.line}: ${l.why}.`); continue; } if (l.enough) w(`    Loop at line ${l.line}: ${l.invariant.length ? `invariant ${l.invariant.join(' × ')}` : 'needs no invariant'}${l.measure ? `, and ${l.measure} goes down` : ''} (tested from ${l.states} states)`); else w(`    Loop at line ${l.line}: I didn't find an invariant that is enough.${l.stuck ? ` What is missing: ${l.stuck.says} (line ${l.stuck.line})` : ''}`); }
    } else { no++; w(`? ${f.name}  line ${f.line}: couldn't run it (${f.why})`); }
  }
  for (const s of a.skipped) { no++; w(`? ${s.name}  line ${s.line}: couldn't read it (${s.why})`); }
  if (a.invariants) { w(''); w('proofs/Invariants.antt'); for (const l of a.invariants.trimEnd().split('\n')) w(l ? `    ${l}` : ''); }
  w(''); w(`${bad} broken, ${ok} held up, ${no} not checked.`); w('Holding up isn\'t a proof. `charmer prove` writes one and has AnTT check it.'); return out.join('\n');
}
void show;
