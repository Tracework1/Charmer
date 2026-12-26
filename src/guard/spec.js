// A screen's contract, written down. The shape follows Rattle's: requires says what must hold of the
// evidence before any verdict is worth having, ensures says what must hold of the answer. Asking for a
// verdict on four confirmed cases is how screens get believed, so requires is where that is refused.
const MEASURES = new Set(['recall', 'fpr', 'selectivity', 'enrichment']);
const EVIDENCE = new Set(['catches', 'rejects', 'space']);
const OPS = new Set(['<=', '>=', '==', '<', '>']);
const KEYS = new Set(['run', 'space', 'catches', 'rejects', 'runs', 'cwd', 'enrichment']);

const bad = (line, msg) => { const e = new Error(`line ${line}: ${msg}`); e.line = line; throw e; };

/** Parse a .screen file. Throws with a line number on anything it cannot read. */
export function parse(text, from = 'screen') {
  const lines = text.split('\n'); let i = 0, head = null;
  const seen = new Set();
  const out = { from, name: null, run: null, space: null, catches: null, rejects: null, runs: 1, cwd: null, enrichment: 10, requires: [], ensures: [] };
  // A # inside quotes belongs to the command. Stripping it silently truncates a shell line, which means
  // the screen runs something other than what it says, so comments are found outside quotes only.
  const strip = s => { let q = null, cut = -1;
    for (let j = 0; j < s.length; j++) { const c = s[j];
      if (q) { if (c === q) q = null; continue; }
      if (c === '"' || c === "'") { q = c; continue; }
      if (c === '#' && (j === 0 || /\s/.test(s[j - 1]))) { cut = j; break; } }
    return (cut < 0 ? s : s.slice(0, cut)).trim(); };
  for (; i < lines.length; i++) { const l = strip(lines[i]); if (!l) continue;
    const m = /^screen\s+"([^"]*)"\s*\{$/.exec(l); if (!m) bad(i + 1, `expected  screen "a name" {  and got  ${l}`); if (!m[1].trim()) bad(i + 1, 'a screen needs a name, and the name is what every verdict is labelled with'); out.name = m[1]; head = i; break; }
  if (head === null) bad(1, 'empty: expected  screen "a name" { ... }');
  let closed = false;
  for (i = head + 1; i < lines.length; i++) { const n = i + 1, l = strip(lines[i]); if (!l) continue;
    if (l === '}') { closed = true; break; }
    const cl = /^(requires|ensures)\s*\{(.*)\}$/.exec(l);
    if (cl) { const [, kind, body] = cl; const e = /^\s*([A-Za-z_][A-Za-z0-9_]*)\s*(<=|>=|==|<|>)\s*(-?(?:[0-9]+(?:\.[0-9]+)?|\.[0-9]+))\s*$/.exec(body);
      if (!e) bad(n, `an ${kind} holds one comparison, like  ${kind} { ${kind === 'requires' ? 'catches >= 10' : 'recall == 1.0'} }  and got  ${body.trim()}`);
      const [, name, op, num] = e; const allowed = kind === 'requires' ? EVIDENCE : MEASURES;
      if (!allowed.has(name)) bad(n, `${kind} knows ${[...allowed].join(', ')}, not ${name}`);
      if (!OPS.has(op)) bad(n, `${op} is not a comparison`); const v = Number(num); if (!Number.isFinite(v)) bad(n, `${num} is not a number`);
      // A rate lives in 0 to 1. "recall >= 95" is the percent trap, and it makes a screen permanently broken.
      if (kind === 'ensures' && name !== 'enrichment' && (v < 0 || v > 1)) bad(n, `${name} is a rate between 0 and 1, so ${v} can never hold. Did you mean ${v > 1 && v <= 100 ? v / 100 : '0.95'}?`);
      // A floor of zero or less refuses nothing, and refusing a verdict on thin evidence is the point of requires.
      if (kind === 'requires' && ['>=', '>'].includes(op) && v <= 0) bad(n, `requires { ${name} ${op} ${v} } holds for every run, so it guards nothing. Give a real floor.`);
      out[kind].push([name, op, v]); continue; }
    const kv = /^([a-z]+)\s+(.+)$/.exec(l); if (!kv) bad(n, `expected  key value  or a requires/ensures block, and got  ${l}`);
    const [, k, v] = kv; if (!KEYS.has(k)) bad(n, `no such setting as ${k}. There is ${[...KEYS].join(', ')}`);
    // Set twice and the second quietly wins, which means the file does not say what runs.
    if (seen.has(k)) bad(n, `${k} is set twice, and the second would quietly win. Keep one.`); seen.add(k);
    if (k === 'runs' || k === 'enrichment') { const x = Number(v); if (!Number.isFinite(x) || (k === 'runs' && (!Number.isInteger(x) || x < 1))) bad(n, `${k} takes ${k === 'runs' ? 'a whole number of at least 1' : 'a number'}, not ${v}`); out[k] = x; }
    else out[k] = v.trim(); }
  if (!closed) bad(lines.length, 'the screen block is never closed with }');
  if (!out.run) bad(head + 1, 'a screen needs  run  : the command that prints what it flagged, one per line');
  if (!out.space) bad(head + 1, 'a screen needs  space  : a file of every candidate it could flag, one per line');
  if (!out.catches && !out.rejects) bad(head + 1, 'a screen with no catches and no rejects cannot be judged. Give at least one.');
  return out;
}

export const render = s => [`screen "${s.name}" {`, `  run       ${s.run}`, `  space     ${s.space}`,
  ...(s.catches ? [`  catches   ${s.catches}`] : []), ...(s.rejects ? [`  rejects   ${s.rejects}`] : []),
  ...(s.cwd ? [`  cwd       ${s.cwd}`] : []), ...(s.runs > 1 ? [`  runs      ${s.runs}`] : []),
  ...(s.enrichment !== 10 ? [`  enrichment ${s.enrichment}`] : []),
  ...s.requires.map(([a, o, b]) => `  requires  { ${a} ${o} ${b} }`), ...s.ensures.map(([a, o, b]) => `  ensures   { ${a} ${o} ${b} }`), '}'].join('\n');
