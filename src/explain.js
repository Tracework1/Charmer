import { scan, obligations } from './scan.js';

/** `elim x [ A ↦ p | B ↦ q ]` reads as a list of cases. */
function cases(s) {
  for (let from = 0; ;) {
    const m = /\belim ([^\[\]|]+?) \[ /.exec(s.slice(from)); if (!m) return s;
    const at = from + m.index, start = at + m[0].length; let d = 1, i = start, last = start; const arms = [];
    for (; i < s.length && d; i++) { if ('[(⟦'.includes(s[i])) d++; else if ('])⟧'.includes(s[i])) d--; else if (s[i] === '|' && d === 1) { arms.push(s.slice(last, i)); last = i + 1; } }
    if (d) return s; arms.push(s.slice(last, i - 1));
    const said = arms.map(a => { const [pat, ...r] = a.split('↦'); return r.length ? `if ${m[1].trim()} is ${pat.trim()}, then ${r.join('↦').trim()}` : a.trim(); }).join('; ');
    s = s.slice(0, at) + said + s.slice(i); from = at + 1;
  }
}

/** Reads an AnTT proposition aloud. It swaps symbols for words and doesn't judge whether the claim is right. */
export function say(text) {
  let s = ' ' + text.replace(/--[^\n]*/g, '').replace(/\s+/g, ' ').trim() + ' ';
  s = cases(s).replace(/ \[\] /g, ' the empty list ').replace(/\bself\.old\b/g, 'self before the call').replace(/\bself\.new\b/g, 'self afterwards')
    .replace(/\b(\w+)\.old\b/g, '$1 before the call').replace(/\b(\w+)\.new\b/g, '$1 afterwards').replace(/\b(\w+)\.now\b/g, '$1')
    .replace(/\((\w+(?: \w+)*) : ([^()]+)\) →/g, (_, v, ty) => `for every ${v.replace(/ /g, ', ')} in ${ty},`)
    .replace(/\bresult\b/g, 'the result').replace(/\bspecs\.(\w[\w-]*)/g, '$1').replace(/\btypes\.(\w[\w-]*)/g, '$1');
  const map = [[' ≡ true ', ' is true '], [' ≡ false ', ' is false '], ['≡', 'equals'], ['≢', 'does not equal'], ['≤ℤ', 'is at most'], ['<ℤ', 'is less than'], ['+ℤ', 'plus'], ['-ℤ', 'minus'], ['*ℤ', 'times'],
    ['≤', 'is at most'], ['≥', 'is at least'], ['×', 'and'], ['⊎', 'or'], ['↔', 'exactly when'], ['→', 'implies'], ['¬', 'not'], ['⊤', 'nothing in particular (always true)'], ['⊥', 'never (always false)'], ['ℕ', 'the natural numbers'], ['ℤ', 'the integers'], ['++', 'followed by'], ['∷', 'then']];
  for (const [a, b] of map) s = s.split(a).join(a.startsWith(' ') ? b : ` ${b} `);
  return s.replace(/ < /g, ' is less than ').replace(/ > /g, ' is greater than ').replace(/\s+/g, ' ').replace(/ ,/g, ',').trim();
}

const MARKS = { total: 'It never panics and always finishes.', never_panics: 'It never panics, but it might run forever.', unconfined: 'It may do IO, such as printing.', partial: 'It opts out of the crate\'s promise to finish.' };
const LEAD = { requires: 'Before calling it, you must show that', ensures: 'When it returns, you know that', always: 'While it runs, it is always the case that', total_if: 'It is sure to finish if', panics_only_if: 'It can panic only if', limited_to: 'Its effects are limited to' };

export function explain(src, name) {
  const f = scan(src, name); const out = []; const data = { file: name, dialect: f.rust ? 'Rust' : 'Rattle', functions: [], types: [] };
  out.push(`${name}: ${f.fns.length} function${f.fns.length === 1 ? '' : 's'}, ${f.types.length} type${f.types.length === 1 ? '' : 's'}.`);
  if (f.rust) out.push('This file uses the Rust dialect. Overflows and bad indices panic, so there is little to prove, and a pass means safe but not correct.');
  else out.push('This is plain Rattle. Overflow, bad indices and division by zero aren\'t checked at run time. You prove that they can\'t happen.');
  for (const c of f.crate) if (/^(total|never_panics)\b/.test(c)) out.push(`Whole crate: ${MARKS[/^\w+/.exec(c)[0]]}`);
  if (!f.rust && !f.crate.some(c => /^targets/.test(c)) && /\busize\b/.test(src)) out.push('Tip: at the crate\'s root, `#![targets("x86_64-linux")]` lets proofs assume that a usize has 64 bits.');
  out.push('');
  for (const ty of f.types) {
    const lines = [`${ty.kind} ${ty.name}  (line ${ty.line})`];
    if (!f.rust) lines.push(ty.droppable ? '  Can be thrown away when you are done with it.' : '  Linear: each value has to be used up exactly once. Add #[derive(Drop)] if you want Rust\'s behavior.');
    for (const i of ty.invariants) lines.push(`  Always true of it (${i.name}): ${say(i.text)}.`);
    data.types.push({ ...ty }); out.push(...lines, '');
  }
  for (const fn of f.fns) {
    const lines = [`fn ${fn.name}(${fn.params})${fn.ret ? ` -> ${fn.ret}` : ''}  (line ${fn.line}${fn.owner ? `, in ${fn.owner}` : ''})`];
    const marks = fn.attrs.map(a => /^\w+/.exec(a)?.[0]).filter(a => MARKS[a]);
    for (const a of marks) lines.push(`  ${MARKS[a]}`);
    if (fn.attrs.some(a => /^test\b/.test(a))) lines.push('  A test. Tests are proved as well as run.');
    for (const c of fn.clauses) {
      if (c.kind === 'ghost') { lines.push(`  Proof-only parameter ${c.label.replace(/:$/, '')}: ${say(c.text)}.`); continue; }
      const label = c.label.replace(/^(pure\s+)?io\b\s*/, '') ; const io = /\bio\b/.test(c.label);
      lines.push(`  ${io ? 'Input and output: ' + LEAD[c.kind][0].toLowerCase() + LEAD[c.kind].slice(1) : LEAD[c.kind]} ${say(c.text)}.${label ? `  [${label}]` : ''}`);
    }
    const promises = fn.clauses.some(c => c.kind === 'ensures');
    if (!f.rust && !promises && !/\bmain\b/.test(fn.name) && !/^impl\b.*\bfor\b/.test(fn.owner ?? '')) lines.push('  No ensures, so callers learn nothing about what it returns. A pass shows only that it is safe.');
    if (/\brequires\b/.test(fn.clauses.map(c => c.kind).join(' ')) && fn.clauses.some(c => c.kind === 'requires' && /^⊥$/.test(c.text))) lines.push('  Warning: its requires is always false, so anything can be "proved" and nobody can call it.');
    if (promises && fn.clauses.filter(c => c.kind === 'ensures').every(c => /^⊤$/.test(c.text))) lines.push('  Warning: its ensures is always true, so it promises nothing.');
    const obs = f.rust ? [] : obligations(fn);
    if (obs.length) {
      lines.push('  Likely to need a proof:');
      const total = marks.includes('total') || f.crate.some(c => /^total\b(?!\()/.test(c)) && !marks.includes('partial');
      for (const o of obs) lines.push(`    line ${o.line}: ${o.say ? 'show that ' + o.say : o.id === 'loop' ? `the loop needs an invariant for anything you want to know after it${total ? ', and a measure that shrinks, since the function is total' : ''}` : 'the for loop needs an invariant if later code relies on what it did'}.  ${o.code.slice(0, 80)}`);
    }
    data.functions.push({ name: fn.name, line: fn.line, attrs: fn.attrs, clauses: fn.clauses.map(c => ({ ...c, plain: say(c.text) })), obligations: obs });
    out.push(...lines, '');
  }
  return { text: out.join('\n').trimEnd(), data };
}
