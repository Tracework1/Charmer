// A light reader for .rt files. It finds functions, types and contracts well enough to explain them.
// It isn't the compiler: it knows no types, so what it says about goals is marked as likely.
const pairs = { '(': ')', '{': '}', '[': ']' };

/** Blanks out comments, strings and characters, keeping every offset. */
export function mask(src) {
  let out = '', i = 0; const blank = s => s.replace(/[^\n]/g, ' ');
  while (i < src.length) {
    const rest = src.slice(i); let m;
    if (rest.startsWith('//')) { m = /^[^\n]*/.exec(rest)[0]; }
    else if (rest.startsWith('/*')) { let d = 0, j = i; do { if (src.startsWith('/*', j)) { d++; j += 2; } else if (src.startsWith('*/', j)) { d--; j += 2; } else j++; } while (d && j < src.length); m = src.slice(i, j); }
    else if (!/[\w]/.test(src[i - 1] ?? ' ') && (m = /^b?r(#*)"/.exec(rest))) { const end = rest.indexOf('"' + m[1], m[0].length); m = end < 0 ? rest : rest.slice(0, end + 1 + m[1].length); }
    else if (rest[0] === '"') { m = /^"(?:\\[\s\S]|[^"\\])*"?/.exec(rest)[0]; }
    else if ((m = /^'(?:\\(?:u\{[^}]*\}|x..|.)|[^'\\\n])'/u.exec(rest))) { m = m[0]; }
    else { out += src[i++]; continue; }
    out += blank(m); i += m.length;
  }
  return out;
}
function close(t, i) { const o = t[i], c = pairs[o]; let d = 0; for (; i < t.length; i++) { if (t[i] === o) d++; else if (t[i] === c && --d === 0) return i; } return t.length - 1; }
const lineAt = (s, i) => s.slice(0, i).split('\n').length;

const CLAUSE = /^(requires|ensures|always|total_if|panics_only_if|limited_to|ghost)\b/;

export function scan(src, name = 'main.rt') {
  const t = mask(src); const fns = [], types = [], impls = [];
  const rust = /\.rs$/.test(name) || /#!\[\s*dialect\s*\(\s*Rust/.test(t);
  const crate = [...t.matchAll(/#!\[([^\]]*)\]/g)].map(m => m[1].trim());
  for (const m of t.matchAll(/\bimpl\b(?=[\s<])/g)) {
    // A header's own braces are the first ones; `impl Trait` in a type never reaches a brace before , ) or ;
    const from = m.index; let j = from; while (j < t.length && !'{;,)='.includes(t[j])) j++;
    if (t[j] === '{') impls.push({ start: j, end: close(t, j), head: src.slice(from, j).replace(/\s+/g, ' ').trim() });
  }
  for (const m of t.matchAll(/\b(struct|enum)\s+(\w+)/g)) {
    let j = m.index + m[0].length; while (j < t.length && !'{;('.includes(t[j])) j++;
    const end = t[j] === ';' ? j : close(t, j); const body = src.slice(j, end + 1); const maskd = t.slice(j, end + 1);
    const attrs = attributes(t, m.index); const invariants = [];
    for (const g of maskd.matchAll(/\bghost\s+(\w+)\s*:\s*\{/g)) { const o = g.index + g[0].length - 1; invariants.push({ name: g[1], text: body.slice(o + 1, close(maskd, o)).trim() }); }
    types.push({ kind: m[1], name: m[2], line: lineAt(src, m.index), attrs, invariants, droppable: rust || attrs.some(a => /\b(Drop|Copy)\b/.test(a)) });
  }
  for (const m of t.matchAll(/\bfn\s+(\w+)/g)) {
    let j = m.index + m[0].length;
    if (/^\s*</.test(t.slice(j))) { j = t.indexOf('<', j); let d = 0; for (; j < t.length; j++) { if (t[j] === '<') d++; else if (t[j] === '>' && t[j - 1] !== '-' && --d === 0) { j++; break; } } }
    while (j < t.length && /\s/.test(t[j])) j++; if (t[j] !== '(') continue;
    const pEnd = close(t, j); const params = src.slice(j + 1, pEnd).replace(/\s+/g, ' ').trim();
    let k = pEnd + 1, ret = ''; const clauses = [];
    const rm = /^\s*->\s*/.exec(t.slice(k));
    if (rm) { k += rm[0].length; const s = k; let d = 0; for (; k < t.length; k++) { const c = t[k]; if ('([<'.includes(c)) d++; else if (')]'.includes(c) || c === '>' && t[k - 1] !== '-') d--; if (d <= 0 && (c === '{' || c === ';' || /\s/.test(t[k - 1]) && (CLAUSE.test(t.slice(k)) || /^where\b/.test(t.slice(k))))) break; } ret = src.slice(s, k).replace(/\s+/g, ' ').trim(); }
    for (;;) {
      while (/\s/.test(t[k] ?? '')) k++;
      const w = /^where\b/.exec(t.slice(k)); if (w) { while (k < t.length && t[k] !== '{' && t[k] !== ';' && !(/\s/.test(t[k - 1]) && CLAUSE.test(t.slice(k)))) k++; continue; }
      const c = CLAUSE.exec(t.slice(k)); if (!c) break;
      const o = t.indexOf('{', k); if (o < 0) break; const e = close(t, o); const label = src.slice(k + c[0].length, o).trim();
      clauses.push({ kind: c[1], label, text: src.slice(o + 1, e).trim() }); k = e + 1;
    }
    const hasBody = t[k] === '{'; const bEnd = hasBody ? close(t, k) : k;
    const inside = impls.filter(x => x.start < m.index && m.index < x.end).pop();
    fns.push({ name: m[1], line: lineAt(src, m.index), attrs: attributes(t, m.index), params, ret, clauses, owner: inside?.head ?? null,
      body: hasBody ? { text: t.slice(k + 1, bEnd), line: lineAt(src, k + 1) } : null });
  }
  return { name, rust, crate, fns, types };
}

/** The attributes written directly above an item. */
function attributes(t, at) {
  let s = t.slice(0, at).replace(/(?:\b(?:pub(?:\s*\([^)]*\))?|const|async|unsafe|asm|extern)\s*)+$/, ''); const out = [];
  for (;;) {
    s = s.trimEnd(); if (!s.endsWith(']')) break; let d = 0, i = s.length - 1;
    for (; i >= 0; i--) { if (s[i] === ']') d++; else if (s[i] === '[' && --d === 0) break; }
    if (s[i - 1] !== '#') break; out.unshift(s.slice(i + 1, -1).trim()); s = s.slice(0, i - 1);
  }
  return out;
}

const OPS = [
  { id: 'add', re: /[\w)\]]\s+(\+)(=?)\s+/g, say: 'the sum doesn\'t overflow' },
  { id: 'sub', re: /[\w)\]]\s+(-)(=?)\s+/g, say: 'the subtraction doesn\'t go below the type\'s minimum' },
  { id: 'mul', re: /[\w)\]]\s+(\*)(=?)\s+/g, say: 'the product doesn\'t overflow' },
  { id: 'div', re: /[\w)\]]\s+([/%])(=?)\s+(?!\d*[1-9])/g, say: 'the divisor isn\'t zero' },
  { id: 'shift', re: /[\w)\]]\s+(<<|>>)(=?)\s+(?!\d)/g, say: 'the shift is less than the number of bits' },
  { id: 'cast', re: /\bas\s+(u8|u16|u32|u64|u128|usize|i8|i16|i32|i64|i128|isize)\b/g, say: 'the number fits the new type' },
  { id: 'index', re: /(?:\w|\)|\])\[(?!\s*\])/g, say: 'the index is in range' },
];
/** Places in a body that probably leave something to prove. */
export function obligations(fn) {
  if (!fn.body) return []; const lines = fn.body.text.split('\n'); const out = [];
  lines.forEach((raw, n) => {
    const text = raw.replace(/#!?\[[^\]]*\]/g, '').replace(/\buse\b[^;]*;/g, '');
    for (const op of OPS) for (const _ of text.matchAll(op.re)) out.push({ line: fn.body.line + n, id: op.id, say: op.say, code: raw.trim() });
    if (/\b(while|loop)\b/.test(text)) out.push({ line: fn.body.line + n, id: 'loop', say: null, code: raw.trim() });
    else if (/\bfor\b[^;]*\bin\b/.test(text)) out.push({ line: fn.body.line + n, id: 'for', say: null, code: raw.trim() });
  });
  return out;
}
