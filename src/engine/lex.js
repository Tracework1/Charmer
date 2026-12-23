// Tokens of a .rt file. Text inside clauses is AnTT, so any character is a token here and nothing throws.
const PUNCT = ['<<=', '>>=', '...', '..=', '->', '=>', '==', '!=', '<=', '>=', '&&', '||', '+=', '-=', '*=', '/=', '%=', '^=', '&=', '|=', '<<', '>>', '::', '..'];
const INT = /^(0x[0-9a-fA-F_]+|0b[01_]+|0o[0-7_]+|[0-9][0-9_]*)/, SUFFIX = /^(u8|u16|u32|u64|u128|usize|i8|i16|i32|i64|i128|isize|f32|f64)\b/;
const ESC = { n: 10, r: 13, t: 9, '0': 0, '\\': 92, "'": 39, '"': 34 };
export function bytesOf(raw) {
  const out = []; const enc = new TextEncoder();
  for (let i = 0; i < raw.length;) {
    if (raw[i] !== '\\') { const c = String.fromCodePoint(raw.codePointAt(i)); out.push(...enc.encode(c)); i += c.length; continue; }
    const e = raw[i + 1];
    if (e === 'x') { out.push(parseInt(raw.slice(i + 2, i + 4), 16)); i += 4; }
    else if (e === 'u') { const m = /^\\u\{([0-9a-fA-F_]+)\}/.exec(raw.slice(i)); out.push(...enc.encode(String.fromCodePoint(parseInt(m[1].replace(/_/g, ''), 16)))); i += m[0].length; }
    else if (e === '\n') { i += 2; while (/\s/.test(raw[i] ?? '')) i++; }
    else { out.push(ESC[e] ?? e.charCodeAt(0)); i += 2; }
  }
  return out;
}
export function lex(src) {
  const out = []; let i = 0; const push = (k, v, n, x) => { out.push({ k, v, s: i, e: i + n, ...x }); i += n; };
  while (i < src.length) {
    const c = src[i]; if (/\s/.test(c)) { i++; continue; }
    const rest = src.slice(i, i + 80); let m;
    if (rest.startsWith('//')) { while (i < src.length && src[i] !== '\n') i++; continue; }
    if (rest.startsWith('/*')) { let d = 0; do { if (src.startsWith('/*', i)) { d++; i += 2; } else if (src.startsWith('*/', i)) { d--; i += 2; } else i++; } while (d && i < src.length); continue; }
    if ((m = /^(b?)r(#*)"/.exec(rest))) { const end = src.indexOf('"' + m[2], i + m[0].length); const stop = end < 0 ? src.length : end; const text = src.slice(i + m[0].length, stop); push('str', [...new TextEncoder().encode(text)], stop - i + 1 + m[2].length, { bytes: !!m[1] }); continue; }
    if ((m = /^(b?)"/.exec(rest))) { let j = i + m[0].length; while (j < src.length && src[j] !== '"') j += src[j] === '\\' ? 2 : 1; push('str', bytesOf(src.slice(i + m[0].length, j)), j + 1 - i, { bytes: !!m[1] }); continue; }
    if ((m = /^(b?)'(\\(?:u\{[^}]*\}|x..|.)|[^'\\\n])'/u.exec(rest))) { const b = m[2][0] === '\\' && m[2][1] !== 'u' ? bytesOf(m[2])[0] : m[2][0] === '\\' ? parseInt(m[2].slice(3), 16) : m[2].codePointAt(0); push('char', b, m[0].length, { bytes: !!m[1] }); continue; }
    if ((m = /^'[A-Za-z_]\w*/.exec(rest))) { push('life', m[0], m[0].length); continue; }
    if ((m = INT.exec(rest))) {
      let text = m[0], n = text.length, f;
      if (/^[0-9]/.test(text) && !/^0[xbo]/.test(text) && (f = /^(?:\.[0-9][0-9_]*(?:[eE][+-]?[0-9_]+)?|[eE][+-]?[0-9]+|\.(?![.\w]))/.exec(rest.slice(n))) && out.at(-1)?.v !== '.') { n += f[0].length; const s = SUFFIX.exec(rest.slice(n)); push('float', parseFloat((text + f[0]).replace(/_/g, '')), n + (s ? s[0].length : 0)); continue; }
      const s = SUFFIX.exec(rest.slice(n).replace(/^_/, '')); const len = n + (s ? s[0].length : 0);
      if (s && s[1][0] === 'f') push('float', Number(text.replace(/_/g, '')), len); else push('int', BigInt(text.replace(/_/g, '')), len, { ty: s?.[1] ?? null }); continue; }
    if ((m = /^(r#)?[\p{L}_][\p{L}\p{N}_]*/u.exec(rest))) { push('id', m[0].replace(/^r#/, ''), m[0].length); continue; }
    const p = PUNCT.find(p => rest.startsWith(p)); push('p', p ?? c, (p ?? c).length);
  }
  out.push({ k: 'eof', v: null, s: src.length, e: src.length }); return out;
}
