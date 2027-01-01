// Reads the contracts out of a Rattle file bound for Solana, and works out whether a clause is true
// of given numbers. Contract arithmetic is mathematical: no wrapping, and result - 1 can be negative.
const RANGE = { u8: 8, u16: 16, u32: 32, u64: 64, u128: 128, usize: 64, i8: -8, i16: -16, i32: -32, i64: -64, bool: 1 };
export const rangeOf = t => { const b = RANGE[t]; if (b === undefined) return null; return b === 1 ? [0n, 1n] : b > 0 ? [0n, (1n << BigInt(b)) - 1n] : [-(1n << BigInt(-b - 1)), (1n << BigInt(-b - 1)) - 1n]; };
export const wordsOf = t => (t === 'u128' ? 2 : RANGE[t] !== undefined ? 1 : null);
const strip = s => s.replace(/\/\*[\s\S]*?\*\//g, m => m.replace(/[^\n]/g, ' ')).replace(/\/\/[^\n]*/g, m => ' '.repeat(m.length));
export class Blind extends Error {}
const UNI = [[/∧/g, ' && '], [/∨/g, ' || '], [/¬/g, ' ! '], [/≡/g, ' == '], [/≠/g, ' != '], [/≤/g, ' <= '], [/≥/g, ' >= '], [/↔/g, ' <=> '], [/→|⇒/g, ' ==> '], [/[·×]/g, ' * '], [/⌈/g, ' ceil( '], [/⌊/g, ' ( '], [/[⌉⌋]/g, ' ) ']];
function lex(s, math) { for (const [a, b] of UNI) s = s.replace(a, b); if (math) s = s.replace(/\^/g, ' ** '); s = s.trim(); const out = []; const re = /\s*(0x[0-9a-fA-F_]+|\d[\d_]*|[A-Za-z_][A-Za-z0-9_]*(?:::[A-Za-z_][A-Za-z0-9_]*)*|<=>|==>|\*\*|&&|\|\||==|!=|<=|>=|<<|>>|[-+*\/%<>!()&|^,{}])/y; let m, at = 0; while (at < s.length) { re.lastIndex = at; m = re.exec(s); if (!m) throw new Blind(`it has a part Charmer can't read: ${s.slice(at).trim().slice(0, 30)}`); out.push(m[1]); at = re.lastIndex; } return out; }
const PREC = { '<=>': 1, '==>': 1, '||': 2, '&&': 3, '==': 4, '!=': 4, '<': 4, '<=': 4, '>': 4, '>=': 4, '|': 5, '^': 6, '&': 7, '<<': 8, '>>': 8, '+': 9, '-': 9, '*': 10, '/': 10, '%': 10, '**': 11 };
/** Turns a clause into a tree once, so that it can be asked about many inputs. */
export function parse(text, math = false) {
  const t = lex(text, math); let i = 0; const eat = x => { if (t[i] !== x) throw new Blind(`it expected ${x} and found ${t[i] ?? 'the end'}`); i++; };
  const atom = () => { const x = t[i++]; if (x === undefined) throw new Blind('it ends early');
    if (x === '(') { const e = expr(0); eat(')'); return post(e); } if (x === '!') return ['!', unary()]; if (x === '-') return ['neg', unary()];
    if (/^\d|^0x/.test(x)) { const lit = x.replace(/_/g, ''); const m = /^(0x[0-9a-fA-F]+|\d+)/.exec(lit); return post(['n', BigInt(m[1])]); }
    if (x === 'true' || x === 'false') return post(['n', x === 'true' ? 1n : 0n]);
    if (x === 'if') { const c = expr(0); eat('{'); const a = expr(0); eat('}'); eat('else'); eat('{'); const b = expr(0); eat('}'); return ['if', c, a, b]; }
    if (/^[A-Za-z_]/.test(x)) { if (t[i] === '(') { i++; const args = []; while (t[i] !== ')') { args.push(expr(0)); if (t[i] === ',') i++; } i++; if (x === 'ceil' && args.length === 1 && args[0][0] === '/') return post(['ceildiv', args[0][1], args[0][2]]); return post(['call', x, args]); } return post(['v', x]); }
    throw new Blind(`it has ${x} where a value should be`); };
  const unary = () => atom(); const post = e => { while (t[i] === 'as') { i += 2; } return e; };
  const expr = min => { let l = atom(); for (;;) { const op = t[i], p = PREC[op]; if (!p || p < min) return l; i++; const r = expr(op === '==>' || op === '**' ? p : p + 1); l = [op, l, r]; } };
  const e = expr(0); if (i < t.length) throw new Blind(`it has ${t[i]} left over`); return e;
}
const MAXES = Object.fromEntries(Object.keys(RANGE).filter(k => k !== 'bool').flatMap(k => [[`${k}::MAX`, rangeOf(k)[1]], [`${k}::MIN`, rangeOf(k)[0]]]));
/** The value of a parsed clause: a bigint (booleans are 1 and 0). Throws Blind for what it can't work out. */
export function value(e, env) {
  const v = x => value(x, env), b = x => (x ? 1n : 0n);
  switch (e[0]) {
    case 'n': return e[1]; case 'v': { const x = env[e[1]] ?? MAXES[e[1]]; if (x === undefined) throw new Blind(`it names ${e[1]}, which is not a parameter, a constant or the result`); return x; }
    case '!': return b(!v(e[1])); case 'neg': return -v(e[1]); case 'if': return v(e[1]) ? v(e[2]) : v(e[3]);
    case 'call': { const a = e[2].map(v); if (e[1] === 'min') return a.reduce((p, q) => (q < p ? q : p)); if (e[1] === 'max') return a.reduce((p, q) => (q > p ? q : p)); if (e[1] === 'old') return a[0]; if (e[1] === 'ceil') return a[0]; throw new Blind(`it calls ${e[1]}, which Charmer does not work out`); }
    case '<=>': return b(!v(e[1]) === !v(e[2])); case '**': { const x = v(e[2]); if (x < 0n || x > 4096n) throw new Blind('it raises to a power Charmer will not work out'); return v(e[1]) ** x; }
    case '==>': return b(!v(e[1]) || v(e[2])); case '||': return b(v(e[1]) || v(e[2])); case '&&': return b(v(e[1]) && v(e[2]));
    case '==': return b(v(e[1]) === v(e[2])); case '!=': return b(v(e[1]) !== v(e[2])); case '<': return b(v(e[1]) < v(e[2])); case '<=': return b(v(e[1]) <= v(e[2])); case '>': return b(v(e[1]) > v(e[2])); case '>=': return b(v(e[1]) >= v(e[2]));
    case '+': return v(e[1]) + v(e[2]); case '-': return v(e[1]) - v(e[2]); case '*': return v(e[1]) * v(e[2]);
    case '/': case '%': { const d = v(e[2]), n = v(e[1]); if (d === 0n) throw new Blind('it divides by zero for this input'); const q = n / d, fl = (n % d !== 0n && (n < 0n) !== (d < 0n)) ? q - 1n : q; return e[0] === '/' ? fl : n - fl * d; }
    case 'ceildiv': { const d = v(e[2]), n = v(e[1]); if (d <= 0n) throw new Blind('it divides by zero for this input'); return n >= 0n ? (n + d - 1n) / d : -((-n) / d); }
    case '&': return v(e[1]) & v(e[2]); case '|': return v(e[1]) | v(e[2]); case '^': return v(e[1]) ^ v(e[2]); case '<<': return v(e[1]) << v(e[2]); case '>>': return v(e[1]) >> v(e[2]);
  }
  throw new Blind('it has a shape Charmer does not know');
}
/** Every function that carries a contract: { name, line, params: [{ name, type }], ret, requires: [clause], ensures: [clause] }, and the file's constants. */
export function contracts(source) {
  const s = strip(source), consts = {}, fns = [], math = !/#!\[dialect\(Rust\)\]/.test(source); const lineAt = i => s.slice(0, i).split('\n').length;
  for (const m of s.matchAll(/\bconst\s+([A-Z_][A-Z0-9_]*)\s*:\s*\w+\s*=\s*([^;]+);/g)) { try { consts[m[1]] = value(parse(m[2], math), consts); } catch { /* a constant Charmer can't work out just stays unknown */ } }
  for (const m of s.matchAll(/\bfn\s+([A-Za-z_]\w*)\s*\(([^)]*)\)\s*(?:->\s*([^\s{]+))?\s*(?=requires|ensures)/g)) {
    const f = { name: m[1], line: lineAt(m.index), params: m[2].split(',').map(p => p.trim()).filter(Boolean).map(p => { const [n, t] = p.split(':').map(x => x.trim()); return { name: n.replace(/^mut\s+/, ''), type: t }; }), ret: m[3] ?? null, requires: [], ensures: [] };
    let i = m.index + m[0].length; const re = /\s*(requires|ensures)\s+(?:([A-Za-z_]\w*)\s*)?\{/y;
    for (;;) { re.lastIndex = i; const c = re.exec(s); if (!c) break; let d = 1, j = re.lastIndex; while (j < s.length && d) { if (s[j] === '{') d++; else if (s[j] === '}') d--; j++; } const text = s.slice(re.lastIndex, j - 1).trim().replace(/\s+/g, ' '); const cl = { label: c[2] ?? null, text, line: lineAt(c.index + c[0].search(/\S/)) }; try { cl.tree = parse(text, math); } catch (e) { cl.blind = e.message; } f[c[1]].push(cl); i = j; }
    fns.push(f);
  }
  return { fns, consts, math };
}
