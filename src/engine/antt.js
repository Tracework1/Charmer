// Evaluates AnTT propositions and definitions on concrete values.
//
// Values: natural number = BigInt, integer = { z }, Bool = true/false, list = array, tuple = { tup }, record = { rec },
// constructor = { con, args }, function = JS function of one argument, proposition = { p }.
// A proposition's p is 1 (true), 0 (false), or .75/.25: true/false as far as a bounded search could see.
export class Unknown extends Error { constructor(what) { super(what); } }
/** A name whose value the logic can't be given. Only a clause that reads it is out of reach. */
export class Blank { constructor(why) { this.why = why; } }
const T = { p: 1 }, F = { p: 0 }, P = p => p === 1 ? T : p === 0 ? F : { p }; export const prop = P;
const FIX = { '→': [0, 'r'], '↔': [0, 'n'], '⊎': [1, 'r'], '×': [2, 'r'], '≡': [4, 'n'], '≢': [4, 'n'], '||': [30, 'l'], '&&': [35, 'l'], '≤': [50, 'n'], '<': [50, 'n'], '≥': [50, 'n'], '>': [50, 'n'], '≤ℤ': [50, 'n'], '<ℤ': [50, 'n'], '≥ℤ': [50, 'n'], '>ℤ': [50, 'n'], '∈': [50, 'n'], '++': [65, 'l'], '+': [65, 'l'], '-': [65, 'l'], '+ℤ': [65, 'l'], '-ℤ': [65, 'l'], '∷': [67, 'r'], '*': [70, 'l'], '/': [70, 'l'], '%': [70, 'l'], '*ℤ': [70, 'l'], '^': [75, 'r'] };

function toks(src) {
  const out = []; const s = src.replace(/\{-[\s\S]*?-\}/g, m => m.replace(/[^\n]/g, ' ')); let i = 0, col = 0;
  while (i < s.length) {
    const c = s[i]; if (c === '\n') { i++; col = 0; continue; } if (/\s/.test(c)) { i++; col++; continue; }
    if (s.startsWith('--', i) && !/[^\s(){}\[\],;-]/.test(s[i + 2] ?? ' ')) { while (i < s.length && s[i] !== '\n') i++; continue; }
    let v; if ('(){}[],;λ⟨⟩⦃⦄⟦⟧'.includes(c)) v = c; else if (c === '«') v = s.slice(i + 1, s.indexOf('»', i)); else if (c === '"') v = /^"(\\.|[^"\\])*"/.exec(s.slice(i))?.[0] ?? c; else if (c === '.' && !/[\w«]/.test(s[i + 1] ?? ' ')) v = '.'; else v = /^\.?[^\s(){}\[\],;⟨⟩⦃⦄⟦⟧"«]+/.exec(s.slice(i))[0];
    let n = v.length + (c === '«' ? 2 : 0); if (v.length > 1 && v.endsWith('.') && !v.endsWith('..')) { v = v.slice(0, -1); n--; }
    if (v[0] === '.' && v.length > 1 && /[\w)\]»]/.test(s[i - 1] ?? ' ') && v !== '..') out.push({ v, col, glued: true }); else out.push({ v, col }); i += n; col += n;
  }
  out.push({ v: null, col: -1 }); return out;
}
const WORD = v => v !== null && !'(){}[],;λ⟨⟩⦃⦄⟦⟧'.includes(v) && !['.', '|', '↦', '=', ':', 'in', 'let', 'elim', 'record', '@', 'where'].includes(v);

/** Parses one expression. ops maps user operators to [precedence, associativity]. */
export function parseTerm(src, ops = {}) {
  const t = toks(src); let i = 0; const fix = { ...FIX, ...ops };
  const no = w => { throw new Unknown(`can't read "${src.trim().slice(0, 40)}": ${w}`); }, is = v => t[i].v === v, eat = v => is(v) && (i++, true), need = v => eat(v) || no(`expected ${v}, found ${t[i].v}`);
  const isOp = () => t[i].v !== null && Object.hasOwn(fix, t[i].v) && !t[i].glued;
  function skipImplicit() { while (is('{') || is('⦃')) { const o = t[i].v, c = o === '{' ? '}' : '⦄'; let d = 0; do { if (is(o)) d++; if (is(c)) d--; i++; } while (d && t[i].v !== null); } }
  function binder() { // ( x y : T ) → or ×, looked ahead for
    if (!is('(') && !is('{') && !is('⦃')) return null; const o = t[i].v, c = { '(': ')', '{': '}', '⦃': '⦄' }[o]; let j = i + 1; const names = []; while (WORD(t[j].v)) names.push(t[j++].v); if (!names.length || t[j].v !== ':') return null;
    let d = 1, e = j; for (; d && t[e].v !== null; e++) { if (t[e].v === o) d++; if (t[e].v === c) d--; } return { names, j, e };
  }
  function expr(min = 0) {
    const b = binder();
    if (b) { let e = b.e; const all = [b]; const save = i; i = b.j + 1; b.ty = expr(); i = b.e; let nx; while ((nx = binder())) { i = nx.j + 1; nx.ty = expr(); i = nx.e; all.push(nx); } if (is('→') || is('×')) { const k = t[i++].v; const body = expr(k === '×' ? 2 : 0); return all.reduceRight((x, y) => y.names.reduceRight((z, n) => ({ k: k === '×' ? 'sig' : 'pi', n, ty: y.ty, x: z }), x), body); } i = save; void e; }
    let l; if (is('λ')) return lam(); if (is('let')) return let_(); l = app();
    for (;;) {
      if (!isOp()) return l; const op = t[i].v, [p, a] = fix[op]; if (p < min) return l; i++;
      const r = is('λ') || is('let') ? expr() : expr(a === 'r' ? p : p + 1); l = { k: 'op', op, l, r };
      if (a === 'n' && isOp() && fix[t[i].v][0] === p) no('operators that need parentheses');
    }
  }
  function lam() { need('λ'); const ps = []; while (!is('.')) { if (is('{') || is('⦃')) { skipImplicit(); continue; } ps.push(patAtom()); } need('.'); return { k: 'lam', ps, x: expr() }; }
  function let_() { const col = t[i + 1].col; need('let'); const bs = []; for (;;) { const p = patAtom(); if (is(':')) { i++; expr(); } if (!is('=')) { const ps = []; while (!is('=')) ps.push(patAtom()); need('='); bs.push({ p, x: { k: 'lam', ps, x: expr() } }); } else { need('='); bs.push({ p, x: expr() }); } if (eat(';')) continue; if (is('in')) break; if (t[i].col === col) continue; no('this let'); } need('in'); return { k: 'let', bs, x: expr() }; }
  function app() {
    let f = atom(); if (!f) no(`unexpected ${t[i].v}`); const as = [];
    for (;;) { skipImplicit(); if (t[i].glued) { const x = proj(as.length ? as.pop() : f); if (as.length || x.arg) as.push(x.v); else f = x.v; if (x.wasArg) as.push(x.v); continue; } if (is('λ') || is('let')) { as.push(expr()); break; } if (t[i].v === null || isOp()) break; const a = atom(); if (!a) break; let b = a; while (t[i].glued) b = proj(b).v; as.push(b); }
    return as.length ? { k: 'app', f, as } : f;
  }
  function proj(x) { for (const n of t[i++].v.slice(1).split('.')) x = { k: 'proj', x, n }; return { v: x }; }
  function atom() {
    const v = t[i].v; if (v === null) return null;
    if (v === '(') { i++; if (isOp() && t[i + 1].v === ')') { const op = t[i].v; i += 2; return { k: 'name', n: `◌${op}◌` }; } if (eat(')')) return { k: 'name', n: 'tt' }; const xs = [expr()]; while (eat(',')) xs.push(expr()); if (is(':')) { i++; expr(); } need(')'); let x = xs.length > 1 ? { k: 'tup', xs } : xs[0]; while (t[i].glued) x = proj(x).v; return x; }
    if (v === '⟦') { i++; const x = expr(); need('⟧'); return x; }
    if (v === '[') { i++; const xs = []; while (!is(']')) { xs.push(expr()); if (!eat(',')) break; } need(']'); return { k: 'list', xs }; }
    if (v === 'elim') { i++; const xs = [app1()]; while (!is('[')) { if (eat(',')) { xs.push(app1()); continue; } no('this elim'); } need('['); const arms = []; eat('|'); while (!is(']')) { const ps = [patTop()]; while (eat(',')) ps.push(patTop()); need('↦'); arms.push({ ps, x: expr() }); if (!eat('|')) break; } need(']'); return { k: 'elim', xs, arms }; }
    if (v === 'record') { i++; skipLevels(); if (!is('{')) return { k: 'name', n: 'record' }; i++; const fs = []; while (!is('}')) { const n = t[i++].v; if (is(':')) no('record types'); need('='); fs.push([n, expr()]); if (!eat(';')) break; } need('}'); return { k: 'rec', fs }; }
    if (v === 'Type') { i++; if (/^\d+$/.test(t[i].v ?? '') || WORD(t[i].v)) i++; return { k: 'name', n: 'Type' }; }
    if (v[0] === '"') { i++; return { k: 'list', xs: [...new TextEncoder().encode(JSON.parse(v))].map(b => ({ k: 'num', v: BigInt(b) })) }; }
    if (!WORD(v) || isOp()) return null; i++;
    if (/^(0x[0-9a-fA-F_]+|\d[\d_]*)$/.test(v)) return { k: 'num', v: BigInt(v.replace(/_/g, '')) }; if (v === '?') no('a hole');
    return { k: 'name', n: v };
  }
  const skipLevels = () => {};
  function app1() { const f = atom() ?? no('this elim'); const as = []; for (;;) { skipImplicit(); if (is('[') || is(',') || isOp() || t[i].v === null) { if (isOp()) { const op = t[i++].v; return { k: 'op', op, l: as.length ? { k: 'app', f, as } : f, r: app1() }; } break; } const a = atom(); if (!a) break; as.push(a); } return as.length ? { k: 'app', f, as } : f; }
  // patterns
  function patTop() { const l = patApp(); if (isOp()) { const op = t[i++].v; if (op !== '∷') no(`the pattern ${op}`); return { k: 'cons', h: l, t: patTop() }; } return l; }
  function patApp() { const a = patAtom(); const as = []; while (!is('↦') && !is(',') && !is(')') && !is(']') && !is('=') && !is('|') && !isOp() && t[i].v !== null) { if (is('{') || is('⦃')) { skipImplicit(); continue; } as.push(patAtom()); } return as.length ? { k: 'con', n: a.n ?? no('this pattern'), as } : a; }
  function patAtom() {
    const v = t[i].v; if (v === '(') { i++; if (eat(')')) return { k: 'any' }; const ps = [patTop()]; while (eat(',')) ps.push(patTop()); if (is(':')) { i++; expr(); } need(')'); return ps.length > 1 ? { k: 'ptup', ps } : ps[0]; }
    if (v === '[') { i++; const ps = []; while (!is(']')) { ps.push(patTop()); if (!eat(',')) break; } need(']'); return ps.reduceRight((t2, h) => ({ k: 'cons', h, t: t2 }), { k: 'nil' }); }
    if (v === '_') { i++; return { k: 'any' }; } if (/^\d+$/.test(v ?? '')) { i++; return { k: 'pnum', v: BigInt(v) }; } if (!WORD(v)) no(`the pattern ${v}`); i++; return { k: 'var', n: v };
  }
  return { expr: () => { const x = expr(); if (t[i].v !== null) no(`unexpected ${t[i].v}`); return x; }, clauseHead: () => { const ps = []; const f = patApp0(); while (!is('=') && !isOp() && t[i].v !== null) { if (is('{') || is('⦃')) { skipImplicit(); continue; } ps.push(patAtom()); } if (isOp()) { const op = t[i++].v; const r = patApp(); need('='); return { name: `◌${op}◌`, ps: [ps.length ? { k: 'con', n: f.n, as: ps } : f, r], x: rest() }; } need('='); return { name: f.n, ps, x: rest() }; } };
  function patApp0() { return patAtom(); }
  function rest() { const x = expr(); if (t[i].v !== null) no(`unexpected ${t[i].v}`); return x; }
}

// ---- library
const nat = (x, f = 'a number') => typeof x === 'bigint' ? x : (() => { throw new Unknown(`${f} was expected`); })(), int = x => x && typeof x === 'object' && 'z' in x ? x.z : typeof x === 'bigint' ? (() => { throw new Unknown('an integer was expected'); })() : (() => { throw new Unknown('an integer was expected'); })(), list = x => Array.isArray(x) ? x : (() => { throw new Unknown('a list was expected'); })(), bool = x => typeof x === 'boolean' ? x : (() => { throw new Unknown('a Bool was expected'); })();
export const asProp = x => x && typeof x === 'object' && 'p' in x ? x : (() => { throw new Unknown('a proposition was expected'); })();
const cur = (n, f) => { const go = as => as.length === n ? f(...as) : a => go([...as, a]); return go([]); };
export const apply = (f, ...as) => as.reduce((g, a) => { if (typeof g === 'function') return g(a); if (g && g.con) return { con: g.con, args: [...g.args, a] }; throw new Unknown('a function was expected'); }, f);
export function same(a, b) {
  if (typeof a === 'function' || typeof b === 'function') throw new Unknown('functions can\'t be compared');
  if (typeof a !== 'object' || typeof b !== 'object' || !a || !b) { if (typeof a !== typeof b) throw new Unknown('two different kinds of value are compared'); return a === b; }
  if (Array.isArray(a)) { if (!Array.isArray(b)) throw new Unknown('a list is compared with something else'); return a.length === b.length && a.every((x, i) => same(x, b[i])); }
  if ('z' in a) { if (!('z' in b)) throw new Unknown('an integer is compared with something else'); return a.z === b.z; }
  if ('p' in a || 'p' in b) throw new Unknown('propositions can\'t be compared');
  if (a.con) return a.con === b.con && a.args.length === b.args.length && a.args.every((x, i) => same(x, b.args[i]));
  if (a.tup) return !!b.tup && a.tup.length === b.tup.length && a.tup.every((x, i) => same(x, b.tup[i]));
  if (a.rec) return !!b.rec && Object.keys(a.rec).every(k => same(a.rec[k], b.rec[k])); if (a.refv) return same(a.refv, b.refv ?? b);
  throw new Unknown('these can\'t be compared');
}
const not = x => P(1 - asProp(x).p), and = (a, b) => { const x = asProp(a).p; return x === 0 ? F : P(Math.min(x, asProp(b()).p)); }, or = (a, b) => { const x = asProp(a).p; return x === 1 ? T : P(Math.max(x, asProp(b()).p)); }, imp = (a, b) => { const x = asProp(a).p; return x === 0 ? T : P(Math.max(1 - x, asProp(b()).p)); };
const pr = b => b ? T : F, some = x => ({ con: 'Some', args: [x] }), none = { con: 'None', args: [] };
const perm = (a, b) => { const r = [...b]; return a.length === b.length && a.every(x => { const i = r.findIndex(y => same(x, y)); if (i < 0) return false; r.splice(i, 1); return true; }); };
export const LIB = {
  '⊤': T, Unit: T, tt: T, '⊥': F, true: true, false: false, zero: 0n, suc: x => nat(x) + 1n, pos: x => ({ z: nat(x) }), '[]': [], None: none, none, Some: some, some, Ok: x => ({ con: 'Ok', args: [x] }), Err: x => ({ con: 'Err', args: [x] }), inl: x => ({ con: 'inl', args: [x] }), inr: x => ({ con: 'inr', args: [x] }),
  length: x => BigInt(list(x).length), 'get_elem?': cur(2, (l, i) => nat(i) < list(l).length ? some(l[Number(i)]) : none), get_or: cur(3, (l, i, d) => nat(i) < list(l).length ? l[Number(i)] : d), take: cur(2, (n, l) => list(l).slice(0, Number(nat(n) > BigInt(l.length) ? BigInt(l.length) : n))), drop: cur(2, (n, l) => list(l).slice(Number(nat(n) > BigInt(l.length) ? BigInt(l.length) : n))), set: cur(3, (l, i, x) => list(l).map((y, j) => BigInt(j) === nat(i) ? x : y)), replicate: cur(2, (n, x) => { if (nat(n) > 5000n) throw new Unknown('a long list'); return Array(Number(n)).fill(x); }), reverse: l => [...list(l)].reverse(), map: cur(2, (f, l) => list(l).map(x => apply(f, x))), filter: cur(2, (f, l) => list(l).filter(x => bool(apply(f, x)))), foldr: cur(3, (f, z, l) => [...list(l)].reverse().reduce((a, x) => apply(f, x, a), z)), foldl: cur(3, (f, z, l) => list(l).reduce((a, x) => apply(f, a, x), z)), concat: l => list(l).flat(1),
  ltb: cur(2, (a, b) => nat(a) < nat(b)), leb: cur(2, (a, b) => nat(a) <= nat(b)), eqb: cur(2, (a, b) => nat(a) === nat(b)), cond: cur(3, (c, a, b) => bool(c) ? a : b), not: b => typeof b === 'boolean' ? !b : not(b), '¬': not, max: cur(2, (a, b) => nat(a) > nat(b) ? a : b), min: cur(2, (a, b) => nat(a) < nat(b) ? a : b), bit_and: cur(2, (a, b) => nat(a) & nat(b)), bit_or: cur(2, (a, b) => nat(a) | nat(b)), bit_xor: cur(2, (a, b) => nat(a) ^ nat(b)), Perm: cur(2, (a, b) => pr(perm(list(a), list(b)))),
};
const pow = (a, b) => { if (b > 4096n) throw new Unknown('a very large power'); return a ** b; }, fdiv = (a, b) => { const q = a / b; return a % b < 0n ? q - (b > 0n ? 1n : -1n) : q; };
const OPS = { '+': (a, b) => nat(a) + nat(b), '-': (a, b) => nat(a) > nat(b) ? a - b : 0n, '*': (a, b) => nat(a) * nat(b), '/': (a, b) => nat(b) === 0n ? (nat(a), 0n) : nat(a) / b, '%': (a, b) => nat(b) === 0n ? nat(a) : nat(a) % b, '^': (a, b) => pow(nat(a), nat(b)), '<': (a, b) => pr(nat(a) < nat(b)), '≤': (a, b) => pr(nat(a) <= nat(b)), '>': (a, b) => pr(nat(a) > nat(b)), '≥': (a, b) => pr(nat(a) >= nat(b)), '<ℤ': (a, b) => pr(int(a) < int(b)), '≤ℤ': (a, b) => pr(int(a) <= int(b)), '>ℤ': (a, b) => pr(int(a) > int(b)), '≥ℤ': (a, b) => pr(int(a) >= int(b)), '+ℤ': (a, b) => ({ z: int(a) + int(b) }), '-ℤ': (a, b) => ({ z: int(a) - int(b) }), '*ℤ': (a, b) => ({ z: int(a) * int(b) }), '≡': (a, b) => pr(same(a, b)), '≢': (a, b) => pr(!same(a, b)), '++': (a, b) => [...list(a), ...list(b)], '∷': (a, b) => [a, ...list(b)], '&&': (a, b) => bool(a) && bool(b), '||': (a, b) => bool(a) || bool(b) };
void fdiv;

// ---- evaluation
export class Specs {
  /** files: { name: text } from specs/. `extra` has the program's own types and constants. */
  constructor(files = {}, extra = {}) {
    this.defs = new Map(); this.ops = {}; this.ctors = new Map([['Some', 1], ['None', 0], ['some', 1], ['none', 0], ['Ok', 1], ['Err', 1], ['true', 0], ['false', 0], ['zero', 0], ['suc', 1], ['tt', 0], ['inl', 1], ['inr', 1], ['Pending', 0], ['Ready', 1]]); this.alias = new Map(); this.types = extra; this.bad = new Map(); this.fuel = 0;
    for (const [n, a] of Object.entries(extra.ctors ?? {})) this.ctors.set(n, a);
    for (const [name, text] of Object.entries(files)) this.load(text, name);
  }
  imports(text) { for (const m of text.matchAll(/from\s+([\w.\- ]+?)\s+use\s+([^;}]*?)(?=;|\}|$|\n\S)/g)) for (const w of m[2].split(',')) { const a = /^\s*(\S+)\s+as\s+(\S+)\s*$/.exec(w); if (a) this.alias.set(a[2], a[1]); } for (const m of text.matchAll(/(?:^|\n|\{)\s*use\s+([\w.\-]+)\s+as\s+([\w-]+)/g)) this.alias.set(m[2], m[1]); }
  load(text, file) {
    const raw = text.replace(/\{-[\s\S]*?-\}/g, '').split('\n').filter(l => !/^\s*--/.test(l)); this.imports(raw.join('\n'));
    // Items start at the block's own indentation. `mod _ {A : Type 0} where` only adds implicit parameters, so its body is read in place.
    const read = (lines, ind) => {
      let cur = null; const its = []; for (const l of lines) { if (!l.trim()) continue; const d = l.length - l.trimStart().length; if (d === ind && !/^\s*[)\]}]/.test(l)) { cur = [l]; its.push(cur); } else if (cur) cur.push(l); }
      let last = null;
      for (const it of its) {
        const head = it[0].trim();
        if (/^(pub )?mod\s/.test(head)) { if (it.length === 1 || !/\bwhere\b/.test(it.join(' '))) { if (/^(pub )?mod\s+\w+\s*$/.test(head)) continue; if (/\([^)]*:/.test(head)) { this.closed = true; } continue; } if (/^(pub )?mod\s+\S+[^{(⦃]*\(/.test(head)) { for (const m of it.join('\n').matchAll(/^\s+(?:(?:abbrev|unfoldable|pub)\s+)*([^\s:]+)\s*:/gm)) this.bad.set(m[1], 'it is in a module with parameters'); continue; } const body = it.slice(1); if (body.length) read(body, Math.min(...body.map(x => x.length - x.trimStart().length))); continue; }
        if (/^(pub\s+)?(from|use|package|ruleset|unfolding|axiom)\b/.test(head)) { if (/unfolding/.test(head)) continue; continue; }
        let m; if ((m = /^infix([lr]?)\s+(\d+)\s+(.*)$/.exec(head))) { for (const o of m[3].split(/\s+/)) { const k = /^◌([^◌]+)◌$/.exec(o); if (k && !(k[1] in FIX)) this.ops[k[1]] = [+m[2], m[1] || 'n']; } continue; }
        if (/^((pub|abbrev|unfoldable|mutual)\s+)*(data|record)\b/.test(head)) { for (const l of it.slice(1)) { const c = /^\s+(\S+)\s*:\s*(.*)$/.exec(l); if (c && !/=$/.test(c[2])) { let n = 0, d = 0; const ty = c[2].replace(/\{[^}]*\}/g, ''); for (const w of ty.split(/\s+/)) { d += (w.match(/\(/g) ?? []).length - (w.match(/\)/g) ?? []).length; if (d === 0 && w === '→') n++; } this.ctors.set(c[1], n); } } continue; }
        const body = it.join('\n'); const sig = /^\s*(?:(?:abbrev|unfoldable|pub|mutual|pattern)\s+)*([^\s:{⦃(]+)(?:\s*[{⦃(][^=]*?)?\s+:\s/.exec(body); const eq = this.topEq(body);
        if (sig && (eq < 0 || body.indexOf(sig[0].trimEnd().slice(-1), 0) < eq && this.topColon(body) < eq && this.topColon(body) >= 0)) { last = sig[1]; if (this.defs.has(last)) { this.bad.set(last, 'two files define it'); } this.defs.set(last, { clauses: [], file, type: body.slice(this.topColon(body) + 1, eq < 0 ? undefined : eq).trim() }); if (eq >= 0) this.defs.get(last).clauses.push(`${last} = ${body.slice(eq + 1)}`); continue; }
        if (eq >= 0) { const w = body.trim().split(/\s+/)[0]; const op = [...this.defs.keys()].find(k => /^◌.+◌$/.test(k) && k === last); const target = this.defs.has(w) ? w : op ?? last; if (target && this.defs.has(target)) this.defs.get(target).clauses.push(body.trim()); }
      }
    };
    read(raw, 0);
  }
  topEq(s) { let d = 0; for (let i = 0; i < s.length; i++) { if ('([{⦃'.includes(s[i])) d++; else if (')]}⦄'.includes(s[i])) d--; else if (d === 0 && s[i] === '=' && /\s/.test(s[i - 1] ?? ' ') && /\s/.test(s[i + 1] ?? ' ')) return i; } return -1; }
  topColon(s) { let d = 0; for (let i = 0; i < s.length; i++) { if ('([{⦃'.includes(s[i])) d++; else if (')]}⦄'.includes(s[i])) d--; else if (d === 0 && s[i] === ':' && /\s/.test(s[i - 1] ?? ' ') && /\s/.test(s[i + 1] ?? ' ')) return i; } return -1; }

  parse(text) { this.cache ??= new Map(); let x = this.cache.get(text); if (!x) { try { x = { ast: parseTerm(text, this.ops).expr() }; } catch (e) { if (!(e instanceof Unknown)) throw e; x = { err: e }; } this.cache.set(text, x); } if (x.err) throw x.err; return x.ast; }
  /** Evaluates text with these names in scope. size bounds the search for `(x : T) →`. */
  eval(text, env, size = 4) { this.fuel = 60000; this.size = size; this.near = env.near ?? []; try { return this.ev(this.parse(text), env); } catch (e) { if (e instanceof RangeError) throw new Unknown('it recurs too deeply'); throw e; } }
  prop(text, env, size) { return asProp(this.eval(text, env, size)).p; }
  def(n) {
    if (this.bad.has(n)) throw new Unknown(`${n}: ${this.bad.get(n)}`); const d = this.defs.get(n); if (!d) return undefined; if (d.v !== undefined) return d.v; if (!d.clauses.length) throw new Unknown(`${n} has no definition that Charmer can read`);
    const cs = d.clauses.map(c => { const h = parseTerm(c, this.ops).clauseHead(); return h; }); const ar = cs[0].ps.length; if (cs.some(c => c.ps.length !== ar)) throw new Unknown(`${n} has clauses of different lengths`);
    if (ar === 0) return d.v = this.ev(cs[0].x, {});
    return d.v = cur(ar, (...as) => { for (const c of cs) { const env = {}; if (c.ps.every((p, i) => this.match(p, as[i], env))) return this.ev(c.x, env); } throw new Unknown(`no clause of ${n} fits`); });
  }
  match(p, v, env) {
    switch (p.k) {
      case 'any': return true; case 'pnum': return typeof v === 'bigint' && v === p.v; case 'nil': return list(v).length === 0;
      case 'cons': return list(v).length > 0 && this.match(p.h, v[0], env) && this.match(p.t, v.slice(1), env);
      case 'ptup': { const xs = v.tup ?? (() => { throw new Unknown('a tuple was expected'); })(); if (xs.length > p.ps.length) return p.ps.slice(0, -1).every((q, i) => this.match(q, xs[i], env)) && this.match(p.ps.at(-1), { tup: xs.slice(p.ps.length - 1) }, env); return xs.length === p.ps.length && p.ps.every((q, i) => this.match(q, xs[i], env)); }
      case 'var': { const n = p.n.split('.').at(-1); if (n === '[]') return list(v).length === 0; if (this.ctors.has(n) && (this.ctors.get(n) === 0)) return this.isCon(n, [], v, env); env[p.n] = v; return true; }
      case 'con': return this.isCon(p.n.split('.').at(-1), p.as, v, env);
    }
  }
  isCon(n, as, v, env) {
    if (n === 'suc') { if (nat(v) === 0n) return false; return this.match(as[0], v - 1n, env); } if (n === 'zero') return nat(v) === 0n; if (n === 'true' || n === 'false') return bool(v) === (n === 'true');
    if (n === 'pos') { if (int(v) < 0n) return false; return this.match(as[0], v.z, env); } n = { some: 'Some', none: 'None' }[n] ?? n; if (n === 'tt') return true; if (!v || !v.con) throw new Unknown(`${n} was expected`); return v.con === n && v.args.length === as.length && as.every((a, i) => this.match(a, v.args[i], env));
  }
  name(n, env) {
    if (Object.hasOwn(env, n)) { if (env[n] instanceof Blank) throw new Unknown(env[n].why); return env[n]; } const parts = n.split('.'); if (parts.length > 1 && env[parts[0]] instanceof Blank) throw new Unknown(env[parts[0]].why); if (parts.length > 1 && Object.hasOwn(env, parts[0])) return parts.slice(1).reduce((x, f) => this.proj(x, f), env[parts[0]]);
    if (parts[0] === 'specs' && parts.length > 1) { for (let k = 1; k < parts.length; k++) { const d = this.def(parts[k]); if (d !== undefined) return parts.slice(k + 1).reduce((x, f) => this.proj(x, f), d); } throw new Unknown(`specs has no ${parts.slice(1).join('.')} that Charmer can read`); }
    const base = parts[0] === 'types' ? parts.slice(1).join('.') : n; const t = this.types.values && Object.hasOwn(this.types.values, base) ? this.types.values[base]() : undefined; if (t !== undefined) return t;
    if (this.ctors.has(base) && !Object.hasOwn(LIB, base)) return { con: base, args: [] };
    const d = this.def(base); if (d !== undefined) return d; const o = /^◌(.+)◌$/.exec(base); if (o && OPS[o[1]]) return cur(2, OPS[o[1]]); const al = this.alias.get(base); if (al && al !== base) return this.name(al.split('.').at(-1), env); if (Object.hasOwn(LIB, base)) return LIB[base];
    if (parts.length > 1 && /^[A-Z]|^native$|^std$/.test(parts[0]) && Object.hasOwn(LIB, parts.at(-1))) return LIB[parts.at(-1)]; throw new Unknown(`"${n}" isn't known here`);
  }
  proj(x, f) {
    if (x && typeof x === 'object') { if (x.refv !== undefined) { if (f === 'new') { if (x.new === undefined) throw new Unknown('the last value of a &mut inside another value'); return x.new; } if (f === 'now' || f === 'old') return x.refv; return this.proj(x.refv, f); } if (x.rec && Object.hasOwn(x.rec, f)) return x.rec[f]; if (x.tup && /^\d+$/.test(f)) { const i = +f; if (i < x.tup.length) return x.tup[i]; } }
    throw new Unknown(`.${f} can't be read here`);
  }
  ev(e, env) {
    if (--this.fuel < 0) throw new Unknown('it takes too long to compute');
    switch (e.k) {
      case 'num': return e.v; case 'name': return this.name(e.n, env); case 'list': return e.xs.map(x => this.ev(x, env)); case 'tup': return { tup: e.xs.flatMap((x, i) => { const v = this.ev(x, env); return i === e.xs.length - 1 && v && v.tup ? v.tup : [v]; }) };
      case 'rec': return { rec: Object.fromEntries(e.fs.map(([n, x]) => [n, this.ev(x, env)])) }; case 'proj': return this.proj(this.ev(e.x, env), e.n);
      case 'lam': return cur(e.ps.length, (...as) => { const in_ = { ...env }; if (!e.ps.every((p, i) => this.match(p, as[i], in_))) throw new Unknown('a pattern that doesn\'t fit'); return this.ev(e.x, in_); });
      case 'let': { const in_ = { ...env }; for (const b of e.bs) if (!this.match(b.p, this.ev(b.x, in_), in_)) throw new Unknown('a pattern that doesn\'t fit'); return this.ev(e.x, in_); }
      case 'app': { if (e.f.k === 'name' && e.f.n === 'Lift') return this.ev(e.as.at(-1), env); if (e.f.k === 'name' && e.f.n === 'cond' && e.as.length >= 3 && !this.defs.has('cond')) { const v = this.ev(bool(this.ev(e.as[0], env)) ? e.as[1] : e.as[2], env); return e.as.slice(3).reduce((f, a) => apply(f, this.ev(a, env)), v); } return e.as.reduce((f, a) => apply(f, this.ev(a, env)), this.ev(e.f, env)); }
      case 'op': {
        const r = () => this.ev(e.r, env); switch (e.op) { case '×': return and(this.ev(e.l, env), r); case '⊎': return or(this.ev(e.l, env), r); case '→': return imp(this.ev(e.l, env), r); case '↔': { const a = asProp(this.ev(e.l, env)), b = asProp(r()); return and(imp(a, () => b), () => imp(b, () => a)); } }
        const own = this.def(`◌${e.op}◌`); if (own !== undefined) return apply(own, this.ev(e.l, env), r()); const f = OPS[e.op]; if (!f) throw new Unknown(`the operator ${e.op}`); return f(this.ev(e.l, env), r());
      }
      case 'elim': { const vs = e.xs.map(x => this.ev(x, env)); for (const a of e.arms) { const in_ = { ...env }; if (a.ps.length === vs.length && a.ps.every((p, i) => this.match(p, vs[i], in_))) return this.ev(a.x, in_); } throw new Unknown('no case fits'); }
      case 'pi': { let m = 1; const d = this.domain(e.ty, env); for (const v of d.vs) { const q = asProp(this.ev(e.x, { ...env, [e.n]: v })).p; if (q === 0) return F; m = Math.min(m, q); } return P(d.all ? m : Math.min(m, .75)); }
      case 'sig': { let m = 0; const d = this.domain(e.ty, env); for (const v of d.vs) { const q = asProp(this.ev(e.x, { ...env, [e.n]: v })).p; if (q === 1) return T; m = Math.max(m, q); } return P(d.all ? m : Math.max(m, .25)); }
    }
  }
  /** Sample values of a type, and whether they are all of them. */
  domain(ty, env) {
    const n = ty.k === 'name' ? ty.n.replace(/^types\./, '') : null; const near = this.near; const uniq = xs => [...new Set(xs)];
    if (n === 'ℕ') return { vs: uniq([...Array(this.size + 1).keys()].map(BigInt).concat(near.filter(x => typeof x === 'bigint'))), all: false }; if (n === 'ℤ') return { vs: [-2n, -1n, 0n, 1n, 2n].map(z => ({ z })), all: false }; if (n === 'Bool') return { vs: [true, false], all: true };
    if (n && env.$T?.[n]) return this.domain({ k: 'name', n: env.$T[n] }, env);
    if (ty.k === 'app' && ty.f.n === 'List') { const d = this.domain(ty.as[0], env).vs.slice(0, 3); return { vs: [[], ...d.map(x => [x]), ...d.flatMap(x => d.map(y => [x, y]))], all: false }; } if (ty.k === 'app' && ty.f.n === 'Option') { const d = this.domain(ty.as[0], env); return { vs: [none, ...d.vs.map(some)], all: d.all }; }
    // A premise such as `(_ : a < b) →` is an implication.
    try { const v = this.ev(ty, env); if (v && v.p !== undefined) return v.p === 0 ? { vs: [], all: true } : { vs: [T], all: v.p === 1 }; } catch (e) { if (!(e instanceof Unknown)) throw e; }
    throw new Unknown(`"for every" over ${n ?? 'this type'}`);
  }
}
