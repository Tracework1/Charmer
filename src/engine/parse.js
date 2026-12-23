// A parser for the part of Rattle that Charmer can run. An item that it can't read is kept as { k: 'skip', why },
// so one exotic function never stops the rest of a file from being checked.
import { lex } from './lex.js';
export class Unsupported extends Error { constructor(what, at) { super(what); this.at = at; } }
const CLAUSES = new Set(['requires', 'ensures', 'always', 'total_if', 'panics_only_if', 'limited_to', 'spec', 'canceled', 'reads']);
const BIN = { '||': 1, '&&': 2, '==': 3, '!=': 3, '<': 3, '>': 3, '<=': 3, '>=': 3, '|': 4, '^': 5, '&': 6, '<<': 7, '>>': 7, '+': 8, '-': 8, '*': 9, '/': 9, '%': 9 };
const ASSIGN = new Set(['=', '+=', '-=', '*=', '/=', '%=', '^=', '&=', '|=', '<<=', '>>=']);

export function parseFile(src) {
  const t = lex(src); let i = 0;
  const no = (what, at = t[i].s) => { throw new Unsupported(what, at); };
  const is = v => t[i].v === v && (t[i].k === 'p' || t[i].k === 'id'), at = (n, v) => t[i + n]?.v === v && t[i + n].k !== 'str' && t[i + n].k !== 'char';
  const eat = v => is(v) && (i++, true), need = v => eat(v) || no(`expected ${v}, found ${t[i].v}`);
  const id = () => t[i].k === 'id' ? t[i++].v : no(`expected a name, found ${t[i].v}`);
  // Splits `>>` and `&&` when a type or pattern needs one half.
  const split = v => { if (v === '<' && t[i].v !== '<<') return; if (t[i].k === 'p' && t[i].v !== v && t[i].v.startsWith(v)) { const x = t[i]; t.splice(i, 1, { ...x, v, e: x.s + v.length }, { ...x, v: x.v.slice(v.length), s: x.s + v.length }); } };
  const matching = (from, soft) => { const o = t[from].v, c = { '{': '}', '(': ')', '[': ']' }[o]; let d = 0; for (let j = from; j < t.length; j++) { if (t[j].k !== 'p') continue; if (t[j].v === o) d++; else if (t[j].v === c && --d === 0) return j; } if (soft) return t.length - 2; no('a bracket that is never closed', t[from].s); };
  const block_text = () => { if (!is('{')) no('expected {'); const e = matching(i); const text = src.slice(t[i].e, t[e].s); i = e + 1; return text; };

  function attrs() { const out = []; for (;;) { if (is('#') && (at(1, '[') || at(1, '!') && at(2, '['))) { const inner = at(1, '!'); if (inner) i++; i++; const e = matching(i); out.push({ inner, text: src.slice(t[i].e, t[e].s).trim() }); i = e + 1; } else return out; } }
  function generics() {
    const out = []; split('<'); if (!eat('<')) return out;
    while (split('>'), !eat('>')) {
      if (t[i].k === 'life') { i++; if (eat(':')) while (t[i].k === 'life' || is('+')) i++; }
      else if (eat('const')) { const name = id(); need(':'); out.push({ const: true, name, ty: type() }); if (eat('=')) no('const defaults'); }
      else if (is('level')) { i++; id(); while (!is(',') && !(split('>'), is('>'))) i++; }
      else { const name = id(); const b = eat(':') ? bounds() : []; if (eat('=')) type(); out.push({ name, bounds: b }); }
      if (!eat(',')) { split('>'); need('>'); break; }
    }
    return out;
  }
  function bounds() { const out = []; do { if (t[i].k === 'life') { i++; continue; } eat('?'); if (is('{') || is(',') || is('=')) break; if (eat('(')) { out.push(...bounds()); need(')'); continue; } if (eat('for')) { generics(); } out.push(type(true)); } while (eat('+')); return out; }
  function where() { const out = []; if (eat('logic')) no('levels'); if (!eat('where')) return out; while (!is('{') && !is(';') && !CLAUSES.has(t[i].v) && t[i].k !== 'eof') { if (is('ghost')) break; if (t[i].k === 'life') { i++; need(':'); bounds(); } else { if (eat('for')) generics();  const ty = type(); need(':'); out.push({ ty, bounds: bounds() }); } if (!eat(',')) break; } return out; }
  function type(noPlus) {
    split('&'); const s = t[i].s;
    if (eat('&')) { if (t[i].k === 'life') i++; const pin = is('pin') && (at(1, 'mut') || at(1, 'const')); if (pin) i++; const mut = eat('mut'); eat('const'); if (pin) no('pinned references', s); return { k: 'ref', mut, t: type(true) }; }
    if (eat('*')) no('raw pointers', s);
    if (eat('(')) { const ts = []; let comma = false; while (!is(')')) { ts.push(type()); if (!eat(',')) break; comma = true; } need(')'); return ts.length === 1 && !comma ? ts[0] : { k: 'tuple', ts }; }
    if (eat('[')) { const x = type(); if (eat(';')) { const n = expr(); need(']'); return { k: 'array', t: x, n }; } need(']'); return { k: 'slice', t: x }; }
    if (eat('_')) return { k: 'infer' }; if (eat('!')) return { k: 'never' };
    if (is('dyn') || is('impl')) { const k = t[i++].v; const b = noPlus ? [type(true)] : bounds(); return { k, b }; }
    if (is('unsafe') || is('extern')) no('foreign function types'); if (eat('for')) generics();
    if (is('fn') && at(1, '(')) { i++; return fnType(); }
    if (eat('<')) { const x = type(); const tr = eat('as') ? type() : null; split('>'); need('>'); need('::'); return { k: 'assoc', t: x, trait: tr, name: id() }; }
    const parts = []; let args = []; eat('::');
    do { parts.push(id()); split('<'); if (is('<') || is('::') && (at(1, '<'))) { eat('::'); args = targs(); } else if (is('(') && /^(Fn|FnMut|FnOnce)$/.test(parts.at(-1))) return { ...fnType(), trait: parts.at(-1) }; } while (eat('::'));
    return { k: 'path', name: parts.at(-1), parts, args };
  }
  function fnType() { need('('); const ps = []; while (!is(')')) { if (t[i].k === 'id' && at(1, ':')) i += 2; ps.push(type()); if (!eat(',')) break; } need(')'); return { k: 'fn', ps, ret: eat('->') ? type(true) : { k: 'tuple', ts: [] } }; }
  function targs() { const out = []; split('<'); need('<'); while (split('>'), !eat('>')) { if (t[i].k === 'life') i++; else if (t[i].k === 'int' || is('{')) out.push({ k: 'const', e: is('{') ? block() : primary() }); else if (t[i].k === 'id' && at(1, '=')) { const name = id(); i++; out.push({ k: 'bind', name, t: type() }); } else if (t[i].k === 'id' && at(1, ':')) { i += 2; bounds(); } else out.push(type()); if (!eat(',')) { split('>'); need('>'); break; } } return out; }

  // ---- items
  function items(end) { const out = []; while (t[i].k !== 'eof' && !(end && is(end))) { const at0 = i; out.push(...item()); if (i === at0) i++; } return out; }
  function item() {
    const start0 = i; let as; try { as = attrs(); } catch (e) { if (!(e instanceof Unsupported)) throw e; i = t.length - 1; return [{ k: 'skip', name: null, why: e.message, s: t[start0].s }]; } if (t[i].k === 'eof' || is('}')) return as.filter(a => a.inner).map(a => ({ k: 'attr', text: a.text }));
    const inner = as.filter(a => a.inner).map(a => ({ k: 'attr', text: a.text })), own = as.filter(a => !a.inner).map(a => a.text); const start = i;
    try { const x = item1(own); return [...inner, ...(x ? [x] : [])]; }
    catch (e) {
      // Reading past the end means that the text stops in the middle of an item.
      if (!(e instanceof Unsupported)) { if (i < t.length) throw e; e = new Unsupported('the file stops in the middle of it', t[start].s); }
      // Skip to the end of this item and remember why.
      i = start; let name = null; while (t[i].k !== 'eof') { if (!name && t[i].k === 'id' && ['fn', 'struct', 'enum', 'trait', 'const', 'static', 'mod', 'type'].includes(t[i - 1]?.v)) name = t[i].v; if (is(';')) { i++; break; } if (is('(') || is('[')) { i = matching(i, true) + 1; continue; } if (is('{')) { const j = matching(i, true); const clause = t.slice(start, i).reverse().find(x => x.k === 'id' && (CLAUSES.has(x.v) || x.v === 'fn' || x.v === 'struct')); i = j + 1; if (clause && CLAUSES.has(clause.v) && (is('{') || CLAUSES.has(t[i].v))) continue; break; } i++; }
      i = Math.max(Math.min(i, t.length - 1), Math.min(start + 1, t.length - 1)); return [...inner, { k: 'skip', name, why: e.message, s: e.at ?? t[start].s }];
    }
  }
  function item1(at_) {
    if (eat('pub') && is('(')) i = matching(i) + 1;
    if (is('ghost') && at(1, '{')) { i++; const text = block_text(); eat(';'); return { k: 'ghost', text }; }
    if (is('ghost')) { i++; const name = id(); let text = null, ty = null; if (eat(':')) ty = block_text(); if (eat('=')) text = block_text(); eat(';'); return { k: 'ghostmember', name, ty, text }; }
    if (eat('use')) { let d = 0; const from = i; while (!(d === 0 && is(';')) && t[i].k !== 'eof') { if (is('{')) d++; if (is('}')) d--; i++; } const text = src.slice(t[from].s, t[i].s); eat(';'); return { k: 'use', text }; }
    if (is('mod')) { i++; const name = id(); if (eat(';')) return { k: 'mod', name, items: null }; need('{'); const its = items('}'); need('}'); return { k: 'mod', name, items: its }; }
    const s = t[i].s; let isConst = false;
    for (;;) { if (is('const') && !(t[i + 1].k === 'id' && !['fn', 'unsafe', 'async', 'extern'].includes(t[i + 1].v))) { i++; isConst = true; } else if (is('default')) i++; else if (is('unsafe') || is('async') || is('extern') || is('asm')) { if (at(1, 'impl') || at(1, 'trait')) { i++; continue; } no(`${t[i].v} code`); } else break; }
    if (eat('fn')) return fn(at_, s);
    if (eat('const') || eat('static')) { eat('mut'); const name = is('_') ? (i++, '_') : id(); generics(); need(':'); const ty = type(); const e = eat('=') ? expr() : null; need(';'); return { k: 'const', name, ty, e, s }; }
    if (eat('type')) { const name = id(); generics(); if (eat(':')) bounds(); const ty = eat('=') ? type() : null; while (!eat(';')) i++; return { k: 'alias', name, ty }; }
    if (eat('struct')) { const name = id(), g = generics(); where(); if (eat(';')) return { k: 'struct', name, g, fields: [], shape: 'unit', ghosts: [], attrs: at_, s }; const f = fields(); if (f.shape === 'tuple') { where(); need(';'); } return { k: 'struct', name, g, ...f, attrs: at_, s }; }
    if (eat('enum')) { const name = id(), g = generics(); where(); need('{'); const vs = []; while (!is('}')) { const va = attrs(); const vn = id(); const f = is('{') || is('(') ? fields() : { fields: [], shape: 'unit', ghosts: [] }; const d = eat('=') ? expr() : null; vs.push({ name: vn, ...f, disc: d, attrs: va.map(a => a.text) }); if (!eat(',')) break; } need('}'); return { k: 'enum', name, g, variants: vs, attrs: at_, s }; }
    if (eat('impl')) { const g = generics(); eat('!'); let ty = type(), trait = null; if (eat('for')) { trait = ty; ty = type(); } let named = null; if (eat('as')) named = id(); where(); need('{'); const its = items('}'); need('}'); return { k: 'impl', g, trait, ty, items: its, named, attrs: at_, s }; }
    if (eat('trait')) { const name = id(); generics(); if (eat(':')) bounds(); where(); need('{'); const its = items('}'); need('}'); return { k: 'trait', name, items: its, s }; }
    if (t[i].k === 'id' && at(1, '!')) no(`the macro ${t[i].v}! as an item`);
    no(`expected an item, found ${t[i].v}`);
  }
  function fields() {
    const out = [], ghosts = []; const tuple = is('('); i++; const end = tuple ? ')' : '}'; let n = 0;
    while (!is(end)) { attrs(); if (is('pub') && at(1, 'ghost')) i++; if (eat('ghost')) { const name = id(); need(':'); ghosts.push({ name, text: block_text() }); } else { if (eat('pub') && is('(') && !(tuple && false)) { if (['crate', 'super', 'self', 'in'].includes(t[i + 1].v)) i = matching(i) + 1; } if (is('pin')) no('pinned fields'); const name = tuple ? String(n++) : id(); if (!tuple) need(':'); out.push({ name, ty: type() }); } if (!eat(',')) break; }
    need(end); return { fields: out, shape: tuple ? 'tuple' : 'named', ghosts };
  }
  function fn(at_, s) {
    const name = id(), g = generics(); need('('); const ps = []; let self = null;
    while (!is(')')) {
      attrs(); const j = i; let ref = null; if (eat('&')) { if (t[i].k === 'life') i++; ref = eat('mut') ? 'mut' : 'shared'; } const mut = eat('mut');
      if (is('self')) { i++; if (eat(':')) { const ty = type(); if (ty.name !== 'Self') no('this kind of self'); } self = ref ?? 'value'; }
      else { i = j; const p = pattern(); need(':'); ps.push({ pat: p, ty: type() }); } if (!eat(',')) break;
    }
    need(')'); const ret = eat('->') ? type() : { k: 'tuple', ts: [] }; const w = where(); const clauses = [];
    for (;;) { if (is('ghost')) { i++; const n = id(); need(':'); clauses.push({ k: 'ghost', label: n, text: block_text(), s: t[i - 1].s }); } else if (CLAUSES.has(t[i].v) && t[i].k === 'id') { const cs = t[i].s, k = t[i++].v; let label = ''; while (!is('{')) label += (label ? ' ' : '') + t[i++].v; clauses.push({ k, label, text: block_text(), s: cs }); } else break; }
    w.push(...where()); const out = { k: 'fn', name, g, ps, self, ret, where: w, clauses, attrs: at_, s, body: null };
    if (eat(';')) return out; const bs = t[i].s; out.body = block(); out.span = [bs, t[i - 1].e]; return out;
  }

  // ---- statements and expressions
  function block() {
    const s = t[i].s; need('{'); attrs(); const ss = []; let tail = null;
    while (!is('}')) {
      if (eat(';')) continue; const as = attrs(); const s0 = t[i].s;
      if (is('let')) { i++; const pat = pattern(); const ty = eat(':') ? type() : null; let e = null, els = null; if (eat('=')) { e = expr(); if (eat('else')) els = block(); } need(';'); ss.push({ k: 'let', pat, ty, e, els, s: s0 }); continue; }
      if (['fn', 'struct', 'enum', 'use', 'static', 'trait', 'mod', 'type'].includes(t[i].v) && t[i].k === 'id' || is('impl') || is('const') && t[i + 1].k === 'id' || is('ghost') && at(1, '{')) { const x = item1(as.map(a => a.text)); ss.push({ k: 'item', x, s: s0 }); continue; }
      const e = expr(false, true); const blocky = ['if', 'match', 'while', 'loop', 'for', 'block'].includes(e.k);
      if (eat(';')) ss.push({ k: 'expr', e, s: s0 }); else if (is('}')) tail = e; else if (blocky || e.k === 'mac' && e.braces) ss.push({ k: 'expr', e, s: s0 }); else no(`expected ; or }, found ${t[i].v}`);
    }
    need('}'); return { k: 'block', ss, tail, s };
  }
  const expr = (ns = false, stmt = false) => assign(ns, stmt);
  function assign(ns, stmt) { const s = t[i].s; const l = range(ns, stmt); if (t[i].k === 'p' && ASSIGN.has(t[i].v)) { const op = t[i++].v; const r = assign(ns); return { k: 'assign', op, l, r, s, e: t[i - 1].e }; } return l; }
  function range(ns, stmt) {
    const s = t[i].s; const stop = () => is(')') || is(']') || is('}') || is(',') || is(';') || is('=>') || ns && is('{') || t[i].k === 'eof';
    if (is('..') || is('..=')) { const inc = t[i++].v === '..='; return { k: 'range', a: null, b: stop() ? null : bin(1, ns), inc, s }; }
    const a = bin(1, ns, stmt); if (is('..') || is('..=')) { const inc = t[i++].v === '..='; return { k: 'range', a, b: stop() ? null : bin(1, ns), inc, s }; } return a;
  }
  function bin(min, ns, stmt) {
    const s = t[i].s; let l = unary(ns, stmt); if (stmt && ['if', 'match', 'while', 'loop', 'for', 'block'].includes(l.k) && !l.paren) return l;
    for (;;) { if (is('as') && min <= 10) { i++; l = { k: 'as', x: l, ty: type(true), s, e: t[i - 1].e }; continue; } const p = t[i].k === 'p' ? BIN[t[i].v] : undefined; if (!p || p < min) return l; const os = t[i].s, op = t[i++].v; const r = bin(p + 1, ns); if (p === 3 && BIN[t[i].v] === 3 && t[i].k === 'p') no("comparisons can't be chained"); l = { k: 'bin', op, l, r, s, os, e: t[i - 1].e }; }
  }
  function unary(ns, stmt) {
    const s = t[i].s; const w = x => ({ ...x, s, e: t[i - 1].e });
    if (eat('-')) return w({ k: 'un', op: '-', x: unary(ns) }); if (eat('!')) return w({ k: 'un', op: '!', x: unary(ns) }); if (eat('*')) return w({ k: 'deref', x: unary(ns) });
    split('&'); if (is('&')) { i++; if (is('raw') && (at(1, 'mut') || at(1, 'const'))) no('raw pointers', s); if (is('pin') && (at(1, 'mut') || at(1, 'const'))) no('pinned references', s); const mut = eat('mut'); return w({ k: 'ref', mut, x: unary(ns) }); }
    return postfix(primary(ns), ns, stmt, s);
  }
  function args() { need('('); const out = []; while (!is(')')) { out.push(expr()); if (!eat(',')) break; } need(')'); return out; }
  function postfix(x, ns, stmt, s) {
    if (stmt && ['if', 'match', 'while', 'loop', 'for', 'block'].includes(x.k) && !is('.') && !is('?')) return x;
    for (;;) {
      if (eat('?')) x = { k: 'try', x, s, e: t[i - 1].e };
      else if (is('(')) x = { k: 'call', f: x, args: args(), s, e: t[i - 1].e };
      else if (eat('[')) { const j = expr(); need(']'); x = { k: 'index', x, i: j, s, e: t[i - 1].e }; }
      else if (is('.')) { i++; if (is('await')) no('await'); if (t[i].k === 'int') x = { k: 'field', x, f: String(t[i++].v), s, e: t[i - 1].e }; else if (t[i].k === 'float') { const [a, b] = src.slice(t[i].s, t[i].e).split('.'); i++; x = { k: 'field', x: { k: 'field', x, f: a, s, e: t[i - 1].e }, f: b, s, e: t[i - 1].e }; } else { const f = id(); let ta = []; if (is('::')) { i++; ta = targs(); } x = is('(') ? { k: 'method', x, f, ta, args: args(), s, e: t[i - 1].e } : { k: 'field', x, f, s, e: t[i - 1].e }; } }
      else return x;
    }
  }
  function cond() { const one = () => { const s = t[i].s; if (eat('let')) { const pat = pattern(); need('='); return { k: 'iflet', pat, x: bin(3, true), s }; } return bin(3, true); }; const orTop = () => { const s = t[i].s; let l = one(); while (is('&&')) { i++; const r = one(); l = { k: 'bin', op: '&&', l, r, s, e: t[i - 1].e }; } if (is('||')) { i++; const r = bin(1, true); l = { k: 'bin', op: '||', l, r, s, e: t[i - 1].e }; } return l; }; return orTop(); }
  function primary(ns) {
    const x = t[i], s = x.s; const w = o => ({ ...o, s, e: t[i - 1].e });
    if (x.k === 'int') { i++; return w({ k: 'int', v: x.v, ty: x.ty }); } if (x.k === 'float') { i++; return w({ k: 'float', v: x.v }); }
    if (x.k === 'str') { i++; return w({ k: 'str', v: x.v, bytes: x.bytes }); } if (x.k === 'char') { i++; return w({ k: x.bytes ? 'int' : 'char', v: BigInt(x.v), ty: 'u8' }); }
    if (x.k === 'life') { i++; need(':'); if (is('{')) { const b = block(); return w({ ...b, label: x.v }); } const l = primary(ns); l.label = x.v; return l; }
    if (eat('(')) { const xs = []; let comma = false; while (!is(')')) { xs.push(expr()); if (!eat(',')) break; comma = true; } need(')'); return xs.length === 1 && !comma ? { ...xs[0], paren: true } : w({ k: 'tuple', xs }); }
    if (eat('[')) { if (eat(']')) return w({ k: 'array', xs: [] }); const a = expr(); if (eat(';')) { const n = expr(); need(']'); return w({ k: 'repeat', x: a, n }); } const xs = [a]; while (eat(',')) { if (is(']')) break; xs.push(expr()); } need(']'); return w({ k: 'array', xs }); }
    if (is('{')) return block();
    if (is('|') || is('||') || is('move')) return closure();
    if (x.k === 'p') { if (eat('<')) no('qualified paths like <T as Trait>::f'); no(`unexpected ${x.v}`); }
    switch (x.v) {
      case 'true': case 'false': i++; return w({ k: 'bool', v: x.v === 'true' });
      case 'if': { i++; const c = cond(); const a = block(); let b = null; if (eat('else')) b = is('if') ? primary() : block(); return w({ k: 'if', c, a, b }); }
      case 'match': { i++; const v = expr(true); need('{'); const arms = []; while (!is('}')) { attrs(); const ps = pattern(); const g = eat('if') ? expr() : null; need('=>'); const e = expr(false, true); arms.push({ pat: ps, g, e }); if (!eat(',') && !is('}') && !['block', 'if', 'match', 'loop', 'while', 'for'].includes(e.k)) no('expected , between arms'); } need('}'); return w({ k: 'match', x: v, arms }); }
      case 'while': { i++; const c = cond(); return w({ k: 'while', c, body: block() }); }
      case 'loop': { i++; return w({ k: 'loop', body: block() }); }
      case 'for': { i++; const pat = pattern(); need('in'); const it = expr(true); return w({ k: 'for', pat, it, body: block() }); }
      case 'return': { i++; const e = is(';') || is('}') || is(',') || is(')') ? null : expr(ns); return w({ k: 'return', x: e }); }
      case 'break': { i++; const l = t[i].k === 'life' ? t[i++].v : null; const e = is(';') || is('}') || is(',') || is(')') ? null : expr(ns); return w({ k: 'break', label: l, x: e }); }
      case 'continue': { i++; return w({ k: 'continue', label: t[i].k === 'life' ? t[i++].v : null }); }
      case 'unsafe': no('unsafe code', s); case 'async': no('async code', s);
      case 'const': i++; return block();
    }
    const parts = []; let ta = []; do { if (parts.length && (split('<'), is('<'))) { ta = targs(); continue; } parts.push(id()); } while (eat('::'));
    if (is('!') && !at(1, '=')) { i++; const e = matching(i); const o = t[i].v; const name = parts.at(-1); const open = i;
      if (name === 'prove') { const text = src.slice(t[i].e, t[e].s); i = e + 1; return w({ k: 'prove', text }); }
      if (['println', 'print', 'eprintln', 'eprint'].includes(name)) { i++; const xs = []; if (t[i].k === 'str') { i++; while (eat(',') && i < e) { if (t[i].k === 'id' && at(1, '=')) i += 2; xs.push(expr()); } } if (i !== e) no(`${name}!`, s); i = e + 1; return w({ k: 'mac', name, xs, rep: null, braces: o === '{' }); }
      if (['write', 'writeln', 'format', 'dbg', 'concat', 'thread_local', 'matches'].includes(name)) { if (name !== 'matches') no(`${name}!`, s); i++; const v = expr(); need(','); const p = pattern(); const g = eat('if') ? expr() : null; eat(','); i = e + 1; return w({ k: 'matches', x: v, pat: p, g }); }
      if (!['assert', 'assert_eq', 'assert_ne', 'debug_assert', 'debug_assert_eq', 'debug_assert_ne', 'panic', 'unreachable', 'todo', 'unimplemented', 'vec'].includes(name)) no(`the macro ${name}!`, s);
      i++; const xs = []; let rep = null; const end = () => i >= e; while (!end()) { if (/^(panic|unreachable|todo|unimplemented)$/.test(name)) { i = e; break; } if (/^(debug_)?assert$/.test(name) && xs.length === 1 || /assert_/.test(name) && xs.length === 2) { i = e; break; } xs.push(expr()); if (eat(';')) { rep = expr(); break; } if (!eat(',')) break; } i = e + 1; return w({ k: 'mac', name, xs, rep, braces: o === '{' }); }
    if (!ns && is('{') && /^[A-Z]/.test(parts.at(-1)) && (at(1, '}') || t[i + 1].k === 'id' && (at(2, ':') || at(2, ',') || at(2, '}')) || at(1, '..') || t[i + 1].k === 'int')) {
      i++; const fs = []; let base = null; while (!is('}')) { if (eat('..')) { base = expr(); break; } const n = t[i].k === 'int' ? String(t[i++].v) : id(); fs.push({ n, e: eat(':') ? expr() : { k: 'path', parts: [n], ta: [], s: t[i - 1].s, e: t[i - 1].e } }); if (!eat(',')) break; } need('}'); return w({ k: 'struct', parts, fs, base }); }
    return w({ k: 'path', parts, ta });
  }
  function closure() { const s = t[i].s; eat('move'); const ps = []; if (!eat('||')) { need('|'); while (!is('|')) { const p = pattern1(); ps.push({ pat: p, ty: eat(':') ? type() : null }); if (!eat(',')) break; } need('|'); } let ret = null; if (eat('->')) ret = type(); if (CLAUSES.has(t[i].v) && t[i].k === 'id') no('closure contracts', s); const body = ret ? block() : expr(); return { k: 'closure', ps, body, ret, s, e: t[i - 1].e }; }

  // ---- patterns
  function pattern() { eat('|'); const p = pattern1(); if (!is('|')) return p; const ps = [p]; while (eat('|')) ps.push(pattern1()); return { k: 'or', ps }; }
  function pattern1() {
    split('&'); const x = t[i];
    if (eat('&')) { eat('mut'); return { k: 'pref', p: pattern1() }; } if (eat('_')) return { k: 'any' }; if (eat('..')) return { k: 'rest' };
    if (eat('(')) { const ps = []; let comma = false; while (!is(')')) { ps.push(pattern()); if (!eat(',')) break; comma = true; } need(')'); return ps.length === 1 && !comma && ps[0].k !== 'rest' ? ps[0] : { k: 'ptuple', ps }; }
    if (eat('[')) { const ps = []; while (!is(']')) { ps.push(pattern()); if (!eat(',')) break; } need(']'); return { k: 'pslice', ps }; }
    const lit = () => { const neg = eat('-'); const y = t[i]; if (y.k === 'int') { i++; return { k: 'int', v: neg ? -y.v : y.v, ty: y.ty }; } if (y.k === 'char') { i++; return y.bytes ? { k: 'int', v: BigInt(y.v), ty: 'u8' } : { k: 'char', v: BigInt(y.v) }; } if (y.k === 'str') { i++; return { k: 'str', v: y.v }; } if (y.k === 'float') no('float patterns'); if (y.k === 'id') { const parts = []; do parts.push(id()); while (eat('::')); return { k: 'path', parts, ta: [] }; } return null; };
    if (x.k === 'int' || x.k === 'char' || x.k === 'str' || is('-')) { const a = lit(); if (is('..=') || is('..')) { const inc = t[i++].v === '..='; const b = is('=>') || is(',') || is(')') || is('|') || is(']') || is('if') ? null : lit(); return { k: 'prange', a, b, inc }; } return { k: 'plit', e: a }; }
    if (is('..=')) { i++; return { k: 'prange', a: null, b: lit(), inc: true }; }
    if (is('true') || is('false')) { i++; return { k: 'plit', e: { k: 'bool', v: x.v === 'true' } }; }
    let byref = false, mut = false; if (eat('ref')) byref = eat('mut') ? 'mut' : 'shared'; if (eat('mut')) mut = true; const parts = []; do { if (parts.length && is('<')) { targs(); continue; } parts.push(id()); } while (eat('::'));
    if (is('(')) { i++; const ps = []; while (!is(')')) { ps.push(pattern()); if (!eat(',')) break; } need(')'); return { k: 'pcon', parts, ps }; }
    if (is('{')) { i++; const fs = []; while (!is('}')) { attrs(); if (eat('..')) break; let r = false; if (is('ref') && t[i + 1].k === 'id') { i++; r = eat('mut') ? 'mut' : 'shared'; } eat('mut'); const n = t[i].k === 'int' ? String(t[i++].v) : id(); fs.push({ n, p: eat(':') ? pattern() : { k: 'bind', name: n, byref: r } }); if (!eat(',')) break; } need('}'); return { k: 'pstruct', parts, fs }; }
    if (is('..=') || is('..') && !byref) { const inc = t[i++].v === '..='; return { k: 'prange', a: { k: 'path', parts, ta: [] }, b: is('=>') ? null : lit(), inc }; }
    if (parts.length === 1 && !byref && !mut && /^[A-Z]/.test(parts[0])) return { k: 'pcon', parts, ps: null };
    if (parts.length > 1) return { k: 'pcon', parts, ps: null }; return { k: 'bind', name: parts[0], byref, sub: eat('@') ? pattern() : null };
  }
  return { items: items(), src };
}
/** The name under which a type's methods are kept. */
export function keyOf(ty) { while (ty?.k === 'ref') ty = ty.t; return !ty ? null : ty.k === 'path' ? ty.name : ty.k === 'slice' ? '[]' : ty.k === 'tuple' ? '()' : ty.k === 'array' ? '[;]' : null; }
