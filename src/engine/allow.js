// What a contract allows. Nothing here trusts the body: it asks which answers the clauses would let through.
// review(): does the contract allow one answer or many?   compare(): what did an edit to the contract change?
import { Unsupported } from './parse.js'; import { Unknown, Blank, Fault, Panic, bound, deref, tyOf, BITS, mk, cellOf, items, some, none } from './run.js'; import { Case, promises, nameOf } from './hunt.js'; import { cloneArg, show } from './gen.js';
const soft = e => e instanceof Unsupported || e instanceof Unknown || e instanceof Fault || e instanceof Panic;
/** Answers close to v, and lazy ones. */
function* near(v, d = 0) {
  if (typeof v === 'boolean') { yield !v; return; } if (!v || typeof v !== 'object' || d > 4) return;
  if (v.i !== undefined) { const t = tyOf(v); if (!t) return; const [lo, hi] = BITS[t]; for (const x of new Set([0n, 1n, v.i + 1n, v.i - 1n, v.i / 2n, hi])) if (x !== v.i && x >= lo && x <= hi) yield mk(x, t); return; }
  if (v.r) { for (const x of near(v.r.get(), d + 1)) yield { r: cellOf(x), m: v.m }; return; }
  const xs = v.vec ?? v.arr ?? (v.sl ? items(v) : null); if (xs) { const w = ys => v.vec ? { ...v, vec: ys } : v.arr ? { ...v, arr: ys } : { sl: ys, lo: 0, len: ys.length, str: v.str }; if (v.vec) { if (xs.length) { yield w([]); yield w(xs.slice(0, -1)); yield w(xs.slice(1)); yield w([...xs, xs.at(-1)]); } if (v.et && BITS[v.et.name]) yield w([...xs, mk(0n, v.et.name)]); } if (xs.length > 1) { yield w([...xs].reverse()); yield w([xs[1], xs[0], ...xs.slice(2)]); yield w(xs.map(() => xs[0])); } for (let i = 0; i < Math.min(xs.length, 3); i++) for (const x of near(xs[i], d + 1)) yield w(xs.map((y, j) => j === i ? x : y)); return; }
  if (v.tup) { for (let i = 0; i < v.tup.length; i++) for (const x of near(v.tup[i], d + 1)) yield { tup: v.tup.map((y, j) => j === i ? x : y) }; if (v.tup.length === 2) yield { tup: [v.tup[1], v.tup[0]] }; return; }
  if (v.v === 'Some') yield none(); if (v.f) for (const k in v.f) for (const x of near(v.f[k], d + 1)) yield { ...v, f: { ...v.f, [k]: x } };
}
/** A value as text, to compare two answers. A reference counts as what it points to. */
const str = x => JSON.stringify(x, (_, y) => { while (y && typeof y === 'object' && 'refv' in y && !('new' in y)) y = y.refv; return typeof y === 'bigint' ? String(y) : y; });
/** One contract, ready to be asked about inputs and answers. */
class Judge {
  constructor(p, f, seed) { this.p = p; this.f = f; this.c = new Case(p, f, { seed }); this.muts = f.ps.map((q, i) => q.ty.k === 'ref' && q.ty.mut ? i : -1).filter(i => i >= 0); this.unit = f.ret.k === 'tuple' && !f.ret.ts.length; this.ens = f.clauses.filter(c => c.k === 'ensures' && !/\bio\b/.test(c.label)); }
  env(x) { return this.c.before(x); }
  takes(x) { const m = this.c.machine(); m.self = this.f.owner; try { for (const z of [x.self, ...x.args]) if (z) m.invariants(z, { s: this.f.s, e: this.f.s }); } catch (e) { if (e instanceof Fault) return 0; throw e; } return this.c.allowed(this.env(x)); }
  /** The answer that the body gives, or null if it can't be run. */
  answer(x) { let r; try { r = this.c.run(x); } catch (e) { if (soft(e)) return null; throw e; } if (r.skip || r.panicked || r.endless || r.bad && r.value === undefined) return null; return { v: r.value, self: r.args.self, args: r.args.args, bad: r.bad ?? null }; }
  make(x) { const y = Case.copy(x); return { v: this.unit ? { tup: [] } : this.c.maker.make(this.f.ret, 2), self: y.self, args: y.args }; }
  *others(a) { if (!this.unit) for (const v of near(a.v)) yield { ...a, v }; if (this.f.self === 'mut') for (const s of near(a.self)) yield { ...a, self: s }; for (const i of this.muts) for (const s of near(a.args[i])) yield { ...a, args: a.args.map((y, j) => j === i ? s : y) }; }
  /** What the clauses can see of an answer, or null if the answer isn't a legal value of its type. */
  seen(x, a) { const m = this.c.machine(); m.self = this.f.owner; try { for (const z of [a.v, this.f.self === 'mut' && a.self, ...this.muts.map(i => a.args[i])]) if (z) m.invariants(z, { s: this.f.s, e: this.f.s }); } catch (e) { if (e instanceof Fault) return null; throw e; } const env = this.c.after(m, this.env(x), { self: a.self, args: a.args }, a.v); const parts = []; if (!this.unit) { if (env.result === undefined || env.result instanceof Blank) throw new Unknown('a result that the logic can\'t name'); parts.push(env.result); } if (this.f.self === 'mut') parts.push(env.self?.new); for (const i of this.muts) { const q = this.f.ps[i].pat; if (q.k === 'bind') parts.push(env[q.name]?.new); } if (parts.some(y => y === undefined)) throw new Unknown('a result that the logic can\'t name'); const ns = new Set(); JSON.stringify(env, (k, y) => { if (typeof y === 'bigint') { if (y < 100000n) { ns.add(y); ns.add(y + 1n); } return String(y); } return k === '$T' ? undefined : y; }); env.near = [...ns].slice(0, 30); return { env, key: str(parts) }; }
  /** 1: allowed. .75: allowed, as far as a bounded search can see. 0: not allowed. null: no clause refuses it, but one of them can't be evaluated. */
  allows(env) { let q = 1, blind = false; for (const c of this.ens) { let v; try { v = this.p.specs.prop(c.text, env, bound(env)); } catch (e) { if (!(e instanceof Unknown)) throw e; blind = true; this.why ??= e.message; continue; } if (v < .75) return 0; q = Math.min(q, v); } return blind ? null : q; }
  say(a) { const xs = []; if (!this.unit) xs.push(show(a.v)); if (this.f.self === 'mut') xs.push(`self = ${show(deref(a.self))}`); for (const i of this.muts) xs.push(`${this.f.ps[i].pat.name ?? 'it'} = ${show(deref(a.args[i]))}`); return xs.join(', '); }
}
const size = w => w.call.length + w.other.length + (w.sure ? 0 : 1000);
/** Does the contract allow one answer? status: loose, tight, empty (no input is allowed), none (it promises nothing), broken, unknown. */
export function review(p, f, o = {}) {
  const out = { name: nameOf(f), status: 'unknown', inputs: 0, tried: 0 }; if (!f.clauses.some(c => c.k === 'ensures')) return { ...out, status: 'none' }; let j; try { j = new Judge(p, f, o.seed ?? 7); } catch (e) { if (soft(e)) return { ...out, why: e.message }; throw e; } if (f.clauses.some(c => c.k === 'ensures' && /\bio\b/.test(c.label))) return { ...out, why: 'a clause about input and output' }; if (j.unit && !j.muts.length && f.self !== 'mut') return { ...out, why: 'it has no result to allow or forbid' };
  const end = Date.now() + (o.ms ?? 1200), wit = []; let skipped = 0, why = null, blind = 0; const pool = [];
  for (let n = 0; n < 900 && out.inputs < (o.inputs ?? 120) && Date.now() < end && wit.length < 40; n++) {
    let x; try { x = j.c.inputs(Math.min(4, 1 + Math.floor(n / 20))); const q = j.takes(x); if (!q) { skipped++; continue; } } catch (e) { if (!soft(e)) throw e; why ??= e.message; if (n > 30 && !out.inputs) break; continue; }
    try {
      const a = j.answer(x); if (a?.bad?.kind === 'ensures') return { ...out, status: 'broken', call: j.c.call(x), says: a.bad.msg }; let base = a && !a.bad ? a : null; const list = []; if (base) list.push(...j.others(base)); for (let k = 0; k < 6; k++) try { list.push(j.make(x)); } catch (e) { if (!soft(e)) throw e; break; } list.push(...pool.slice(-6).map(b => ({ ...b, self: base?.self ?? x.self, args: base?.args ?? x.args }))); out.inputs++; let first = base ? j.seen(x, base) : null;
      for (const b of list.slice(0, 70)) { let s; try { s = j.seen(x, b); } catch (e) { if (e instanceof Unknown) throw e; if (!soft(e)) throw e; continue; } if (!s) continue; out.tried++; if (first && s.key === first.key) continue; const q = j.allows(s.env); if (q === null) { blind++; continue; } if (!q) continue; if (!first) { first = s; base = b; continue; } wit.push({ call: j.c.call(x), own: j.say(base), ran: !!(a && !a.bad), other: j.say(b), sure: q === 1, input: x }); break; } if (base) pool.push({ v: base.v });
    } catch (e) { if (!soft(e)) throw e; why ??= e.message; blind++; if (out.inputs > 15 && !out.tried) break; }
  }
  if (wit.length) { wit.sort((a, b) => size(a) - size(b)); const { input, ...w } = wit[0]; return { ...out, status: 'loose', ...w }; } if (!out.inputs) return skipped > 200 ? { ...out, status: 'empty', skipped } : { ...out, why: why ?? 'no input that I tried is allowed' }; if (!out.tried || why && out.tried < 20) return { ...out, why: why ?? 'I had no other answers to try' }; if (blind) return { ...out, blind, why: `no clause that I can evaluate refuses some other answers, and I can't evaluate one of them (${j.why ?? why})` }; return { ...out, status: 'tight' };
}
/** The types and constants of a crate that a contract leans on, and whether they differ between two versions. */
export function leans(pa, a, pb, b) {
  const about = (p, f) => { const ns = new Set(), go = t => { if (!t || typeof t !== 'object') return; if (t.k === 'path' && p.types.has(t.name) && !ns.has(t.name)) { ns.add(t.name); const d = p.types.get(t.name); go(d.fields); go(d.variants); } for (const k in t) if (typeof t[k] === 'object') go(t[k]); }; go([f.owner, f.ps.map(q => q.ty), f.ret]); const t = [...ns].sort().map(n => { const d = p.types.get(n); return [n, d.ghosts?.map(g => g.text.trim()), d.variants?.map(v => v.ghosts?.map(g => g.text.trim())), p.models.get(n)]; }); const words = f.clauses.map(c => c.text).join(' ') + JSON.stringify(t); const cs = [...p.consts].filter(([n]) => new RegExp(`\\b${n}\\b`).test(words)).map(([n, c]) => [n, p.files[c.file]?.slice(c.s, c.e ?? c.s).replace(/\s+/g, ' ') ?? '', plainer(c.e)]); return JSON.stringify([t, cs]); };
  return about(pa, a) !== about(pb, b);
}
const plainer = x => JSON.stringify(x, (k, y) => ['s', 'e', 'os'].includes(k) && typeof y === 'number' ? undefined : typeof y === 'bigint' ? String(y) : y);
export const reshaped = (pa, a, pb, b) => shape(pa, a) !== shape(pb, b);
const shape = (p, f) => { const seen = new Set(); const go = t => { if (!t || typeof t !== 'object') return; if (t.k === 'path' && p.types.has(t.name) && !seen.has(t.name)) { seen.add(t.name); go(p.types.get(t.name)); } for (const k in t) if (typeof t[k] === 'object') go(t[k]); }; const bare = x => JSON.stringify(x, (k, y) => ['attrs', 'file', 'text', 'label'].includes(k) || ['s', 'e', 'os'].includes(k) && typeof y === 'number' ? undefined : typeof y === 'bigint' ? String(y) : y); const sig = [f.self, f.owner, f.g, f.implG, f.where, f.ps.map(q => q.ty), f.ret]; go(sig); return bare([sig, [...seen].sort().map(n => { const t = p.types.get(n); return [n, t.fields, t.variants]; })]); };
export const contractText = f => f.clauses.map(c => `${c.k} ${(c.label ?? '').trim()} ${c.text.replace(/--[^\n]*/g, '').replace(/\s+/g, ' ').trim()}`).join(' | ');
/** What changed between two contracts for the same function. findings: { kind, call, ... }. kinds that can hurt a caller:
 *  asks-more, promises-less, may-panic, may-not-end. The rest are gains: asks-less, promises-more. */
export function compare(pa, a, pb, b, o = {}) {
  const out = { name: nameOf(b), findings: [], inputs: 0, tried: 0, why: null }; const wa = promises(pa, a), wb = promises(pb, b); if (wa.total && !wb.total) out.findings.push({ kind: 'may-not-end' }); if (wa.never && !wb.never) out.findings.push({ kind: 'may-panic' }); if ((wa.panics ?? '').trim() !== (wb.panics ?? '').trim() && !(wa.never && !wb.never)) out.findings.push({ kind: 'panics-changed', was: wa.panics, now: wb.panics });
  if (shape(pa, a) !== shape(pb, b)) return { ...out, status: 'reshaped', why: 'its parameters, its result or one of their types changed' }; const more = kind => out.findings.find(x => x.kind === kind); const keep = (kind, w) => { const old = more(kind); if (!old) out.findings.push({ kind, ...w }); else if ((w.call + (w.answer ?? '')).length + (w.sure ? 0 : 1000) < (old.call + (old.answer ?? '')).length + (old.sure ? 0 : 1000)) Object.assign(old, w); };
  let A, B; try { A = new Judge(pa, a, o.seed ?? 7); B = new Judge(pb, b, o.seed ?? 7); } catch (e) { if (soft(e)) return { ...out, status: 'unknown', why: e.message }; throw e; } if ([a, b].some(f => f.clauses.some(c => /\bio\b/.test(c.label)))) out.why = 'its clauses about input and output';
  const end = Date.now() + (o.ms ?? 1500); let bad = 0, blind = 0; const maker = { 0: A, 1: B };
  for (let n = 0; n < 1200 && Date.now() < end && out.inputs < 200; n++) {
    let x, qa, qb; try { x = maker[n % 2].c.inputs(Math.min(4, 1 + Math.floor(n / 30))); qa = A.takes(x); qb = B.takes(x); } catch (e) { if (!soft(e)) throw e; out.why ??= e.message; blind++; if (++bad > 60 && !out.inputs) break; continue; }
    const call = B.c.call(x); if (qa === 1 && !qb) keep('asks-more', { call, sure: true }); if (qb === 1 && !qa) keep('asks-less', { call, sure: true }); if (!qa || !qb) continue; out.inputs++;
    try { const list = []; for (const j of [A, B]) { const y = j.answer(x); if (y && y.v !== undefined) list.push(y, ...B.others(y)); } for (let k = 0; k < 8; k++) try { list.push(B.make(x)); } catch (e) { if (!soft(e)) throw e; break; }
      for (const y of list.slice(0, 120)) { const s = A.seen(x, y), t = B.seen(x, y); if (!s && !t) continue; out.tried++; const u = s ? A.allows(s.env) : 0, v = t ? B.allows(t.env) : 0; if (u === null || v === null) { blind++; out.why ??= A.why ?? B.why; continue; } if (!u && v) keep('promises-less', { call, answer: B.say(y), sure: v === 1 }); if (u && !v) keep('promises-more', { call, answer: B.say(y), sure: u === 1 }); }
    } catch (e) { if (!soft(e)) throw e; out.why ??= e.message; blind++; if (++bad > 60 && !out.tried) break; }
  }
  const hurt = out.findings.some(x => ['asks-more', 'promises-less', 'may-panic', 'may-not-end', 'panics-changed'].includes(x.kind)); const lost = !out.inputs || (a.clauses.some(c => c.k === 'ensures') || b.clauses.some(c => c.k === 'ensures')) && !out.tried || blind > 0; return { ...out, status: hurt ? 'weaker' : lost ? 'unknown' : out.findings.length ? 'stronger' : 'same' };
}
void cloneArg; void some;
