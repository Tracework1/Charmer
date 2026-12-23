// Looks for an input that breaks what a function promises.
import { Unsupported } from './parse.js'; import { Machine, Fault, Panic, Endless, Unknown, Blank, bound, deref, tyOf, items, BITS, mk, cellOf } from './run.js'; import { Maker, rng, cloneArg, smaller, show } from './gen.js'; import { where } from './load.js';
const hasMutRef = (t, d = 0) => !!t && d < 9 && (t.k === 'ref' && t.mut || [t.t, ...(t.ts ?? []), ...(t.args ?? [])].some(x => hasMutRef(x, d + 1)));
export const nameOf = f => [...(f.path ?? []), f.owner?.name, f.name].filter(Boolean).join('::');
export function promises(p, f) {
  const own = f.attrs.map(a => /^\w+/.exec(a)?.[0]); const c = k => f.clauses.find(x => x.k === k); const partial = own.includes('partial');
  const total = own.includes('total') || p.marks.has('total') && !partial && !p.rust; const never = total || own.includes('never_panics') || p.marks.has('never_panics') && !p.rust;
  return { total: total && !c('total_if'), never: never && !c('panics_only_if'), panics: c('panics_only_if')?.text ?? null };
}
/** Everything needed to run one function many times. */
export class Case {
  constructor(p, f, o = {}) { this.p = p; this.f = f; this.o = o; if (!f.body) throw new Unsupported('it has no body'); if (f.attrs.some(a => /^test\b/.test(a))) throw new Unsupported('it is a test'); if (f.clauses.some(c => c.k === 'ghost')) throw new Unsupported('ghost parameters'); if (f.attrs.some(a => /defines\(/.test(a))) throw new Unsupported('its contract is declared in another crate'); if (f.clauses.some(c => c.k === 'spec')) throw new Unsupported('a spec clause'); if (f.inherits && !p.rust) throw new Unsupported(`its contract comes from the trait ${f.inherits}`); if (hasMutRef(f.ret)) throw new Unsupported('a result that lends a &mut'); const { gen, open } = Maker.instantiate(f, p); this.gen = gen; this.will = promises(p, f); this.blind = new Set(); const m = this.machine(); this.maker = new Maker(p, m, rng(o.seed ?? 7)); this.maker.gen = gen; for (const [n, ts] of open) { let why; const ok = ts.find(t => { gen[n] = t; try { for (let k = 0; k < 3; k++) this.maker.make(t, 2); return true; } catch (e) { if (!(e instanceof Unsupported || e instanceof Unknown)) throw e; why = e; return false; } }); if (!ok) throw why; } }
  machine(o) { const m = new Machine(this.p, { steps: 6000, ...o, gen: this.gen }); m.gen = this.gen; m.self = this.f.owner; m.env = new Map(); return m; }
  inputs(size) { const f = this.f; const self = f.self ? this.maker.make(f.self === 'value' ? f.owner : { k: 'ref', mut: f.self === 'mut', t: f.owner }, size) : null; const args = f.ps.map(p => this.maker.make(p.ty, size)); return { self, args: this.relate(args) }; }
  /** Random inputs rarely have anything to do with each other, and bugs often need them to. So sometimes one is taken from another. */
  relate(args) {
    const r = this.maker.r; if (args.length < 2 || r() > .5) return args; const ints = args.map((a, i) => [a?.i !== undefined ? a : a?.r?.get()?.i !== undefined ? a.r.get() : null, i]).filter(x => x[0]); if (!ints.length) return args; const [v, at] = r.pick(ints); const t = tyOf(v), pool = [];
    args.forEach((a, i) => { if (i === at) return; const d = deref(a); if (d?.i !== undefined) pool.push(d.i, d.i + 1n, d.i - 1n); const xs = d && typeof d === 'object' ? items(d) : null; if (xs) { pool.push(BigInt(xs.length), BigInt(xs.length) - 1n); for (const x of xs) if (deref(x)?.i !== undefined) pool.push(deref(x).i, deref(x).i); } }); const [lo, hi] = BITS[t]; const ok = pool.filter(x => x >= lo && x <= hi); if (!ok.length) return args; const w = mk(r.pick(ok), t); return args.map((a, i) => i !== at ? a : a.r ? { r: cellOf(w), m: a.m } : w);
  }
  static copy(x) { return { self: x.self && cloneArg(x.self), args: x.args.map(cloneArg) }; }
  before(x) { const m = this.machine(); m.self = this.f.owner; return m.names(this.f, x.args, x.self); }
  /** Does the input meet `requires`? 1 yes, .75 as far as we can see, 0 no. Throws Unknown if we can't tell. */
  allowed(env) { let v = 1; for (const c of this.f.clauses) if (c.k === 'requires') { if (/\bio\b/.test(c.label)) throw new Unknown('a requires about input and output'); v = Math.min(v, this.p.specs.prop(c.text, env, bound(env))); if (v < .75) return 0; } return v; }
  /** Runs it once. Gives null if all is well, or what went wrong. */
  run(x, hooks = {}, body) {
    const f = body ? { ...this.f, body } : this.f; const env = this.before(x); const ok = this.allowed(env); if (!ok) return { skip: true }; const y = Case.copy(x); const m = this.machine(hooks); let v;
    try { v = m.call(f, y.args, f, y.self); for (const z of [f.self === 'mut' && y.self, ...y.args.filter((_, i) => f.ps[i].ty.k === 'ref' && f.ps[i].ty.mut), v]) if (z) m.invariants(z, { s: this.f.s, e: this.f.s }); } catch (e) {
      if (e instanceof Fault) return { bad: { kind: 'goal', goal: e.goal, msg: e.message, node: e.node, fn: e.fn ?? f, fault: e }, sure: ok === 1 };
      if (e instanceof Panic) { if (this.will.never) return { bad: { kind: 'panic', goal: 'allowed', msg: e.message, node: e.node, fn: e.fn ?? f }, sure: ok === 1 }; if (this.will.panics) { let q; try { q = this.p.specs.prop(this.will.panics, env, bound(env)); } catch (u) { if (!(u instanceof Unknown)) throw u; } if (q === 0) return { bad: { kind: 'panic', goal: 'allowed', msg: e.message, node: e.node, fn: e.fn ?? f }, sure: true }; } return { panicked: true }; }
      if (e instanceof Endless) return this.will.total ? { endless: true } : { panicked: true }; if (e instanceof RangeError && /call stack/i.test(e.message)) return { panicked: true }; throw e; }
    let after; try { after = this.after(m, env, y, v); } catch (e) { if (e instanceof Fault || e instanceof Panic) throw new Unsupported('a result that is worked out later'); throw e; } const out = { value: v, args: y, env: after };
    for (const c of f.clauses) { if (c.k !== 'ensures') continue; if (/\bio\b/.test(c.label)) { this.blind.add('a clause about input and output'); continue; } let q; try { q = this.p.specs.prop(c.text, after, bound(after)); } catch (u) { if (!(u instanceof Unknown)) throw u; this.blind.add(u.message); continue; } if (q === 0) return { ...out, bad: { kind: 'ensures', goal: 'returns', msg: c.text.trim().replace(/\s+/g, ' '), node: { s: c.s, e: c.s }, fn: this.f, label: c.label }, sure: ok === 1 }; }
    return out;
  }
  after(m, env, y, v) { const out = { ...env, $T: env.$T }; m.gen = this.gen; try { out.result = m.mathOf(v, this.f.ret); } catch (u) { if (!(u instanceof Unknown)) throw u; } const upd = (n, z) => { if (env[n] instanceof Blank) return; if (z?.r || z?.sl) { try { out[n] = { refv: env[n].refv, new: m.math(deref(z)).refv ?? m.math(deref(z)) }; } catch (u) { if (!(u instanceof Unknown)) throw u; } } }; if (this.f.self === 'mut') upd('self', y.self); this.f.ps.forEach((p, i) => { if (p.pat.k === 'bind' && p.ty.k === 'ref' && p.ty.mut) upd(p.pat.name, y.args[i]); }); return out; }
  key(b) { return `${b.kind}:${b.goal}:${b.node?.s}`; }
  shrink(x, key) { let best = x, tries = 0; for (let again = true; again && tries < 1500;) { again = false; const parts = [...(best.self ? [['self', best.self]] : []), ...best.args.map((a, i) => [i, a])]; for (const [k, v] of parts) { for (const w of smaller(v)) { if (++tries > 1500) break; const y = k === 'self' ? { self: w, args: best.args } : { self: best.self, args: best.args.map((a, i) => i === k ? w : a) }; let r; try { r = this.run(y); } catch (e) { if (e instanceof Unsupported || e instanceof Unknown) continue; throw e; } if (r.bad && this.key(r.bad) === key) { best = y; again = true; break; } } if (again) break; } } return best; }
  /** The call as source, with what each argument is. */
  call(x) { const f = this.f; return `${x.self ? `(${show(x.self)}).` : ''}${f.name}(${x.args.map(a => show(a)).join(', ')})`; }
}
/** Hunts in one function. Returns { name, status, found: [..], runs, blind, why }. status: broken, clean, unknown. */
export function hunt(p, f, o = {}) {
  const name = nameOf(f), at = where(p, f, f); const out = { name, line: at.line, found: [], runs: 0, blind: [], status: 'unknown' }; let c;
  try { c = new Case(p, f, o); } catch (e) { if (e instanceof Unsupported || e instanceof Unknown) return { ...out, why: e.message }; throw e; }
  const end = Date.now() + (o.ms ?? 600), want = o.runs ?? 400, seen = new Map(); let skipped = 0, panics = 0, endless = 0, why = null, whyN = 0; const noInputs = !f.ps.length && !f.self;
  for (let n = 0; n < want * 12 && out.runs < want && Date.now() < end; n++) {
    let x, r; const size = Math.min(6, 1 + Math.floor(n / 25)); try { x = c.inputs(size); r = c.run(x); } catch (e) { if (!(e instanceof Unsupported || e instanceof Unknown)) throw e; why ??= e.message; if (++whyN > 25 && !out.runs) break; continue; }
    if (r.skip) { skipped++; if (skipped > 3000 && !out.runs) break; continue; } out.runs++; if (r.panicked) panics++; if (r.endless) endless++; if (r.bad && (r.sure || o.unsure)) { const k = c.key(r.bad); if (!seen.has(k)) seen.set(k, x); if (seen.size > 5) break; } if (noInputs) break;
  }
  for (const [k, x] of seen) { const s = c.shrink(x, k); for (const a of s.args) deref(a)?.table?.forEach(e => { e[2] = false; }); const r = c.run(s); const b = r.bad; const w = where(p, b.node, b.fn); out.found.push({ kind: b.kind, goal: b.goal, msg: b.msg, label: b.label, where: w, input: s, call: c.call(s), result: r.value === undefined ? null : show(r.value), inside: b.fn !== f && b.fn.name !== f.name ? nameOf(b.fn) : null, after: f.self === 'mut' || f.ps.some(q => q.ty.k === 'ref' && q.ty.mut) ? r.args && [r.args.self, ...r.args.args].filter(Boolean).map(show) : null, fault: b.fault, node: b.node }); }
  out.blind = [...c.blind]; out.panics = panics; out.endless = endless; out.skipped = skipped; out.will = c.will; out.case = c; if (!out.runs) { out.why = why ?? (skipped ? 'no input that I tried meets its requires' : 'nothing ran'); return out; } out.partly = whyN ? why : null; out.status = out.found.length ? 'broken' : 'clean'; return out;
}
