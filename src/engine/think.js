// Works out things that a person would otherwise have to guess: a loop's invariant and measure, the `requires` that a
// function is missing, how much its contract pins down, and what happened on the way to a failure.
import { Unsupported } from './parse.js'; import { Unknown, Fault, Panic, Endless, bound, listIter, cellOf, mk, tyOf, BITS, some, none, deref } from './run.js'; import { Case, hunt, nameOf } from './hunt.js'; import { cloneArg, show, rng } from './gen.js'; import { where } from './load.js';
const soft = e => e instanceof Unsupported || e instanceof Unknown; class Stop extends Error {}
export function* nodes(x) { if (!x || typeof x !== 'object') return; if (Array.isArray(x)) { for (const y of x) yield* nodes(y); return; } if (x.k) yield x; for (const k in x) if (k !== 'ty' && k !== 'pat' && typeof x[k] === 'object') yield* nodes(x[k]); }
const kind = v => typeof v === 'bigint' ? 'nat' : v?.z !== undefined ? 'int' : typeof v === 'boolean' ? 'bool' : Array.isArray(v) ? 'list' : 'other';

// ---- inputs that the function accepts
function accepted(c, n, ms = 400) { const out = []; const end = Date.now() + ms; let why; for (let k = 0; out.length < n && k < n * 30 && Date.now() < end; k++) { try { const x = c.inputs(Math.min(6, 1 + Math.floor(k / 12))); if (c.allowed(c.before(x)) >= .75) out.push(x); } catch (e) { if (!soft(e)) throw e; why = e; if (k > 40 && !out.length) throw e; } } if (!out.length && why) throw why; return out; }

// ---- loops
export function loopName(e) { if (e.label) return e.label.slice(1); if (e.k === 'for') return `loop-${firstName(e.pat) ?? 'for'}`; const v = e.c && [...nodes(e.c)].find(x => x.k === 'path' && x.parts.length === 1 && /^[a-z_]/.test(x.parts[0])); return v ? `loop-${v.parts[0]}` : 'loop'; }
const firstName = p => p.k === 'bind' ? p.name : p.k === 'pref' ? firstName(p.p) : (p.ps ?? []).map(firstName).find(Boolean);
export function state(m, e, st, args) {
  const rec = { args: { rec: args } }; for (const [k, c] of m.visible()) { if (c.v === undefined || c.v?.fn) continue; try { rec[k] = m.math(c.v); if (c.v?.vec || c.v?.arr) rec[k] = m.math(c.v); } catch (x) { if (!(x instanceof Unknown)) throw x; } }
  if (st) { const n = firstName(e.pat); if (st.it.counter) { if (n) { rec[n] = big(st.it.counter.lo, st); rec[`${n}-end`] = big(st.it.counter.hi, st); } } else if (n) { try { rec[`${n}-iterator`] = m.math(st.it).map(x => x?.refv !== undefined ? x.refv : x); } catch (x) { if (!(x instanceof Unknown || x instanceof Unsupported)) throw x; } } } return { now: { rec }, $T: {} };
}
const big = i => i < 0n ? { z: i } : i;
const top = (s, sep) => { const out = []; let d = 0, last = 0; const w = ` ${sep} `; for (let i = 0; i < s.length; i++) { if ('([{'.includes(s[i])) d++; else if (')]}'.includes(s[i])) d--; else if (!d && s.startsWith(w, i)) { out.push(s.slice(last, i)); last = i + w.length; i = last - 1; } } out.push(s.slice(last)); return out.map(x => x.trim()); };
const par = s => /^[\w.\-?!']+$|^\(.*\)$|^\[[^\]]*\]$/.test(s) && !/^\(.*\).*\(.*\)$/.test(s) ? s : `(${s})`;

function candidates(p, f, states, e) {
  const last = states.at(-1).env.now.rec; const nats = [], lists = [], all = []; const moving = new Set();
  for (const [a, b] of states.pairs) for (const k in b.now.rec) if (k !== 'args' && k in a.now.rec) { try { if (JSON.stringify(a.now.rec[k], bi) !== JSON.stringify(b.now.rec[k], bi)) moving.add(k); } catch { /* functions */ } }
  const muts = new Set(f.ps.filter(q => q.pat.k === 'bind' && q.ty.k === 'ref' && q.ty.mut).map(q => q.pat.name)); if (f.self === 'mut') muts.add('self');
  const add = (text, v, k) => { const t = kind(v); const x = { text, t, moving: moving.has(k), k }; all.push(x); if (t === 'nat') nats.push(x); if (t === 'list') lists.push(x); };
  for (const k in last) { if (k === 'args') continue; const v = last[k]; if (v?.refv !== undefined) add(`now.${k}.${muts.has(k) ? 'old' : 'now'}`, v.refv, k); else add(`now.${k}`, v, k); const r = v?.rec ?? v?.refv?.rec; if (r) for (const g in r) add(`now.${k}${v.refv !== undefined ? muts.has(k) ? '.old' : '.now' : ''}.${g}`, r[g], k); }
  const out = new Map(); const put = (text, rank) => { if (!out.has(text)) out.set(text, rank); };
  // What the contract says about the result, restated for part of the input
  const names = f.ps.filter(q => q.pat.k === 'bind').map(q => q.pat.name).concat(f.self ? ['self'] : []);
  const inside = (s, args) => { for (const n of names) s = s.replace(new RegExp(`(?<![\\w.\\-])${n}(\\.(?:old|now|new))?(?![\\w\\-])`, 'g'), (_, d) => d === '.old' ? `now.args.${n}.old` : d ? `now.${n}${d}` : args || moving.has(n) ? `now.args.${n}` : `now.${n}`); return s.replace(/\bspecs\./g, ''); };
  for (const c of f.clauses) {
    if (c.k !== 'ensures' || /\bio\b/.test(c.label)) continue; const text = c.text.replace(/\s+/g, ' ').trim();
    for (const part of top(text, '×').map(x => /^\(.*\)$/.test(x) && top(x.slice(1, -1), '×').length === 1 ? x.slice(1, -1) : x)) {
      let m; if ((m = /^(result(?:\.\w+)?|\w+\.new) ≡ (.*)$/.exec(part)) && top(part, '→').length === 1) {
        const out_ = /\.new$/.test(m[1]) ? m[1].slice(0, -4) : null; const rhs = m[2].replace(/^Some /, ''); const E = inside(rhs, false); const forms = [];
        const ls = [...new Set([...lists.filter(l => !l.moving || l.k !== undefined).map(l => l.text), ...names.map(n => `now.args.${n}.old`)])].filter(l => E.includes(l));
        const it = Object.keys(last).filter(k => k.endsWith('-iterator') && Array.isArray(last[k])); const movNat = nats.filter(n => n.moving && !/-end$/.test(n.k));
        for (const L of ls) { for (const i of movNat) { forms.push(['is', E.split(L).join(`(take ${i.text} ${L})`)]); forms.push(['rest', E.split(L).join(`(drop ${i.text} ${L})`)]); } for (const k of it) forms.push(['rest', E.split(L).join(`now.${k}`)]); for (const o of lists) if (o.moving && o.text !== L && !o.k.endsWith('-iterator')) forms.push(['rest', E.split(L).join(o.text)]); }
        for (const n of names) { const N = new RegExp(`now\\.(args\\.)?${n}(?![\\w.\\-])`, 'g'); if (N.test(E)) for (const i of movNat) forms.push(['is', E.replace(N, i.text)]); }
        const E2 = inside(rhs, false).replace(/now\.args\.(\w+)(?!\.|\w)/g, (x, n) => moving.has(n) ? `now.${n}` : x); if (E2 !== E) put(`${E2} ≡ ${E}`, 1);
        for (const a of all) { if (!a.moving || out_ && a.k !== out_ || /-iterator$/.test(a.k)) continue; put(`${a.text} ≡ ${E}`, 3); for (const [w, x] of forms) { if (w === 'is') put(`${a.text} ≡ ${x}`, 1); else { if (a.t === 'nat') { put(`${a.text} + ${par(x)} ≡ ${E}`, 1); put(`${a.text} * ${par(x)} ≡ ${E}`, 1); } if (a.t === 'list') put(`${a.text} ++ ${par(x)} ≡ ${E}`, 1); } } if (a.t === 'nat') for (const b of movNat) if (b !== a) put(`${a.text} + ${b.text} ≡ ${E}`, 2); }
      }
      if ((m = /^(?:.*?result ≡ (?:None|true|false) → )(.*?)\((\w+) : ℕ\) → (.*)$/.exec(part))) for (const i of nats.filter(n => n.moving)) put(`${inside(m[1], false)}(${m[2]} : ℕ) → ${m[2]} < ${i.text} → ${inside(m[3], false)}`, 1);
    }
  }
  // Bounds and lengths
  const terms = [...nats.map(x => ({ ...x })), ...lists.map(l => ({ ...l, text: `length ${l.text}` }))]; for (const a of terms) { for (const b of terms) { if (a.k === b.k && a.text === b.text || !a.moving && !b.moving) continue; put(`${a.text} ≤ ${b.text}`, 4); if (a.text < b.text) put(`${a.text} ≡ ${b.text}`, 3); } if (a.moving) { put(`1 ≤ ${a.text}`, 5); if (names.includes(a.k) || muts.has(a.k)) put(`${a.text} ≤ ${a.text.replace('now.', 'now.args.')}`, 4), put(`${a.text} ≡ ${a.text.replace('now.', 'now.args.')}`, 3); } }
  if (nats.length <= 6) for (const a of terms) for (const b of terms) for (const c of terms) if (a.text < b.text && (a.moving || b.moving) && c.text !== a.text && c.text !== b.text && !c.moving) put(`${a.text} + ${b.text} ≡ ${c.text}`, 3);
  return { list: [...out].map(([text, rank]) => ({ text, rank })).slice(0, 1500), terms, moving };
}
const bi = (_, v) => typeof v === 'bigint' ? `${v}n` : v;

/** Changes a variable to something else that it could hold. */
function jiggle(v, r, set, pool) {
  if (typeof v === 'boolean') return r() < .5; if (v === null || typeof v !== 'object') return v;
  if (v.i !== undefined) { const t = tyOf(v), x = r(); let i = x < .35 ? v.i : x < .55 ? v.i + 1n : x < .7 ? v.i - 1n : x < .97 ? BigInt(r.int(9)) : t ? BITS[t][1] - BigInt(r.int(2)) : v.i; const [lo, hi] = BITS[t ?? 'i32']; return { i: i < lo ? lo : i > hi ? hi : i, c: v.c }; }
  const xs = v.vec ?? v.arr; if (xs) { if (v.arr) return { arr: xs.map(x => r() < .5 ? x : jiggle(x, r, null, pool)) }; const src = [...xs, ...pool]; const n = r() < .5 ? xs.length : r.int(4); return { ...v, vec: Array.from({ length: src.length ? n : 0 }, (_, j) => j < xs.length && r() < .6 ? xs[j] : clone1(r.pick(src))) }; }
  if (v.sl) { const a = r.int(v.len + 1); return { ...v, lo: v.lo + a, len: r.int(v.len - a + 1) }; } if (v.r) { if (v.m) v.r.set(jiggle(v.r.get(), r, null, pool)); return v; } if (v.tup) return { tup: v.tup.map(x => jiggle(x, r, null, pool)) }; if (v.en === 'Option') return v.v === 'None' ? (pool.length && r() < .4 ? some(clone1(r.pick(pool))) : v) : r() < .3 ? none() : some(jiggle(v.f[0], r, null, pool)); if (v.f && !v.rng) return { ...v, f: Object.fromEntries(Object.entries(v.f).map(([k, x]) => [k, jiggle(x, r, null, pool)])) }; return v;
}
const clone1 = v => v && v.r ? { r: cellOf(clone1(v.r.get())), m: v.m } : cloneArg(v);

/** Finds an invariant for each loop of a function, and tests it the way a proof would: from any state that satisfies it. */
export function invariants(p, f, o = {}) {
  const loops = [...nodes(f.body)].filter(e => ['while', 'loop', 'for'].includes(e.k)); if (!loops.length) return { name: nameOf(f), loops: [], why: 'it has no loops' };
  let c, xs; try { c = new Case(p, f, o); xs = accepted(c, 90); } catch (e) { if (soft(e)) return { name: nameOf(f), loops: [], why: e.message }; throw e; } if (!xs.length) return { name: nameOf(f), loops: [], why: 'no input that I tried meets its requires' };
  const names = new Map(); const out = { name: nameOf(f), fn: f, case: c, loops: [] };
  for (const e of loops) { const n = loopName(e); const k = (names.get(n) ?? 0) + 1; names.set(n, k); const l = oneLoop(p, f, c, xs, e, o); out.loops.push({ ...l, name: k > 1 ? `${n}-${k}` : n, line: where(p, e, f).line, kind: e.k }); } return out;
}
function oneLoop(p, f, c, xs, e, o) {
  const r = rng(11), states = []; states.pairs = []; const pool = []; let ran = 0;
  for (const x of xs) { let prev = null, n = 0; const hook = { onLoop: (m, node, st) => { if (node !== e || n++ > 12) return; const env = state(m, e, st, c.argsMath); if (!pool.length || pool.length < 30) for (const [, q] of m.visible()) { const l = deref(q.v); const ys = l?.vec ?? l?.arr ?? (l?.sl ? l.sl.slice(l.lo, l.lo + l.len) : null); if (ys) for (const y of ys.slice(0, 2)) if (pool.length < 30) pool.push(clone1(y)); } states.push({ env, x }); if (prev) states.pairs.push([prev, env]); prev = env; } }; c.argsMath = strip(c.before(x)); try { c.run(x, hook); ran++; } catch (u) { if (!soft(u)) throw u; } if (states.length > 500) break; }
  if (!states.length) return { why: ran ? 'no run reached this loop' : 'it can\'t be run' }; if (!states.pairs.length) return { why: 'no run went round this loop twice' };
  const { list, terms, moving } = candidates(p, f, states, e); const sample = states.length > 160 ? states.filter((_, i) => i % Math.ceil(states.length / 160) === 0) : states; const val = (t, env) => { try { return p.specs.prop(t, env, bound(env)); } catch (u) { if (u instanceof Unknown) return -1; throw u; } };
  let live = list.filter(k => { for (const s of sample) if (val(k.text, s.env) < .75) return false; return true; });
  // One turn from an arbitrary state that the invariant allows. Gives what broke, or null.
  const canJump = e.k !== 'for'; const turn = (inv, watch) => {
    const x = r.pick(xs); c.argsMath = strip(c.before(x)); let hit = 0, first = null, res = { reached: false }; const hook = { onLoop: (m, node, st) => {
      if (node !== e) return; hit++; if (hit === 1) {
        for (const [k, q] of m.visible()) if (moving.has(k) && q.v !== undefined && !q.v?.fn) q.v = jiggle(q.v, r, null, pool);
        if (st) { if (st.it.counter) { const s = st.it.counter; const span = s.hi > s.lo ? s.hi - s.lo : 0n; s.lo += BigInt(r.int(Number(span > 8n ? 8n : span) + 1)); } else if (st.it.it.len && st.it.it.back) { const cur = st.it.it.rest(); const src = [...cur, ...pool.filter(q => !!q?.r === !!cur[0]?.r && cur.length)]; st.it = listIter(Array.from({ length: src.length ? r.int(4) : 0 }, () => clone1(r.pick(src)))); } else res.fixed = true; }
        const env = state(m, e, st, c.argsMath); if (!inv.every(t => val(t, env) >= .75)) throw new Stop(); res.reached = true; first = env; return; }
      const env = state(m, e, st, c.argsMath); res.broke = watch.filter(t => val(t, env) === 0); res.pair = [first, env]; throw new Stop(); } };
    let y; try { y = c.run(x, hook); } catch (u) { if (u instanceof Stop) return res; if (soft(u)) return { reached: false }; throw u; } if (res.reached && y.bad) res.bad = y.bad; res.left = res.reached; return res; };
  void canJump; const test = (inv, want, ms) => { const end = Date.now() + ms; let n = 0, tries = 0; const pairs = []; let bad = null; while (n < want && tries < want * 60 && Date.now() < end) { tries++; const q = turn(inv, inv); if (!q.reached) continue; n++; if (q.pair) pairs.push(q.pair); if (q.broke?.length) return { n, broke: q.broke }; if (q.bad) { bad = q.bad; return { n, bad }; } } return { n, pairs, bad }; };
  // Tautologies say nothing
  const odd = []; for (let k = 0; k < 400 && odd.length < 60; k++) { const q = (() => { let got = null; const x = r.pick(xs); c.argsMath = strip(c.before(x)); try { c.run(x, { onLoop: (m, node, st) => { if (node !== e) return; for (const [n, z] of m.visible()) if (moving.has(n) && z.v !== undefined && !z.v?.fn) z.v = jiggle(z.v, r, null, pool); if (st?.it.counter) st.it.counter.lo += BigInt(r.int(3)); else if (st?.it.it.len && st.it.it.back) { const cur = st.it.it.rest(); const src = cur.length ? [...cur, ...pool.filter(q => !!q?.r === !!cur[0]?.r)] : []; st.it = listIter(Array.from({ length: src.length ? r.int(4) : 0 }, () => clone1(r.pick(src)))); } got = state(m, e, st, c.argsMath); throw new Stop(); } }); } catch (u) { if (!(u instanceof Stop) && !soft(u)) throw u; } return got; })(); if (q) odd.push(q); }
  live = live.filter(k => odd.some(env => val(k.text, env) === 0)); live.sort((a, b) => a.rank - b.rank || a.text.length - b.text.length);
  // Same meaning, longer text: keep the short one. Then drop whatever one turn can break, until nothing breaks.
  const sig = new Map(); live = live.filter(k => { const s = odd.map(env => val(k.text, env)).join(); if (sig.has(s)) return false; sig.set(s, k); return true; }).slice(0, 60);
  let inv = live.map(k => k.text), n = 0; const end = Date.now() + (o.ms ?? 2500); for (let round = 0; round < 60 && Date.now() < end; round++) { const q = test(inv, 120, 700); n = q.n; if (q.broke) inv = inv.filter(t => !q.broke.includes(t)); else break; }
  let q = test(inv, 200, 900); let enough = !q.bad && !q.broke; const rank = new Map(live.map(k => [k.text, k.rank]));
  if (enough) for (const t of [...inv].sort((a, b) => rank.get(b) - rank.get(a) || b.length - a.length)) { if (Date.now() > end + 4000) break; const less = inv.filter(z => z !== t); const z = test(less, Math.max(150, Math.min(q.n, 200)), 500); if (!z.bad && !z.broke && z.n >= Math.min(60, q.n)) { inv = less; q = z; } }
  else inv = inv.filter(t => rank.get(t) <= 4).slice(0, 8);
  const final = test(inv, 300, 1200); enough = !final.bad && !final.broke; const pairs = [...(final.pairs ?? []), ...states.pairs.slice(0, 200)]; let measure = null;
  if (e.k !== 'for') { const ms = []; for (const a of terms) if (a.moving) ms.push(a.text); for (const a of terms) for (const b of terms) if (a.text !== b.text && b.moving) ms.push(`${a.text} - ${b.text}`); for (const a of terms) for (const b of terms) if (a.text < b.text && a.moving && b.moving) ms.push(`${a.text} + ${b.text}`); measure = ms.find(t => pairs.length && pairs.every(([a, b]) => val(`${t.replaceAll('now.', 'b.now.')} < ${t.replaceAll('now.', 'a.now.')}`, { a: { rec: a }, b: { rec: b } }) === 1)) ?? null; }
  return { invariant: inv, measure, states: final.n, enough: enough && final.n >= 20, thin: final.n < 20, stuck: final.bad ? { goal: final.bad.goal, msg: final.bad.msg, where: where(p, final.bad.node, final.bad.fn) } : null };
}
const strip = env => { const { $T, ...x } = env; void $T; return x; };
const PRELUDE = new Set('Bool Err List None Ok Option Result Some bit_and bit_or bit_xor cond drop eqb false inl inr leb length ltb max min not pos refl take true ℕ ℤ ⊤'.split(' ')), LISTS = new Set('get_elem? get_or replicate set'.split(' ')), STD = new Set('map reverse'.split(' ')), NATS = new Set('suc zero'.split(' '));
const OPNAMES = ['≡', '≢', '≤', '<', '+', '-', '*', '/', '%', '^', '++', '∷', '⊎', '↔', '<ℤ', '≤ℤ', '+ℤ', '-ℤ', '*ℤ', '&&', '||', '≥', '>'];
/** A whole proofs/Invariants.antt for these results: header, imports and a record for each function with loops. */
export function paste(p, all, crate = 'CRATE') {
  const recs = [], given = [], ids = all.map(({ f }) => idOf(f)), specs = new Set(), used = new Set(); const defs = [...p.specs.defs.keys()].filter(d => !/◌/.test(d));
  // Names as proofs/ sees them: an alias from the source goes back to what it stands for, and a spec that shares a function's name gets another.
  const fix = t => t.split(/(\s+|[()\[\]{};,])/).map(w => { if (/^now\b/.test(w)) return w; const al = p.specs.alias.get(w); if (al && !defs.includes(w)) w = al.split('.').at(-1); if (defs.includes(w)) { specs.add(w); return ids.includes(w) ? `${w}-spec` : w; } used.add(w); return w; }).join('');
  for (const { f, res } of all) {
    const id = idOf(f), fs = []; for (const l of res.loops) { if (!l.invariant) continue; if (!l.enough) { if (l.measure) fs.push(`  -- ${l.name} still needs an invariant`); continue; } fs.push(`  ${l.name} = λ ${l.invariant.length ? 'now' : '_'}. ${l.invariant.length ? l.invariant.map(t => fix(l.invariant.length > 1 ? par(t) : t)).join(' × ') : 'Unit {0}'};`); if (l.measure) fs.push(`  ${l.name}-measure = λ now. ${fix(l.measure)};`); }
    if (!fs.some(x => !/^ {2}--/.test(x)) || res.loops.every(l => !l.invariant?.length && !l.measure)) continue; const g = f.g.length || f.implG?.length; given.push(`${id}-given`); recs.push(`abbrev pub ${id} {𝓁} : ${g ? `(g : _) → ${id}-given {𝓁, _} g` : `${id}-given {𝓁, _}`}\n${id}${g ? ' _' : ''} = record {\n${fs.join('\n')}\n}`);
  }
  if (!recs.length) return null; const pick = set => [...used].filter(w => set.has(w)).sort(); const pre = [...pick(PRELUDE), ...OPNAMES.filter(o => used.has(o)).map(o => `◌${o}◌`)]; const line = (m, xs) => xs.length ? `from ${m} use ${xs.join(', ')}\n` : '';
  return `from RattleGenerated.Prelude use ThisTarget\nmod invariants ⦃this_target : ThisTarget⦄ where\n\n${line('Prim.Native.Nat', pick(NATS))}${line(`Rattle.${crate}.crate.given`, given)}${line(`Rattle.${crate}.specs`, [...specs].map(d => ids.includes(d) ? `${d} as ${d}-spec` : d))}${line('RattleGenerated.Prelude', pre)}${line('native.List', pick(LISTS))}${line('std.List', pick(STD))}\n${recs.join('\n\n')}\n`;
}
const idOf = f => [...(f.path ?? []), f.owner ? `impl-${f.owner.name}` : null, f.name].filter(Boolean).join('-');

// ---- a missing requires
const NAT = { '+': '+', '*': '*', '/': '/', '%': '%' };
/** Rust arithmetic over parameters, as AnTT. Gives null if it uses anything else. */
export function toAntt(e, f) {
  const ps = new Map(f.ps.filter(q => q.pat.k === 'bind').map(q => [q.pat.name, q.ty])); const go = x => { switch (x.k) { case 'int': return String(x.v); case 'path': { if (x.parts.length !== 1 || !ps.has(x.parts[0])) return null; const t = ps.get(x.parts[0]); return t.k === 'ref' ? null : /^i/.test(t.name ?? '') ? null : x.parts[0]; } case 'deref': { const n = x.x.k === 'path' && x.x.parts[0]; const t = ps.get(n); return t?.k === 'ref' ? `${n}.${t.mut ? 'old' : 'now'}` : null; } case 'as': return go(x.x); case 'method': { if (x.f !== 'len' || x.x.k !== 'path') return null; const n = x.x.parts[0], t = ps.get(n); if (!t) return null; return `length ${n}${t.k === 'ref' ? t.mut ? '.old' : '.now' : ''}`; } case 'bin': { const a = go(x.l), b = go(x.r); return a && b && NAT[x.op] ? `${wrap(a)} ${NAT[x.op]} ${wrap(b)}` : null; } } return null; }; return go(e);
}
const wrap = s => /\s/.test(s) && !/^\(.*\)$/.test(s) && !/^length \S+$/.test(s) ? `(${s})` : s;
export function suggestRequires(p, f, found, o = {}) {
  const e = found.node, x = found.fault; if (!e || !x || found.inside) return null; const max = x.ty && x.ty[0] === 'u' ? `2 ^ ${{ usize: 64 }[x.ty] ?? x.ty.slice(1)}` : null; const t = y => toAntt(y, f); let text = null;
  if (e.k === 'bin' && x.goal === 'overflow' && max) { const a = t(e.l), b = t(e.r); if (a && b) text = e.op === '-' ? `${wrap(b)} ≤ ${wrap(a)}` : e.op === '<<' || e.op === '>>' ? `${wrap(b)} < ${max.slice(4)}` : `${wrap(a)} ${e.op} ${wrap(b)} < ${max}`; } else if (x.goal === 'nonzero') { const b = t(e.r ?? {}); if (b) text = `${b} ≢ 0`; } else if (x.goal === 'cast' && max) { const a = t(e.x); if (a) text = `${wrap(a)} < ${max}`; } else if (x.goal === 'in_bounds' && e.k === 'index' && e.x.k === 'path') { const i = t(e.i), q = f.ps.find(z => z.pat.name === e.x.parts[0]); if (i && q) text = `${wrap(i)} < length ${q.pat.name}${q.ty.k === 'ref' ? q.ty.mut ? '.old' : '.now' : ''}`; }
  if (!text) return null; const g = { ...f, clauses: [...f.clauses, { k: 'requires', label: '', text, s: f.s }] }; const h = hunt(p, g, { ...o, ms: 300, runs: 250 }); const again = h.found.some(y => y.goal === found.goal && y.node?.s === found.node.s); return h.status === 'unknown' || again ? null : { text, clean: h.status === 'clean', runs: h.runs };
}

// ---- what a contract lets through
const SWAP = { '+': ['-'], '-': ['+'], '*': ['+'], '/': ['*'], '%': ['/'], '<': ['<=', '>'], '<=': ['<', '>='], '>': ['>=', '<'], '>=': ['>', '<='], '==': ['!='], '!=': ['=='], '&&': ['||'], '||': ['&&'], '&': ['|'], '|': ['&'], '<<': ['>>'], '>>': ['<<'] };
export function mutants(body) {
  const out = []; const all = [...nodes(body)]; const make = (i, change, say, node) => { const b = structuredClone(body); const n = [...nodes(b)][i]; change(n); out.push({ body: b, say, node }); };
  all.forEach((n, i) => { if (n.k === 'bin') for (const w of SWAP[n.op] ?? []) make(i, x => { x.op = w; }, `${n.op} becomes ${w}`, n); if (n.k === 'assign' && n.op.length > 1 && SWAP[n.op.slice(0, -1)]) make(i, x => { x.op = SWAP[n.op.slice(0, -1)][0] + '='; }, `${n.op} becomes ${SWAP[n.op.slice(0, -1)][0]}=`, n); if (n.k === 'int') make(i, x => { x.v += 1n; }, `${n.v} becomes ${n.v + 1n}`, n); if (n.k === 'bool') make(i, x => { x.v = !x.v; }, `${n.v} becomes ${!n.v}`, n); if (n.k === 'if' && n.c.k !== 'iflet') make(i, x => { x.c = { k: 'un', op: '!', x: x.c, s: x.c.s, e: x.c.e }; }, 'the if is turned round', n.c); if (n.k === 'method' && { min: 'max', max: 'min', wrapping_add: 'wrapping_sub', wrapping_sub: 'wrapping_add', saturating_add: 'saturating_sub', saturating_sub: 'saturating_add', first: 'last', last: 'first' }[n.f]) { const w = { min: 'max', max: 'min', wrapping_add: 'wrapping_sub', wrapping_sub: 'wrapping_add', saturating_add: 'saturating_sub', saturating_sub: 'saturating_add', first: 'last', last: 'first' }[n.f]; make(i, x => { x.f = w; }, `${n.f} becomes ${w}`, n); } if (n.k === 'block') n.ss.forEach((s, j) => { if (s.k === 'expr' && (s.e.k === 'assign' || s.e.k === 'method')) make(i, x => { x.ss.splice(j, 1); }, 'this line is removed', s.e); }); }); return out.slice(0, 80);
}
/** Bodies that do no work: a constant, or one of the arguments. A good contract refuses them all. */
function lazy(f, resolve) {
  const at = { s: f.span[0], e: f.span[0] }; const path = n => ({ k: 'path', parts: [n], ta: [], ...at }); const zero = ty => { ty = resolve(ty); if (BITS[ty.name]) return [{ k: 'int', v: 0n, ty: ty.name, ...at }, '0']; if (ty.name === 'bool') return [{ k: 'bool', v: false, ...at }, 'false']; if (ty.name === 'Option') return [path('None'), 'None']; if (ty.name === 'Vec') return [{ k: 'mac', name: 'vec', xs: [], rep: null, ...at }, 'an empty vector']; if (ty.k === 'tuple' && ty.ts.length) { const zs = ty.ts.map(zero); return zs.every(Boolean) ? [{ k: 'tuple', xs: zs.map(z => z[0]), ...at }, `(${zs.map(z => z[1]).join(', ')})`] : null; } return null; };
  const out = [], body = (e, say) => out.push({ body: { k: 'block', ss: [], tail: e, ...at }, say, node: { s: f.s, e: f.s }, lazy: true }); const unit = f.ret.k === 'tuple' && !f.ret.ts.length; if (unit) { body(null, 'the body does nothing'); return out; }
  const z = zero(f.ret); if (z) body(z[0], `the body just returns ${z[1]}`); const same = (a, b) => JSON.stringify(a) === JSON.stringify(b); for (const q of f.ps) if (q.pat.k === 'bind' && f.ret.k === 'path' && same(resolve(q.ty), resolve(f.ret))) body(path(q.pat.name), `the body just returns ${q.pat.name}`); return out;
}
export function strength(p, f, o = {}) {
  const base = { name: nameOf(f) }; let c, xs; try { c = new Case(p, f, o); xs = accepted(c, 70); } catch (e) { if (soft(e)) return { ...base, why: e.message }; throw e; } const good = []; const sign = r => { const b = []; try { b.push(JSON.stringify(r.env.result, bi)); for (const k in r.env) if (r.env[k]?.new !== undefined) b.push(JSON.stringify(r.env[k].new, bi)); } catch { return null; } return b.join('|') + (r.env.result === undefined ? show(r.value) : ''); };
  for (const x of xs) { try { const r = c.run(x); if (r.bad) return { ...base, why: 'fix what the hunt found first' }; if (r.env) good.push([x, sign(r), r]); } catch (e) { if (!soft(e)) throw e; } } if (good.length < 3) return { ...base, why: 'too few runs to tell' };
  let caught = 0, same = 0; const missed = []; const end = Date.now() + (o.ms ?? 2500); const rm = c.machine(); for (const m of [...lazy(f, t => rm.resolve(t)), ...mutants(f.body)]) { if (Date.now() > end) break; let diff = null, dead = false, ran = 0; for (const [x, s, r0] of good) { let r; try { r = c.run(x, { steps: 3000 }, m.body); } catch (e) { if (!soft(e)) throw e; continue; } ran++; if (r.bad || r.endless && c.will.total) { dead = true; break; } if (r.env && sign(r) !== s && !diff) diff = { call: c.call(x), was: tell(r0), now: tell(r) }; } if (dead) caught++; else if (diff) missed.push({ say: m.say, where: where(p, m.node, f), ...diff }); else same += ran ? 1 : 0; }
  return { ...base, caught, missed, same, blind: [...c.blind], score: caught + missed.length ? caught / (caught + missed.length) : null, ideas: missed.length ? ideas(p, f, c, good.map(g => g[2])) : [] };
}
const tell = r => { const xs = [r.args.self, ...r.args.args].filter(a => a?.m || a?.r && a.m); const v = show(r.value); return xs.length ? `${v === '()' ? '' : v + ', '}${xs.map(x => show(x)).join(', ')}` : v; };
/** Clauses that held in every run and would say more. */
function ideas(p, f, c, runs) {
  const env = runs[0].env; if (env.result === undefined) return []; const k = kind(env.result.refv ?? env.result); const ts = { nat: [], list: [], bool: [], int: [], other: [] }; for (const q of f.ps) if (q.pat.k === 'bind') { const v = env[q.pat.name]; if (v === undefined) continue; const n = v.refv !== undefined ? `${q.pat.name}.${q.ty.mut ? 'old' : 'now'}` : q.pat.name; const x = v.refv ?? v; ts[kind(x)]?.push(n); if (Array.isArray(x)) ts.nat.push(`length ${n}`); } const N = ts.nat, L = ts.list, out = []; const res = env.result.refv !== undefined ? 'result.now' : 'result';
  const fn = [...p.specs.defs].filter(([, d]) => d.type && !/◌/.test(d.type)).map(([n, d]) => [n, d.type.split('→').map(x => x.trim())]); for (const [n, ty] of fn) { const want = { nat: 'ℕ', list: 'List ℕ', bool: 'Bool' }[k]; if (ty.at(-1) !== want) continue; const go = (i, as) => { if (i === ty.length - 1) { out.push(`${res} ≡ specs.${n} ${as.map(wrap).join(' ')}`); return; } for (const a of { ℕ: N, 'List ℕ': L, Bool: ts.bool }[ty[i]] ?? []) if (!as.includes(a) || N.length < 2) go(i + 1, [...as, a]); }; go(0, []); }
  if (k === 'nat') { for (const a of N) { out.push(`${res} ≡ ${a}`); for (const b of N) if (a !== b) for (const op of ['+', '-', '*']) out.push(`${res} ≡ ${wrap(a)} ${op} ${wrap(b)}`); for (const b of N) if (a < b) out.push(`${res} ≡ max ${wrap(a)} ${wrap(b)}`, `${res} ≡ min ${wrap(a)} ${wrap(b)}`); } for (const a of N) for (const b of N) if (a !== b) out.push(`${res} ≡ ${wrap(a)} / ${wrap(b)}`, `${res} ≡ ${wrap(a)} % ${wrap(b)}`); for (const n of [2, 10]) for (const a of N) out.push(`${res} ≡ ${wrap(a)} / ${n}`, `${res} ≡ ${wrap(a)} * ${n}`, `${res} ≡ ${wrap(a)} % ${n}`); for (const a of N) out.push(`${res} ≡ ${wrap(a)} + 1`, `${res} ≡ ${wrap(a)} - 1`, `${res} ≤ ${a}`, `${a} ≤ ${res}`); } if (k === 'bool') for (const a of N) { for (const b of [...N, 0, 1]) if (a !== b) out.push(`${res} ≡ ltb ${wrap(a)} ${wrap(String(b))}`, `${res} ≡ leb ${wrap(a)} ${wrap(String(b))}`, `${res} ≡ eqb ${wrap(a)} ${wrap(String(b))}`); } if (k === 'list') { for (const l of L) { out.push(`${res} ≡ ${l}`, `${res} ≡ reverse ${l}`); for (const n of N) out.push(`${res} ≡ take ${wrap(n)} ${l}`, `${res} ≡ drop ${wrap(n)} ${l}`); for (const m of L) out.push(`${res} ≡ ${l} ++ ${m}`); out.push(`length ${res} ≡ length ${l}`); } } if (k === 'other' && env.result.con) for (const l of L) for (const n of [...N, '0']) out.push(`${res} ≡ get_elem? ${l} ${wrap(n)}`);
  const seen = new Set(); return out.filter(t => { if (seen.has(t)) return false; seen.add(t); try { return runs.length >= 8 && runs.every(r => p.specs.prop(t, r.env, bound(r.env)) === 1) && !f.clauses.some(q => q.text.replace(/\s+/g, ' ').trim() === t); } catch (u) { if (u instanceof Unknown) return false; throw u; } }).slice(0, 3);
}

// ---- a trace
export function trace(p, f, input, o = {}) {
  const c = o.case ?? new Case(p, f, o); const steps = []; const old = new Map(); const look = (m, node) => { if (steps.length > 60) return; const ch = []; for (const [k, q] of m.visible()) { if (q.v === undefined || q.v?.fn) continue; const s = show(q.v); if (old.get(k) !== s) { old.set(k, s); ch.push([k, s]); } } if (ch.length || !node) steps.push({ line: node && where(p, node, m.cur).line, code: node && where(p, node, m.cur).code, changed: ch, depth: m.depth }); };
  for (const [i, q] of f.ps.entries()) if (q.pat.k === 'bind') old.set(q.pat.name, show(input.args[i])); let r; try { r = c.run(input, { onStep: (m, s) => { if (m.cur?.name === f.name) look(m, s); }, onLoop: (m, e, st) => { if (st && m.cur?.name === f.name && steps.length < 60) steps.push({ line: where(p, e, f).line, code: where(p, e, f).code, left: show(st.it), changed: [] }); } }); } catch (e) { if (!soft(e)) throw e; r = { why: e.message }; } return { call: c.call(input), steps, end: r };
}
