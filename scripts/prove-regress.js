// Two checks of `charmer prove` over the crates in anthropics/rattle that are built with proofs, with the real antt.
// 1. How many functions it proves. 2. Whether it can be fooled: it breaks each function on purpose, and a broken version
// that has a counterexample must never be proved. Usage: ANTT=... node scripts/prove-regress.js PATH_TO_RATTLE
import path from 'node:path'; import { crates, proved } from './corpus.js'; import { load } from '../src/engine/load.js'; import { hunt, nameOf } from '../src/engine/hunt.js'; import { project } from '../src/engine/prove.js'; import { mutants } from '../src/engine/think.js'; import { prove, findAntt, check } from '../src/prover.js';
const antt = findAntt(); if (!process.argv[2] || antt.why) { console.error(antt.why ?? 'usage: ANTT=... node scripts/prove-regress.js PATH_TO_RATTLE'); process.exit(2); }
const { base, all } = crates(process.argv[2]); const n = { crates: 0, proved: 0, 'of them with something to show': 0, open: 0, 'left out': 0, broken: 0, 'refused by antt': 0, 'broken versions tried': 0, 'broken versions proved': 0, crashes: 0 }, why = {}; const at = Date.now();
for (const [d, files] of all) {
  if (!proved(d, base)) continue; n.crates++;
  for (const main of Object.keys(files).filter(f => /\.rt$/.test(f) && !/tests?\.rt$/.test(f))) {
    let r; try { r = prove(files, main, antt); } catch (e) { n.crashes++; console.log('crash', path.relative(base, d), main, e.message.slice(0, 200)); continue; } for (const b of r.broken) { n['refused by antt']++; if (process.argv.includes('--why')) console.log('refused', path.relative(base, d), b.slice(0, 160)); }
    for (const f of r.functions) { n[f.status === 'left' ? 'left out' : f.status]++; if (f.status === 'proved' && f.lemmas.length) n['of them with something to show']++; if (f.status === 'left') why[f.why.replace(/ (the name|of this type|calling) .*/, ' $1')] = (why[f.why.replace(/ (the name|of this type|calling) .*/, ' $1')] ?? 0) + 1; if (f.status === 'open' && process.argv.includes('--open')) console.log('open', path.relative(base, d), f.name, f.lemmas.filter(x => !x.proved).map(x => `${x.kind}: ${x.claim}`).join(' | ').slice(0, 300)); }
    if (process.argv.includes('--quick')) continue;
    for (const f of r.functions.filter(x => x.status === 'proved')) { const p = load(files, main), t = p.targets.find(x => nameOf(x) === f.name); if (!t?.body) continue; for (const m of mutants(t.body).slice(0, +(process.env.BREAK ?? 12))) { const g = { ...t, body: m.body }; let h; try { h = hunt(p, g, { ms: 120, runs: 120 }); } catch { continue; } if (h.status !== 'broken') continue; n['broken versions tried']++; const q = project(p, [g]); if (q.left.length) continue; const v = check(q.files, antt); if (q.goals.every(x => v.byName.get(x.name)?.ok)) { n['broken versions proved']++; console.log('FOOLED', path.relative(base, d), f.name, h.found[0].call, h.found[0].msg); } } }
  }
}
console.table({ ...n, seconds: Math.round((Date.now() - at) / 1000) }); if (process.argv.includes('--why')) console.log(Object.entries(why).sort((a, b) => b[1] - a[1]).slice(0, 30)); process.exitCode = n['broken versions proved'] || n.crashes || n.broken ? 1 : 0;
