// Runs the engine over every crate in anthropics/rattle that is built with proofs. Proved code has no counterexamples,
// so each one that Charmer reports there is a bug in Charmer. Usage: node scripts/regress.js PATH_TO_RATTLE [--loops]
import path from 'node:path'; import { crates, proved } from './corpus.js'; import { load } from '../src/engine/load.js'; import { hunt } from '../src/engine/hunt.js'; import { invariants, nodes } from '../src/engine/think.js';
if (!process.argv[2]) { console.error('usage: node scripts/regress.js PATH_TO_RATTLE [--loops]'); process.exit(2); }
const { base, all } = crates(process.argv[2]), loops = process.argv.includes('--loops');
const n = { crates: 0, 'left out, since they are not proved': 0, 'functions run': 0, 'functions it could not run': 0, runs: 0, 'false alarms': 0, crashes: 0 }, l = { loops: 0, 'an invariant that is enough': 0 };
for (const [d, files] of all) {
  if (!proved(d, base)) { n['left out, since they are not proved']++; continue; } n.crates++;
  for (const main of Object.keys(files).filter(f => /\.rt$/.test(f) && !/tests?\.rt$/.test(f))) {
    let p; try { p = load(files, main); } catch (e) { n.crashes++; console.log('crash', d, main, e.message); continue; }
    for (const f of p.targets) { if (f.name === 'main') continue; try { const h = hunt(p, f, { ms: 250, runs: 150 }); n.runs += h.runs; if (h.status === 'unknown') { n['functions it could not run']++; continue; } n['functions run']++; for (const x of h.found) { n['false alarms']++; console.log('false alarm', path.relative(base, d), `${main}:${x.where.line}`, x.goal, x.msg, x.call); } if (loops && h.status === 'clean' && f.body && [...nodes(f.body)].some(e => ['while', 'loop', 'for'].includes(e.k))) for (const x of invariants(p, f, { ms: 1500 }).loops) if (!x.why) { l.loops++; if (x.enough) l['an invariant that is enough']++; } } catch (e) { n.crashes++; console.log('crash', d, f.name, e.message); } }
  }
}
console.table({ ...n, ...(loops ? l : {}) }); process.exitCode = n['false alarms'] || n.crashes ? 1 : 0;
