// Measures Charmer against the compiler's own expected errors.
// Usage: node scripts/coverage.js PATH_TO_RATTLE_CHECKOUT
import fs from 'node:fs'; import path from 'node:path';
import { parse, ruleFor } from '../src/diagnostics.js'; import { explain } from '../src/explain.js'; import { scan } from '../src/scan.js';
const root = process.argv[2]; if (!root) { console.error('usage: node scripts/coverage.js PATH_TO_RATTLE_CHECKOUT'); process.exit(2); }
const files = []; (function walk(d) { for (const e of fs.readdirSync(d, { withFileTypes: true })) { if (e.isSymbolicLink() || e.name === '.git') continue; const p = path.join(d, e.name); e.isDirectory() ? walk(p) : files.push(p); } })(root);
let n = 0, hit = 0, expected = 0, located = 0; const miss = new Map(), kinds = new Map(), used = new Map();
for (const f of files.filter(f => f.endsWith('.stderr'))) {
  const text = fs.readFileSync(f, 'utf8'); expected += (text.match(/^(error|warning): /gm) ?? []).length;
  for (const d of parse(text)) { n++; if (d.line) located++; const r = ruleFor(d.message); const shape = d.message.replace(/`[^`]*`/g, '`_`').replace(/\d+/g, 'N'); kinds.set(shape, !!r); if (r) { hit++; used.set(r.id, (used.get(r.id) ?? 0) + 1); } else miss.set(shape, (miss.get(shape) ?? 0) + 1); }
}
let rt = 0, bad = [], fns = 0, declared = 0, clauses = 0;
for (const f of files.filter(f => f.endsWith('.rt'))) { rt++; try { const s = fs.readFileSync(f, 'utf8'); const t = Date.now(); explain(s, f); if (Date.now() - t > 3000) bad.push('slow ' + f); const x = scan(s, f); fns += x.fns.length; clauses += x.fns.reduce((a, b) => a + b.clauses.length, 0); } catch (e) { bad.push(f + ' ' + e.message); } }
const shapes = [...kinds.values()];
console.log(`diagnostics parsed      ${n}/${expected}`); console.log(`with a location         ${located}/${n}`);
console.log(`explained               ${hit}/${n} (${(100 * hit / n).toFixed(1)}%)`); console.log(`distinct messages       ${shapes.filter(Boolean).length}/${shapes.length}`);
console.log(`source files read       ${rt - bad.length}/${rt}, ${fns} functions, ${clauses} clauses`);
if (bad.length) console.log(bad.slice(0, 5).join('\n'));
if (process.argv.includes('--missing')) for (const [k, v] of [...miss].sort((a, b) => b[1] - a[1])) console.log(v, k);
if (process.argv.includes('--rules')) for (const [k, v] of [...used].sort((a, b) => b[1] - a[1])) console.log(v, k);
