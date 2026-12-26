// Running a screen and reading back what it flagged. A screen that answers differently on the same input
// is not a screen, so it is run more than once where asked, and disagreement is a finding and not a retry.
import fs from 'node:fs'; import path from 'node:path'; import { spawnSync } from 'node:child_process';
import { measure, review } from './measure.js';

const ids = text => text.split('\n').map(l => l.replace(/\s+#.*$/, '').trim()).filter(l => l && !l.startsWith('#')).map(l => l.split(/\t/)[0]);
const readIds = (f, root, what) => { const at = path.resolve(root, f); let t; try { t = fs.readFileSync(at, 'utf8'); } catch (e) { throw new Error(`can't read ${what} at ${f}: ${e.code}`); } const x = ids(t); if (!x.length) throw new Error(`${what} at ${f} has no entries`); return x; };

/** Run the screen's command once. Returns what it flagged, or throws with what went wrong. */
export function once(spec, root, o = {}) {
  const r = spawnSync(spec.run, { shell: true, encoding: 'utf8', cwd: path.resolve(root, spec.cwd ?? '.'), maxBuffer: 1 << 28, timeout: o.timeout ?? 1800000, env: { ...process.env, ...o.env } });
  const tail = r.stderr ? `:\n${r.stderr.trim().split('\n').slice(-8).join('\n')}` : '';
  if (r.error?.code === 'ETIMEDOUT') throw new Error(`the screen's command took longer than ${(o.timeout ?? 1800000) / 1000}s`);
  if (r.error?.code === 'ENOBUFS') throw new Error(`the screen's command printed more than ${(o.maxBuffer ?? 1 << 28) >> 20} MB, so its answer was cut off${tail}`);
  if (r.error) throw new Error(`the screen's command didn't run: ${r.error.message}`);
  if (r.signal) throw new Error(`the screen's command was killed by ${r.signal}${r.signal === 'SIGKILL' ? ', which usually means it ran out of memory' : ''}${tail}`);
  if (r.status !== 0) throw new Error(`the screen's command exited ${r.status}${tail}`);
  return ids(r.stdout);
}

/** Run a screen as many times as its contract asks, and measure what it is worth. */
export function run(spec, root = '.', o = {}) {
  const space = readIds(spec.space, root, 'the candidate space');
  const catches = spec.catches ? readIds(spec.catches, root, 'the confirmed positives') : [];
  const rejects = spec.rejects ? readIds(spec.rejects, root, 'the confirmed negatives') : [];
  const short = [];
  for (const [name, op, want] of spec.requires) { const got = { catches: catches.length, rejects: rejects.length, space: space.length }[name];
    if (!({ '<=': got <= want, '>=': got >= want, '<': got < want, '>': got > want, '==': got === want })[op]) short.push({ name, op, want, got }); }
  if (short.length) return { status: 'not-enough', short, spec: spec.name };

  const takes = []; for (let i = 0; i < spec.runs; i++) takes.push(once(spec, root, o));
  const key = x => [...new Set(x)].sort().join('\n');
  const wobbly = takes.length > 1 && new Set(takes.map(key)).size > 1;
  const m = measure({ space, flagged: takes[0], catches, rejects });
  const r = review(m, { bounds: spec.ensures, enrichment: spec.enrichment });
  if (wobbly) { const all = takes.map(t => new Set(t)); const un = [...new Set(takes.flat())].filter(x => !all.every(s => s.has(x)));
    r.findings.unshift({ kind: 'not-deterministic', runs: spec.runs, ids: un.slice(0, 8), n: un.length }); r.status = 'broken'; }
  return { ...r, spec: spec.name, runs: spec.runs };
}
