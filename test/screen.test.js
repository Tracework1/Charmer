import test from 'node:test'; import assert from 'node:assert/strict';
import fs from 'node:fs'; import os from 'node:os'; import path from 'node:path'; import { spawnSync } from 'node:child_process'; import { fileURLToPath } from 'node:url';
import { wilson, mcnemar, measure, review } from '../src/guard/measure.js'; import { compare, hurts } from '../src/guard/compare.js';
import { renderReview, renderDiff } from '../src/guard/render.js';
import { parse, render } from '../src/guard/spec.js';
const fact = n => { let r = 1n; for (let i = 2n; i <= BigInt(n); i++) r *= i; return r; }; import { run } from '../src/guard/run.js';

const bin = fileURLToPath(new URL('../bin/charmer.js', import.meta.url));
const SPACE = Array.from({ length: 1000 }, (_, i) => 'p' + i), POS = Array.from({ length: 10 }, (_, i) => 'p' + (i + 1)), NEG = ['p900', 'p901'];
const pad = n => Array.from({ length: n }, (_, i) => 'p' + (100 + i));
const m = (flagged, o = {}) => measure({ space: o.space ?? SPACE, flagged, catches: o.catches ?? POS, rejects: o.rejects ?? NEG });
const st = (a, b) => { const c = compare(a, b); return c.status + (c.sure ? '' : '?'); };
const sandbox = () => { const d = fs.mkdtempSync(path.join(os.tmpdir(), 'charmer-screen-')); fs.writeFileSync(path.join(d, 'space.txt'), SPACE.join('\n')); fs.writeFileSync(path.join(d, 'pos.txt'), POS.join('\n')); fs.writeFileSync(path.join(d, 'neg.txt'), NEG.join('\n')); return d; };
const wipe = d => fs.rmSync(d, { recursive: true, force: true, maxRetries: 5 });
const cli = (d, ...args) => spawnSync('node', [bin, 'screen', ...args], { cwd: d, encoding: 'utf8' });
const SPEC = 'screen "s" {\n  run       sh v.sh\n  space     space.txt\n  catches   pos.txt\n  rejects   neg.txt\n}\n';

test('wilson is honest where there are few cases', () => {
  assert.deepEqual(wilson(0, 0), { p: null, lo: 0, hi: 1 });
  const all = wilson(22, 22); assert.equal(all.p, 1); assert.ok(all.lo > 0.84 && all.lo < 0.86, `22 of 22 gives at least ${all.lo}`); assert.equal(all.hi, 1);
  const half = wilson(1, 2); assert.equal(half.p, 0.5); assert.ok(Math.abs((half.lo + half.hi) / 2 - 0.5) < 1e-9, 'symmetric at a half');
  assert.ok(wilson(9, 10).lo < wilson(90, 100).lo, 'more cases, a tighter floor for the same rate');
  assert.throws(() => wilson(3, 2)); assert.throws(() => wilson(-1, 2)); assert.throws(() => wilson(1.5, 2));
});

test('mcnemar matches the exact binomial, and is symmetric', () => {
  assert.equal(mcnemar(0, 0), 1); assert.equal(mcnemar(1, 0), 1); assert.equal(mcnemar(5, 0), 0.0625); assert.equal(mcnemar(6, 0), 0.03125);
  assert.equal(mcnemar(0, 5), mcnemar(5, 0)); assert.equal(mcnemar(3, 2), 1);
  assert.ok(mcnemar(8, 0) < 0.05 && mcnemar(4, 0) > 0.05, 'four of four is not yet a finding, eight of eight is');
  assert.throws(() => mcnemar(-1, 0)); assert.throws(() => mcnemar(1.5, 0));
});

test('a screen is measured on what it caught and how much it flagged to do it', () => {
  const r = m([...POS, ...pad(40)]);
  assert.deepEqual([r.caught, r.size.flagged, r.size.space], [10, 50, 1000]); assert.equal(r.selectivity, 0.05); assert.equal(r.enrichment, 20);
  assert.deepEqual(m([...POS.slice(0, 7), ...pad(40)]).missed, ['p8', 'p9', 'p10']);
  const out = measure({ space: ['a'], flagged: ['a', 'zz'], catches: ['a', 'nope'] });
  assert.deepEqual(out.outside, ['nope'], 'a case the screen never saw is not a case it missed'); assert.deepEqual(out.stray, ['zz']);
});

test('the four verdicts on one run are charmers own words', () => {
  assert.equal(review(m([...POS, ...pad(40)])).status, 'tight');
  assert.equal(review(m([...POS, ...pad(490)])).status, 'loose', 'catching everything by flagging half the space is loose, not tight');
  assert.equal(review(m([])).status, 'empty');
  assert.equal(review(m([...POS.slice(0, 7), ...pad(40)])).status, 'broken', 'missing a confirmed case breaks it');
  assert.equal(review(m([...POS, ...pad(40), 'p900'])).status, 'broken', 'flagging a confirmed negative breaks it');
  assert.equal(review(m([...POS, ...pad(40)]), { bounds: [['enrichment', '>=', 50]] }).status, 'broken');
  assert.equal(review(m([...POS, ...pad(40)]), { enrichment: 50 }).status, 'loose', 'the floor moves the line between loose and tight');
});

test('a change is weaker only when something got worse and nothing got better', () => {
  const base = m([...POS, ...pad(40)]);
  assert.equal(st(base, m([...POS, ...pad(40)])), 'same');
  assert.equal(st(base, m([...POS, ...pad(5)])), 'stronger');
  assert.equal(st(base, m([...POS.slice(0, 6), ...pad(94)])), 'weaker', 'flagging more is exact, so one certain axis settles it');
  assert.equal(st(base, m([...POS.slice(0, 7), ...pad(13)])), 'reshaped?', 'catching less but flagging less is a trade, not a weakening');
  assert.match(compare(base, m([...POS.slice(0, 7), ...pad(13)])).why, /catches less, but flags less/);
});

test('matching counts are not the same answer', () => {
  const a = m([...POS.slice(0, 7), ...pad(40)]), b = m([...POS.slice(3, 10), ...pad(40)]);
  const c = compare(a, b); assert.equal(c.status, 'reshaped'); assert.equal(c.sure, true);
  assert.match(c.why, /same number but not the same cases/); assert.ok(hurts(c), 'a person has to look at it');
});

test('two runs that cannot be compared say so instead of guessing', () => {
  const base = m([...POS, ...pad(40)]);
  assert.equal(compare(base, m([...POS, ...pad(40)], { space: SPACE.slice(0, 500) })).status, 'reshaped');
  assert.match(compare(base, m([...POS, ...pad(40)], { catches: POS.slice(0, 5) })).why, /confirmed positives are not the same set/);
});

test('the ranking is a real partial order, over sets that actually differ', () => {
  // every subset of the first four confirmed positives, so two runs can catch the same number of
  // different cases. Nested prefixes would never produce that, and that is the only interesting case.
  const runs = []; for (let bits = 0; bits < 16; bits++) for (const extra of [5, 40, 300])
    runs.push(m([...POS.filter((_, i) => i < 4 && (bits >> i) & 1), ...POS.slice(4), ...pad(extra)]));
  const le = (x, y) => ['same', 'stronger'].includes(compare(x, y).status);
  let swapped = 0;
  for (const x of runs) for (const y of runs) {
    const c = compare(x, y); if (c.findings.some(f => f.kind === 'recall-swapped')) swapped++;
    if (le(x, y) && le(y, x)) assert.equal(c.status, 'same', 'antisymmetry');
  }
  assert.ok(swapped > 0, 'the set really does contain count-equal, case-different pairs');
  for (const x of runs) for (const y of runs) { if (!le(x, y)) continue; for (const z of runs) if (le(y, z)) assert.ok(le(x, z), 'transitivity'); }
});

test('a spec says what it means or says where it went wrong', () => {
  const p = parse(SPEC); assert.equal(p.name, 's'); assert.equal(p.runs, 1); assert.equal(p.run, 'sh v.sh');
  assert.deepEqual(parse(render(parse(SPEC))), parse(SPEC), 'it round trips through its own rendering');
  const bad = (t, re) => assert.throws(() => parse(t), re, t);
  bad('screen x {', /line 1: expected/); bad(SPEC.replace('  run', '  nope'), /no such setting as nope/);
  bad(SPEC.replace('}', '  ensures { catches >= 1 }\n}'), /ensures knows recall/);
  bad(SPEC.replace('}', '  requires { recall >= 1 }\n}'), /requires knows catches/);
  bad(SPEC.replace('}', '  ensures { recall >>> 1 }\n}'), /holds one comparison/);
  bad(SPEC.replace('  catches   pos.txt\n', '').replace('  rejects   neg.txt\n', ''), /cannot be judged/);
  bad(SPEC.replace('}', '  runs 0\n}'), /at least 1/); bad(SPEC.slice(0, -2), /never closed/); bad('', /empty/);
});

test('a hash inside the command is part of the command, not a comment', () => {
  const mk = run => parse(`screen "t" {\n  run       ${run}\n  space     space.txt\n  catches   pos.txt\n}`);
  assert.equal(mk("sh -c 'echo a; echo b # kept'").run, "sh -c 'echo a; echo b # kept'", 'truncating this would run a different command than the one written');
  assert.equal(mk('python3 r.py --tag "v1 # rc2" --out x').run, 'python3 r.py --tag "v1 # rc2" --out x');
  assert.equal(mk('sh -c "echo a#b"').run, 'sh -c "echo a#b"');
  assert.equal(mk('echo hi   # a real comment').run, 'echo hi', 'a comment outside quotes still goes');
  assert.equal(parse('# a note\nscreen "t" {\n  # another\n  run x\n  space s\n  catches p\n}').run, 'x');
});

test('a screen that answers differently each run is broken before anything else is read', () => {
  const d = sandbox(); try {
    fs.writeFileSync(path.join(d, 'v.sh'), `${POS.map(x => `echo ${x}`).join('\n')}\nc=$(cat n 2>/dev/null || echo 0); c=$((c+1)); echo $c > n; echo p$((200+c))\n`);
    const r = run(parse(SPEC.replace('run       sh v.sh', 'run       sh v.sh\n  runs      3')), d);
    assert.equal(r.status, 'broken'); assert.equal(r.findings[0].kind, 'not-deterministic');
  } finally { wipe(d); }
});

test('a verdict is refused where the evidence is too thin', () => {
  const d = sandbox(); try {
    fs.writeFileSync(path.join(d, 'v.sh'), POS.map(x => `echo ${x}`).join('\n'));
    const r = run(parse(SPEC.replace('}', '  requires  { catches >= 25 }\n}')), d);
    assert.equal(r.status, 'not-enough'); assert.deepEqual(r.short, [{ name: 'catches', op: '>=', want: 25, got: 10 }]);
  } finally { wipe(d); }
});

test('a screen that will not run is a clear error and not a verdict', () => {
  const d = sandbox(); try {
    assert.throws(() => run(parse(SPEC.replace('sh v.sh', 'exit 3')), d), /exited 3/);
    assert.throws(() => run(parse(SPEC.replace('space     space.txt', 'space     gone.txt')), d), /can't read the candidate space/);
  } finally { wipe(d); }
});

test('a kept run survives json and still compares', () => {
  const d = sandbox(); try {
    fs.writeFileSync(path.join(d, 'v.sh'), [...POS, ...pad(40)].map(x => `echo ${x}`).join('\n'));
    fs.writeFileSync(path.join(d, 's.screen'), SPEC);
    assert.equal(cli(d, 's.screen', '--save', 'base.json').status, 0);
    const kept = JSON.parse(fs.readFileSync(path.join(d, 'base.json'), 'utf8')).run;
    assert.ok(Array.isArray(kept.at.flagged) && kept.at.flagged.length === 50, 'a Set would have serialised to nothing');
    fs.writeFileSync(path.join(d, 'v.sh'), [...POS.slice(0, 6), ...pad(94)].map(x => `echo ${x}`).join('\n'));
    const r = cli(d, 's.screen', '--against', 'base.json');
    assert.equal(r.status, 1, r.stdout + r.stderr); assert.match(r.stdout, /^WEAKER/m); assert.match(r.stdout, /It catches less/);
  } finally { wipe(d); }
});

test('the command line says what happened and sets an exit code ci can use', () => {
  const d = sandbox(); try {
    fs.writeFileSync(path.join(d, 'v.sh'), [...POS, ...pad(40)].map(x => `echo ${x}`).join('\n'));
    fs.writeFileSync(path.join(d, 's.screen'), SPEC);
    const good = cli(d, 's.screen'); assert.equal(good.status, 0); assert.match(good.stdout, /^TIGHT/); assert.match(good.stdout, /20\.0x better than random/);
    assert.match(good.stdout, /above 72\.2%, not at 100\.0%/, 'it refuses to read 10 of 10 as a hundred percent');
    fs.writeFileSync(path.join(d, 'v.sh'), [...POS, ...pad(490)].map(x => `echo ${x}`).join('\n'));
    const loose = cli(d, 's.screen'); assert.equal(loose.status, 0); assert.match(loose.stdout, /^LOOSE/);
    fs.writeFileSync(path.join(d, 'bad.screen'), SPEC.replace('  run', '  nope'));
    const broke = cli(d, 'bad.screen'); assert.equal(broke.status, 2); assert.match(broke.stderr, /line 2: no such setting/);
    assert.equal(cli(d).status, 2); assert.equal(JSON.parse(cli(d, 's.screen', '--json').stdout).status, 'loose');
  } finally { wipe(d); }
});

test('the exact binomial stays exact where it is hard', () => {
  // k > 2 is where a truncating binomial coefficient would first go wrong
  assert.equal(mcnemar(10, 0), 2 / 2 ** 10); assert.equal(mcnemar(12, 2), 2 * (1 + 14 + 91) / 2 ** 14);
  assert.equal(mcnemar(20, 8), 2 * [0, 1, 2, 3, 4, 5, 6, 7, 8].reduce((t, i) => t + Number(fact(28) / (fact(i) * fact(28 - i))), 0) / 2 ** 28);
  assert.equal(mcnemar(7, 7), 1, 'an even split is a certainty, and doubling it must still be capped at 1');
  assert.equal(mcnemar(1, 1), 1); assert.equal(mcnemar(60, 60), 1);
  for (const n of [1500, 2000, 4000, 4001, 9000]) { const p = mcnemar(Math.ceil(n / 2) + 20, Math.floor(n / 2) - 20);
    assert.ok(Number.isFinite(p) && p >= 0 && p <= 1, `n=${n} gives ${p}`); }
  assert.ok(Math.abs(mcnemar(2020, 1980) - mcnemar(2021, 1981)) < 0.02, 'nothing jumps at the exact-to-approximate boundary');
  assert.ok(mcnemar(533, 469) < 0.06, 'a real difference at n=1002 is not hidden by a sloppy approximation');
});

test('only what is inside the candidate space is scored against it', () => {
  const r = measure({ space: ['a', 'b'], flagged: ['a', 'x', 'y'], catches: ['a'] });
  assert.equal(r.selectivity, 0.5, 'two stray ids must not make it look like it flagged 150% of the space');
  assert.equal(r.enrichment, 2); assert.deepEqual(r.stray, ['x', 'y']);
  const out = measure({ space: ['a'], flagged: ['a'], catches: ['a', 'elsewhere'] });
  assert.deepEqual(out.missed, [], 'a confirmed case outside the space was never asked about, so it is not missed');
  assert.deepEqual(out.outside, ['elsewhere']); assert.equal(out.size.catches, 1);
});

test('a screen with only confirmed negatives is judged, and says what it did not judge', () => {
  const r = { spec: 'negatives only', ...review(measure({ space: ['a', 'b', 'c', 'd'], flagged: ['a'], rejects: ['c', 'd'] })) };
  assert.equal(r.status, 'tight'); assert.equal(r.unscored, true); assert.equal(r.enrichment, null);
  assert.match(renderReview(r), /was not measured/); assert.doesNotMatch(renderReview(r, { long: true }), /NaN|undefined/);
  assert.doesNotMatch(renderReview(review(measure({ space: ['a'], flagged: ['a'], catches: ['a'] }))), /undefined/, 'a run with no name still renders');
});

test('flagging nothing still reports what it therefore missed', () => {
  const r = review(m([]));
  assert.equal(r.status, 'empty'); assert.ok(r.findings.some(f => f.kind === 'missed'), 'it missed every confirmed case and should say so');
});

test('a run that answers differently is not compared, it is refused', () => {
  const wobbly = { ...m([...POS, ...pad(40)]), findings: [{ kind: 'not-deterministic', runs: 3, ids: ['z'], n: 1 }] };
  const c = compare(m([...POS, ...pad(40)]), wobbly);
  assert.equal(c.status, 'unknown', 'SAME above a BROKEN review is the headline a log scraper would believe');
  assert.ok(hurts(c)); assert.match(renderDiff(c, 'x'), /not deterministic/);
});

test('the determinism check reads the set, not the order or the repeats', () => {
  const d = sandbox(); try {
    fs.writeFileSync(path.join(d, 'v.sh'), 'if [ -f n ]; then echo p2; echo p1; echo p1; else : > n; echo p1; echo p2; fi');
    const r = run(parse(SPEC.replace('run       sh v.sh', 'run       sh v.sh\n  runs      2')), d);
    assert.ok(!r.findings.some(f => f.kind === 'not-deterministic'), 'the same set in another order, with a repeat, is the same answer');
    fs.writeFileSync(path.join(d, 'v.sh'), 'c=$(cat k 2>/dev/null || echo 0); c=$((c+1)); echo $c > k; echo p1; [ $c = 3 ] && echo p77; exit 0');
    const w = run(parse(SPEC.replace('run       sh v.sh', 'run       sh v.sh\n  runs      3')), d);
    assert.equal(w.findings[0]?.kind, 'not-deterministic', 'a disagreement that appears only on the third run still counts');
  } finally { wipe(d); }
});

test('a spec that cannot mean what it says is refused', () => {
  const mk = extra => `screen "s" {\n  run       x\n  space     s.txt\n  catches   p.txt\n${extra}}`;
  assert.throws(() => parse(mk('  ensures { recall >= 95 }\n')), /rate between 0 and 1/);
  assert.throws(() => parse(mk('  requires { catches >= 0 }\n')), /guards nothing/);
  assert.throws(() => parse(mk('  run       y\n')), /set twice/);
  assert.throws(() => parse('screen "" {\n  run x\n  space s\n  catches c\n}'), /needs a name/);
  const t0 = Date.now(); assert.throws(() => parse(mk(`  ensures { recall >= ${'9'.repeat(120000)}x }\n`)));
  assert.ok(Date.now() - t0 < 3000, 'a long run of digits must not take seconds to reject');
  const full = parse('screen "s" {\n  run x\n  space s\n  catches c\n  cwd ../p\n  enrichment 50\n  runs 3\n}');
  assert.deepEqual(parse(render(full)), full, 'cwd and the enrichment floor survive a round trip');
});

test('a kept run that is not a kept run is a clear message', () => {
  const d = sandbox(); try {
    fs.writeFileSync(path.join(d, 'v.sh'), POS.map(x => `echo ${x}`).join('\n'));
    fs.writeFileSync(path.join(d, 's.screen'), SPEC); fs.writeFileSync(path.join(d, 'empty.json'), '{}');
    const r = cli(d, 's.screen', '--against', 'empty.json');
    assert.equal(r.status, 2); assert.match(r.stderr, /is not a kept run/); assert.doesNotMatch(r.stderr, /TypeError/);
  } finally { wipe(d); }
});
