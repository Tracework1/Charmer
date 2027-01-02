import test from 'node:test'; import assert from 'node:assert/strict';
import fs from 'node:fs'; import os from 'node:os'; import path from 'node:path'; import { spawnSync } from 'node:child_process'; import { fileURLToPath } from 'node:url';
import { rule, verdict, byHand, registration, render, read, falsePass, calibrate, casesNeeded, peeking, chance, Z, Z2, MOST } from '../src/bio/prereg.js'; import { check } from '../src/svm/bytes.js'; import { wilson } from '../src/guard/measure.js'; import { rng } from '../src/svm/bytes.js';
const bin = fileURLToPath(new URL('../bin/charmer.js', import.meta.url)), FX = fileURLToPath(new URL('./fixtures/bio/', import.meta.url)), fx = f => fs.readFileSync(FX + f);
const R = rule({ recall: 0.9, stray: 0.05, confidence: 95, name: 'a splice-variant screen' });

test('the bar is written from its thresholds, and the compiled one in the repo is this one', () => {
  assert.equal(R.recall, 9000); assert.equal(R.stray, 500); assert.match(R.source, /const MIN_RECALL: u64 = 9_000;/); assert.match(R.source, /const MAX_STRAY: u64 = 500;/); assert.match(R.source, /const Z2: u64 = 39_216;/); assert.match(R.source, /\/\/! confidence: 95\n/); assert.match(R.source, /raised from 3\.8416 to 3\.9216/); assert.match(R.source, /catches at least 90 percent/);
  assert.equal(R.source, fx('bar.rt').toString(), 'test/fixtures/bio/bar.rt is the 90/5/95 bar; rebuild the fixtures if the template changes');
  assert.match(rule({ recall: 0.975, stray: 0.001, confidence: 99 }).source, /MIN_RECALL: u64 = 9_750;[^]*MAX_STRAY: u64 = 10;/); assert.match(rule({ confidence: 99, calibrate: false }).source, /Z2: u64 = 66_349;/); assert.deepEqual(read(R.source), { recall: 9000, stray: 500, z2: 39216, confidence: 95 });
  assert.throws(() => rule({ recall: 1.2 }), /between 0 and 1/); assert.throws(() => rule({ recall: 0.90001 }), /four decimal places/); assert.throws(() => rule({ confidence: 80 }), /90, 95 or 99/);
  for (const [c, z2] of Object.entries(Z2)) assert.ok(Math.abs(Z[c] ** 2 * 10000 - z2) < 1, `z squared for ${c}`);
});

test('small samples do not pass on a good-looking rate', () => {
  const so = fx('bar.so'); assert.equal(verdict(so, { hits: 46, misses: 2, strays: 3, clean: 180 }).status, 'fails', '46 of 48 cannot rule out 86 percent'); assert.equal(verdict(so, { hits: 460, misses: 20, strays: 3, clean: 380 }).status, 'passes');
  assert.equal(verdict(so, { hits: 0, misses: 0, strays: 0, clean: 0 }).status, 'fails', 'no evidence is not a pass'); assert.equal(verdict(so, { hits: 1000, misses: 0, strays: 0, clean: 0 }).status, 'fails', 'nothing shown about strays'); assert.equal(verdict(so, { hits: 1000, misses: 0, strays: 0, clean: 1000 }).status, 'passes');
  assert.equal(verdict(so, { hits: MOST, misses: 1, strays: 0, clean: 5 }).status, 'too-many'); assert.equal(verdict(so, { hits: MOST, misses: 0, strays: 0, clean: MOST }).status, 'passes');
  assert.throws(() => verdict(so, { hits: -1 }), /whole number/); assert.throws(() => verdict(fs.readFileSync(fileURLToPath(new URL('./fixtures/svm/payout.so', import.meta.url))), { hits: 1 }), /charmer prereg/);
  assert.match(render(R, verdict(so, { hits: 46, misses: 2, strays: 3, clean: 180 }), { hits: 46, misses: 2, strays: 3, clean: 180 }), /^FAILS {3}the bar[^]*at least 85\.9%[^]*not met[^]*cannot know whether the counts are true/);
});

test('the program, the rule by hand and the floating-point interval agree', () => {
  const so = fx('bar.so'), r = rng(4); let pass = 0, fail = 0, close = 0;
  for (let i = 0; i < 600; i++) { const np = 1 + r.int(i % 3 ? 400 : 200000), nn = 1 + r.int(i % 3 ? 600 : 200000), c = { hits: Math.round(np * (.8 + .2 * r())), strays: Math.round(nn * (i % 2 ? .08 : .03) * r()) }; c.misses = np - c.hits; c.clean = nn - c.strays;
    const v = verdict(so, c), h = byHand(R, c); assert.equal(v.status === 'passes', h.recall && h.stray, JSON.stringify(c)); v.status === 'passes' ? pass++ : fail++;
    const a = wilson(c.hits, np, Math.sqrt(3.9216)), b = wilson(c.strays, nn, Math.sqrt(3.9216)); if (Math.abs(a.lo - .9) < 1e-6 || Math.abs(b.hi - .05) < 1e-6) { close++; continue; } assert.equal(h.recall, a.lo >= .9, `recall bound ${a.lo} for ${JSON.stringify(c)}`); assert.equal(h.stray, b.hi <= .05, `stray bound ${b.hi} for ${JSON.stringify(c)}`); }
  assert.ok(pass > 60 && fail > 60, `${pass} pass, ${fail} fail`); assert.ok(close < 10);
});

test('the compiled bar keeps its own contract, and the contract leaves no wrong answer room', () => {
  const c = check({ source: fx('bar.rt').toString(), shipped: fx('bar.so'), plain: fx('bar.plain.so'), idl: JSON.parse(fx('bar.json')) }, { ms: 2500 }); assert.equal(c.ok, true); assert.deepEqual(c.functions.map(f => `${f.name} ${f.status} ${f.build}`), ['at_least holds plain', 'at_most holds plain', 'passes holds plain']);
  for (const f of c.functions.slice(0, 2)) { assert.ok(f.runs > 500); assert.deepEqual(f.wrong.silent, [], `${f.name}: the exact clause allows one answer`); assert.ok(f.wrong.caught >= 8); } assert.equal(c.entry.differ.length, 0);
  assert.equal(registration(fx('bar.so')).length, 64); assert.notEqual(registration(fx('bar.so')), registration(fx('bar.plain.so')));
});

test('the commands', () => {
  const go = (...a) => spawnSync(process.execPath, [bin, ...a], { encoding: 'utf8', env: { ...process.env, RATTLEC: '', PATH: '' } }), tmp = fs.mkdtempSync(path.join(os.tmpdir(), 'charmer-bar-'));
  try { const p = go('prereg', '--recall', '0.95', '--stray', '0.02', '--confidence', '99', '--out', tmp); assert.equal(p.status, 0, p.stderr); assert.match(p.stdout, /recall is at least 95% and the stray rate is at most 2%/); assert.match(p.stdout, /install rattlec/); assert.match(fs.readFileSync(path.join(tmp, 'bar.rt'), 'utf8'), /MIN_RECALL: u64 = 9_500;/); } finally { fs.rmSync(tmp, { recursive: true, force: true }); }
  const f = go('verdict', FX + 'bar.so', '--hits', '46', '--misses', '2', '--strays', '3', '--clean', '180'); assert.equal(f.status, 1); assert.match(f.stdout, /^FAILS/); assert.match(f.stdout, /\nbar [0-9a-f]{64}\n/);
  const ok = go('verdict', FX + 'bar.so', '--hits', '460', '--misses', '20', '--strays', '3', '--clean', '380', '--json'); assert.equal(ok.status, 0); assert.equal(JSON.parse(ok.stdout).status, 'passes'); assert.equal(go('prereg', '--recall', '2').status, 2);
  const h = go('help').stdout; assert.ok(h.includes('charmer prereg') && h.includes('charmer verdict'));
});

test('on the threshold: the textbook constant lets too many through, and the calibrated one does not', () => {
  const book = falsePass('recall', 9000, Z2[95]); assert.ok(book.worst > 0.025 && book.worst < 0.03, `the textbook Wilson bound passes a 90% screen ${book.worst} of the time at ${book.at} cases`); assert.equal(book.at, 84);
  const c = calibrate(9000, 500, 95); assert.equal(c.z2, 39216); assert.ok(c.after.recall.worst <= 0.025 && c.after.stray.worst <= 0.025); assert.ok(c.before.recall.worst > 0.025);
  for (const n of [10, 84, 127, 500, 3000]) assert.ok(chance('recall', 9000, c.z2, n, 0.9) <= 0.025 + 1e-12, `n=${n}`); assert.ok(chance('recall', 9000, c.z2, 500, 0.97) > 0.99, 'and a good screen still passes');
  assert.deepEqual(falsePass('stray', 0, 38416), { worst: 0, at: 0 }, 'a bar of zero has no threshold to sit on');
});

test('how many cases, and why one report only', () => {
  const n = casesNeeded('recall', 9000, 39216, 0.95); assert.ok(n > 150 && n < 400, `a 95% screen needs ${n} positives to clear a 90% bar four times in five`); assert.equal(casesNeeded('recall', 9000, 39216, 0.9, 0.8, 400), null, 'a screen on the threshold never gets there');
  const once = chance('recall', 9000, 39216, 500, 0.9), many = peeking(9000, 39216, 500, 2000); assert.ok(once <= 0.025); assert.ok(many > 0.08, `reported after every case, a screen on the threshold passes ${many} of the time`); assert.ok(many > 3 * once);
});
