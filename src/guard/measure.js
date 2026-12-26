// What a screen is worth, and what a change did to it. A screen names a subset of a candidate space.
// Three things decide its worth: does it still catch what we know is real, how much of the space does it
// flag to get there, and does it flag what we know is not real. Only the middle one is a fact. The other
// two are estimates from a handful of confirmed cases, so they are compared with a test and not an eye.

/** Wilson score interval for k of n, at z standard deviations. Honest where n is small, unlike k/n alone. */
export function wilson(k, n, z = 1.96) {
  if (!Number.isInteger(k) || !Number.isInteger(n) || k < 0 || n < 0 || k > n) throw new RangeError('wilson needs 0 <= k <= n, both whole');
  if (n === 0) return { p: null, lo: 0, hi: 1 };
  const p = k / n, zz = z * z, d = 1 + zz / n;
  const c = (p + zz / (2 * n)) / d, h = (z / d) * Math.sqrt(p * (1 - p) / n + zz / (4 * n * n));
  return { p, lo: Math.max(0, c - h), hi: Math.min(1, c + h) };
}

// C(n,i) exactly. Multiplying before dividing is load bearing: C(n,j)*(n-j) always divides by j+1.
const choose = (n, i) => { let r = 1n; for (let j = 0n; j < BigInt(i); j++) r = r * (BigInt(n) - j) / (j + 1n); return r; };
const SCALE = 10n ** 20n;
// Numerical Recipes erfc, fractional error below 1.2e-7. Only for n past the exact limit.
const erfc = x => { const t = 1 / (1 + x / 2), y = t * Math.exp(-x * x - 1.26551223 + t * (1.00002368 + t * (0.37409196 + t * (0.09678418 + t * (-0.18628806 + t * (0.27886807 + t * (-1.13520398 + t * (1.48851587 + t * (-0.82215223 + t * 0.17087277))))))))); return x >= 0 ? y : 2 - y; };

/** Exact two-sided McNemar: b cases only the old one caught, c cases only the new one did.
 *  Under no real change each discordant case is a coin flip, so b ~ Binomial(b+c, 1/2).
 *  Exact in whole numbers, so no 2^n ever becomes Infinity and no answer is ever NaN. */
export function mcnemar(b, c) {
  if (!Number.isInteger(b) || !Number.isInteger(c) || b < 0 || c < 0) throw new RangeError('mcnemar needs two whole counts, neither below zero');
  const n = b + c; if (n === 0) return 1;
  if (n > 4000) { const z = Math.max(0, Math.abs(b - c) - 1) / Math.sqrt(n); return Math.min(1, erfc(z / Math.SQRT2)); }
  const k = Math.min(b, c); let tail = 0n; for (let i = 0; i <= k; i++) tail += choose(n, i);
  return Math.min(1, Number(tail * 2n * SCALE >> BigInt(n)) / Number(SCALE));
}

const setOf = xs => xs instanceof Set ? xs : new Set(xs);
const hits = (f, p) => { let n = 0; for (const x of p) if (f.has(x)) n++; return n; };

/** What one run of a screen is worth. space is every candidate it could have flagged, flagged is what it did,
 *  catches is what we know is real, rejects what we know is not. Members of catches and rejects outside the
 *  space are counted and reported, never silently dropped: a case the screen never saw is not a case it missed. */
export function measure(run, z = 1.96) {
  const space = setOf(run.space), flagged = setOf(run.flagged), catches = setOf(run.catches ?? []), rejects = setOf(run.rejects ?? []);
  const outside = [...catches, ...rejects].filter(x => !space.has(x));
  const stray = [...flagged].filter(x => !space.has(x));
  const inCatch = [...catches].filter(x => space.has(x)), inReject = [...rejects].filter(x => space.has(x));
  const caught = hits(flagged, inCatch), wrongly = hits(flagged, inReject);
  const recall = inCatch.length ? wilson(caught, inCatch.length, z) : { p: null, lo: 0, hi: 1 };
  const fpr = inReject.length ? wilson(wrongly, inReject.length, z) : { p: null, lo: 0, hi: 1 };
  // Only what the screen flagged inside the space can be scored against the space. Strays are reported
  // separately; counting them here would let a stray id quietly deflate the screen's own enrichment.
  const inSpace = [...flagged].filter(x => space.has(x)).length;
  const selectivity = space.size ? inSpace / space.size : null; // a fact: the whole flagged set is observed
  const enrichment = recall.p !== null && selectivity ? recall.p / selectivity : null;
  return {
    size: { space: space.size, flagged: flagged.size, catches: inCatch.length, rejects: inReject.length },
    caught, missed: inCatch.filter(x => !flagged.has(x)), wrongly, wronglyAt: inReject.filter(x => flagged.has(x)),
    recall, fpr, selectivity, enrichment, outside, stray,
    // arrays, never Sets: a kept run goes through JSON, and a Set serialises to {} and loses everything.
    at: { catches: inCatch, rejects: inReject, flagged: [...flagged] },
  };
}

/** Does one run meet what was asked of it? The vocabulary is Charmer's: broken, empty, loose, tight. */
export function review(m, want = {}) {
  const findings = [];
  if (m.outside.length) findings.push({ kind: 'outside-space', ids: m.outside.slice(0, 8), n: m.outside.length });
  if (m.stray.length) findings.push({ kind: 'stray-flag', ids: m.stray.slice(0, 8), n: m.stray.length });
  if (m.missed.length) findings.push({ kind: 'missed', ids: m.missed.slice(0, 8), n: m.missed.length, of: m.size.catches });
  if (m.wronglyAt.length) findings.push({ kind: 'false-positive', ids: m.wronglyAt.slice(0, 8), n: m.wronglyAt.length, of: m.size.rejects });
  // Flagging nothing is its own verdict, but it is still worth saying what it therefore missed.
  if (m.size.flagged === 0) return { status: 'empty', findings, ...m };
  for (const [k, cmp, v] of want.bounds ?? []) {
    const got = k === 'recall' ? m.recall.p : k === 'fpr' ? m.fpr.p : k === 'selectivity' ? m.selectivity : k === 'enrichment' ? m.enrichment : undefined;
    if (got === undefined) findings.push({ kind: 'no-such-measure', name: k });
    else if (got === null) findings.push({ kind: 'cannot-measure', name: k });
    else if (!({ '<=': got <= v, '>=': got >= v, '<': got < v, '>': got > v, '==': got === v })[cmp]) findings.push({ kind: 'bound', name: k, cmp, want: v, got });
  }
  const broke = findings.some(f => ['missed', 'bound', 'false-positive'].includes(f.kind));
  if (broke) return { status: 'broken', findings, ...m };
  // It caught everything asked of it. Whether that is worth anything depends on how much it flagged to do it,
  // and with no confirmed positive inside the space there is no such thing to work out. Say so, do not guess.
  const floor = want.enrichment ?? 10;
  if (m.enrichment === null) return { status: 'tight', unscored: true, floor, findings, ...m };
  return { status: m.enrichment < floor ? 'loose' : 'tight', floor, findings, ...m };
}
