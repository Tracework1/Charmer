// What a change did to a screen. Three axes decide it: what it still catches, how much it flags to get
// there, and what it wrongly flags. Flagged size is observed whole, so a difference there is a fact.
// The other two are read off a handful of confirmed cases, so a difference there is tested before it is
// called one. Better on one axis and worse on another is not weaker, it is a trade, and Charmer will not
// rank a trade. Nor will it call two runs the same because their counts match: catching seven of ten is
// not catching the same seven.
import { mcnemar } from './measure.js';

const only = (a, b, xs) => { const A = new Set(a), B = new Set(b); return xs.filter(x => A.has(x) && !B.has(x)); };

/** One axis: which way it went, whether a handful of cases can tell, and whether the cases themselves swapped. */
function axis(name, exact, aHit, bHit, aSet, bSet, cases, alpha) {
  const up = bHit > aHit, good = name === 'recall'; // for recall more is better; for fpr and selectivity, less
  const dir = bHit === aHit ? 'same' : (up === good ? 'better' : 'worse');
  if (exact) return { name, dir, sure: true, aHit, bHit, p: null, lost: 0, won: 0 };
  const lost = only(aSet, bSet, cases), won = only(bSet, aSet, cases); // lost: a had it, b doesn't
  const p = mcnemar(lost.length, won.length);
  return { name, dir, sure: dir !== 'same' && p < alpha, p, lost, won, aHit, bHit, swapped: dir === 'same' && lost.length > 0 };
}

/** Compare two measured runs of the same screen, in Charmer's own vocabulary: same, stronger, weaker, reshaped.
 *  `sure` says whether the verdict rests on something a bounded set of confirmed cases can actually settle. */
export function compare(a, b, o = {}) {
  const alpha = o.alpha ?? 0.05, findings = [], why = [];
  // A run that answers differently each time has no single answer to compare, and saying SAME above a
  // BROKEN review is worse than saying nothing: the headline is the line a log scraper reads.
  const wobbly = [a, b].filter(x => (x.findings ?? []).some(f => f.kind === 'not-deterministic')).length;
  if (wobbly) return { status: 'unknown', sure: true, axes: [], findings, why: `${wobbly === 2 ? 'neither run is' : 'one of the two runs is not'} deterministic, so there is no single answer to compare` };
  const sameSet = (x, y) => { if (x.length !== y.length) return false; const Y = new Set(y); return x.every(v => Y.has(v)); };
  if (a.size.space !== b.size.space) why.push(`the candidate space went from ${a.size.space} to ${b.size.space}`);
  if (!sameSet(a.at.catches, b.at.catches)) why.push('the confirmed positives are not the same set');
  if (!sameSet(a.at.rejects, b.at.rejects)) why.push('the confirmed negatives are not the same set');
  if (why.length) return { status: 'reshaped', why: why.join(', '), sure: true, axes: [], findings };

  const axes = [];
  if (a.size.catches) axes.push(axis('recall', false, a.caught, b.caught, a.at.flagged, b.at.flagged, a.at.catches, alpha));
  else findings.push({ kind: 'cannot-measure', name: 'recall' });
  if (a.size.rejects) axes.push(axis('fpr', false, a.wrongly, b.wrongly, a.at.flagged, b.at.flagged, a.at.rejects, alpha));
  else findings.push({ kind: 'cannot-measure', name: 'fpr' });
  if (a.size.space) axes.push(axis('selectivity', true, a.size.flagged, b.size.flagged, null, null, null, alpha));

  const worse = axes.filter(x => x.dir === 'worse'), better = axes.filter(x => x.dir === 'better'), swapped = axes.filter(x => x.swapped);
  for (const x of [...worse, ...better]) findings.push({ kind: `${x.name}-${x.dir}`, ...x });
  for (const x of swapped) findings.push({ kind: `${x.name}-swapped`, ...x });

  const word = { recall: { worse: 'catches less', better: 'catches more' }, fpr: { worse: 'wrongly flags more', better: 'wrongly flags less' }, selectivity: { worse: 'flags more', better: 'flags less' } };
  const say = xs => xs.map(x => word[x.name][x.dir]).join(' and ');

  // Counts that match while the cases underneath them swap is a change the headline hides, not a non-change.
  if (!worse.length && !better.length && swapped.length) return {
    status: 'reshaped', sure: true, axes, findings,
    why: `it ${swapped.map(x => `${x.name === 'recall' ? 'catches' : 'wrongly flags'} the same number but not the same cases (${x.lost.length} dropped, ${x.won.length} picked up)`).join(', ')}`,
  };

  const status = worse.length && better.length ? 'reshaped' : worse.length ? 'weaker' : better.length ? 'stronger' : 'same';
  // One axis that certainly went the wrong way settles the verdict on its own, so `some`, not `every`.
  const sure = status === 'same' ? !swapped.length
    : status === 'reshaped' ? worse.some(x => x.sure) && better.some(x => x.sure)
    : (status === 'weaker' ? worse : better).some(x => x.sure);
  return { status, sure, axes, findings, why: status === 'reshaped' ? `it ${say(worse)}, but ${say(better)}` : undefined };
}

/** Whether a person has to look before this goes in. Charmer's own rule, same shape as for contracts. */
export const hurts = r => ['weaker', 'reshaped', 'unknown'].includes(r.status) || r.status === 'broken';
