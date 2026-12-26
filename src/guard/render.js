// Saying it the way Charmer says everything else: the verdict, then the one or two lines that earned it.
const few = (xs, n = 3) => xs.slice(0, n).join(', ') + (xs.length > n ? `, and ${xs.length - n} more` : '');
const pc = x => x === null ? 'unknown' : `${(x * 100).toFixed(x < 0.01 ? 2 : 1)}%`;
const plural = (n, w) => `${n} ${w}${n === 1 ? '' : 's'}`;

const WHY = {
  'not-deterministic': f => `It gave a different answer on run ${f.runs}. ${plural(f.n, 'candidate')} came and went: ${few(f.ids)}. Nothing below can be trusted until that is fixed.`,
  missed: f => `It missed ${f.n} of ${f.of} confirmed: ${few(f.ids)}`,
  'false-positive': f => `It flagged ${f.n} of ${f.of} confirmed negatives: ${few(f.ids)}`,
  bound: f => { const rate = f.name !== 'enrichment', say = x => rate ? pc(x) : `${(+x).toFixed(2)}x`; return `${f.name} is ${say(f.got)}, and the contract asks for ${f.cmp} ${say(f.want)}`; },
  'outside-space': f => `${plural(f.n, 'confirmed case')} are not in the candidate space at all, so the screen was never asked about them: ${few(f.ids)}`,
  'stray-flag': f => `It flagged ${plural(f.n, 'thing')} that are not in the candidate space: ${few(f.ids)}`,
  'cannot-measure': f => `There is nothing to measure ${f.name} against.`,
  'no-such-measure': f => `There is no measure called ${f.name}.`,
};

export function renderReview(r, o = {}) {
  const name = r.spec ?? 'the screen';
  if (r.status === 'not-enough') return [`TOO THIN  ${name}`, ...r.short.map(s => `          ${s.name} is ${s.got}, and the contract will not give a verdict below ${s.op} ${s.want}`),
    '', 'No verdict. A screen judged on too few confirmed cases is how a bad screen gets believed.'].join('\n');
  const tag = { broken: 'BROKEN  ', loose: 'LOOSE   ', tight: 'TIGHT   ', empty: 'EMPTY   ' }[r.status];
  const out = [tag + name];
  for (const f of r.findings) if (WHY[f.kind]) out.push(`          ${WHY[f.kind](f)}`);
  if (r.status === 'empty') out.push('          It flagged nothing at all, so it promises nothing.');
  if (r.status === 'loose') out.push(`          It caught everything asked of it by flagging ${pc(r.selectivity)} of the space. That is ${r.enrichment.toFixed(1)}x better than flagging at random, and the contract asks for ${r.floor}x.`,
    '          Loose is not wrong. It means the screen does not narrow things enough for the catch to mean much.');
  if (r.status === 'tight' && r.unscored) out.push(`          Nothing it wrongly flagged, out of ${plural(r.size.rejects, 'confirmed negative')}. It flagged ${plural(r.size.flagged, 'candidate')} of ${r.size.space} (${pc(r.selectivity)}).`,
    '          There is no confirmed positive inside the candidate space, so how much of what is real it catches was not measured, and this verdict does not speak to it.');
  else if (r.status === 'tight') out.push(`          Caught ${r.caught} of ${r.size.catches} confirmed by flagging ${plural(r.size.flagged, 'candidate')} of ${r.size.space} (${pc(r.selectivity)}), ${r.enrichment.toFixed(1)}x better than random.`,
    `          On ${plural(r.size.catches, 'confirmed case')} that puts real recall somewhere above ${pc(r.recall.lo)}, not at ${pc(r.recall.p)}.`);
  if (o.long && r.status !== 'empty' && r.recall.p !== null) out.push(`          recall ${pc(r.recall.p)} (${pc(r.recall.lo)} to ${pc(r.recall.hi)}), selectivity ${pc(r.selectivity)}, enrichment ${r.enrichment?.toFixed(2)}`);
  return out.join('\n');
}

const MOVE = {
  'recall-worse': x => `It catches less: ${x.bHit} of the confirmed, was ${x.aHit}. ${x.sure ? `That is a real drop (p=${x.p.toFixed(3)}).` : `On this few cases that could be chance (p=${x.p.toFixed(3)}), so it is a warning and not a verdict.`} Dropped: ${few(x.lost)}`,
  'recall-better': x => `It catches more: ${x.bHit} of the confirmed, was ${x.aHit}.${x.sure ? ` A real gain (p=${x.p.toFixed(3)}).` : ` Too few cases to be sure (p=${x.p.toFixed(3)}).`}`,
  'fpr-worse': x => `It wrongly flags more: ${x.bHit} of the confirmed negatives, was ${x.aHit}.`,
  'fpr-better': x => `It wrongly flags less: ${x.bHit} of the confirmed negatives, was ${x.aHit}.`,
  'selectivity-worse': x => `It flags more: ${x.bHit} candidates, was ${x.aHit}.`,
  'selectivity-better': x => `It flags less: ${x.bHit} candidates, was ${x.aHit}.`,
  'recall-swapped': x => `It catches the same number, but not the same ones. Dropped ${few(x.lost)}; picked up ${few(x.won)}.`,
  'fpr-swapped': x => `It wrongly flags the same number, but not the same ones.`,
  'cannot-measure': f => `There is nothing to measure ${f.name} against.`,
};

export function renderDiff(d, name) {
  const tag = { weaker: 'WEAKER  ', reshaped: 'CHANGED ', stronger: 'BETTER  ', same: 'SAME    ', unknown: '?       ' }[d.status];
  const out = [(d.sure ? tag : tag.trimEnd().padEnd(7) + '?') + ' ' + name];
  for (const f of d.findings) if (MOVE[f.kind]) out.push(`          ${MOVE[f.kind](f)}`);
  if (d.status === 'reshaped') out.push(`          ${d.why[0].toUpperCase()}${d.why.slice(1)}, so neither is simply better. A person has to choose.`);
  if (d.status === 'unknown') out.push(`          Couldn't compare them: ${d.why}.`);
  if (d.status === 'same') out.push('          Every confirmed case landed the same way, and it flags exactly as much.');
  if (!d.sure && !['same', 'unknown'].includes(d.status)) out.push('          The ? is because only a handful of confirmed cases spoke. More cases, or a wet-lab result, would settle it.');
  return out.join('\n');
}
