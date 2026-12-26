// Whether the thing you are about to build is already built. The cheapest check there is, and the one
// most often skipped, because an agent that half recognises a field is confident in it. Four places are
// asked at once: what is on GitHub, what is on PyPI under that name, and what has been published.
// A source that cannot be reached is said so, never quietly treated as nothing found.
const UA = 'charmer-prior (https://github.com/Tracework1/Charmer)';
const STOP = new Set('a an and are as at be build building built by can create creating do for from get how in into is it make making my no not of on one ones only or other our own so that the this to use using want wants need needs new with without write writing tool library package project implementation version thing something'.split(' '));

export const terms = q => [...new Set(q.toLowerCase().replace(/[^a-z0-9+#. -]/g, ' ').split(/[\s-]+/).map(w => w.replace(/^[.]+|[.]+$/g, '')).filter(w => w.length > 2 && !STOP.has(w)))];

const get = async (url, fetcher, ms = 12000, auth = true) => {
  const stop = AbortSignal.timeout ? AbortSignal.timeout(ms) : undefined;
  const token = auth && process.env.GITHUB_TOKEN && url.includes('api.github.com');
  const r = await fetcher(url, { headers: { 'User-Agent': UA, Accept: 'application/json', ...(token ? { Authorization: `Bearer ${process.env.GITHUB_TOKEN}` } : {}) }, signal: stop });
  // A token meant for something else is worse than no token: GitHub search answers fine without one.
  if (r.status === 401 && token) return get(url, fetcher, ms, false);
  if (!r.ok) { const e = new Error(`HTTP ${r.status}`); e.status = r.status; throw e; }
  return r.json();
};

// Words so common on a package index that a package named only this tells you nothing about your idea.
const PLAIN = new Set('tensorflow pytorch torch numpy scipy pandas keras sklearn jax deep data api client server test bench benchmark model models train graph core utils common web app cli json yaml http async parser config'.split(' '));

const SOURCES = {
  github: {
    what: 'code on GitHub',
    // GitHub ands every word, so a sentence finds nothing. Narrow to the distinctive words, then widen the net.
    tries: q => { const t = terms(q), own = t.filter(w => !PLAIN.has(w)).sort((a, b) => b.length - a.length), pick = own.length ? own : t;
      return [...new Set([pick.slice(0, 3), pick.slice(0, 2), pick.slice(0, 1)].map(x => x.join(' ')).filter(Boolean))]
        .map(x => `https://api.github.com/search/repositories?q=${encodeURIComponent(x)}&sort=stars&per_page=5`); },
    rows: j => (j.items ?? []).map(x => ({ title: x.full_name, why: x.description ?? '', at: x.html_url, weight: x.stargazers_count ?? 0, unit: 'star', when: (x.pushed_at ?? '').slice(0, 10) })),
  },
  pypi: {
    what: 'a package of that name on PyPI',
    many: q => { const t = terms(q), own = t.filter(w => !PLAIN.has(w));
      // the likeliest name for a thing is its own word, so those go before the pairs or the cap eats them
      const names = [...own, t.join('-'), ...own.flatMap(w => [`open${w}`, `py${w}`]), ...own.flatMap(w => own.filter(v => v !== w).map(v => `${w}-${v}`))];
      return [...new Set(names)].slice(0, 14).map(n => `https://pypi.org/pypi/${encodeURIComponent(n)}/json`); },
    rows: (j, probe) => j?.info ? [{ title: j.info.name, why: (j.info.summary ?? '').slice(0, 160), at: j.info.project_url ?? `https://pypi.org/project/${j.info.name}/`, weight: Object.keys(j.releases ?? {}).length, unit: 'release', when: j.info.version, probe }] : [],
  },
  openalex: {
    what: 'published work',
    url: q => `https://api.openalex.org/works?search=${encodeURIComponent(terms(q).join(' '))}&per-page=5&select=title,publication_year,doi,cited_by_count`,
    rows: j => (j.results ?? []).map(x => ({ title: x.title ?? '(untitled)', why: '', at: x.doi ?? '', weight: x.cited_by_count ?? 0, unit: 'citation', when: x.publication_year })),
  },
  crossref: {
    what: 'published work (crossref)',
    url: q => `https://api.crossref.org/works?query=${encodeURIComponent(q)}&rows=5&select=title,issued,DOI,is-referenced-by-count`,
    rows: j => (j.message?.items ?? []).map(x => ({ title: (x.title ?? ['(untitled)'])[0], why: '', at: x.DOI ? `https://doi.org/${x.DOI}` : '', weight: x['is-referenced-by-count'] ?? 0, unit: 'citation', when: x.issued?.['date-parts']?.[0]?.[0] })),
  },
};

/** Ask every source what already exists. Never throws: an unreachable source is a reported gap. */
export async function prior(q, o = {}) {
  const fetcher = o.fetch ?? globalThis.fetch, only = o.only ?? Object.keys(SOURCES), found = [], gaps = [];
  if (!terms(q).length) return { query: q, terms: [], found, close: [], near: [], gaps, verdict: 'no-words' };
  await Promise.all(only.filter(k => SOURCES[k]).map(async k => {
    const s = SOURCES[k];
    try {
      if (s.many) { const sick = [];
        const hits = await Promise.all(s.many(q).map(u => get(u, fetcher, o.ms).then(j => s.rows(j, decodeURIComponent(u.split('/').at(-2)))).catch(e => { if (e.status !== 404) sick.push(e); return []; })));
        found.push(...hits.flat().map(r => ({ ...r, from: k })));
        // a 404 is the answer "that name is free"; anything else means the source was never actually read
        if (sick.length && !hits.flat().length) throw sick[0]; }
      else if (s.tries) { let last, got = false; for (const u of s.tries(q)) { try { const rs = s.rows(await get(u, fetcher, o.ms)); got = true; if (rs.length) { found.push(...rs.map(r => ({ ...r, from: k }))); break; } } catch (e) { last = e; } } if (!got && last) throw last; }
      else found.push(...s.rows(await get(s.url(q), fetcher, o.ms)).map(r => ({ ...r, from: k })));
    } catch (e) { gaps.push({ from: k, what: s.what, why: e.status ? `HTTP ${e.status}` : e.name === 'TimeoutError' ? 'timed out' : e.message }); }
  }));
  const t = terms(q);
  for (const r of found) {
    const hay = `${r.title} ${r.why}`.toLowerCase();
    // Matching a rare word means more than matching an ordinary one, so score on the distinctive words.
    const own = t.filter(w => !PLAIN.has(w)), use = own.length ? own : t;
    r.overlap = use.filter(w => hay.includes(w)).length / (use.length || 1);
    // Only a package probe is a name. A repository path or a paper title is prose, and prose that happens
    // to contain the words is not evidence that the thing is named after them.
    const name = (r.probe ?? '').toLowerCase();
    r.named = name ? t.filter(w => name.includes(w)).length : 0;
    if (r.probe && r.named <= 1 && PLAIN.has(name)) r.overlap = 0;
  }
  const rank = r => r.overlap * 2 + r.named / 10 + Math.log10(1 + r.weight) / 20;
  found.sort((a, b) => rank(b) - rank(a) || b.weight - a.weight);
  const close = found.filter(r => r.overlap >= 0.6), near = found.filter(r => r.overlap >= 0.3);
  return { query: q, terms: t, found, close, near, gaps, verdict: close.length ? 'taken' : near.length ? 'nearby' : found.length ? 'adjacent' : 'nothing-found' };
}

const line = r => `  ${String(r.weight).padStart(5)} ${r.unit}${r.weight === 1 ? ' ' : 's'}  ${r.title}${r.when ? `  (${r.when})` : ''}\n           ${r.why ? r.why.slice(0, 96) + '\n           ' : ''}${r.at}`;

export function render(p) {
  const out = [];
  if (p.verdict === 'no-words') return `NOTHING TO ASK  "${p.query}" has no distinctive words in it. Describe the thing itself, in the words its field would use.`;
  const head = { taken: `ALREADY THERE  ${p.close.length} close ${p.close.length === 1 ? 'match' : 'matches'} for "${p.query}"`, nearby: `CLOSE BY       ${p.near.length} ${p.near.length === 1 ? 'thing' : 'things'} in the same territory as "${p.query}"`, adjacent: `ADJACENT ONLY  nothing in the same territory as "${p.query}", but these came back`, 'nothing-found': `NOTHING FOUND  for "${p.query}"` }[p.verdict];
  out.push(head, '');
  for (const k of ['github', 'pypi', 'openalex', 'crossref']) {
    const want = p.close.length ? p.close : p.near, close = want.filter(r => r.from === k), loose = p.found.filter(r => r.from === k && !close.includes(r));
    if (close.length) out.push(`${SOURCES[k].what}:`, ...close.slice(0, 5).map(line), '');
    else if (loose.length) out.push(`${SOURCES[k].what}, nothing close but nearest:`, ...loose.slice(0, 2).map(line), ''); }
  if (p.gaps.length) out.push(`Not asked: ${p.gaps.map(g => `${g.what} (${g.why})`).join(', ')}. Treat this as an incomplete check.`, '');
  out.push(p.verdict === 'taken' ? 'Read these before you build. Being fourth to do something is worse than not doing it.'
    : p.verdict === 'nearby' ? 'Read these before you build. None is your idea exactly, and one of them may be close enough that yours is a feature of it.'
    : 'Finding nothing is weak evidence. It means these four places had nothing under these words, not that the idea is open. Try the words the field would use, not the words you would.');
  return out.join('\n');
}
