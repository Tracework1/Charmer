import test from 'node:test'; import assert from 'node:assert/strict';
import { prior, render, terms } from '../src/guard/prior.js';

const reply = body => ({ ok: true, status: 200, json: async () => body });
const dead = status => ({ ok: false, status, json: async () => ({}) });
const repo = (full_name, description, stargazers_count = 1) => ({ full_name, description, stargazers_count, html_url: `https://github.com/${full_name}`, pushed_at: '2026-01-01T00:00:00Z' });
const pkg = (name, summary) => ({ info: { name, summary, project_url: `https://pypi.org/project/${name}/` }, releases: { '1.0': [] } });
// one fake internet: a route table from url fragment to body, everything else a 404
const net = routes => async url => { for (const [frag, body] of routes) if (url.includes(frag)) return reply(body); return dead(404); };

test('the words that matter are kept and the filler dropped', () => {
  assert.deepEqual(terms('a numpy port of SpliceAI without TensorFlow'), ['numpy', 'port', 'spliceai', 'tensorflow']);
  assert.deepEqual(terms('I want to build a new tool for making benchmarks'), ['benchmarks'], 'filler verbs go too');
  assert.deepEqual(terms(''), []);
});

test('a thing that already exists comes back as taken', async () => {
  const p = await prior('spliceai without tensorflow', { only: ['github', 'pypi'], fetch: net([
    ['search/repositories', { items: [repo('Kuanhao-Chao/OpenSpliceAI', 'SpliceAI reimplemented in PyTorch, no TensorFlow', 120)] }],
    ['pypi/openspliceai/json', pkg('openspliceai', 'SpliceAI without TensorFlow')]]) });
  assert.equal(p.verdict, 'taken'); assert.ok(p.close.length >= 1);
  assert.match(render(p), /^ALREADY THERE/); assert.match(render(p), /Being fourth to do something is worse/);
});

test('nothing found says so without pretending it is proof', async () => {
  const p = await prior('a wholly unprecedented widget', { only: ['github', 'pypi'], fetch: net([['search/repositories', { items: [] }]]) });
  assert.equal(p.verdict, 'nothing-found'); assert.deepEqual(p.found, []);
  assert.match(render(p), /Finding nothing is weak evidence/);
});

test('a package named after one ordinary word is not prior art', async () => {
  const asked = []; const f = async url => { asked.push(url); return net([['pypi/tensorflow/json', pkg('tensorflow', 'TensorFlow is an open source machine learning framework')], ['pypi/spliceai/json', pkg('spliceai', 'identify splice variants')]])(url); };
  const p = await prior('spliceai without tensorflow', { only: ['pypi'], fetch: f });
  assert.ok(!asked.some(u => u.endsWith('/pypi/tensorflow/json')), 'it never even asks whether a package called tensorflow exists');
  assert.ok(asked.some(u => u.endsWith('/pypi/spliceai/json')), 'it does ask about the distinctive word');
  assert.deepEqual(p.found.map(r => r.title), ['spliceai']);
});

test('a source that cannot be reached is reported, not counted as nothing found', async () => {
  const p = await prior('anything at all', { only: ['github', 'openalex'], fetch: async url => url.includes('github') ? dead(403) : reply({ results: [] }) });
  assert.equal(p.gaps.length, 1); assert.equal(p.gaps[0].from, 'github'); assert.match(p.gaps[0].why, /403/);
  assert.match(render(p), /Treat this as an incomplete check/);
});

test('a name that is simply free is an answer, not a broken source', async () => {
  const p = await prior('zzzqqq', { only: ['pypi'], fetch: async () => dead(404) });
  assert.deepEqual(p.gaps, [], 'a 404 from pypi means the name is free'); assert.equal(p.verdict, 'nothing-found');
});

test('pypi being unreachable is reported, exactly as github would be', async () => {
  for (const boom of [async () => { throw new TypeError('getaddrinfo ENOTFOUND pypi.org'); }, async () => dead(429), async () => dead(500)]) {
    const p = await prior('spliceai tensorflow', { only: ['pypi'], fetch: boom });
    assert.equal(p.gaps.length, 1, 'otherwise charmer says nothing found when it never looked');
    assert.equal(p.gaps[0].from, 'pypi'); assert.match(render(p), /Treat this as an incomplete check/);
  }
});

test('github keeps narrowing after a rejected query instead of giving up', async () => {
  const asked = []; const f = async url => { asked.push(decodeURIComponent(new URL(url).searchParams.get('q')));
    return asked.length === 1 ? dead(422) : reply({ items: [repo('Illumina/SpliceAI', 'identify splice variants', 500)] }); };
  const p = await prior('a numpy port of spliceai with no tensorflow', { only: ['github'], fetch: f });
  assert.equal(asked.length, 2, 'a 422 on the wider query must not bury the narrower one'); assert.deepEqual(p.gaps, []);
  assert.equal(p.found.length, 1);
  const all = await prior('spliceai pytorch', { only: ['github'], fetch: async () => dead(403) });
  assert.equal(all.gaps.length, 1, 'but when every try fails, say so'); assert.match(all.gaps[0].why, /403/);
});

test('a query with no distinctive words is told so, not answered', async () => {
  let asked = 0; const p = await prior('a new one of the', { only: ['github', 'pypi'], fetch: async () => { asked++; return reply({ items: [] }); } });
  assert.equal(p.verdict, 'no-words'); assert.equal(asked, 0, 'nothing is worth asking');
  assert.match(render(p), /NOTHING TO ASK/); assert.doesNotMatch(render(p), /weak evidence/);
});

test('the line between taken and merely close by is where it is said to be', async () => {
  const two = q => prior(q, { only: ['github'], fetch: net([['search/repositories', { items: [repo('x/y', 'spliceai only', 5)] }]]) });
  assert.equal((await two('spliceai')).verdict, 'taken', 'every distinctive word matched');
  assert.equal((await two('spliceai pangolin mmsplice squirls')).verdict, 'adjacent', 'one word of four is not the same idea');
  const half = await two('spliceai pangolin'); assert.equal(half.verdict, 'nearby', 'one of two is the same territory');
  // two of three sits between the two thresholds, which is the only place a moved line shows up
  const most = await prior('spliceai pangolin mmsplice', { only: ['github'], fetch: net([['search/repositories', { items: [repo('x/y', 'spliceai and pangolin', 5)] }]]) });
  assert.equal(most.found[0].overlap.toFixed(2), '0.67'); assert.equal(most.verdict, 'taken', 'two distinctive words of three is the same idea');
});

test('a heavily used canonical project is not buried by a passing mention', async () => {
  const p = await prior('spliceai reimplementation', { only: ['github'], fetch: net([['search/repositories', { items: [
    repo('Illumina/SpliceAI', 'identify splice variants', 4000), repo('a/notes', 'spliceai reimplementation is not discussed here', 0)] }]]) });
  assert.equal(p.found.length, 2, 'both are shown either way, which is what stops a ranking bug hiding anything');
  assert.ok(p.found.every(r => r.named === 0), 'a repository path is prose, never a package name');
});

test('github is asked in words it can answer, narrowing until it finds something', async () => {
  const asked = []; const f = async url => { asked.push(decodeURIComponent(new URL(url).searchParams.get('q')));
    return reply({ items: asked.length < 2 ? [] : [repo('Illumina/SpliceAI', 'identify splice variants', 500)] }); };
  const p = await prior('a numpy port of spliceai with no tensorflow', { only: ['github'], fetch: f });
  assert.deepEqual(asked, ['spliceai port', 'spliceai'], 'it drops the ordinary words, narrows, and never asks the same thing twice');
  assert.equal(p.found.length, 1, 'it stops at the first try that answers');
});

test('published work counts the same as code', async () => {
  const p = await prior('spliceai benchmark', { only: ['openalex'], fetch: net([['openalex', { results: [{ title: 'Benchmarking SpliceAI', publication_year: 2021, doi: 'https://doi.org/10.1/x', cited_by_count: 90 }] }]]) });
  assert.equal(p.verdict, 'taken'); assert.match(render(p), /Benchmarking SpliceAI/); assert.match(render(p), /90 citations/);
});
