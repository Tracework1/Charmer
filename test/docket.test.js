import test from 'node:test'; import assert from 'node:assert/strict'; import fs from 'node:fs'; import os from 'node:os'; import path from 'node:path'; import { spawnSync } from 'node:child_process'; import { fileURLToPath } from 'node:url';
import * as D from '../src/docket/docket.js'; import { life, PEOPLE } from '../src/docket/attack.js'; import { main, unb58, rehearse } from '../src/docket/cli.js'; import { b58 } from '../src/solana/sealed.js';
import { Bank, onCurve, findAddress, SYSTEM } from '../src/svm/world.js'; import { Program } from '../src/svm/vm.js'; import { readElf } from '../src/svm/elf.js'; import { check, rng, mutants } from '../src/svm/bytes.js'; import { verify, decodeAll } from '../src/svm/isa.js';
const PLAIN = fileURLToPath(new URL('./fixtures/docket.plain.so', import.meta.url)), bin = fileURLToPath(new URL('../bin/charmer.js', import.meta.url)), PID = Buffer.alloc(32, 0x0d), SO = fs.readFileSync(D.FILE), prog = new Program(readElf(SO));
const bank = () => { const b = new Bank({ slot: 100 }); b.set({ key: SYSTEM, lamports: 1n, executable: true }); for (const key of PEOPLE) b.set({ key, lamports: 10n ** 10n }); return b; };
const play = (L, swap) => { const b = bank(), got = L.steps.map(s => { if (s.slot) b.slot = s.slot; const x = b.send(prog, PID, s.ix.data, s.ix.metas, { swap, budget: 80000 }); return x.ok ? 'ok' : D.ERRORS[Number(x.code)] ?? x.why; }); return { b, got, study: b.get(L.study) }; };

test('program addresses: off the curve, with the highest bump', () => {
  assert.equal(onCurve(Buffer.from('5866666666666666666666666666666666666666666666666666666666666666', 'hex')), true, 'the base point'); const f = findAddress([Buffer.from('study'), PEOPLE[0]], PID); assert.equal(onCurve(f.address), false); assert.ok(f.bump <= 255 && f.bump > 200);
});

test('a plan keeps its promise over all its looks, and the textbook statistic does not', () => {
  const p = D.plan({ looks: ['150/300', '150/300', '200/400'] }); assert.equal(p.z2, 47500); assert.ok(p.textbook.recall > 0.04 || p.textbook.stray > 0.04); assert.ok(p.exact.recall <= 0.025 && p.exact.stray <= 0.025);
  const r = rng(8), N = 30000; let ever = 0; for (let i = 0; i < N; i++) { let k = 0, n = 0; for (const l of p.looks) { for (let j = 0; j < l.positives; j++) if (r() < 0.9) k++; n += l.positives; if (k * 10000 >= 9000 * n && (k * 10000 - 9000 * n) ** 2 * 10000 >= p.z2 * 9000 * 1000 * n) { ever++; break; } } } assert.ok(Math.abs(ever / N - p.exact.recall) < 0.004, `simulated ${ever / N}, exact ${p.exact.recall}`);
  assert.equal(D.plan({ looks: ['500/1000'] }).looks.length, 1); assert.throws(() => D.plan({ looks: [] }), /one to 4/); assert.throws(() => D.plan({ looks: ['2000/2000'] }), /at most 3000/); assert.throws(() => D.plan({ looks: ['x'] }), /POSITIVES\/NEGATIVES/); assert.throws(() => D.plan({ recall: 1, looks: ['5/5'] }), /below 1/);
});

test('sealing: the hash hides and binds, and each side has its own tag', () => {
  const a = D.seal('calls', [true, false, true]), b = D.seal('calls', [true, false, true]); assert.notEqual(a.hash, b.hash, 'the salt differs'); assert.equal(Buffer.from(a.opening, 'hex').length, 33); assert.equal(Buffer.from(a.opening, 'hex')[32], 0b101); assert.notEqual(D.seal('labels', [true], Buffer.alloc(31)).hash, D.seal('calls', [true], Buffer.alloc(31)).hash);
  assert.deepEqual(D.answers('a\nb\n# note\nc\n', 'c\na\n'), [true, false, true]); assert.throws(() => D.answers('a\na', ''), /listed twice/); assert.throws(() => D.answers('a', 'z'), /not one of the items/);
});

test('the docket program keeps its contracts, and both builds agree', () => {
  const c = check({ source: fs.readFileSync(D.SOURCE, 'utf8'), shipped: SO, plain: fs.readFileSync(PLAIN), idl: JSON.parse(fs.readFileSync(D.FILE.replace(/so$/, 'json'), 'utf8')) }, { ms: 2500 }); assert.deepEqual(c.functions.map(f => `${f.name} ${f.status}`), ['at_least holds', 'at_most holds', 'ones holds', 'room holds', 'settle holds']); for (const f of c.functions) assert.deepEqual(f.wrong.silent, [], f.name); assert.equal(c.entry.differ.length, 0); assert.deepEqual(verify(decodeAll(readElf(SO).text)), []);
});

test('honest and hostile lives: every cheat is refused by name, and the counts are right', () => {
  const r = rng(5), ends = {}, moves = new Set(); let tried = 0;
  for (let i = 0; i < 250; i++) { const L = life(PID, r), { got, study } = play(L); L.steps.forEach((s, j) => { moves.add(s.move); tried++; if (s.want) assert.equal(got[j], s.want, s.move); else assert.notEqual(got[j], 'ok', s.move); }); const s = D.decode(study.data); assert.equal(s.state, L.end); ends[L.end] = (ends[L.end] ?? 0) + 1; if (L.hits !== undefined) assert.deepEqual([s.hits, s.misses, s.strays, s.clean], [L.hits, L.misses, L.strays, L.clean]); }
  assert.ok(tried > 2000); assert.ok(moves.size >= 50, `${moves.size} kinds of move`); for (const e of ['passed', 'failed', 'lapsed', 'open']) assert.ok(ends[e] > 5, e);
});

test('the attacks would notice a wrong docket: changed rules are caught', () => {
  const r = rng(77), lives = Array.from({ length: 60 }, () => life(PID, r, { size: 12 })), base = lives.map(L => { const x = play(L); return x.got.join() + x.study.data.toString('hex'); }), at = n => prog.at(n), next = pc => Math.min(...prog.functions.map(f => f.pc).filter(p => p > pc));
  for (const [name, least] of [['lapse', 1], ['commit', 0.85]]) { const ms = mutants(prog.code, at(name), next(at(name))); const caught = ms.filter(m => lives.some((L, i) => { let x; try { x = play(L, new Map([[m.pc, m.now]])); } catch { return true; } return x.got.join() + x.study.data.toString('hex') !== base[i]; })).length; assert.ok(caught / ms.length >= least, `${name}: ${caught} of ${ms.length}`); }
});

test('the audit reads a weak statistic off the record', () => {
  const L = new D.Rehearsal(), proto = D.sha('weak'), looks = Array(4).fill({ positives: 60, negatives: 90 }); assert.equal(L.send(D.instruction.open(L.program, L.sponsor, L.assessor, proto, { recall: 9000, stray: 500, z2: 27055, looks }, 900)).ok, true); const s = L.read(proto), a = D.audit(s); assert.equal(a.confidence, null); assert.ok(a.worst > 0.05); assert.match(D.render(s), /weaker than 90% confidence/); assert.match(D.render(s, undefined, 901), /anyone may mark it lapsed/); assert.throws(() => D.decode(Buffer.alloc(400)), /not a study/);
});

test('the commands: seal, open, commit, judge, read, list, with a stand-in node', async () => {
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), 'charmer-docket-')), f = n => path.join(dir, n), K = { p: b58(PID), s: b58(PEOPLE[0]), a: b58(PEOPLE[1]) };
  try {
    assert.ok(unb58(K.p).equals(PID)); assert.throws(() => unb58('nope'), /Solana address/); fs.writeFileSync(f('items.txt'), 'v1\nv2\nv3\nv4\n'); fs.writeFileSync(f('yes.txt'), 'v1\nv2\n'); fs.writeFileSync(f('protocol.md'), 'we will test it');
    for (const k of ['calls', 'labels']) assert.match((await main(['seal', k, '--items', f('items.txt'), '--yes', f('yes.txt'), '--out', f(`${k}.json`)])).text, /^SEALED {2}4/); await assert.rejects(main(['seal', 'calls', '--items', f('items.txt'), '--yes', f('yes.txt'), '--out', f('calls.json')]), /already there/);
    const ix = t => { const j = JSON.parse(t); return { program: unb58(j.programId), data: Buffer.from(j.data, 'base64'), metas: j.keys.map(k => ({ key: unb58(k.pubkey), signer: k.isSigner, writable: k.isWritable })) }; }, b = bank(), send = async a => { const i = ix((await main(a)).text), x = b.send(prog, i.program, i.data, i.metas); assert.equal(x.ok, true, `${a[0]}: ${x.why}`); return i; }, hash = k => JSON.parse(fs.readFileSync(f(`${k}.json`), 'utf8')).hash;
    const o = await send(['open', '--program', K.p, '--sponsor', K.s, '--assessor', K.a, '--protocol', f('protocol.md'), '--due', '900', '--look', '2/2']), st = b58(o.metas[2].key); await send(['commit', '--program', K.p, '--sponsor', K.s, '--assessor', K.a, '--study', st, '--calls', hash('calls'), '--labels', hash('labels')]); await send(['judge', '--program', K.p, '--study', st, '--calls', f('calls.json'), '--labels', f('labels.json')]);
    const acct = k => { const a = b.get(k); return { owner: b58(a.owner), data: [a.data.toString('base64'), 'base64'] }; }, fetch = async (u, q) => { const { method, params } = JSON.parse(q.body); return { ok: true, status: 200, json: async () => ({ result: method === 'getSlot' ? 950 : method === 'getAccountInfo' ? { value: acct(unb58(params[0])) } : [{ pubkey: st, account: acct(unb58(st)) }] }) }; };
    const read = await main(['read', st], { fetch }); assert.match(read.text, /^FAILED {2}1 of 1/, 'four items show nothing, however right they are'); assert.match(read.text, /2 of 2 caught/); assert.equal(read.code, 1); assert.match((await main(['list', '--program', K.p, '--sponsor', K.s], { fetch })).text, /1 study opened by .*: 1 failed/);
    const t = JSON.parse(fs.readFileSync(f('calls.json'), 'utf8')); t.opening = t.opening.slice(0, -2) + 'ff'; fs.writeFileSync(f('bad.json'), JSON.stringify(t)); await assert.rejects(main(['judge', '--program', K.p, '--study', st, '--calls', f('bad.json'), '--labels', f('labels.json')]), /changed since it was sealed/);
    const p = spawnSync(process.execPath, [bin, 'docket', 'program', '--out', f('out')], { encoding: 'utf8' }); assert.equal(p.status, 0, p.stderr); assert.ok(fs.readFileSync(f('out/docket.so')).equals(SO)); assert.equal(spawnSync(process.execPath, [bin, 'docket', 'nonsense'], { encoding: 'utf8' }).status, 2);
  } finally { fs.rmSync(dir, { recursive: true, force: true }); }
});

test('a rehearsal tells the story, cheats included', () => { const r = rehearse(D.plan({ looks: ['150/300', '150/300'] }), { recall: 0.95, stray: 0.02 }, 3); assert.match(r.text, /refused, WrongOpening/); assert.match(r.text, /judged a second time: refused, WrongState/); assert.ok(['passed', 'failed'].includes(r.study.state)); });
