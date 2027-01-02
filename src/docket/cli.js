// charmer docket: the commands. Everything that needs a signature comes out as an instruction for a
// wallet to sign. Charmer never sees a key.
import fs from 'node:fs'; import * as D from './docket.js'; import { call, isAddress } from '../solana/rpc.js'; import { b58 } from '../solana/sealed.js'; import { rng } from '../svm/bytes.js';
const ABC = '123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz';
export function unb58(s, what = 'an address') { if (!isAddress(s ?? '')) throw new Error(`${what} is a Solana address. Got ${s ?? 'nothing'}`); let n = 0n; for (const c of s) n = n * 58n + BigInt(ABC.indexOf(c)); const h = n.toString(16), z = /^1*/.exec(s)[0].length, b = Buffer.concat([Buffer.alloc(z), n ? Buffer.from(h.length % 2 ? '0' + h : h, 'hex') : Buffer.alloc(0)]); if (b.length !== 32) throw new Error(`${what} is not 32 bytes: ${s}`); return b; }
export const HELP = `charmer docket: a public record of what a study promised and what it found, kept by one Rattle program on Solana.

  plan       --recall 0.9 --stray 0.05 --confidence 95 --look 150/300 --look 150/300
             work out a rule that keeps its promise over every planned look
  seal       calls|labels --items ITEMS.txt --yes YES.txt --out OPENING.json
             seal one side's answers. Publish the hash, keep the file secret
  open       the plan's options, and --program ID --sponsor KEY --assessor KEY --protocol FILE --due SLOT
  commit     --program ID --sponsor KEY --assessor KEY --study KEY --calls HASH --labels HASH
  judge      --program ID --study KEY --calls OPENING.json --labels OPENING.json
  lapse      --program ID --study KEY
             each writes one instruction, as JSON, for a wallet to sign and send
  read       STUDY            a study's record, read off the chain, with its statistic worked out again
  list       --program ID --sponsor KEY      every study a sponsor has opened, whatever came of it
  rehearse   [the plan's options] [--truth 0.96/0.02] [--seed N]     a whole study, in Charmer's own machine
  program    --out DIR        the program itself: source, compiled file and its hash`;
function flags(a) { const f = { _: [], look: [] }; for (let i = 0; i < a.length; i++) { if (!a[i].startsWith('--')) { f._.push(a[i]); continue; } const k = a[i].slice(2); if (k === 'json') { f.json = true; continue; } if (a[i + 1] === undefined) throw new Error(`--${k} needs a value`); if (k === 'look') f.look.push(a[++i]); else f[k] = a[++i]; } return f; }
const planOf = f => D.plan({ recall: f.recall, stray: f.stray, confidence: f.confidence, looks: f.look.length ? f.look : ['150/300', '150/300', '200/400'] });
const wire = ix => JSON.stringify({ programId: b58(ix.program), keys: ix.metas.map(m => ({ pubkey: b58(m.key), isSigner: m.signer, isWritable: m.writable })), data: ix.data.toString('base64') }, null, 2);
const opening = (file, kind) => { const o = JSON.parse(fs.readFileSync(file, 'utf8')); if (o.kind !== kind || !/^[0-9a-f]+$/.test(o.opening ?? '')) throw new Error(`${file} is not a sealed file of ${kind}`); if (D.sha(Buffer.from(o.opening, 'hex')).toString('hex') !== o.hash) throw new Error(`${file} has been changed since it was sealed`); return o.opening; };
const account = async (k, o) => { const r = await call('getAccountInfo', [k, { encoding: 'base64', commitment: 'finalized' }], o); if (!r?.value) throw new Error(`there is no account at ${k}`); return { owner: r.value.owner, data: Buffer.from(r.value.data[0], 'base64') }; };
const plain = s => ({ ...s, sponsor: b58(s.sponsor), assessor: b58(s.assessor), protocol: s.protocol.toString('hex'), calls: s.calls.toString('hex'), labels: s.labels.toString('hex'), audit: D.audit(s) });
/** Plays a whole study. Gives the story as lines. */
export function rehearse(p, truth, seed = 1) {
  const L = new D.Rehearsal(), r = rng(seed), I = D.instruction, proto = D.sha('a rehearsal'), st = L.study(proto), out = [], say = (w, x) => out.push(`  ${w.padEnd(11)}${x}`), must = (x, w) => { if (!x.ok) throw new Error(`the rehearsal failed at ${w}: ${x.error}`); return x; };
  say('open', `${must(L.send(I.open(L.program, L.sponsor, L.assessor, proto, p, 100000)), 'open').run.steps.toLocaleString('en-US')} steps. The rule and ${p.looks.length} look${p.looks.length > 1 ? 's' : ''} are fixed`);
  for (let k = 0; k < p.looks.length; k++) { L.bank.slot += 100; const l = p.looks[k], lab = [...Array(l.positives).fill(true), ...Array(l.negatives).fill(false)]; for (let i = lab.length - 1; i > 0; i--) { const j = r.int(i + 1); [lab[i], lab[j]] = [lab[j], lab[i]]; } const cal = lab.map(x => r() < (x ? truth.recall : truth.stray)), C = D.seal('calls', cal), B = D.seal('labels', lab);
    must(L.send(I.commit(L.program, L.sponsor, L.assessor, st, C.hash, B.hash)), 'commit'); say(`look ${k + 1}`, `both sides seal ${lab.length} answers`);
    const best = D.seal('calls', lab, Buffer.from(C.opening, 'hex').subarray(1, 32)), cheat = L.send(I.judge(L.program, st, best.opening, B.opening)); if (!cal.every((x, i) => x === lab[i])) say('', `the sponsor now sees the labels and sends perfect calls instead: ${cheat.ok ? 'TAKEN' : `refused, ${cheat.error}`}`);
    const j = must(L.send(I.judge(L.program, st, C.opening, B.opening)), 'judge'), s = L.read(proto); say('', `the program counts ${s.hits} of ${s.hits + s.misses} caught, ${s.strays} of ${s.strays + s.clean} flagged wrongly, in ${j.run.steps.toLocaleString('en-US')} steps: ${s.state === 'open' ? 'not shown yet, on to the next look' : s.state}`);
    const again = L.send(I.judge(L.program, st, C.opening, B.opening)); say('', `judged a second time: ${again.ok ? 'TAKEN' : `refused, ${again.error}`}`); if (s.state !== 'open') break; }
  return { text: out.join('\n'), study: L.read(proto) };
}
/** Runs one command. Gives { text, code }. o.fetch and o.rpc reach the node. */
export async function main(argv, o = {}) {
  const [cmd, ...a] = argv; if (!cmd || cmd === 'help' || cmd === '--help') return { text: HELP, code: 0 }; const f = flags(a), I = D.instruction, json = x => JSON.stringify(x, (k, v) => (typeof v === 'bigint' ? String(v) : v), 2), prog = () => unb58(f.program, '--program');
  switch (cmd) {
    case 'plan': { const p = planOf(f); return { text: f.json ? json(p) : D.renderPlan(p), code: 0 }; }
    case 'seal': { const kind = f._[0]; if (!['calls', 'labels'].includes(kind)) throw new Error('say which side this is: charmer docket seal calls, or charmer docket seal labels'); if (!f.items || !f.yes || !f.out) throw new Error('give --items, --yes and --out'); if (fs.existsSync(f.out)) throw new Error(`${f.out} is already there. An opening that is lost or replaced can never be judged, so choose another name`); const s = D.seal(kind, D.answers(fs.readFileSync(f.items, 'utf8'), fs.readFileSync(f.yes, 'utf8'))); fs.writeFileSync(f.out, JSON.stringify(s, null, 2) + '\n', { mode: 0o600 }); return { text: f.json ? json({ hash: s.hash, items: s.items }) : `SEALED  ${s.items} ${kind}\n\n  ${s.hash}\n\nThat hash can be public now. ${f.out} must stay secret until both hashes are on chain, and must not be lost: without it the look can never be judged.`, code: 0 }; }
    case 'open': { const p = planOf(f), due = Number(f.due); if (!f.protocol) throw new Error('give the protocol document with --protocol FILE'); if (!Number.isSafeInteger(due) || due < 1) throw new Error('--due is the last slot the study may be judged in'); const ix = I.open(prog(), unb58(f.sponsor, '--sponsor'), unb58(f.assessor, '--assessor'), D.sha(fs.readFileSync(f.protocol)), p, due); return { text: wire(ix), code: 0 }; }
    case 'commit': return { text: wire(I.commit(prog(), unb58(f.sponsor, '--sponsor'), unb58(f.assessor, '--assessor'), unb58(f.study, '--study'), f.calls ?? '', f.labels ?? '')), code: 0 };
    case 'judge': { if (!f.calls || !f.labels) throw new Error('give both openings, with --calls and --labels'); return { text: wire(I.judge(prog(), unb58(f.study, '--study'), opening(f.calls, 'calls'), opening(f.labels, 'labels'))), code: 0 }; }
    case 'lapse': return { text: wire(I.lapse(prog(), unb58(f.study, '--study'))), code: 0 };
    case 'read': { unb58(f._[0], 'a study'); const x = await account(f._[0], o), s = D.decode(x.data), now = Number(await call('getSlot', [{ commitment: 'finalized' }], o)); return { text: f.json ? json({ ...plain(s), program: x.owner }) : `${D.render(s, b58, now)}\n  program    ${x.owner}\n\nThis record is as good as that program. To check it: charmer sealed ${x.owner} --elf docket.so`, code: s.state === 'passed' ? 0 : 1 }; }
    case 'list': { prog(); unb58(f.sponsor, '--sponsor'); const r = await call('getProgramAccounts', [f.program, { encoding: 'base64', commitment: 'finalized', filters: [{ memcmp: { offset: 0, bytes: b58(D.MARK) } }, { memcmp: { offset: 8, bytes: f.sponsor } }] }], o), all = r.map(x => ({ study: x.pubkey, ...D.decode(Buffer.from(x.account.data[0], 'base64')) })).sort((x, y) => x.openedAt - y.openedAt), count = k => all.filter(s => s.state === k).length;
      return { text: f.json ? json(all.map(s => ({ study: s.study, ...plain(s) }))) : all.length ? [`${all.length} stud${all.length === 1 ? 'y' : 'ies'} opened by ${f.sponsor}: ${['passed', 'failed', 'lapsed', 'open', 'committed'].filter(count).map(k => `${count(k)} ${k}`).join(', ')}`, '', ...all.map(s => `  ${s.state.padEnd(10)}${s.study}  opened ${s.openedAt}, ${s.hits}/${s.hits + s.misses} caught, ${s.strays}/${s.strays + s.clean} wrong`), '', 'This is every study under this key. It cannot show studies opened under another.'].join('\n') : `No study on this docket was opened by ${f.sponsor}.`, code: 0 }; }
    case 'rehearse': { const p = planOf(f), m = /^(0?\.\d+|1|0)\/(0?\.\d+|0|1)$/.exec(f.truth ?? '0.97/0.015'); if (!m) throw new Error('--truth is RECALL/STRAY, such as 0.96/0.02'); const r = rehearse(p, { recall: Number(m[1]), stray: Number(m[2]) }, Number(f.seed ?? 1)); return { text: f.json ? json(plain(r.study)) : `${D.renderPlan(p)}\n\nA REHEARSAL  in Charmer's own sBPF machine, nothing sent\n\n${r.text}\n\n${D.render(r.study)}`, code: 0 }; }
    case 'program': { const dir = f.out ?? '.'; fs.mkdirSync(dir, { recursive: true }); for (const n of ['docket.rt', 'docket.so', 'docket.json']) fs.copyFileSync(new URL(n, import.meta.url), `${dir}/${n}`); return { text: `Wrote docket.rt, docket.so and docket.json to ${dir}\n\n  sha256 of docket.so  ${D.sha(fs.readFileSync(D.FILE)).toString('hex')}\n\nDeploy it once, then give up its upgrade authority (solana program set-upgrade-authority ID --final).\nUntil then whoever holds that key can rewrite every rule in it.`, code: 0 }; }
    default: throw new Error(`there is no charmer docket ${cmd}. Try charmer docket help`);
  }
}
