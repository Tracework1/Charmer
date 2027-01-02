#!/usr/bin/env node
import fs from 'node:fs'; import { spawn } from 'node:child_process';
import { diagnose, render } from '../src/diagnostics.js'; import { explain } from '../src/explain.js'; import { TOPICS } from '../src/topics.js'; import { scaffold } from '../src/scaffold.js';
import { audit, report } from '../src/engine/index.js'; import { crateOf } from '../src/crate.js';
const HELP = `charmer: a buddy for the Rattle language

  charmer live [FOLDER]         a small window beside your editor. It checks on every save and
                                shows one thing at a time, with buttons that you, Skydive or
                                Claude in Chrome can press
  charmer next FILE.rt [NAME]   the one thing to do next
  charmer setup [APP]           connect Charmer to codex, claude or skydive
  charmer audit FILE.rt [NAME]  run the code, hunt for inputs that break it, score its
                                contracts and work out loop invariants
  charmer hunt FILE.rt [NAME]   only the hunt, with a trace of each failure
  charmer contract FILE.rt [NAME]
                                what the contract really allows: an answer it shouldn't
                                accept, or a proof that it accepts only one
  charmer diff OLD NEW          what an edit did to the contracts, by meaning and not by text
  charmer diff --base REF       the same for a git branch. Exits with 1 if one got weaker
  charmer screen FILE.screen    run an analysis pipeline against its contract: does it still catch
                                what is known to be real, and how much does it flag to do it
                                --save FILE keeps this run, --against FILE compares with a kept one
  charmer solana FILE            a Rattle file on its way to Solana (what its contract lets through,
                                since the compiler sets contracts aside), or an Anchor .rs file
                                (patterns that have cost people money)
  charmer bytes FILE.rt         hold the contracts against the compiled Solana program itself. Runs
                                the sBPF bytes in Charmer's own machine: does every ensures hold for
                                what they return, would the contract notice one wrong instruction,
                                and does the shipped build match the plain one at the entrypoint
                                --so FILE.so is the file you will deploy, --plain an unoptimised one
  charmer reach FILE.rt         take the compiled bytes to the machine the Solana proofs trust: writes
                                them as a value of svm-antt's sBPF model and has AnTT's kernel run it.
                                --svm DIR is your svm-antt checkout, --out DIR keeps the AnTT module
  charmer duel                  set Charmer's sBPF machine against svm-antt's, the one the Solana proofs
                                trust: random programs run on both, AnTT's kernel as referee.
                                --programs N (1000), --seed N, --svm DIR
                                --real sets it against the real Solana VM instead (pip install solders)
  charmer twin OLD NEW --idl F  an old Solana program and its new version, on the real Solana VM, sent the same
                                transactions. Finds the first one where they part. Learns how to use the
                                program by itself. charmer twin token is the demo; charmer twin help
  charmer docket                a public record of what a study promised and what it found, kept by a
                                Rattle program on Solana. charmer docket help lists its commands
  charmer prereg                write a pre-registered bar for a screen or a trial as a Rattle program
                                for Solana: --recall 0.9 --stray 0.05 --confidence 95 --out DIR.
                                Compiles it, checks its bytes, and prints the hash to publish
  charmer verdict BAR.so        judge counts with a compiled bar: --hits --misses --strays --clean
  charmer sealed PROGRAM        is the program on chain the file that was checked (--elf FILE.so),
                                and can anyone still replace it
  charmer svm FILE.so           what a program file is: version, syscalls, whether a loader takes it.
                                --asm lists its instructions
  charmer token MINT            what a Solana token's own rules still let its makers do:
                                mint more, freeze accounts, take fees. "charmer" names Charmer's
  charmer holder WALLET [MINT]  how much of a token a wallet holds (Charmer's by default)
  charmer prior "WHAT YOU ARE ABOUT TO BUILD"
                                asks GitHub, PyPI and the literature whether it already exists,
                                before you write it
  charmer prove FILE.rt [NAME]  write the proof, and have Anthropic's proof checker (antt)
                                check it. --antt PATH says where that is, and --out DIR
                                keeps the proof
  charmer explain FILE.rt...    what the code does and promises, in plain English
  charmer why [LOG]             explain compiler errors, from a file or a pipe
  charmer check -- COMMAND...   run your build, and explain it if it fails
  charmer learn [TOPIC]         short lessons: ${Object.keys(TOPICS).join(', ')}
  charmer new DIR               start a small crate with a contract and a proof
  charmer mcp                   serve the same tools over MCP, for Codex, Claude and others

  --json    machine-readable output, for next, audit, hunt, contract, diff, prove, explain and why
  --seed N  try different inputs
  --short   leave out the "why" lines

  --port N, --no-open   for live

Examples:
  charmer live examples/bank
  charmer audit examples/bank/src/lib.rt
  bazel build //my:crate 2>&1 | charmer why
  charmer check -- bazel run //my:crate.dev`;
const argv = process.argv.slice(2); const split = argv.indexOf('--'); const own = split < 0 ? argv : argv.slice(0, split);
const si = own.indexOf('--seed'); const seed = si < 0 ? undefined : +own.splice(si, 2)[1];
const take = n => { const i = own.indexOf(n); if (i < 0) return undefined; const v = own.splice(i, 2)[1]; if (!v) { console.error(`${n} needs a path`); process.exit(2); } return v; }; const anttAt = take('--antt'), outDir = take('--out'), baseRef = take('--base'), against = take('--against'), soAt = take('--so'), plainAt = take('--plain'), rattlecAt = take('--rattlec'), elfAt = take('--elf'), svmAt = take('--svm'), programsN = take('--programs'), recallAt = take('--recall'), strayAt = take('--stray'), confAt = take('--confidence'), nameAt = take('--name'), hitsN = take('--hits'), missesN = take('--misses'), straysN = take('--strays'), cleanN = take('--clean'), saveAt = take('--save');
const portAt = take('--port'); const json = own.includes('--json'), noOpen = own.includes('--no-open'), doIt = own.includes('--run'), short = own.includes('--short'); const [cmd, ...rest] = own.filter(a => a !== '--json' && !['--short', '--no-open', '--run'].includes(a));
const fail = (s, code = 2) => { console.error(s); process.exit(code); };
const read = f => { try { return fs.readFileSync(f, 'utf8'); } catch (e) { fail(f === 0 ? 'Nothing was piped in.' : `can't read ${f}: ${e.code}`); } };
const plain = list => list.map(({ rule, goals, ...d }) => ({ ...d, rule: rule && { id: rule.id, title: rule.title, why: rule.why, fix: rule.fix, see: rule.see, rust: rule.rust }, goals: goals.map(g => ({ name: g.name, line: g.line, claim: g.claim, title: g.about?.title, fix: g.about?.fix })) }));
switch (cmd) {
  case 'live': {
    const { Live, serveLive, openPage } = await import('../src/live.js'); const port = portAt === undefined ? 4747 : +portAt; if (!Number.isInteger(port) || port < 0 || port > 65535) fail('--port takes a number up to 65535'); let live; try { live = new Live(rest[0] ?? '.'); } catch (e) { fail(e.code === 'ENOENT' ? `There is no ${rest[0]}` : e.message); }
    const url = await serveLive(live, port).catch(e => fail(`Can't open the window: ${e.message}`)); console.log(`Charmer is watching ${live.dir}\n${url}\n\nKeep that page beside your editor. Ctrl+C stops it.`); if (!noOpen) openPage(url); const stop = () => { live.close(); process.exit(0); }; process.on('SIGINT', stop); process.on('SIGTERM', stop); break; }
  case 'next': {
    if (!rest[0]) fail('Which file? For example: charmer next src/lib.rt'); read(rest[0]); const { steps, answers, render: say } = await import('../src/next.js'); const c = crateOf(rest[0]); let base; if (baseRef) { try { base = (await import('../src/git.js')).before(rest[0], baseRef); } catch (e) { fail(e.message); } }
    let r; try { r = steps(c.files, c.main, { crate: c.crate, answers: answers(c.root), only: rest[1], seed, show: rest[0], base }); } catch (e) { fail(e.message, 3); } if (rest[1] && !r.rows.length) fail(`No function called ${rest[1]} in ${rest[0]}.`); console.log(json ? JSON.stringify(r, null, 2) : say(r)); process.exitCode = r.cards.length ? 1 : 0; break; }
  case 'setup': { const { setup } = await import('../src/setup.js'); try { process.exitCode = setup(rest[0], doIt); } catch (e) { fail(e.message); } break; }
  case 'audit': case 'hunt': {
    if (!rest[0]) fail(`Which file? For example: charmer ${cmd} src/lib.rt`); if (seed !== undefined && !Number.isFinite(seed)) fail('--seed takes a number'); read(rest[0]); const c = crateOf(rest[0]); const a = audit(c.files, c.main, { only: rest[1], crate: c.crate, seed, shallow: cmd === 'hunt' });
    if (rest[1] && !a.functions.length) fail(`No function called ${rest[1]} in ${rest[0]}.`); if (cmd === 'hunt') for (const f of a.functions) { delete f.contract; delete f.loops; }
    console.log(json ? JSON.stringify(a, null, 2) : report(a, { trace: cmd === 'hunt' })); process.exitCode = a.functions.some(f => f.status === 'broken') ? 1 : 0; break; }
  case 'contract': case 'diff': {
    const { review, diff, renderReview, renderDiff, hurts } = await import('../src/contract.js'); const { findAntt } = await import('../src/prover.js'); const found = findAntt(anttAt); if (anttAt && found.why) fail(found.why); const antt = found.why ? null : found;
    if (cmd === 'contract') { if (!rest[0]) fail('Which file? For example: charmer contract src/lib.rt'); read(rest[0]); const c = crateOf(rest[0]); let r; try { r = review(c.files, c.main, { only: rest[1], antt, seed }); } catch (e) { fail(e.message, 3); } if (rest[1] && !r.length) fail(`No function called ${rest[1]} in ${rest[0]}.`); console.log(json ? JSON.stringify(r, null, 2) : renderReview(r, { short, antt })); process.exitCode = r.some(x => ['broken', 'empty'].includes(x.status)) ? 1 : 0; break; }
    let jobs; try { if (baseRef) { const { changes } = await import('../src/git.js'); jobs = changes(baseRef); } else { if (rest.length !== 2) fail('Compare what? For example: charmer diff --base main, or charmer diff old/src/lib.rt new/src/lib.rt'); rest.forEach(read); const a = crateOf(rest[0]), b = crateOf(rest[1]); const files = { ...a.files }; if (a.main !== b.main) { files[b.main] = files[a.main]; delete files[a.main]; } jobs = [{ file: rest[1], main: b.main, before: files, after: b.files }]; } } catch (e) { fail(e.message); }
    const all = jobs.map(j => { try { if (!j.after) return { file: j.file, functions: [{ name: 'the whole file', line: null, status: 'gone', findings: [], had: 1 }], same: 0, body: 0 }; return { file: j.file, ...diff(j.before ?? { [j.main]: '' }, j.after, j.main, { antt, seed }) }; } catch (e) { return { file: j.file, functions: [{ name: 'the whole file', line: null, status: 'unknown', findings: [], why: e.message }], same: 0, body: 0 }; } });
    console.log(json ? JSON.stringify(all, null, 2) : all.length ? all.map(d => `${d.file}\n\n${renderDiff(d, { antt })}`).join('\n\n') : 'No Rattle contracts or specs changed.'); process.exitCode = all.some(d => d.functions.some(hurts)) ? 1 : 0; break; }
  case 'screen': {
    if (!rest[0]) fail('Which screen? For example: charmer screen screens/abca4.screen');
    const path = await import('node:path'); const { parse } = await import('../src/guard/spec.js'); const { run } = await import('../src/guard/run.js');
    const { compare } = await import('../src/guard/compare.js'); const { renderReview, renderDiff } = await import('../src/guard/render.js');
    const text = read(rest[0]); const root = path.dirname(path.resolve(rest[0]));
    let spec; try { spec = parse(text, rest[0]); } catch (e) { fail(`${rest[0]}, ${e.message}`); }
    let r; try { r = run(spec, root); } catch (e) { fail(e.message, 3); }
    if (saveAt) fs.writeFileSync(saveAt, JSON.stringify({ spec: spec.name, at: new Date().toISOString(), run: r }, null, 2));
    if (!against) { console.log(json ? JSON.stringify(r, null, 2) : renderReview(r, { long: !short })); process.exitCode = ['broken', 'empty', 'not-enough'].includes(r.status) ? 1 : 0; break; }
    let was; try { was = JSON.parse(read(against)).run; } catch (e) { fail(`can't read the kept run at ${against}: ${e.message}`); }
    if (!was?.size || !was?.at?.flagged) fail(`${against} is not a kept run. Make one with: charmer screen ${rest[0]} --save ${against}`);
    if (was.status === 'not-enough' || r.status === 'not-enough') fail('One of the two runs had too little evidence for a verdict, so there is nothing to compare.');
    const d = compare(was, r); const { hurts } = await import('../src/guard/compare.js');
    console.log(json ? JSON.stringify({ now: r, diff: d }, null, 2) : `${renderDiff(d, spec.name)}\n\n${renderReview(r, { long: !short })}`);
    process.exitCode = hurts(d) || ['broken', 'empty'].includes(r.status) ? 1 : 0; break; }
  case 'bytes': {
    if (!rest[0]) fail('Which file? For example: charmer bytes src/lib.rt');
    const B = await import('../src/svm/bytes.js'); const source = read(rest[0]); let g;
    try {
      const given = soAt ? fs.readFileSync(soAt) : null, rc = B.findRattlec(rattlecAt);
      if (rc) { const b = B.build(rest[0], rc); g = { source, shipped: b.shipped, plain: b.plain, idl: b.idl, given }; }
      else if (given) { const j = `${soAt}.json`, alt = soAt.replace(/\.so$/, '.json'); g = { source, shipped: given, plain: plainAt ? fs.readFileSync(plainAt) : null, idl: [j, alt].filter(f => fs.existsSync(f)).map(f => JSON.parse(fs.readFileSync(f, 'utf8')))[0] ?? null }; }
      else fail(B.HOW, 3);
    } catch (e) { fail(e.message, 3); }
    let r; try { r = B.check(g, { seed, only: rest[1] }); } catch (e) { fail(e.message, 3); }
    console.log(json ? JSON.stringify(r, (k, v) => (typeof v === 'bigint' ? String(v) : v), 2) : B.render(r, rest[0], { short })); process.exitCode = r.ok ? 0 : 1; break; }
  case 'reach': {
    if (!rest[0]) fail('Which file? For example: charmer reach src/lib.rt');
    const R = await import('../src/svm/reach.js'), B = await import('../src/svm/bytes.js'), { findAntt } = await import('../src/prover.js'); const source = read(rest[0]); let m, v = null;
    try { const rc = B.findRattlec(rattlecAt), plain = plainAt ? fs.readFileSync(plainAt) : rc ? B.build(rest[0], rc).plain : null; if (!plain) fail(B.HOW.replace('charmer bytes needs a compiled program', 'charmer reach needs the program compiled without the optimiser (--plain FILE.so)'), 3); m = R.module_({ source, plain }, { seed }); } catch (e) { fail(e.message, 3); }
    if (!m.cases.length) { console.log(R.render(m, null, rest[0])); process.exitCode = 3; break; }
    const antt = findAntt(anttAt), svm = svmAt ?? process.env.SVM_ANTT;
    if (antt.why || !svm) { if (outDir) { fs.mkdirSync(`${outDir}/src`, { recursive: true }); fs.writeFileSync(`${outDir}/src/Reach.antt`, m.text); fs.writeFileSync(`${outDir}/src/Lib.antt`, 'pub mod Reach\n'); console.log(R.render(m, null, rest[0])); console.log(`\nWrote ${outDir}/src/Reach.antt. It needs a project file that mounts std, native and svm.`); process.exitCode = 0; break; } fail(R.HOW, 3); }
    try { v = R.check(m, antt, svm, { out: outDir }); } catch (e) { fail(e.message, 3); }
    console.log(json ? JSON.stringify({ ok: v.ok, cases: m.cases, rejected: v.rejected, left: m.left, seconds: v.seconds }, null, 2) : R.render(m, v, rest[0])); process.exitCode = v.ok ? 0 : 1; break; }
  case 'twin': { const { main } = await import('../src/twin/cli.js'), tty = process.stderr.isTTY; let r; try { r = await main(process.argv.slice(process.argv.indexOf('twin') + 1), tty ? { onBatch: x => process.stderr.write(`\r${x.txs.toLocaleString('en-US')} transactions, ${x.accepted.toLocaleString('en-US')} accepted, ${x.differ} differ `), onMutant: (a, b) => process.stderr.write(`\rmistake ${a} of ${b}                                  `) } : {}); } catch (e) { fail(e.message, /Solana node|no account/.test(e.message) ? 3 : 2); } if (tty) process.stderr.write('\r' + ' '.repeat(70) + '\r'); console.log(r.text); process.exitCode = r.code; break; }
  case 'docket': { // it reads its own flags, before the shared ones are taken
    const { main } = await import('../src/docket/cli.js'); let r; try { r = await main(process.argv.slice(process.argv.indexOf('docket') + 1)); } catch (e) { fail(e.message, /Solana node|no account/.test(e.message) ? 3 : 2); } console.log(r.text); process.exitCode = r.code; break; }
  case 'duel': {
    if (own.includes('--real')) {
      const A = await import('../src/svm/agave.js'), vm = A.findVm(); if (!vm) fail(A.HOW, 3); const want = Number(programsN ?? 20000); if (!(want > 0)) fail('--programs needs a number above zero');
      let r; try { r = A.duel(vm, { programs: want, seed: seed ?? 1 }); } catch (e) { fail(e.message, 3); } console.log(json ? JSON.stringify(r, null, 2) : A.render(r)); process.exitCode = r.agreed === r.programs ? 0 : 1; break; }
    const D = await import('../src/svm/duel.js'), R = await import('../src/svm/reach.js'), { findAntt } = await import('../src/prover.js'); const antt = findAntt(anttAt), svm = svmAt ?? process.env.SVM_ANTT;
    if (antt.why || !svm) fail(R.HOW.replace(/charmer reach/g, 'charmer duel').replace(/\n\nWithout them[^]*$/, ''), 3);
    const want = Number(programsN ?? 1000); if (!(want > 0)) fail('--programs needs a number above zero');
    let r; try { r = D.duel(antt, svm, { programs: want, seed: seed ?? 1, onBatch: o => { if (!json && process.stderr.isTTY) process.stderr.write(`\r${o.programs} of ${want} judged, ${o.programs - o.agreed} disagreements `); } }); } catch (e) { fail(e.message, 3); }
    if (!json && process.stderr.isTTY) process.stderr.write('\r' + ' '.repeat(60) + '\r');
    console.log(json ? JSON.stringify(r, null, 2) : D.render(r)); process.exitCode = r.found.length ? 1 : 0; break; }
  case 'prereg': {
    const P = await import('../src/bio/prereg.js'), B = await import('../src/svm/bytes.js'); let r; try { r = P.rule({ recall: recallAt ?? undefined, stray: strayAt ?? undefined, confidence: confAt ?? undefined, name: nameAt ?? undefined }); } catch (e) { fail(e.message); }
    const dir = outDir ?? '.', rt = `${dir}/bar.rt`; fs.mkdirSync(dir, { recursive: true }); fs.writeFileSync(rt, r.source);
    const pct = b => `${(b / 100).toFixed(2).replace(/\.?0+$/, '')}%`; const cal = r.calibration, p2 = x => `${(100 * x).toFixed(2)}%`, need = [P.casesNeeded('recall', r.recall, r.z2, Math.min(0.9999, (r.recall + (10000 - r.recall) / 2) / 10000)), P.casesNeeded('stray', r.stray, r.z2, r.stray / 20000)];
    console.log([`Wrote ${rt}: the bar, as a Rattle program for Solana.`, '', `  passes only if, at ${r.confidence}% confidence, recall is at least ${pct(r.recall)} and the stray rate is at most ${pct(r.stray)}`, '',
      `  on the threshold  a screen exactly at ${pct(r.recall)} recall passes that half at most ${p2(cal.after.recall.worst)} of the time (worst at ${cal.after.recall.at} cases), and one exactly at ${pct(r.stray)} strays at most ${p2(cal.after.stray.worst)}.`,
      `                    Worked out exactly for every sample size up to ${cal.upTo.toLocaleString('en-US')}.${cal.z2 !== P.Z2[r.confidence] ? ` The textbook constant let ${p2(Math.max(cal.before.recall.worst, cal.before.stray.worst))} through, so z squared is ${(cal.z2 / 10000).toFixed(4)}, not ${(P.Z2[r.confidence] / 10000).toFixed(4)}.` : ''}`,
      `  how many cases    a screen truly half way between the bar and perfect needs about ${need[0] ?? `more than ${cal.upTo}`} positives and ${need[1] ?? `more than ${cal.upTo}`} negatives to pass four times in five.`,
      `  one report only   reported again after every new case, a screen exactly on the recall threshold would pass ${p2(P.peeking(r.recall, r.z2))} of the time within 500 cases. The bar is for a single report.`, ''].join('\n'));
    const rc = B.findRattlec(rattlecAt); if (!rc) { console.log(`To compile it, check its bytes and get its registration, install rattlec and run this again:\n\n  git clone https://github.com/RattleSolana/rattlec && cd rattlec && cargo build --release\n  export RATTLEC=$PWD/target/release/rattlec`); break; }
    let b, c; try { b = B.build(rt, rc); fs.writeFileSync(`${dir}/bar.so`, b.shipped); fs.writeFileSync(`${dir}/bar.plain.so`, b.plain); fs.writeFileSync(`${dir}/bar.json`, JSON.stringify(b.idl, null, 2)); c = B.check({ source: r.source, shipped: b.shipped, plain: b.plain, idl: b.idl }, { seed }); } catch (e) { fail(e.message, 3); }
    console.log(B.render(c, rt, { short: true }).split('\n').filter(l => !/^This runs the bytes/.test(l)).join('\n').trimEnd() + '\n');
    if (!c.ok) { console.log('The compiled bar does not keep its own contract. Do not register it.'); process.exitCode = 1; break; }
    console.log([`REGISTRATION  ${P.registration(b.shipped)}`, '', `That is the sha256 of ${dir}/bar.so. Publish it before the data exists. Anyone can then check a deployed`, 'program against it, and that nobody can replace it:', '', `  charmer sealed PROGRAM_ADDRESS --elf ${dir}/bar.so`, '', 'and judge a result with the same bytes:', '', `  charmer verdict ${dir}/bar.so --hits 46 --misses 2 --strays 3 --clean 180`].join('\n')); break; }
  case 'verdict': {
    if (!rest[0]) fail('Which bar? For example: charmer verdict bar.so --hits 46 --misses 2 --strays 3 --clean 180');
    const P = await import('../src/bio/prereg.js'); const so = fs.readFileSync(rest[0]), c = { hits: hitsN ?? '0', misses: missesN ?? '0', strays: straysN ?? '0', clean: cleanN ?? '0' }; let v, r;
    try { v = P.verdict(so, c); const src = [rest[0].replace(/\.so$/, '.rt')].find(f => fs.existsSync(f)); r = src ? P.read(fs.readFileSync(src, 'utf8')) : null; } catch (e) { fail(e.message, 3); }
    if (json) console.log(JSON.stringify({ status: v.status, steps: v.steps, registration: P.registration(so), counts: c }, null, 2)); else { console.log(r ? P.render(r, v, c) : `${v.status === 'passes' ? 'PASSES' : v.status === 'fails' ? 'FAILS ' : 'TOO MANY'}  the bar, as the compiled program judges it\n\n(The bar's source, ${rest[0].replace(/\.so$/, '.rt')}, is not beside it, so the rates are not worked out here.)`); console.log(`\nbar ${P.registration(so)}`); }
    process.exitCode = v.status === 'passes' ? 0 : 1; break; }
  case 'svm': {
    if (!rest[0]) fail('Which program file? For example: charmer svm target/deploy/program.so');
    const { readElf } = await import('../src/svm/elf.js'); const I = await import('../src/svm/isa.js'); let e; try { e = readElf(fs.readFileSync(rest[0])); } catch (x) { fail(x.message, 3); }
    const code = I.decodeAll(e.text), bad = e.version === 3 ? I.verify(code) : [], sys = [...new Set(code.filter(i => i.k === 'syscall').map(i => I.SYSCALLS.get(i.hash) ?? `0x${i.hash.toString(16)}`))].sort();
    if (json) { console.log(JSON.stringify({ bytes: e.size, version: e.version, instructions: code.length, entry: e.entry, functions: e.functions, syscalls: sys, refused: bad, notes: e.notes }, null, 2)); process.exitCode = bad.length ? 1 : 0; break; }
    console.log(`${rest[0]}: ${e.size.toLocaleString('en-US')} bytes, sBPF v${e.version}, ${code.length.toLocaleString('en-US')} instructions, ${e.rodata.length.toLocaleString('en-US')} bytes of read-only data`); for (const n of e.notes) console.log(`  note: ${n}`);
    console.log(`  starts at instruction ${e.entry}${e.functions.length ? `, names ${e.functions.length} functions` : ', names no functions'}`); console.log(sys.length ? `  asks the runtime for: ${sys.join(', ')}` : '  makes no syscalls');
    if (sys.some(x => /invoke_signed/.test(x))) console.log('  it calls other programs, so what it does depends on them too');
    if (e.version !== 3) console.log('  Charmer checks and runs sBPF v3 only, so this file is listed and not judged.'); else console.log(bad.length ? `\nREFUSED  a loader would not take it:\n${bad.slice(0, 12).map(b => `  instruction ${b.pc}: ${b.why}`).join('\n')}` : '\nWELL FORMED  every instruction is one sBPF v3 knows, every jump and call lands on an instruction, and the code cannot run off its end.');
    if (own.includes('--asm')) { console.log(''); code.forEach((i, pc) => { const f = e.functions.find(g => g.pc === pc); if (f) console.log(`\n${f.name}:`); console.log(`  ${String(pc).padStart(5)}  ${I.show(i)}`); }); }
    process.exitCode = bad.length ? 1 : 0; break; }
  case 'sealed': {
    if (!rest[0]) fail('Which program? Give its address: charmer sealed PROGRAM_ADDRESS --elf program.so');
    const S = await import('../src/solana/sealed.js'); let r; try { r = await S.sealed(rest[0], { elf: elfAt ? fs.readFileSync(elfAt) : null }); } catch (e) { fail(e.message, /not a Solana address/.test(e.message) ? 2 : 3); }
    console.log(json ? JSON.stringify(r, null, 2) : S.render(r)); process.exitCode = r.status === 'sealed' ? 0 : 1; break; }
  case 'token': {
    if (!rest[0]) fail('Which token? Give its mint address, or: charmer token charmer');
    const { token, render: say } = await import('../src/solana/token.js'); let r;
    try { r = await token(rest[0]); } catch (e) { fail(e.message, /not a Solana address/.test(e.message) ? 2 : 3); }
    console.log(json ? JSON.stringify(r, null, 2) : say(r)); process.exitCode = r.status === 'loose' ? 1 : 0; break; }
  case 'holder': {
    if (!rest[0]) fail('Which wallet? For example: charmer holder YOUR_WALLET_ADDRESS');
    const { holding, renderHolding } = await import('../src/solana/token.js'); let h;
    try { h = await holding(rest[0], rest[1]); } catch (e) { fail(e.message, /not a Solana address/.test(e.message) ? 2 : 3); }
    console.log(json ? JSON.stringify(h, null, 2) : renderHolding(h)); break; }
  case 'solana': {
    if (!rest[0]) fail('Which file? For example: charmer solana src/lib.rt, or charmer solana programs/vault/src/lib.rs');
    const src = read(rest[0]); const P = await import('../src/solana/program.js');
    if (/\.rs$/.test(rest[0]) && /anchor_lang|solana_program|#\[program\]/.test(src)) { const r = P.anchor(src); console.log(json ? JSON.stringify(r, null, 2) : P.renderAnchor(r, rest[0])); process.exitCode = r.findings.length ? 1 : 0; break; }
    const { review, renderReview } = await import('../src/contract.js'); const c = crateOf(rest[0]); let rv; try { rv = review(c.files, c.main, { seed }); } catch (e) { fail(e.message, 3); }
    const r = P.rattleOnSolana(src);
    console.log(json ? JSON.stringify({ contract: rv, solana: r }, null, 2) : `${renderReview(rv, { short })}\n\n${P.renderRattle(r, rest[0])}`);
    process.exitCode = rv.some(x => ['broken', 'empty', 'loose'].includes(x.status)) ? 1 : 0; break; }
  case 'prior': {
    const q = rest.join(' ').trim(); if (!q) fail('What are you about to build? For example: charmer prior "a numpy port of SpliceAI"');
    const { prior, render: say } = await import('../src/guard/prior.js'); let p;
    try { p = await prior(q); } catch (e) { fail(e.message, 3); }
    console.log(json ? JSON.stringify(p, null, 2) : say(p)); process.exitCode = p.verdict === 'taken' ? 1 : 0; break; }
  case 'prove': {
    if (!rest[0]) fail('Which file? For example: charmer prove src/lib.rt'); read(rest[0]); const { prove, findAntt, render: say, HOW } = await import('../src/prover.js'); const antt = findAntt(anttAt); if (antt.why) fail(`${antt.why}.\n\n${HOW}`); const c = crateOf(rest[0]); let r; try { r = prove(c.files, c.main, antt, { only: rest[1], seed }); } catch (e) { fail(e.message, 3); }
    if (rest[1] && !r.functions.length) fail(`No function called ${rest[1]} in ${rest[0]}.`); if (outDir) { const path = await import('node:path'); for (const [f, t] of Object.entries(r.files)) { const to = path.join(outDir, f); fs.mkdirSync(path.dirname(to), { recursive: true }); fs.writeFileSync(to, t); } fs.writeFileSync(path.join(outDir, 'antt-project.json'), JSON.stringify({ name: 'charmer', mounts: { std: antt.lib, native: path.join(antt.lib, 'native') }, 'native-extensions': ['nat'] }, null, 2) + '\n'); }
    console.log(json ? JSON.stringify(r, null, 2) : say(r, { short })); process.exitCode = r.functions.length && r.functions.every(f => f.status === 'proved') && !r.broken.length ? 0 : 1; break; }
  case 'explain': {
    if (!rest.length) fail('Which file? For example: charmer explain src/lib.rt');
    const all = rest.map(f => explain(read(f), f)); console.log(json ? JSON.stringify(all.map(x => x.data), null, 2) : all.map(x => x.text).join('\n\n')); break; }
  case 'why': {
    if (!rest.length && process.stdin.isTTY) fail('Pipe the build\'s output in, or name a log: charmer why build.log');
    const list = diagnose(read(rest[0] ?? 0)); console.log(json ? JSON.stringify(plain(list), null, 2) : render(list, { beginner: !short })); break; }
  case 'check': {
    const run = split < 0 ? [] : argv.slice(split + 1); if (!run.length) fail('What should I run? For example: charmer check -- bazel build //my:crate');
    const p = spawn(run[0], run.slice(1), { stdio: ['inherit', 'pipe', 'pipe'] }); let log = '';
    p.stdout.on('data', d => { log += d; process.stdout.write(d); }); p.stderr.on('data', d => { log += d; process.stderr.write(d); });
    p.on('error', e => fail(`can't run ${run[0]}: ${e.code}`, 127));
    p.on('close', (code, signal) => {
      // The build's own exit status is the verdict. Charmer only explains it.
      if (code === 0) console.log('\ncharmer: the command succeeded.'); else { const list = diagnose(log); console.log('\n---- charmer ----\n' + (list.length ? render(list, { beginner: !short }) : `The command failed (${signal ?? 'exit ' + code}), and printed no Rattle errors that I can read.`)); }
      process.exit(code ?? 1); }); break; }
  case 'learn': {
    if (!rest[0]) { for (const [k, t] of Object.entries(TOPICS)) console.log(k.padEnd(12) + t[0]); break; }
    const t = Object.hasOwn(TOPICS, rest[0]) ? TOPICS[rest[0]] : fail(`No lesson called ${rest[0]}. Try: ${Object.keys(TOPICS).join(', ')}`); console.log(`${t[0]}\n\n${t[1]}\n\nRead next: github.com/anthropics/rattle/blob/main/${t[2]}`); break; }
  case 'new': {
    if (!rest[0]) fail('Name a folder: charmer new hello'); try { console.log(scaffold(rest[0]).map(f => `wrote ${rest[0]}/${f}`).join('\n') + `\n\nNext: charmer explain ${rest[0]}/src/lib.rt`); } catch (e) { fail(e.message); } break; }
  case 'mcp': (await import('../src/mcp.js')).serve(); break;
  case undefined: case 'help': case '--help': case '-h': console.log(HELP); break;
  default: fail(`Unknown command ${cmd}.\n\n${HELP}`);
}
