import test from 'node:test'; import assert from 'node:assert/strict';
import fs from 'node:fs'; import { spawnSync } from 'node:child_process'; import { fileURLToPath } from 'node:url';
import { decode, decodeAll, verify, show, murmur3, SYSCALLS } from '../src/svm/isa.js'; import { readElf } from '../src/svm/elf.js'; import { Program, run } from '../src/svm/vm.js';
import { contracts, parse, value, Blind } from '../src/svm/contract.js'; import { serialize, readBack } from '../src/svm/input.js'; import { check, checkFunction, compare, render } from '../src/svm/bytes.js';
import { sealed, render as renderSealed, b58, UPGRADEABLE, FIXED } from '../src/solana/sealed.js';

const bin = fileURLToPath(new URL('../bin/charmer.js', import.meta.url)), FX = fileURLToPath(new URL('./fixtures/svm/', import.meta.url)), fx = f => fs.readFileSync(FX + f);
// a hand assembler: one 8-byte slot per instruction
const ins = (opc, dst = 0, src = 0, off = 0, imm = 0) => { const b = Buffer.alloc(8); b[0] = opc; b[1] = (src << 4) | dst; b.writeInt16LE(off, 2); b.writeInt32LE(imm | 0, 4); return b; };
const EXIT = ins(0x95), mov = (d, v) => ins(0xb7, d, 0, 0, v), lddw = (d, v) => [ins(0x18, d, 0, 0, Number(v & 0xffffffffn)), ins(0, 0, 0, 0, Number(v >> 32n))];
const prog = (...code) => { const p = Object.create(Program.prototype); p.code = decodeAll(Buffer.concat(code.flat())); p.rodata = Buffer.from('read only'); p.entry = 0; p.functions = []; return p; };
const r0 = (...code) => { const x = run(prog(...code, EXIT)); assert.equal(x.status, 'exit', x.why); return x.r0; };
const U = (1n << 64n) - 1n;

test('syscalls are named by the murmur3 of their name', () => {
  assert.equal(murmur3('sol_log_'), 0x207559bd); assert.equal(murmur3('abort'), 0xb6fc1a11); assert.equal(murmur3('sol_log_64_'), 0x5c2a3178); assert.equal(murmur3('sol_panic_'), 0x686093bb);
  assert.equal(SYSCALLS.get(0xb6fc1a11), 'abort');
});

test('64-bit arithmetic wraps, and shifts take their amount mod 64', () => {
  assert.equal(r0(mov(0, -1), ins(0x07, 0, 0, 0, 2)), 1n, 'add wraps past 2^64');
  assert.equal(r0(mov(0, 0), ins(0x17, 0, 0, 0, 1)), U, 'sub wraps below zero');
  assert.equal(r0(mov(0, -1), ins(0x27, 0, 0, 0, 2)), U - 1n, 'mul wraps');
  assert.equal(r0(mov(0, 1), mov(1, 65), ins(0x6f, 0, 1)), 2n, 'lsh by 65 is lsh by 1');
  assert.equal(r0(mov(0, -8), ins(0x77, 0, 0, 0, 1)), U >> 1n & ~3n | 0x7ffffffffffffffcn, 'rsh is logical');
  assert.equal(r0(mov(0, -8), ins(0xc7, 0, 0, 0, 1)), U - 3n, 'arsh keeps the sign');
  assert.equal(r0(mov(0, 5), ins(0x87, 0)), U - 4n, 'neg');
  assert.equal(r0(mov(0, -1)), U, 'an immediate is sign-extended to 64 bits');
  assert.equal(r0(...lddw(0, 0x1234567890abcdefn)), 0x1234567890abcdefn, 'lddw takes two slots');
});

test('division and remainder by zero fault, they do not give zero', () => {
  for (const opc of [0x3f, 0x9f, 0x3c, 0x9c]) { const x = run(prog(mov(0, 7), mov(1, 0), ins(opc, 0, 1), EXIT)); assert.equal(x.status, 'fault'); assert.match(x.why, /divided by zero/); }
  assert.equal(r0(mov(0, 7), mov(1, 2), ins(0x3f, 0, 1)), 3n); assert.equal(r0(mov(0, 7), mov(1, 2), ins(0x9f, 0, 1)), 1n);
});

test('32-bit add, sub and mul sign-extend their result; the rest zero-extend', () => {
  assert.equal(r0(mov(0, 0x7fffffff), ins(0x04, 0, 0, 0, 1)), 0xffffffff80000000n, 'add32 into the sign bit');
  assert.equal(r0(mov(0, 0), ins(0x14, 0, 0, 0, 1)), U, 'sub32 below zero');
  assert.equal(r0(mov(0, -1), ins(0xb4, 0, 0, 0, -1)), 0xffffffffn, 'mov32 keeps 32 bits');
  assert.equal(r0(mov(0, -1), ins(0x74, 0, 0, 0, 4)), 0x0fffffffn, 'rsh32 is zero-extended');
  assert.equal(r0(mov(0, -16), ins(0xc4, 0, 0, 0, 2)), 0xfffffffcn, 'arsh32 keeps the sign inside 32 bits');
});

test('jumps compare unsigned or signed as their name says, and jmp32 looks at the low half', () => {
  const taken = (opc, a, b) => r0(mov(1, a), mov(2, b), mov(0, 0), ins(opc, 1, 2, 1), EXIT, mov(0, 1));
  assert.equal(taken(0x2d, -1, 1), 1n, 'jgt: 2^64-1 is above 1'); assert.equal(taken(0x6d, -1, 1), 0n, 'jsgt: -1 is not above 1');
  assert.equal(taken(0xcd, -1, 1), 1n, 'jslt: -1 is below 1'); assert.equal(taken(0xad, -1, 1), 0n, 'jlt');
  assert.equal(taken(0x1d, 5, 5), 1n); assert.equal(taken(0x5d, 5, 5), 0n); assert.equal(taken(0x4d, 6, 1), 0n, 'jset'); assert.equal(taken(0x4d, 6, 2), 1n);
  assert.equal(r0(...lddw(1, 0x100000005n), mov(2, 5), mov(0, 0), ins(0x1e, 1, 2, 1), EXIT, mov(0, 1)), 1n, 'jeq32 ignores the high half');
});

test('memory is four regions, and anything outside them faults', () => {
  assert.equal(r0(mov(1, 0x55), ins(0x7b, 10, 1, -8), ins(0x79, 0, 10, -8)), 0x55n, 'the stack holds what was stored');
  assert.equal(r0(mov(1, 0), ins(0x71, 0, 1, 0)), BigInt('r'.charCodeAt(0)), 'read-only data is at address 0');
  assert.equal(run(prog(mov(1, 0), ins(0x73, 1, 1, 0), EXIT)).status, 'fault', 'and it cannot be written');
  assert.equal(run(prog(...lddw(1, 1n << 32n), ins(0x79, 0, 1, 0), EXIT)).status, 'fault', 'the code itself is not readable');
  assert.equal(r0(...lddw(1, 3n << 32n), mov(2, 9), ins(0x63, 1, 2, 32764), ins(0x61, 0, 1, 32764)), 9n, 'the heap is 32 KiB');
  assert.equal(run(prog(...lddw(1, 3n << 32n), ins(0x63, 1, 2, 32765), EXIT)).status, 'fault', 'and no more');
  const x = run(prog(ins(0x79, 0, 1, 0), EXIT), { input: Buffer.from([7, 0, 0, 0, 0, 0, 0, 0]) }); assert.equal(x.r0, 7n, 'r1 points at the input, at 2^34');
});

test('a call saves r6 to r9 and the frame pointer, and gives the callee a fresh frame', () => {
  //  0: r6 = 11; r1 = 5; stash 77 in the caller's frame; call +2; r0 += r6; add what is still in the frame; exit
  //  callee: r6 = 99 (must not leak); write 1 into its own frame at the same offset; r0 = r1 * 2; exit
  const p = prog(mov(6, 11), mov(1, 5), mov(3, 77), ins(0x7b, 10, 3, -8), ins(0x85, 0, 1, 0, 4), ins(0x0f, 0, 6), ins(0x79, 4, 10, -8), ins(0x0f, 0, 4), EXIT, mov(6, 99), mov(3, 1), ins(0x7b, 10, 3, -8), ins(0xbf, 0, 1), ins(0x27, 0, 0, 0, 2), EXIT);
  const x = run(p); assert.equal(x.status, 'exit'); assert.equal(x.r0, 10n + 11n + 77n);
  const deep = run(prog(ins(0x85, 0, 1, 0, -1), EXIT)); assert.equal(deep.status, 'fault'); assert.match(deep.why, /64 deep/);
  assert.equal(run(prog(ins(0x05, 0, 0, -1))).status, 'budget', 'a loop ends when the budget does');
});

test('the syscalls it plays: log, log_64, memcpy, abort. The rest stop the run and say so', () => {
  const sys = n => ins(0x85, 0, 0, 0, murmur3(n) | 0);
  const x = run(prog(mov(1, 0), mov(2, 4), sys('sol_log_'), mov(1, 1), mov(2, 2), mov(3, 3), mov(4, 4), mov(5, 5), sys('sol_log_64_'), EXIT)); assert.deepEqual(x.logs, ['read', '1 2 3 4 5']);
  assert.equal(run(prog(sys('abort'), EXIT)).status, 'abort'); const b = run(prog(sys('sol_invoke_signed_c'), EXIT)); assert.equal(b.status, 'blind'); assert.match(b.why, /sol_invoke_signed_c/);
});

test('the verifier refuses what a loader would', () => {
  const why = (...c) => verify(decodeAll(Buffer.concat(c.flat()))).map(b => b.why).join('; ');
  assert.equal(why(mov(0, 1), EXIT), ''); assert.match(why(ins(0xff), EXIT), /no sBPF v3 instruction/); assert.match(why(ins(0x05, 0, 0, 5), EXIT), /outside the code/);
  assert.match(why(ins(0x05, 0, 0, 1), ...lddw(0, 1n), EXIT), /middle of the lddw/); assert.match(why(ins(0x18, 0, 0, 0, 1), EXIT), /without its second slot/);
  assert.match(why(mov(10, 1), EXIT), /writes r10/); assert.match(why(mov(0, 1)), /run off its end/); assert.match(why(ins(0x37, 0, 0, 0, 0), EXIT), /constant zero/);
  assert.match(why(ins(0x85, 0, 0, 0, 12345), EXIT), /not one Charmer knows/); assert.equal(show(decode(ins(0x79, 0, 1, 8))), 'ldxdw r0, [r1+8]');
});

test('contract clauses are read as mathematics, in ASCII or in symbols', () => {
  const v = (s, e, math) => value(parse(s, math), e);
  assert.equal(v('(result - 1) * SCALE < amount * rate', { result: 0n, SCALE: 10000n, amount: 1n, rate: 1n }), 1n, 'result - 1 may be negative');
  assert.equal(v('result ≡ ⌈amount · 3 / 100⌉ ∧ 2 ^ 64 > x', { result: 1n, amount: 10n, x: 5n }, true), 1n); assert.equal(v('a → b', { a: 1n, b: 0n }, true), 0n); assert.equal(v('a ↔ b', { a: 0n, b: 0n }, true), 1n);
  assert.equal(v('a ^ b', { a: 6n, b: 3n }, false), 5n, 'in the Rust dialect ^ is xor'); assert.equal(v('x <= u64::MAX && min(x, 3) == 3', { x: 9n }), 1n);
  assert.throws(() => v('a / b', { a: 1n, b: 0n }), Blind); assert.throws(() => v('mystery(a)', { a: 1n }), Blind); assert.throws(() => parse("counter' == 1"), Blind);
  const c = contracts(fx('payout.rt').toString()); assert.deepEqual(c.fns.map(f => f.name), ['payout']); assert.deepEqual(c.fns[0].ensures.map(e => e.label), ['pro_rata', 'capped', 'not_short', 'solvent']); assert.equal(c.fns[0].requires.length, 2); assert.equal(c.fns[0].line, 10);
});

test('the input is laid out as the loader lays it out, and reads back', () => {
  const k = n => Buffer.alloc(32, n), buf = serialize([{ key: k(1), owner: k(2), lamports: 5n, data: Buffer.from([9, 8, 7]), signer: true, writable: false }, { dup: 0 }], Buffer.from([0, 1]), k(3));
  assert.equal(buf.readBigUInt64LE(0), 2n); assert.deepEqual([...buf.subarray(8, 12)], [0xff, 1, 0, 0]); assert.equal(buf.readBigUInt64LE(8 + 72), 5n); assert.equal(buf.readBigUInt64LE(8 + 80), 3n);
  const after = 8 + 88 + 3 + 10240 + 5 + 8; assert.equal(buf[after], 0, 'the repeat is an 8-byte stub naming account 0'); assert.equal(buf.readBigUInt64LE(after + 8), 2n, 'then the data length'); assert.equal(buf.length, after + 8 + 8 + 2 + 32);
  const back = readBack(buf); assert.equal(back[0].lamports, 5n); assert.deepEqual([...back[0].data], [9, 8, 7]); assert.equal(back[1].dup, 0);
});

test('a real program file: header, functions, and a loader would take it', () => {
  const e = readElf(fx('payout.so')); assert.equal(e.version, 3); assert.deepEqual(e.notes, []); assert.ok(e.functions.some(f => f.name === 'quote')); assert.ok(e.functions.some(f => f.name === 'entrypoint' && f.pc === e.entry));
  assert.deepEqual(verify(decodeAll(e.text)), []); assert.throws(() => readElf(Buffer.from('not a program')), /no ELF header/);
  assert.equal(readElf(fx('payout.so')).functions.some(f => f.name === 'payout'), false, 'the shipped build folded payout into its caller'); assert.ok(new Program(readElf(fx('payout.plain.so'))).at('payout') !== undefined);
});

const GOOD = () => ({ source: fx('payout.rt').toString(), shipped: fx('payout.so'), plain: fx('payout.plain.so'), idl: JSON.parse(fx('payout.json')) });

test('the bytes keep the contract, the contract notices wrong bytes, and both builds agree', () => {
  const r = check(GOOD(), { ms: 3000 }), f = r.functions[0];
  assert.equal(r.ok, true); assert.equal(f.status, 'holds'); assert.equal(f.build, 'plain'); assert.ok(f.runs > 1000); assert.ok(f.wrong.caught >= 5, 'the contract catches changes to the bytes'); assert.deepEqual(f.wrong.silent, [], 'and lets none through: it allows one answer');
  assert.ok(f.outside, 'outside requires it shows what the bytes do'); assert.equal(r.entry.differ.length, 0); assert.ok(r.entry.runs > 500); assert.ok(r.entry.reached / r.entry.of > .5); assert.ok(r.entry.results.ok > 0 && r.entry.results.BadShares > 0 && r.entry.results.MissingSignature > 0, 'the entrypoint was really exercised');
  const t = render(r, 'payout.rt'); assert.match(t, /^payout\.rt: 6,512 bytes of sBPF v3/); assert.match(t, /HOLDS {4}payout/); assert.match(t, /SAME {5}the shipped build/); assert.match(t, /not a proof/);
});

test('through the entrypoint the bytes compute what the source says', () => {
  const p = new Program(readElf(fx('payout.so'))), k = n => Buffer.alloc(32, n), u = v => { const b = Buffer.alloc(8); b.writeBigUInt64LE(v); return b; };
  const tx = (signer, ...nums) => run(p, { input: serialize([{ key: k(1), owner: k(0), lamports: 1n, data: Buffer.alloc(0), signer, writable: false }], Buffer.concat([Buffer.from([0]), ...nums.map(u)]), k(7)) });
  const ok = tx(true, 3n, 10n, 1000n, 500n); assert.equal(ok.status, 'exit'); assert.equal(ok.r0, 0n); assert.equal(ok.logs.at(-1), '300 700 3 10 0', '3 of 10 shares of 1000 is 300');
  assert.equal(tx(true, 3n, 10n, 1000n, 250n).logs.at(-1), '250 750 3 10 0', 'capped'); assert.equal(tx(true, 1n, 3n, 10n, 99n).logs.at(-1), '3 7 1 3 0', 'rounded down');
  assert.equal(tx(true, 11n, 10n, 1000n, 500n).r0, 6000n, 'BadShares'); assert.equal(tx(true, 1n, 0n, 1n, 1n).r0, 6000n); assert.equal(tx(false, 3n, 10n, 1000n, 500n).r0, 2002n, 'MissingSignature'); assert.equal(tx(true, 3n).r0, 101n, 'InstructionDataLength');
});

test('bytes that round the wrong way are caught, with the smallest call that shows it', () => {
  const r = check({ source: fx('payout_up.rt').toString(), shipped: fx('payout_up.so'), plain: fx('payout_up.plain.so') }, { wrong: false }), f = r.functions[0];
  assert.equal(r.ok, false); assert.equal(f.status, 'broken'); assert.equal(f.found[0].label, 'pro_rata'); assert.equal(f.found[0].call, 'payout(1, 2, 1, 1)'); assert.equal(f.found[0].gives, '1');
  assert.match(render(r, 'x.rt'), /BROKEN {3}payout {2}line 13 {2}the bytes break `pro_rata`: payout\(1, 2, 1, 1\) returns 1/);
});

test('a contract that says less lets wrong bytes through, and each one is shown', () => {
  const g = GOOD(), c = contracts(g.source), f = { ...c.fns[0], ensures: c.fns[0].ensures.filter(e => e.label === 'capped' || e.label === 'solvent') };
  const r = checkFunction(new Program(readElf(g.plain)), f, c.consts, { ms: 3000 }); assert.equal(r.status, 'holds'); assert.ok(r.wrong.silent.length > 0, 'without pro_rata and not_short, a changed instruction passes'); const s = r.wrong.silent[0]; assert.notEqual(s.got, s.had); assert.match(s.call, /^payout\(/);
});

test('two builds that differ are told apart at the entrypoint', () => {
  const g = GOOD(), r = compare(new Program(readElf(g.shipped)), new Program(readElf(fx('payout_up.plain.so'))), g.idl, { runs: 1500 });
  assert.ok(r.differ.length > 0); assert.equal(r.differ[0].instruction, 'quote'); assert.equal(r.differ[0].what, 'the log');
});

test('what it cannot judge is said, and never counted as a pass', () => {
  const g = GOOD(), p = new Program(readElf(g.plain)), c = contracts(g.source), f = c.fns[0];
  assert.equal(checkFunction(new Program(readElf(g.shipped)), f, c.consts).status, 'missing'); assert.equal(checkFunction(p, { ...f, ensures: [] }, c.consts).status, 'blind');
  assert.match(checkFunction(p, { ...f, params: [...f.params.slice(0, 3), { name: 'cap', type: '&Account' }] }, c.consts).why, /whole numbers only/);
  const odd = checkFunction(p, { ...f, ensures: [{ label: 'x', text: 'mystery(result)', tree: parse('mystery(result)'), line: 1 }] }, c.consts); assert.equal(odd.status, 'blind'); assert.match(odd.why, /mystery/);
  const r = check({ ...g, given: fx('payout_up.so') }, { wrong: false, entry: false }); assert.equal(r.same, false); assert.equal(r.ok, false); assert.match(render(r, 'x'), /DIFFERS {2}the program file you gave/);
});

// a stand-in node holding one upgradeable program
const reply = b => ({ ok: true, status: 200, json: async () => ({ result: b }) }), DATA = Buffer.alloc(32, 9), WHO = Buffer.alloc(32, 5), PROG = 'Prog1111111111111111111111111111111111111111';
const node = (o = {}) => async (u, q) => { const a = JSON.parse(q.body).params[0], b64 = d => [d.toString('base64'), 'base64'];
  if (a === b58(DATA)) { const h = Buffer.alloc(45); h.writeUInt32LE(3, 0); h.writeBigUInt64LE(123456n, 4); if (o.authority) { h[12] = 1; WHO.copy(h, 13); } return reply({ value: { owner: UPGRADEABLE, data: b64(Buffer.concat([h, o.code ?? fx('payout.so'), Buffer.alloc(2000)])) } }); }
  if (o.none) return reply({ value: null }); if (o.fixed) return reply({ value: { owner: FIXED[0], executable: true, data: b64(fx('payout.so')) } }); if (o.wallet) return reply({ value: { owner: '11111111111111111111111111111111', data: b64(Buffer.alloc(0)) } });
  const d = Buffer.alloc(36); d.writeUInt32LE(o.buffer ? 1 : 2, 0); DATA.copy(d, 4); return reply({ value: { owner: UPGRADEABLE, executable: true, data: b64(d) } }); };

test('sealed: the bytes on chain are the checked file, and nobody can change them', async () => {
  const r = await sealed(PROG, { fetch: node(), elf: fx('payout.so') }); assert.equal(r.status, 'sealed'); assert.equal(r.match, true); assert.equal(r.authority, null); assert.equal(r.slot, 123456); assert.equal(r.onChain.sha256, r.checked.sha256);
  assert.deepEqual(r.onChain.syscalls, ['abort', 'sol_log_', 'sol_log_64_']); assert.match(renderSealed(r), /^SEALED/); assert.match(renderSealed(r), /byte for byte/);
  const f = await sealed(PROG, { fetch: node({ fixed: true }), elf: fx('payout.so') }); assert.equal(f.status, 'sealed'); assert.match(renderSealed(f), /no upgrades/);
});

test('sealed: a program someone can replace is open, however well it matches', async () => {
  const r = await sealed(PROG, { fetch: node({ authority: true }), elf: fx('payout.so') }); assert.equal(r.status, 'open'); assert.equal(r.match, true); assert.equal(r.authority, b58(WHO)); assert.match(renderSealed(r), /^OPEN/); assert.match(renderSealed(r), /until that key signs an upgrade, and not after/);
  const bare = await sealed(PROG, { fetch: node({ authority: true }) }); assert.equal(bare.status, 'open'); assert.equal(bare.match, undefined);
});

test('sealed: other bytes are other bytes', async () => {
  const r = await sealed(PROG, { fetch: node({ code: fx('payout_up.so') }), elf: fx('payout.so') }); assert.equal(r.status, 'differs'); assert.ok(r.firstDifference > 0); assert.match(renderSealed(r), /^DIFFERS/); assert.match(renderSealed(r), /says anything about what runs/);
});

test('sealed: what is not a program is refused plainly', async () => {
  await assert.rejects(sealed('nope', { fetch: node() }), /not a Solana address/); await assert.rejects(sealed(PROG, { fetch: node({ none: true }) }), /no account/); await assert.rejects(sealed(PROG, { fetch: node({ wallet: true }) }), /not a program/); await assert.rejects(sealed(PROG, { fetch: node({ buffer: true }) }), /not a program account/);
  assert.equal(b58(Buffer.alloc(32)), '1'.repeat(32)); assert.equal(b58(Buffer.from('0102', 'hex')), '5T');
});

test('the commands: exit codes, and help names them', () => {
  const go = (...a) => spawnSync(process.execPath, [bin, ...a], { encoding: 'utf8', env: { ...process.env, RATTLEC: '', PATH: '' } });
  const good = go('bytes', FX + 'payout.rt', '--so', FX + 'payout.so', '--plain', FX + 'payout.plain.so'); assert.equal(good.status, 0, good.stderr); assert.match(good.stdout, /HOLDS/); assert.match(good.stdout, /SAME/);
  const bad = go('bytes', FX + 'payout_up.rt', '--so', FX + 'payout_up.so', '--plain', FX + 'payout_up.plain.so', '--short'); assert.equal(bad.status, 1); assert.match(bad.stdout, /BROKEN/);
  const none = go('bytes', FX + 'payout.rt'); assert.equal(none.status, 3); assert.match(none.stderr, /rattlec/);
  const svm = go('svm', FX + 'payout.so', '--asm'); assert.equal(svm.status, 0); assert.match(svm.stdout, /WELL FORMED/); assert.match(svm.stdout, /\nquote:\n/);
  const j = JSON.parse(go('bytes', FX + 'payout.rt', '--so', FX + 'payout.so', '--plain', FX + 'payout.plain.so', '--json').stdout); assert.equal(j.ok, true); assert.equal(j.functions[0].status, 'holds');
  assert.equal(go('sealed', 'nope').status, 2); const h = go('help').stdout; for (const c of ['charmer bytes', 'charmer sealed', 'charmer svm']) assert.ok(h.includes(c), c);
});

// ---- reach: the bytes as a value of svm-antt's machine
import { module_, toIsa, check as reachCheck, render as renderReach } from '../src/svm/reach.js'; import { findAntt } from '../src/prover.js';
test('reach: every instruction has its place in svm-antt\'s Insn', () => {
  const t = (b, next) => toIsa(decode(b), next && decode(next));
  assert.equal(t(ins(0x07, 1, 0, 0, 8)), 'alu64 aadd 1 (imm 8)'); assert.equal(t(ins(0xbf, 0, 1)), 'alu64 amov 0 (reg 1)'); assert.equal(t(ins(0x17, 0, 0, 0, -1)), 'alu64 asub 0 (imm 4294967295)', 'an immediate is its 32-bit pattern');
  assert.equal(t(ins(0x64, 2, 0, 0, 3)), 'alu32 alsh 2 (imm 3)'); assert.equal(t(ins(0x7f, 2, 3)), 'alu64 ashr 2 (reg 3)'); assert.equal(t(ins(0xc7, 2, 0, 0, 1)), 'alu64 asar 2 (imm 1)');
  const [lo, hi] = lddw(2, 0xffffffffffffffffn); assert.equal(t(lo, hi), 'lddw 2 18446744073709551615', 'lddw carries the whole value'); assert.equal(t(hi), 'lddw2 4294967295');
  assert.equal(t(ins(0x79, 0, 10, -8)), 'ldx 8 0 10 65528', 'an offset is its 16-bit pattern'); assert.equal(t(ins(0x7b, 10, 3, -16)), 'stx 8 10 3 65520'); assert.equal(t(ins(0x62, 10, 0, -8, 1234)), 'st 4 10 65528 1234');
  assert.equal(t(ins(0x55, 1, 0, -3, 0)), 'jmp jne 1 (imm 0) 65533'); assert.equal(t(ins(0x1e, 1, 2, 1)), 'jmp32 jeq 1 (reg 2) 1'); assert.equal(t(ins(0x05, 0, 0, 4)), 'ja 4');
  assert.equal(t(ins(0x85, 0, 1, 0, 2)), 'call 2'); assert.equal(t(ins(0x85, 0, 0, 0, murmur3('abort') | 0)), `syscall ${0xb6fc1a11}`); assert.equal(t(EXIT), 'exit');
});

test('reach: the module states each run as a theorem about the machine', () => {
  const m = module_({ source: fx('payout.rt').toString(), plain: fx('payout.plain.so') }, { per: 4 });
  assert.equal(m.instructions, 1981); assert.ok(m.cases.length >= 3 && m.cases.length <= 5); assert.deepEqual(m.left, []); assert.ok(m.cases.every(c => c.fn === 'payout' && !c.breaks && c.steps > 50));
  assert.match(m.text, /from svm\.sBPF\.Isa use Insn, reg, imm/); assert.match(m.text, /\nabbrev body : List Insn\nbody = \[ /); const c = m.cases[0], p = new Program(readElf(fx('payout.plain.so'))).at('payout');
  assert.match(m.text, new RegExp(`\\n${c.name} : outcome \\(run \\(cfg \\(lddw 1 \\d+ ∷ lddw2 \\d+ ∷ .*call ${1 + p} ∷ exit ∷ body\\)\\) \\d+ \\(start \\[\\]\\)\\) ≡ \\(halted, ${c.gives}\\)\\nunfolding run .*\\n${c.name} = refl\\n`));
  const w = module_({ source: fx('payout_up.rt').toString(), plain: fx('payout_up.plain.so') }); assert.ok(w.cases.some(x => x.breaks === 'pro_rata'), 'a run that breaks the contract is stated as what the bytes really return');
  assert.deepEqual(module_({ source: fx('payout.rt').toString(), plain: fx('payout.so') }).left.map(l => l.fn), ['payout'], 'the shipped build has no payout to call'); assert.match(renderReach(m, null, 'p.rt'), /WRITTEN {2}payout/);
});

const ANTT = findAntt(), SVM = process.env.SVM_ANTT;
test('reach: AnTT\'s kernel runs the bytes on svm-antt\'s machine and agrees, and refuses a wrong answer', { skip: ANTT.why || !SVM ? 'needs antt (ANTT) and svm-antt (SVM_ANTT)' : false }, () => {
  const m = module_({ source: fx('payout.rt').toString(), plain: fx('payout.plain.so') }, { per: 4 }); const v = reachCheck(m, ANTT, SVM); assert.equal(v.ok, true, v.said); assert.equal(v.admitted, m.cases.length); assert.match(renderReach(m, v, 'p.rt'), /REACHED {2}payout/);
  const c = m.cases[1], bad = { ...m, text: m.text.replace(new RegExp(`(${c.name} : outcome .*≡ \\(halted, )(\\d+)\\)`), (a, b, n) => `${b}${BigInt(n) + 1n})`) }; const r = reachCheck(bad, ANTT, SVM); assert.equal(r.ok, false); assert.deepEqual(r.rejected, [c.name]); assert.match(renderReach(bad, r, 'p.rt'), /REFUSED {2}payout {2}AnTT does not agree on 1 of/);
});

// ---- the duel: two machines, random programs, the kernel as referee
import { program as duelProgram, mine as duelMine, isaCode, plant, duel, render as renderDuel, listing as duelListing } from '../src/svm/duel.js'; import { rng as seeded } from '../src/svm/bytes.js';
test('duel: its programs are ones a loader would take, they end, and a seed gives the same ones again', () => {
  const r = seeded(3), again = seeded(3); let ended = 0, faulted = 0, kinds = new Set();
  for (let i = 0; i < 300; i++) { const g = duelProgram(r), h = duelProgram(again); assert.ok(g.bytes.equals(h.bytes), 'the same seed, the same program'); const code = decodeAll(g.bytes); assert.deepEqual(verify(code).filter(v => !/constant zero|shifts a/.test(v.why)), [], duelListing(g)); for (const c of code) kinds.add(c.k === 'alu64' || c.k === 'alu32' ? `${c.k}:${c.op}` : c.k);
    const m = duelMine(g); if (!m) continue; m.stat === 'halted' ? ended++ : faulted++; assert.ok(m.steps > 0 && m.steps <= 6000); }
  assert.ok(ended > 100 && faulted > 30, `${ended} ended, ${faulted} faulted`); for (const k of ['alu64:arsh', 'alu32:arsh', 'alu32:add', 'alu64:div', 'alu32:mod', 'jmp', 'jmp32', 'ldx', 'stx', 'st', 'call', 'callx', 'lddw', 'ja']) assert.ok(kinds.has(k), `no ${k} among them`);
});

test('duel: the programs are sensitive. A wrong shift changes the answer of some of them', () => {
  const r = seeded(5); let depends = 0;
  for (let i = 0; i < 400; i++) { const g = duelProgram(r), b = Buffer.from(g.bytes), code = decodeAll(b); code.forEach((c, k) => { if (c.op === 'arsh') b[k * 8] = (b[k * 8] & 0x0f) | 0x70; }); const m = duelMine(g), w = duelMine({ bytes: b, input: g.input }); if (m && w && (m.r0 !== w.r0 || m.stat !== w.stat)) depends++; }
  assert.ok(depends >= 5, `only ${depends} of 400 programs notice an arithmetic shift turned logical`);
  const g = duelProgram(seeded(9)); plant(true); const wrong = isaCode(g.bytes); plant(false); assert.equal(wrong.includes(' asar '), false); assert.equal(isaCode(g.bytes).replace(/ asar /g, ' ashr '), wrong);
});

test('duel: the two machines agree, and a planted mistake is caught and shown', { skip: ANTT.why || !SVM ? 'needs antt (ANTT) and svm-antt (SVM_ANTT)' : false }, () => {
  const fair = duel(ANTT, SVM, { programs: 100, seed: 2, batch: 50 }); assert.equal(fair.found.length, 0, renderDuel(fair)); assert.equal(fair.agreed, fair.programs); assert.match(renderDuel(fair), /AGREED {3}on all 100/);
  const rigged = duel(ANTT, SVM, { programs: 600, seed: 5, batch: 50, plant: true, stop: 1, shrink: false }); assert.ok(rigged.found.length >= 1, 'a machine that shifts wrongly must lose somewhere'); const f = rigged.found[0]; assert.match(f.listing, /arsh/); assert.notEqual(`${f.charmer.stat} ${f.charmer.r0}`, `${f.svmAntt.stat} ${f.svmAntt.r0}`); assert.match(renderDuel(rigged), /DISAGREE/);
});
