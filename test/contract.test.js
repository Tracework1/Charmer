import test from 'node:test'; import assert from 'node:assert/strict'; import fs from 'node:fs'; import os from 'node:os'; import path from 'node:path'; import { spawnSync } from 'node:child_process'; import { fileURLToPath } from 'node:url';
import { review, diff } from '../src/contract.js'; import { findAntt, prove } from '../src/prover.js'; import { handle } from '../src/mcp.js';
const antt = findAntt(); const real = { skip: antt.why ? 'antt is not here. Set ANTT to run these' : false }; const crate = (s, x) => ({ 'src/lib.rt': s, ...(x ? { 'specs/Lib.antt': x } : {}) }); const look = (s, o) => review(crate(s), 'src/lib.rt', o)[0]; const edit = (a, b, xa, xb, o) => diff(crate(a, xa), crate(b, xb ?? xa), 'src/lib.rt', o).functions[0]; const kinds = r => r.findings.map(x => x.kind).sort().join();
const MAX = 'fn f(a: u8, b: u8) -> u8 ensures { result ≡ max a b } { if a < b { b } else { a } }';

test('a loose contract comes with a second answer that it accepts', () => {
  const r = look('fn f(a: u8, most: u8) -> u8 ensures { result ≤ most } { if a < most { a } else { most } }'); assert.equal(r.status, 'loose'); assert.ok(r.sure); assert.notEqual(r.own, r.other); assert.equal(look(MAX).status, 'tight'); assert.equal(look('fn f(a: u8) -> u8 { a }').status, 'none');
  const s = look('fn f(xs: &mut [u8], i: usize) requires { i < length xs.old } ensures { get_or xs.new i 0 ≡ 0 } { xs[i] = 0; }'); assert.equal(s.status, 'loose'); assert.match(s.other, /xs = /); assert.equal(look('fn f(a: u8) -> u8 requires { a < 3 × 5 < a } ensures { result ≡ 9 } { 1 }').status, 'empty');
});
test('a clause that can\'t be evaluated is never taken as a refusal', () => {
  const s = 'fn f(a: u8) -> u8 ensures { result ≤ 9 } ensures { nowhere result ≡ a } { 0 }'; const r = look(s); assert.equal(r.status, 'unknown'); assert.match(r.why, /can't evaluate/); assert.equal(edit(MAX, MAX.replace('{ result ≡ max a b }', '{ result ≡ max a b } ensures { nowhere result ≡ a }')).status, 'unknown');
});
const ROWS = '(j : ℕ) → j < length result → get_or result j 0 < length keys.now × get_or keys.now (get_or result j 0) 0 ≡ key'; const LOOKUP = (more, body) => `pub fn lookup(keys: &[u32], key: u32) -> Vec<usize> ensures { ${ROWS} } ${more} { ${body} }`; const REAL = 'let mut rows = Vec::new(); let mut i = 0; while i < keys.len() { if keys[i] == key { rows.push(i); } i += 1; } rows';
test('an index that may return nothing: the smallest one where that goes wrong', () => {
  const r = look(LOOKUP('', REAL)); assert.deepEqual([r.status, r.call, r.own, r.other], ['loose', 'lookup(&[0], 0)', 'vec![0]', 'vec![]']); const all = 'ensures { (i : ℕ) → i < length keys.now → get_or keys.now i 0 ≡ key → (j : ℕ) × (j < length result × get_or result j 0 ≡ i) }'; assert.equal(look(LOOKUP(all, REAL)).other, 'vec![0, 0]');
});
test('antt proves the lookup that does nothing', real, () => assert.equal(prove(crate(LOOKUP('', 'Vec::new()')), 'src/lib.rt', antt).functions[0].status, 'proved'));
test('a reference and its value are the same answer', () => assert.notEqual(look('fn f(b: &[u8]) -> (u8, u8) requires { length b.now ≡ 2 } ensures { b.now ≡ [ result.0, result.1 ] } { match *b { [x, y] => (x, y), _ => (0, 0) } }').status, 'loose'));
test('a clause that closes the gap is suggested', () => assert.equal(look('fn f(p: u32, off: u32) -> u32 ensures { result ≤ p } { p.saturating_sub(off) }').fix, 'result ≡ p - off'));
test('an edit is judged by meaning', () => {
  assert.equal(kinds(edit(MAX, MAX.replace('{ result ≡ max a b }', '{ a ≤ result × b ≤ result }'))), 'promises-less'); assert.equal(edit(MAX, MAX.replace('max a b', 'max b a')).status, 'same'); assert.equal(kinds(edit('fn f(a: u8) -> u8 { a }', 'fn f(a: u8) -> u8 requires { a < 9 } { a }')), 'asks-more'); assert.equal(kinds(edit('fn f(a: u8) -> u8 requires { a < 9 } { a }', 'fn f(a: u8) -> u8 { a }')), 'asks-less');
  assert.equal(kinds(edit('#[total] fn f(a: u8) -> u8 { a }', 'fn f(a: u8) -> u8 { a }')), 'may-not-end,may-panic'.split(',').sort().join()); assert.equal(edit(MAX, MAX.replace('b: u8', 'b: u16')).status, 'reshaped'); assert.equal(edit(MAX, 'fn g() {}').status, 'gone');
  const d = diff(crate(MAX), crate(`\n\n${MAX}`), 'src/lib.rt'); assert.deepEqual([d.functions.length, d.same, d.body], [0, 1, 0]); assert.equal(diff(crate(MAX), crate(MAX.replace('a < b', 'a <= b')), 'src/lib.rt').body, 1);
});
const UP = n => `from Prim.Native.Nat use ℕ, ◌+◌\n\nabbrev pub up : ℕ → ℕ\nup n = ${n}\n`, F = 'fn f(a: u8) -> u16 ensures { result ≡ specs.up a } { a as u16 + 1 }';
test('a change to a type\'s own promise or to a constant counts too', () => {
  const S = g => `#[derive(Drop)] pub struct R { lo: u8, hi: u8${g} } pub fn f(a: u8) -> R ensures { result.lo ≡ a } { R { lo: a, hi: a } }`; assert.match(kinds(edit(S(', ghost ok: { lo ≤ hi }'), S(''))), /promises-less/); assert.match(kinds(edit(S(''), S(', ghost ok: { lo ≤ hi }'))), /promises-more/);
  const C = n => `const TOP: u8 = ${n}; fn f(a: u8) -> u8 ensures { result ≤ types.TOP } { 0 }`; assert.match(kinds(edit(C(9), C(20))), /promises-less/); assert.equal(diff(crate(C(9)), crate(C(9)), 'src/lib.rt').functions.length, 0);
});
test('a change to a spec counts, though the contract reads the same', () => assert.match(kinds(edit(F, F, UP('n + 1'), UP('n + 2'))), /promises-less/));
test('antt proves exact contracts and safe edits, and never the others', real, () => {
  assert.equal(look(MAX, { antt }).proved, true); assert.equal(edit(MAX, MAX.replace('{ result ≡ max a b }', '{ a ≤ result × b ≤ result × (result ≡ a ⊎ result ≡ b) }'), null, null, { antt }).proved, true); assert.equal(edit(MAX, MAX.replace('{ result ≡ max a b }', '{ a ≤ result }'), null, null, { antt }).proved, false); assert.equal(diff(crate(F, UP('n + 1')), crate(F, UP('1 + n')), 'src/lib.rt', { antt }).functions.length, 0); assert.equal(look('fn f(a: u8) -> u8 requires { a < 3 × 5 < a } ensures { result ≡ 9 } { 1 }', { antt }).proved, true);
});
test('MCP: contract and diff', () => { const call = (name, args) => handle({ id: 1, method: 'tools/call', params: { name, arguments: args } }).result.content[0].text; assert.match(call('rattle_contract', { source: 'fn f(a: u8) -> u8 ensures { result ≤ a } { a }' }), /LOOSE/); assert.match(call('rattle_diff', { before: MAX, after: MAX.replace('≡ max a b', '≤ 255') }), /WEAKER/); });
test('diff --base reads the other version from git', { skip: spawnSync('git', ['--version']).error ? 'no git' : false }, () => {
  const d = fs.mkdtempSync(path.join(os.tmpdir(), 'charmer-git-')), git = (...a) => spawnSync('git', ['-c', 'user.name=t', '-c', 'user.email=t@t', '-c', 'commit.gpgsign=false', ...a], { cwd: d, encoding: 'utf8' }); try { fs.mkdirSync(path.join(d, 'c/src'), { recursive: true }); const file = path.join(d, 'c/src/lib.rt'); fs.writeFileSync(file, MAX); git('init', '-q'); git('add', '.'); git('commit', '-qm', 'a'); const run = () => spawnSync(process.execPath, [fileURLToPath(new URL('../bin/charmer.js', import.meta.url)), 'diff', '--base', 'HEAD'], { cwd: d, encoding: 'utf8' }); assert.equal(run().status, 0); fs.writeFileSync(file, MAX.replace('≡ max a b', '≤ 255')); const r = run(); assert.equal(r.status, 1, r.stderr); assert.match(r.stdout, /WEAKER {2}f/); } finally { fs.rmSync(d, { recursive: true, force: true }); }
});
