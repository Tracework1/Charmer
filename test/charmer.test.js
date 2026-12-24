import { fileURLToPath } from 'node:url'; import test from 'node:test'; import assert from 'node:assert/strict'; import fs from 'node:fs'; import os from 'node:os'; import path from 'node:path'; import { spawnSync } from 'node:child_process';
import { parse, diagnose, render, ruleFor } from '../src/diagnostics.js'; import { scan, mask, obligations } from '../src/scan.js'; import { explain, say } from '../src/explain.js'; import { handle } from '../src/mcp.js'; import { RULES } from '../data/rules.js';
const here = f => new URL('./fixtures/' + f, import.meta.url), read = f => fs.readFileSync(here(f), 'utf8'), bin = fileURLToPath(new URL('../bin/charmer.js', import.meta.url));
const run = (args, input = '') => spawnSync('node', [bin, ...args], { input, encoding: 'utf8' });
const id = m => ruleFor(m)?.id;

test('reads every error in the compiler\'s own fixtures', () => {
  for (const f of ['bodies', 'indices', 'leaks']) { const t = read(f + '.stderr'); const list = parse(t); assert.equal(list.length, +/found (\d+) errors?/.exec(t)[1]); assert.ok(list.every(d => d.line && d.column && d.file === f + '.rt')); }
});
test('the right rule wins, not just any rule', () => {
  assert.equal(id('only a `const fn` can be called here, and no thread local can be used'), 'only-const-fn');
  assert.equal(id('`Linear` doesn\'t implement `Drop`'), 'no-drop');
  assert.equal(id('`A` doesn\'t implement `B`'), 'no-trait');
  assert.equal(id('this needs an `unsafe` block'), 'unsafe');
  assert.equal(id('this needs an impl of `core::ops::index::IndexMut`'), 'no-trait');
  assert.equal(id('neither the trait nor the type decides one of this impl\'s parameters'), 'unconstrained');
  assert.equal(id('neither the trait nor the type is from this crate'), 'orphan');
  assert.equal(id('clauses on an `async` closure aren\'t supported yet'), 'unsupported');
  assert.equal(id('this depends on itself, or on an item that has an error'), 'cascade');
  assert.equal(id('something never seen before'), undefined);
});
test('rules are complete and have their own ids', () => { assert.equal(new Set(RULES.map(r => r.id)).size, RULES.length); for (const r of RULES) assert.ok(r.title && r.why && r.fix && r.see, r.id); });
test('open goals are read by name, line and claim', () => {
  const [d] = diagnose(read('goals.txt')); assert.equal(d.rule.id, 'goals-left'); assert.equal(d.line, 3);
  assert.deepEqual(d.goals.map(g => [g.name, g.line, g.about.id]), [['overflow_add-sum', 4, 'overflow'], ['returns', null, 'returns']]);
  assert.match(render([d]), /is less than/);
});
test('an unknown error says so instead of guessing', () => assert.match(render(diagnose('error: zorp\n --> a.rt:1:1\n')), /no explanation for this one yet/));
test('bazel noise, colors and Windows line ends don\'t matter', () => { const l = parse('INFO: x\r\n\x1b[31merror: this place isn\'t mutable\x1b[0m\r\n --> a.rt:2:3\r\n'); assert.deepEqual([l.length, l[0].line, l[0].message], [1, 2, 'this place isn\'t mutable']); });

test('comments and strings are hidden, and offsets kept', () => { const s = 'a /* { /* } */ */ "}" \'{\' r#"}"# // }\nb'; const m = mask(s); assert.equal(m.length, s.length); assert.ok(!/[{}]/.test(m)); assert.ok(m.endsWith('\nb')); });
test('a lifetime isn\'t a character', () => assert.equal(mask("fn f<'a>(x: &'a u8)"), "fn f<'a>(x: &'a u8)"));
test('functions, clauses and attributes', () => {
  const s = scan(read('cat.rt')); assert.deepEqual(s.fns.map(f => f.name), ['write_all', 'copy', 'main']);
  assert.deepEqual(s.fns[0].clauses.map(c => c.kind), ['requires', 'always', 'ensures']); assert.deepEqual(s.fns[2].attrs, ['never_panics']); assert.equal(s.fns[0].ret, 'Result<(), Errno>');
});
test('generics with bounds and arrows', () => { const [f] = scan('pub fn go<F: Fn(u8) -> u8 + Drop>(f: F) -> Vec<u8> where F: Copy requires { ⊤ } { f(1); }').fns; assert.deepEqual([f.params, f.ret, f.clauses.length], ['f: F', 'Vec<u8>', 1]); });
test('likely goals', () => {
  const ids = b => obligations(scan(`fn f() { ${b} }`).fns[0]).map(o => o.id);
  assert.deepEqual(ids('a + b'), ['add']); assert.deepEqual(ids('x / 2'), []); assert.deepEqual(ids('x / y'), ['div']); assert.deepEqual(ids('&x; *y = 1; -> u8'), []);
  assert.deepEqual(ids('xs[i] as u8'), ['cast', 'index']); assert.deepEqual(ids('x.wrapping_add(y)'), []);
});
test('the Rust dialect has no operator goals', () => assert.doesNotMatch(explain('fn f(a: u8) -> u8 { a + 1 }', 'f.rs').text, /Likely to need/));
test('empty promises are called out', () => { assert.match(explain('fn f() requires { ⊥ } {}').text, /always false/); assert.match(explain('fn f() ensures { ⊤ } {}').text, /promises nothing/); });
test('clauses read aloud', () => {
  assert.equal(say('self.new ≡ self.old ++ [ value ]'), 'self afterwards equals self before the call followed by [ value ]');
  assert.equal(say('elim result [ Ok n ↦ n < 3 | Err _ ↦ ⊤ ]'), 'if the result is Ok n, then n is less than 3; if the result is Err _, then nothing in particular (always true)');
});

test('MCP: handshake, list, call and errors', () => {
  assert.equal(handle({ id: 1, method: 'initialize', params: { protocolVersion: '2025-06-18' } }).result.serverInfo.name, 'charmer'); assert.equal(handle({ method: 'notifications/initialized' }), null);
  assert.equal(handle({ id: 2, method: 'tools/list' }).result.tools.length, 11);
  assert.match(handle({ id: 3, method: 'tools/call', params: { name: 'rattle_explain_errors', arguments: { output: read('leaks.stderr') } } }).result.content[0].text, /linear/);
  assert.ok(handle({ id: 4, method: 'tools/call', params: { name: 'rattle_explain_code', arguments: {} } }).result.isError); assert.ok(handle({ id: 5, method: 'tools/call', params: { name: 'toString' } }).error);
});
test('MCP over real pipes', () => { const p = run(['mcp'], '{"jsonrpc":"2.0","id":1,"method":"ping"}\nnope\n'); assert.deepEqual(p.stdout.trim().split('\n').map(l => JSON.parse(l).error?.code ?? 'ok'), ['ok', -32700]); });
test('check keeps the build\'s own exit status', () => {
  const bad = run(['check', '--', 'node', '-e', 'console.error("error: this place isn\'t mutable\\n --> a.rt:1:1"); process.exit(3)']); assert.equal(bad.status, 3); assert.match(bad.stdout, /can't write through this/);
  assert.equal(run(['check', '--', 'node', '-e', '0']).status, 0); assert.equal(run(['check', '--', 'no-such-command']).status, 127);
});
test('new writes a crate, and never over one', () => {
  const d = path.join(fs.mkdtempSync(path.join(os.tmpdir(), 'ch-')), 'hello'); assert.equal(run(['new', d]).status, 0); assert.equal(run(['new', d]).status, 2); assert.equal(scan(fs.readFileSync(path.join(d, 'src/lib.rt'), 'utf8')).fns[0].name, 'max'); assert.equal(run(['new', '../Bad-Name']).status, 2);
});
test('every lesson prints', () => { assert.equal(run(['learn']).status, 0); assert.equal(run(['learn', 'loops']).status, 0); assert.equal(run(['learn', 'constructor']).status, 2); });
