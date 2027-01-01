import test from 'node:test'; import assert from 'node:assert/strict';
import fs from 'node:fs'; import os from 'node:os'; import path from 'node:path'; import { spawnSync } from 'node:child_process'; import { fileURLToPath } from 'node:url';
import { token, render, holding, renderHolding, CHARMER_MINT } from '../src/solana/token.js'; import { isAddress, call } from '../src/solana/rpc.js';
import { anchor, renderAnchor, rattleOnSolana, renderRattle } from '../src/solana/program.js';

const bin = fileURLToPath(new URL('../bin/charmer.js', import.meta.url));
const TOKEN = 'TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA', T22 = 'TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb', WHO = 'Auth111111111111111111111111111111111111111', WALLET = 'Ho1der11111111111111111111111111111111111111';
const reply = b => ({ ok: true, status: 200, json: async () => ({ result: b }) });
// a fake node: a mint, its largest accounts, and one wallet's token accounts
const node = (info, o = {}) => { const asked = []; const f = async (u, q) => { const r = JSON.parse(q.body); asked.push(r.method);
  if (r.method === 'getAccountInfo') return reply({ value: o.none ? null : { owner: o.owner ?? TOKEN, data: { parsed: { type: o.type ?? 'mint', info } } } });
  if (r.method === 'getTokenLargestAccounts') return o.noTop ? { ok: true, status: 200, json: async () => ({ error: { message: 'not supported here' } }) } : reply({ value: [{ address: 'Pool', amount: '200' }, { address: 'B', amount: '50' }] });
  return reply({ value: [{ account: { data: { parsed: { info: { tokenAmount: { amount: '1500000', decimals: 6 } } } } } }, { account: { data: { parsed: { info: { tokenAmount: { amount: '500000', decimals: 6 } } } } } }] }); }; f.asked = asked; return f; };
const FIXED = { mintAuthority: null, freezeAuthority: null, supply: '1000', decimals: 6 };

test('a token whose rules nobody can change is exact', async () => {
  const r = await token(CHARMER_MINT, { fetch: node(FIXED) });
  assert.equal(r.status, 'tight'); assert.deepEqual(r.findings, []); assert.equal(r.top1, 20); assert.equal(r.top10, 25);
  assert.match(render(r), /^EXACT/); assert.match(render(r), /says nothing about price/); assert.match(render(r), /often a pool/);
  assert.equal((await token('charmer', { fetch: node(FIXED) })).mint, CHARMER_MINT, 'charmer names the community token');
});

test('a token someone can still mint or freeze is loose, and it says who', async () => {
  const r = await token(CHARMER_MINT, { fetch: node({ ...FIXED, mintAuthority: WHO, freezeAuthority: WHO }) });
  assert.equal(r.status, 'loose'); assert.deepEqual(r.findings.map(f => f.kind), ['can-mint', 'can-freeze']);
  assert.match(render(r), /^LOOSE/); assert.match(render(r), new RegExp(`${WHO} holds the mint authority`));
  const ext = await token(CHARMER_MINT, { fetch: node({ ...FIXED, extensions: [{ extension: 'permanentDelegate' }, { extension: 'metadataPointer' }] }, { owner: T22 }) });
  assert.equal(ext.program, 'token-2022'); assert.deepEqual(ext.findings.map(f => f.name), ['permanentDelegate'], 'a harmless extension is not a finding');
});

test('nothing is sent anywhere for something that is not an address', async () => {
  const f = node(FIXED); await assert.rejects(token('not-an-address', { fetch: f }), /not a Solana address/); await assert.rejects(holding('0x1234', undefined, { fetch: f }), /not a Solana address/);
  assert.deepEqual(f.asked, []); assert.ok(isAddress(CHARMER_MINT)); assert.ok(!isAddress('O0Il'));
});

test('an account that is not a mint, or is not there, is said plainly', async () => {
  await assert.rejects(token(CHARMER_MINT, { fetch: node(FIXED, { none: true }) }), /no account at/);
  await assert.rejects(token(CHARMER_MINT, { fetch: node(FIXED, { type: 'account' }) }), /not a token mint/);
  await assert.rejects(token(CHARMER_MINT, { fetch: node(FIXED, { owner: 'Other' }) }), /not a token mint/);
});

test('a node that refuses is a clear message, and a missing holder list does not hide the rules', async () => {
  await assert.rejects(call('getAccountInfo', [], { fetch: async () => ({ ok: false, status: 429 }) }), /rate limiting.*CHARMER_RPC/);
  await assert.rejects(call('getAccountInfo', [], { fetch: async () => { throw new TypeError('fetch failed'); } }), /couldn't reach the Solana node/);
  const r = await token(CHARMER_MINT, { fetch: node({ ...FIXED, mintAuthority: WHO }, { noTop: true }) });
  assert.equal(r.status, 'loose'); assert.equal(r.holders, null); assert.match(render(r), /Couldn't read the largest holders/);
});

test('a holding adds up every account the wallet has for that token', async () => {
  const h = await holding(WALLET, undefined, { fetch: node(FIXED) });
  assert.deepEqual([h.accounts, h.raw, h.amount, h.holds, h.mint], [2, '2000000', 2, true, CHARMER_MINT]); assert.match(renderHolding(h), /^HOLDS/);
  const none = await holding(WALLET, undefined, { fetch: async () => reply({ value: [] }) }); assert.equal(none.holds, false); assert.match(renderHolding(none), /^NONE/);
});

test('anchor patterns are found on the line they are on', () => {
  const src = ["use anchor_lang::prelude::*;", "#[derive(Accounts)]", "pub struct W<'info> {", "    pub authority: AccountInfo<'info>,", "    /// CHECK: only read", "    pub oracle: UncheckedAccount<'info>,",
    "    #[account(init_if_needed, payer = payer, space = 16)]", "    pub vault: Account<'info, Vault>,", "}", "pub fn w(ctx: Context<W>, n: u64) -> Result<()> {", "    ctx.accounts.vault.balance -= n; // balance += 1", "    for a in ctx.remaining_accounts {}", "    invoke(&ix, &accs)?; Ok(()) }"].join('\n');
  const r = anchor(src); assert.deepEqual(r.findings.map(f => [f.kind, f.line]), [['unchecked-account', 4], ['reinit', 7], ['wrapping-math', 11], ['remaining-accounts', 12], ['raw-invoke', 13]]);
  assert.ok(!r.findings.some(f => f.line === 6), 'a CHECK comment answers for an account that is not an authority');
  assert.equal(anchor(src.replace('pub oracle', 'pub admin').replace('pub authority: AccountInfo', 'pub authority: Signer')).findings[0].line, 6, 'but never for one that is');
  assert.match(renderAnchor(r, 'lib.rs'), /not a proof and not an audit/); assert.match(renderAnchor(anchor('fn a() {}'), 'x.rs'), /^QUIET[\s\S]*not an audit/);
});

test('a rattle file bound for solana is told its contract will not be enforced there', () => {
  const r = rattleOnSolana('fn fee(x: u64) -> u64 requires { x < 9 } ensures { result <= x } { x / 2 } // Vec\nfn g(v: Vec<u8>, w: u128) {}');
  assert.equal(r.contracts, 2); assert.deepEqual(r.findings.map(f => [f.what, f.line]), [['Vec', 2], ['u128', 2]], 'a word in a comment is not a use');
  assert.match(renderRattle(r, 'lib.rt'), /sets them aside/); assert.match(renderRattle(rattleOnSolana('fn a() {}'), 'a.rt'), /no contract in this file/);
});

test('the command line checks the address before it does anything', () => {
  const run = (...a) => spawnSync('node', [bin, ...a], { encoding: 'utf8' });
  const bad = run('token', 'nope'); assert.equal(bad.status, 2); assert.match(bad.stderr, /not a Solana address/);
  assert.equal(run('token').status, 2); assert.equal(run('holder').status, 2); assert.equal(run('solana').status, 2);
  const d = fs.mkdtempSync(path.join(os.tmpdir(), 'charmer-sol-')); try {
    fs.writeFileSync(path.join(d, 'lib.rs'), "use anchor_lang::prelude::*;\npub struct W<'info> { pub authority: AccountInfo<'info> }");
    const r = run('solana', path.join(d, 'lib.rs')); assert.equal(r.status, 1); assert.match(r.stdout, /^LOOK/);
  } finally { fs.rmSync(d, { recursive: true, force: true, maxRetries: 5 }); }
});
