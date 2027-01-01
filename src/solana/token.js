// What a token's own rules let its makers do. A token makes a promise too: the supply is what it says,
// and what you hold stays yours to move. Whether that promise is tight is written on chain, in the mint.
// This reads it. It says nothing about price, and nothing about the people, only about the rules.
import { call, isAddress } from './rpc.js';
export const CHARMER_MINT = 'Hd8tEA6exR8qDbVqvKWELvNTr15pUMVBpXQHoe3ypump';   // made by someone in the community, not by this project
const PROGRAMS = { TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA: 'token', TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb: 'token-2022' };
// Token-2022 extensions that change what a holder can count on, and what each one lets someone do.
const EXT = {
  permanentDelegate: 'a permanent delegate can move or burn tokens out of any account',
  transferHook: 'every transfer runs another program, which can refuse it',
  transferFeeConfig: 'a fee is taken out of every transfer, and it can be changed',
  nonTransferable: 'the tokens cannot be moved at all',
  defaultAccountState: 'new accounts can start frozen',
  confidentialTransferMint: 'balances can be hidden, so supply held is harder to audit',
  pausableConfig: 'all transfers can be paused',
};
const alias = m => (m === 'charmer' ? CHARMER_MINT : m);

/** Read a mint and say what its rules still allow. Never throws on a finding, only on not being able to look. */
export async function token(mintArg, o = {}) {
  const mint = alias(mintArg); if (!isAddress(mint)) throw new Error(`${mintArg} is not a Solana address`);
  const acc = (await call('getAccountInfo', [mint, { encoding: 'jsonParsed' }], o))?.value;
  if (!acc) throw new Error(`there is no account at ${mint}`);
  const program = PROGRAMS[acc.owner]; const info = acc.data?.parsed?.info;
  if (!program || acc.data?.parsed?.type !== 'mint' || !info) throw new Error(`${mint} is an account, but not a token mint`);
  const supply = BigInt(info.supply), findings = [];
  if (info.mintAuthority) findings.push({ kind: 'can-mint', who: info.mintAuthority });
  if (info.freezeAuthority) findings.push({ kind: 'can-freeze', who: info.freezeAuthority });
  for (const e of info.extensions ?? []) if (EXT[e.extension]) findings.push({ kind: 'extension', name: e.extension, means: EXT[e.extension] });
  let holders = null, gap = null;
  try {
    const top = (await call('getTokenLargestAccounts', [mint], o))?.value ?? [];
    const share = a => supply ? Number(BigInt(a.amount) * 1000000n / supply) / 10000 : 0;
    holders = top.map(a => ({ account: a.address, share: share(a) }));
  } catch (e) { gap = e.message; }   // some nodes refuse this call; the rules above still stand without it
  const status = findings.length ? 'loose' : 'tight';
  return { mint, program, decimals: info.decimals, supply: info.supply, status, findings, holders, gap,
    top1: holders?.[0]?.share ?? null, top10: holders ? +holders.slice(0, 10).reduce((s, h) => s + h.share, 0).toFixed(2) : null };
}

const SAY = {
  'can-mint': f => `More can be minted. ${f.who} holds the mint authority, so the supply is not fixed.`,
  'can-freeze': f => `Accounts can be frozen. ${f.who} holds the freeze authority and can stop a holder from moving theirs.`,
  extension: f => `It uses ${f.name}: ${f.means}.`,
};
export function render(r) {
  const out = [`${r.status === 'tight' ? 'EXACT   ' : 'LOOSE   '}${r.mint}`];
  for (const f of r.findings) out.push(`          ${SAY[f.kind](f)}`);
  if (r.status === 'tight') out.push('          Nobody can mint more and nobody can freeze an account. The rules of this token cannot be changed by anyone.');
  if (r.holders?.length) out.push(`          The largest account holds ${r.top1}% and the ten largest hold ${r.top10}%.`,
    '          A large account is often a pool or a launch curve and not a person. Charmer cannot tell which from here.');
  else if (r.gap) out.push(`          Couldn't read the largest holders: ${r.gap}`);
  out.push('', 'This is what the rules allow, read off the chain. It says nothing about price or about who is behind it.');
  return out.join('\n');
}

/** How much of a token a wallet holds. */
export async function holding(wallet, mintArg = CHARMER_MINT, o = {}) {
  const mint = alias(mintArg); if (!isAddress(wallet)) throw new Error(`${wallet} is not a Solana address`); if (!isAddress(mint)) throw new Error(`${mintArg} is not a Solana address`);
  const r = (await call('getTokenAccountsByOwner', [wallet, { mint }, { encoding: 'jsonParsed' }], o))?.value ?? [];
  let raw = 0n, decimals = 0; for (const a of r) { const t = a.account?.data?.parsed?.info?.tokenAmount; if (t) { raw += BigInt(t.amount); decimals = t.decimals; } }
  const whole = decimals ? Number(raw / 10n ** BigInt(decimals)) : Number(raw);
  return { wallet, mint, accounts: r.length, raw: raw.toString(), decimals, amount: whole, holds: raw > 0n };
}
export const renderHolding = h => h.holds ? `HOLDS   ${h.wallet}\n          ${h.amount.toLocaleString('en-US')} of ${h.mint}` : `NONE    ${h.wallet}\n          It holds none of ${h.mint}.`;
