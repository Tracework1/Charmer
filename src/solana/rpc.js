// Asking a Solana node. One small JSON-RPC call, nothing installed. The node is whatever CHARMER_RPC
// names, or the public mainnet one, which is rate limited and is the first thing to swap if it refuses.
export const ENDPOINT = () => process.env.CHARMER_RPC || 'https://api.mainnet-beta.solana.com';
const B58 = /^[1-9A-HJ-NP-Za-km-z]{32,44}$/;
/** Whether a string is shaped like a Solana address. Checked before anything is sent anywhere. */
export const isAddress = s => typeof s === 'string' && B58.test(s);
export async function call(method, params, o = {}) {
  const fetcher = o.fetch ?? globalThis.fetch, url = o.rpc ?? ENDPOINT();
  let r; try { r = await fetcher(url, { method: 'POST', headers: { 'content-type': 'application/json' }, body: JSON.stringify({ jsonrpc: '2.0', id: 1, method, params }), signal: AbortSignal.timeout ? AbortSignal.timeout(o.ms ?? 15000) : undefined }); }
  catch (e) { throw new Error(`couldn't reach the Solana node at ${url}: ${e.name === 'TimeoutError' ? 'it took too long' : e.message}`); }
  if (r.status === 429) throw new Error(`the Solana node at ${url} is rate limiting. Set CHARMER_RPC to your own node and try again.`);
  if (!r.ok) throw new Error(`the Solana node at ${url} answered HTTP ${r.status}`);
  const j = await r.json(); if (j.error) throw new Error(`the Solana node refused ${method}: ${j.error.message ?? JSON.stringify(j.error)}`);
  return j.result;
}
