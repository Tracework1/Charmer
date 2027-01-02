// Is the program on chain the program that was checked, and can it be swapped? A proof or a test is
// about one exact file. On Solana an upgradeable program's bytes belong to whoever holds its upgrade
// authority, so a verdict about today's bytes lasts only as long as that key does nothing.
import crypto from 'node:crypto'; import { call, isAddress } from './rpc.js'; import { readElf } from '../svm/elf.js'; import { decodeAll, verify, SYSCALLS } from '../svm/isa.js';
const ABC = '123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz';
export function b58(buf) { let n = BigInt('0x' + (Buffer.from(buf).toString('hex') || '0')), s = ''; while (n > 0n) { s = ABC[Number(n % 58n)] + s; n /= 58n; } for (const b of buf) { if (b) break; s = '1' + s; } return s; }
export const UPGRADEABLE = 'BPFLoaderUpgradeab1e11111111111111111111111', FIXED = ['BPFLoader2111111111111111111111111111111111', 'BPFLoader1111111111111111111111111111111111'], V4 = 'LoaderV411111111111111111111111111111111111';
const account = async (address, o) => { const r = await call('getAccountInfo', [address, { encoding: 'base64', commitment: 'finalized' }], o); if (!r?.value) return null; return { owner: r.value.owner, executable: !!r.value.executable, data: Buffer.from(r.value.data[0], 'base64') }; };
const sha = b => crypto.createHash('sha256').update(b).digest('hex');
/** Cuts the zeros a program's data account is padded with: the loader allocates room to grow. */
const trim = b => { let n = b.length; while (n > 0 && b[n - 1] === 0) n--; return b.subarray(0, n + ((8 - (n % 8)) % 8) > b.length ? b.length : n + ((8 - (n % 8)) % 8)); };
/** o: { elf: Buffer of the file that was checked, fetch, rpc }. status: sealed, open, differs, and what it found. */
export async function sealed(program, o = {}) {
  if (!isAddress(program)) throw new Error(`${program} is not a Solana address`);
  const p = await account(program, o); if (!p) throw new Error(`there is no account at ${program}. On another cluster? Set CHARMER_RPC to a node of that cluster.`);
  const out = { program, loader: p.owner, authority: null, slot: null, status: 'open', findings: [] }; let code;
  if (p.owner === UPGRADEABLE) {
    if (p.data.length < 36 || p.data.readUInt32LE(0) !== 2) throw new Error(`${program} belongs to the upgradeable loader but is not a program account. Give the program's own address, not its data account or a buffer.`);
    out.dataAccount = b58(p.data.subarray(4, 36)); const d = await account(out.dataAccount, o); if (!d || d.data.length < 45 || d.data.readUInt32LE(0) !== 3) throw new Error(`the program's data account ${out.dataAccount} is missing or is not program data. The program may have been closed.`);
    out.slot = Number(d.data.readBigUInt64LE(4)); out.authority = d.data[12] === 1 ? b58(d.data.subarray(13, 45)) : null; code = d.data.subarray(45);
  } else if (FIXED.includes(p.owner)) { code = p.data; out.fixedLoader = true; }
  else if (p.owner === V4) throw new Error(`${program} is deployed with loader v4, which Charmer does not read yet`);
  else throw new Error(`${program} is not a program: its owner is ${p.owner}, which is not a BPF loader`);
  const elf = trim(code); if (o.keep) Object.defineProperty(out, 'file', { value: Buffer.from(elf) }); out.onChain = { bytes: elf.length, sha256: sha(elf) };
  try { const e = readElf(elf), ins = decodeAll(e.text); out.onChain.version = e.version; out.onChain.instructions = ins.length; out.onChain.syscalls = [...new Set(ins.filter(i => i.k === 'syscall').map(i => SYSCALLS.get(i.hash) ?? `0x${i.hash.toString(16)}`))].sort(); if (e.version === 3) out.onChain.refused = verify(ins).length; } catch (e) { out.onChain.unreadable = e.message; }
  if (o.elf) { const mine = trim(Buffer.from(o.elf)); out.checked = { bytes: mine.length, sha256: sha(mine) }; out.match = mine.equals(elf); if (!out.match) { let at = 0; while (at < mine.length && at < elf.length && mine[at] === elf[at]) at++; out.firstDifference = at; out.findings.push({ kind: 'differs', say: `the program on chain is not the file that was checked: they part ways at byte ${at}${mine.length !== elf.length ? `, and they are ${mine.length} and ${elf.length} bytes long` : ''}` }); } }
  if (out.authority) out.findings.push({ kind: 'can-replace', who: out.authority, say: `${out.authority} holds the upgrade authority and can replace every byte of this program in one transaction` });
  out.status = out.match === false ? 'differs' : out.authority ? 'open' : 'sealed'; return out;
}
export function render(r) {
  const c = r.onChain, out = []; const head = r.status === 'sealed' ? `SEALED  ${r.program}` : r.status === 'differs' ? `DIFFERS  ${r.program}` : `OPEN  ${r.program}`; out.push(head, '');
  out.push(`  on chain   ${c.bytes.toLocaleString('en-US')} bytes, sha256 ${c.sha256}`); if (r.checked) out.push(`  checked    ${r.checked.bytes.toLocaleString('en-US')} bytes, sha256 ${r.checked.sha256}`);
  out.push('             (sizes and hashes leave out the zeros a program file and its account are padded with)');
  if (r.slot !== null) out.push(`  deployed   slot ${r.slot.toLocaleString('en-US')} (the last time its bytes were written)`);
  if (c.unreadable) out.push(`  code       Charmer could not read it as a program (${c.unreadable.replace(/^not a Solana program file: /, '')})`); else out.push(`  code       sBPF v${c.version}, ${c.instructions.toLocaleString('en-US')} instructions${c.syscalls.length ? `, asks the runtime for: ${c.syscalls.join(', ')}` : ''}`);
  out.push('');
  if (r.match === true) out.push('The program on chain is byte for byte the file that was checked.'); for (const f of r.findings) out.push(`${f.kind === 'differs' ? 'Not the same program' : 'Can be replaced'}: ${f.say}.`);
  if (r.status === 'sealed') out.push(r.fixedLoader ? 'It was deployed with a loader that has no upgrades, so these bytes are the program for good.' : 'Its upgrade authority is gone, so these bytes are the program for good.', r.checked ? 'Whatever was shown about the checked file is true of what runs.' : 'Give --elf FILE.so to compare it with the file that was proved or tested.');
  else if (r.status === 'open') out.push('', `So anything proved or tested about these bytes holds until that key signs an upgrade${r.match === true ? ', and not after' : ''}. A program is only as final as its upgrade authority.`, 'To seal it: solana program set-upgrade-authority PROGRAM --final');
  else out.push('', 'Nothing that was shown about the checked file says anything about what runs at this address.');
  return out.join('\n');
}
