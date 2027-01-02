// The bytes a Solana program is handed: Agave's serialized parameters, in the aligned layout the
// loader uses (and svm-antt's Serial models). A count, then each account in full or as an 8-byte
// stub when it repeats an earlier one, then the instruction data and the program's own address.
export const REALLOC = 10240;
/** accounts: [{ key, owner, lamports, data, signer, writable, executable, dup }] with 32-byte keys; dup is the index it repeats. */
export function serialize(accounts, data, programId) {
  const parts = []; const u64 = v => { const b = Buffer.alloc(8); b.writeBigUInt64LE(BigInt.asUintN(64, BigInt(v))); return b; }; parts.push(u64(accounts.length));
  for (const a of accounts) {
    if (a.dup !== undefined) { const b = Buffer.alloc(8); b[0] = a.dup; parts.push(b); continue; }
    const d = a.data ?? Buffer.alloc(0), head = Buffer.alloc(8); head[0] = 0xff; head[1] = a.signer ? 1 : 0; head[2] = a.writable ? 1 : 0; head[3] = a.executable ? 1 : 0;
    parts.push(head, a.key, a.owner, u64(a.lamports ?? 0), u64(d.length), d, Buffer.alloc(REALLOC + ((8 - (d.length % 8)) % 8)), u64(a.rentEpoch ?? 0));
  }
  parts.push(u64(data.length), data, programId); return Buffer.concat(parts);
}
/** What the runtime reads back after the program exits: each account's lamports, owner and data. */
export function readBack(buf, lens) { // lens: each account's length before, when the program may have resized one. Its room was laid out from that
  const n = Number(buf.readBigUInt64LE(0)), out = []; let o = 8;
  for (let i = 0; i < n; i++) { if (buf[o] !== 0xff) { out.push({ dup: buf[o] }); o += 8; continue; } const len = Number(buf.readBigUInt64LE(o + 80)); out.push({ key: buf.subarray(o + 8, o + 40), owner: Buffer.from(buf.subarray(o + 40, o + 72)), lamports: buf.readBigUInt64LE(o + 72), data: Buffer.from(buf.subarray(o + 88, o + 88 + len)) }); const was = lens?.[i] ?? len; if (len > was + REALLOC) throw new Error('an account grew past its room'); o += 88 + was + REALLOC + ((8 - (was % 8)) % 8) + 8; }
  return out;
}
