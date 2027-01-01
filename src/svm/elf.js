// Reads a Solana program file the way the v3 loader does: the ELF header and the program headers, and
// nothing else. The symbol table is read too, but only to name functions for people.
export const TEXT = 0x100000000n;
export function readElf(b) {
  const bad = why => { throw new Error(`not a Solana program file: ${why}`); };
  if (!Buffer.isBuffer(b)) b = Buffer.from(b); if (b.length < 64 || b.readUInt32BE(0) !== 0x7f454c46) bad('it has no ELF header'); if (b[4] !== 2 || b[5] !== 1) bad('it is not 64-bit little-endian');
  const machine = b.readUInt16LE(18), flags = b.readUInt32LE(48), entry = b.readBigUInt64LE(24), phoff = Number(b.readBigUInt64LE(32)), shoff = Number(b.readBigUInt64LE(40)), phsz = b.readUInt16LE(54), phn = b.readUInt16LE(56), shsz = b.readUInt16LE(58), shn = b.readUInt16LE(60);
  if (machine !== 247 && machine !== 263) bad(`machine ${machine} is not BPF`);
  const ph = []; for (let i = 0; i < phn; i++) { const o = phoff + i * phsz; if (o + 56 > b.length) bad('a program header is past the end'); ph.push({ type: b.readUInt32LE(o), flags: b.readUInt32LE(o + 4), off: Number(b.readBigUInt64LE(o + 8)), vaddr: b.readBigUInt64LE(o + 16), size: Number(b.readBigUInt64LE(o + 32)) }); }
  const notes = []; if (flags !== 3) notes.push(`its e_flags say sBPF v${flags}, and Charmer's machine is v3`);
  const x = ph.find(p => p.type === 1 && p.flags & 1), r = ph.find(p => p.type === 1 && !(p.flags & 1));
  if (!x) bad('it has no executable segment'); if (x.off + x.size > b.length || x.size % 8) bad('its code segment is cut short'); if (x.vaddr !== TEXT) notes.push(`its code loads at 0x${x.vaddr.toString(16)}, not 0x100000000`);
  const text = b.subarray(x.off, x.off + x.size), rodata = r ? b.subarray(r.off, r.off + r.size) : Buffer.alloc(0); if (r && r.vaddr !== 0n) notes.push('its read-only data does not load at 0');
  const e = entry - x.vaddr; if (e < 0n || e % 8n || e >= BigInt(x.size)) bad('its entry point is outside the code');
  const functions = []; // names, when the file carries them
  try { for (let i = 0; i < shn; i++) { const o = shoff + i * shsz; if (b.readUInt32LE(o + 4) !== 2) continue; const so = Number(b.readBigUInt64LE(o + 24)), ss = Number(b.readBigUInt64LE(o + 32)), link = b.readUInt32LE(o + 40), lo = shoff + link * shsz, st = Number(b.readBigUInt64LE(lo + 24));
    for (let k = 24; k + 24 <= ss; k += 24) { const nm = b.readUInt32LE(so + k), info = b[so + k + 4], v = b.readBigUInt64LE(so + k + 8) - x.vaddr; if ((info & 15) !== 2 || v < 0n || v % 8n) continue; let z = st + nm; while (b[z]) z++; functions.push({ name: b.toString('utf8', st + nm, z), pc: Number(v / 8n) }); } } } catch { /* a file without readable symbols is still a program */ }
  functions.sort((a, c) => a.pc - c.pc); return { text, rodata, entry: Number(e / 8n), functions, version: flags, notes, size: b.length };
}
