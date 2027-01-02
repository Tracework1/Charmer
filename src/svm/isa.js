// The sBPF v3 instruction set, as Solana runs it: SIMD-0178 static syscalls, SIMD-0189 strict ELF,
// SIMD-0377 jmp32. Written from the solana-sbpf interpreter's rules, and read against the machine in
// aeyakovenko/svm-antt (src/sBPF/Isa.antt), which is the model the Solana proofs trust. This is a
// third, independent reading of the same machine, so that a disagreement shows up somewhere.
export const ALU = ['add', 'sub', 'mul', 'div', 'or', 'and', 'lsh', 'rsh', 'neg', 'mod', 'xor', 'mov', 'arsh'];
export const JMP = { 1: 'jeq', 2: 'jgt', 3: 'jge', 4: 'jset', 5: 'jne', 6: 'jsgt', 7: 'jsge', 10: 'jlt', 11: 'jle', 12: 'jslt', 13: 'jsle' };
const WIDTH = { 0x61: 4, 0x69: 2, 0x71: 1, 0x79: 8, 0x63: 4, 0x6b: 2, 0x73: 1, 0x7b: 8, 0x62: 4, 0x6a: 2, 0x72: 1, 0x7a: 8 };
/** Murmur3 (x86, 32 bit, seed 0): how sBPF names a syscall. */
export function murmur3(s) {
  const d = Buffer.from(s); let h = 0, i = 0; const c1 = 0xcc9e2d51, c2 = 0x1b873593; const rotl = (x, r) => (x << r) | (x >>> (32 - r));
  for (; i + 4 <= d.length; i += 4) { let k = d.readUInt32LE(i); k = Math.imul(k, c1); k = rotl(k, 15); k = Math.imul(k, c2); h ^= k; h = rotl(h, 13); h = (Math.imul(h, 5) + 0xe6546b64) | 0; }
  let k = 0; const t = d.length & 3; if (t === 3) k ^= d[i + 2] << 16; if (t >= 2) k ^= d[i + 1] << 8; if (t >= 1) { k ^= d[i]; k = Math.imul(k, c1); k = rotl(k, 15); k = Math.imul(k, c2); h ^= k; }
  h ^= d.length; h ^= h >>> 16; h = Math.imul(h, 0x85ebca6b); h ^= h >>> 13; h = Math.imul(h, 0xc2b2ae35); h ^= h >>> 16; return h >>> 0;
}
export const SYSCALLS = new Map(['abort', 'sol_panic_', 'sol_log_', 'sol_log_64_', 'sol_log_pubkey', 'sol_log_compute_units_', 'sol_log_data', 'sol_memcpy_', 'sol_memmove_', 'sol_memset_', 'sol_memcmp_', 'sol_invoke_signed_c', 'sol_invoke_signed_rust', 'sol_create_program_address', 'sol_try_find_program_address', 'sol_sha256', 'sol_keccak256', 'sol_blake3', 'sol_secp256k1_recover', 'sol_get_clock_sysvar', 'sol_get_rent_sysvar', 'sol_get_epoch_schedule_sysvar', 'sol_get_sysvar', 'sol_set_return_data', 'sol_get_return_data', 'sol_get_stack_height', 'sol_get_processed_sibling_instruction', 'sol_remaining_compute_units', 'sol_curve_validate_point', 'sol_curve_group_op', 'sol_poseidon', 'sol_alt_bn128_group_op', 'sol_big_mod_exp', 'sol_alloc_free_'].map(n => [murmur3(n), n]));
/** One 8-byte slot, decoded. k is what kind of instruction it is, or 'bad'. */
export function decode(b, at = 0) {
  const opc = b[at], dst = b[at + 1] & 15, src = b[at + 1] >> 4, off = b.readInt16LE(at + 2), imm = b.readInt32LE(at + 4), cls = opc & 7, x = { opc, dst, src, off, imm };
  if (cls === 7 || cls === 4) { const op = ALU[opc >> 4]; if (!op || (op === 'neg' && opc & 8)) return { ...x, k: 'bad' }; return { ...x, k: cls === 7 ? 'alu64' : 'alu32', op, reg: !!(opc & 8) }; }
  if (opc === 0x18) return { ...x, k: 'lddw' }; if (opc === 0) return { ...x, k: 'lddw2' };
  if ([0x61, 0x69, 0x71, 0x79].includes(opc)) return { ...x, k: 'ldx', w: WIDTH[opc] }; if ([0x63, 0x6b, 0x73, 0x7b].includes(opc)) return { ...x, k: 'stx', w: WIDTH[opc] }; if ([0x62, 0x6a, 0x72, 0x7a].includes(opc)) return { ...x, k: 'st', w: WIDTH[opc] };
  if (opc === 0x05) return { ...x, k: 'ja' }; if (opc === 0x85) return src === 1 ? { ...x, k: 'call' } : src === 0 ? { ...x, k: 'syscall', hash: imm >>> 0 } : { ...x, k: 'bad' }; if (opc === 0x8d) return { ...x, k: 'callx' }; if (opc === 0x95) return { ...x, k: 'exit' };
  if ((cls === 5 || cls === 6) && JMP[opc >> 4]) return { ...x, k: cls === 5 ? 'jmp' : 'jmp32', op: JMP[opc >> 4], reg: !!(opc & 8) };
  return { ...x, k: 'bad' };
}
export const decodeAll = text => { const out = []; for (let i = 0; i + 8 <= text.length; i += 8) out.push(decode(text, i)); return out; };
const so = n => (n >= 0 ? `+${n}` : `${n}`);
/** One instruction as text, in the spelling rattlec's listing uses. */
export function show(i) {
  const s = i.reg ? `r${i.src}` : `${i.imm}`;
  switch (i.k) {
    case 'alu64': return i.op === 'neg' ? `neg64 r${i.dst}` : `${i.op}64 r${i.dst}, ${s}`; case 'alu32': return i.op === 'neg' ? `neg32 r${i.dst}` : `${i.op}32 r${i.dst}, ${s}`;
    case 'lddw': return `lddw r${i.dst}, ${'0x' + (i.imm >>> 0).toString(16)}`; case 'lddw2': return `  (high 0x${(i.imm >>> 0).toString(16)})`;
    case 'ldx': return `ldx${'bhw d'[i.w >> 1] === ' ' ? 'w' : { 1: 'b', 2: 'h', 4: 'w', 8: 'dw' }[i.w]} r${i.dst}, [r${i.src}${so(i.off)}]`; case 'stx': return `stx${{ 1: 'b', 2: 'h', 4: 'w', 8: 'dw' }[i.w]} [r${i.dst}${so(i.off)}], r${i.src}`; case 'st': return `st${{ 1: 'b', 2: 'h', 4: 'w', 8: 'dw' }[i.w]} [r${i.dst}${so(i.off)}], ${i.imm}`;
    case 'ja': return `ja ${so(i.off)}`; case 'jmp': return `${i.op} r${i.dst}, ${s}, ${so(i.off)}`; case 'jmp32': return `${i.op}32 r${i.dst}, ${s}, ${so(i.off)}`;
    case 'call': return `call ${so(i.imm)}`; case 'syscall': return `syscall ${SYSCALLS.get(i.hash) ?? '0x' + i.hash.toString(16)}`; case 'callx': return `callx r${i.dst}`; case 'exit': return 'exit';
    default: return `.byte 0x${i.opc.toString(16).padStart(2, '0')}`;
  }
}
/** What a loader's verifier would refuse, and what this machine can't name. [{ pc, why }] */
export function verify(code) {
  const bad = [], n = code.length, say = (pc, why) => bad.push({ pc, why }); const second = pc => code[pc]?.k === 'lddw2';
  code.forEach((i, pc) => {
    if (i.k === 'bad') return say(pc, `byte 0x${i.opc.toString(16)} is no sBPF v3 instruction`);
    if (i.k === 'lddw2') { if (code[pc - 1]?.k !== 'lddw') say(pc, 'an empty slot that is not the second half of an lddw'); return; }
    if (i.dst > 10 || (i.reg || ['ldx', 'stx'].includes(i.k)) && i.src > 10) say(pc, 'a register past r10');
    if (i.dst === 10 && ['alu64', 'alu32', 'lddw', 'ldx'].includes(i.k)) say(pc, 'it writes r10, the frame pointer');
    if (i.k === 'lddw' && !second(pc + 1)) say(pc, 'an lddw without its second slot');
    if (['ja', 'jmp', 'jmp32'].includes(i.k)) { const t = pc + 1 + i.off; if (t < 0 || t >= n) say(pc, `it jumps to ${t}, outside the code`); else if (second(t)) say(pc, `it jumps into the middle of the lddw at ${t - 1}`); }
    if (i.k === 'call') { const t = pc + 1 + i.imm; if (t < 0 || t >= n) say(pc, `it calls ${t}, outside the code`); else if (second(t)) say(pc, 'it calls into the middle of an lddw'); }
    if (i.k === 'syscall' && !SYSCALLS.has(i.hash)) say(pc, `syscall 0x${i.hash.toString(16)} is not one Charmer knows by name`);
    if ((i.k === 'alu64' || i.k === 'alu32') && !i.reg && (i.op === 'div' || i.op === 'mod') && i.imm === 0) say(pc, 'it divides by a constant zero');
    if ((i.k === 'alu64' || i.k === 'alu32') && !i.reg && ['lsh', 'rsh', 'arsh'].includes(i.op) && (i.imm < 0 || i.imm >= (i.k === 'alu64' ? 64 : 32))) say(pc, `it shifts a ${i.k === 'alu64' ? 64 : 32}-bit value by a constant ${i.imm}`);
  });
  if (n && !['exit', 'ja'].includes(code[n - 1].k) && code[n - 1].k !== 'lddw2') say(n - 1, 'the code can run off its end');
  return bad;
}
