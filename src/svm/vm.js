// An sBPF v3 machine. One step is one instruction is one compute unit, as in svm-antt's Isa: registers
// are u64 and wrap, division by zero faults, four regions at fixed addresses (read-only data at 0,
// stack at 2^33 in 4096-byte frames, a 32 KiB heap at 3·2^32, the input at 2^34), and r6..r9 and r10
// are saved and restored by the machine around every call.
import { decodeAll, SYSCALLS } from './isa.js'; import { play } from './world.js';
const M = (1n << 64n) - 1n, M32 = 0xffffffffn, STACK = 1n << 33n, HEAP = 3n << 32n, INPUT = 1n << 34n, FRAME = 4096n, DEPTH = 64;
const sx32 = v => (v & 0x80000000n ? v | 0xffffffff00000000n : v), sgn = v => (v >> 63n ? v - (1n << 64n) : v);
const alu64 = (op, a, b) => { switch (op) { case 'add': return (a + b) & M; case 'sub': return (a - b) & M; case 'mul': return (a * b) & M; case 'div': return b ? a / b : null; case 'mod': return b ? a % b : null; case 'or': return a | b; case 'and': return a & b; case 'xor': return a ^ b; case 'lsh': return (a << (b & 63n)) & M; case 'rsh': return a >> (b & 63n); case 'neg': return (-a) & M; case 'mov': return b; case 'arsh': return (sgn(a) >> (b & 63n)) & M; } };
const alu32 = (op, a, b) => { a &= M32; b &= M32; switch (op) { case 'add': return sx32((a + b) & M32); case 'sub': return sx32((a - b) & M32); case 'mul': return sx32((a * b) & M32); case 'div': return b ? a / b : null; case 'mod': return b ? a % b : null; case 'or': return a | b; case 'and': return a & b; case 'xor': return a ^ b; case 'lsh': return (a << (b & 31n)) & M32; case 'rsh': return a >> (b & 31n); case 'neg': return (-a) & M32; case 'mov': return b; case 'arsh': return (sgn(sx32(a)) >> (b & 31n)) & M32; } };
const cnd = (op, a, b) => { switch (op) { case 'jeq': return a === b; case 'jne': return a !== b; case 'jgt': return a > b; case 'jge': return a >= b; case 'jlt': return a < b; case 'jle': return a <= b; case 'jset': return (a & b) !== 0n; case 'jsgt': return sgn(a) > sgn(b); case 'jsge': return sgn(a) >= sgn(b); case 'jslt': return sgn(a) < sgn(b); case 'jsle': return sgn(a) <= sgn(b); } };
export class Program { constructor(elf) { this.code = decodeAll(elf.text); this.rodata = elf.rodata; this.entry = elf.entry; this.functions = elf.functions; } at(name) { return this.functions.find(f => f.name === name)?.pc; } }
/**
 * Runs code from pc until it exits its first frame. o: { pc, regs: [bigint], input: Buffer, budget, swap: Map(pc → insn) }
 * Gives { status, r0, r1, steps, logs, input, why, pcs }. status: exit, abort, fault, budget, blind (a syscall this machine doesn't play).
 */
export function run(prog, o = {}) {
  const code = prog.code, n = code.length, swap = o.swap, reg = new Array(11).fill(0n); (o.regs ?? []).forEach((v, i) => { reg[i] = BigInt.asUintN(64, BigInt(v)); });
  const stack = Buffer.alloc(Number(FRAME) * DEPTH), heap = Buffer.alloc(32768), input = o.input ? Buffer.from(o.input) : Buffer.alloc(0), ro = prog.rodata, frames = [], logs = [], seen = o.cover ? new Uint8Array(n) : null;
  reg[10] = STACK + FRAME; if (o.input && o.regs === undefined) reg[1] = INPUT; let pc = o.pc ?? prog.entry, steps = 0; const budget = o.budget ?? 200000;
  const region = (a, w, write) => { const r = a >> 32n, off = Number(a & M32); const m = r === 0n ? (write ? null : ro) : r === 2n ? stack : r === 3n ? heap : r === 4n ? input : null; return m && off + w <= m.length ? [m, off] : null; };
  const rd = (a, w) => { const x = region(a, w, false); if (!x) return null; const [m, f] = x; return w === 8 ? m.readBigUInt64LE(f) : BigInt(w === 4 ? m.readUInt32LE(f) : w === 2 ? m.readUInt16LE(f) : m[f]); };
  const wr = (a, w, v) => { const x = region(a, w, true); if (!x) return false; const [m, f] = x; if (w === 8) m.writeBigUInt64LE(v & M, f); else if (w === 4) m.writeUInt32LE(Number(v & M32), f); else if (w === 2) m.writeUInt16LE(Number(v & 0xffffn), f); else m[f] = Number(v & 0xffn); return true; };
  const bytes = (a, len, write) => { const x = region(a, Number(len), write); return x ? x[0].subarray(x[1], x[1] + Number(len)) : null; };
  let sys = 0; const done = (status, why) => ({ status, why: why ?? null, r0: reg[0], r1: reg[1], steps, logs, input, pc, pcs: seen, syscalls: sys });
  for (;;) {
    if (steps >= budget) return done('budget', `it had not finished after ${budget} instructions`); if (pc < 0 || pc >= n) return done('fault', 'it ran outside the code');
    const i = swap?.get(pc) ?? code[pc]; steps++; if (seen) seen[pc] = 1;
    switch (i.k) {
      case 'alu64': { const v = alu64(i.op, reg[i.dst], i.reg ? reg[i.src] : BigInt.asUintN(64, BigInt(i.imm))); if (v === null) return done('fault', 'it divided by zero'); reg[i.dst] = v; pc++; break; }
      case 'alu32': { const v = alu32(i.op, reg[i.dst], i.reg ? reg[i.src] : BigInt.asUintN(64, BigInt(i.imm))); if (v === null) return done('fault', 'it divided by zero'); reg[i.dst] = v; pc++; break; }
      case 'lddw': reg[i.dst] = BigInt(i.imm >>> 0) | (BigInt((swap?.get(pc + 1) ?? code[pc + 1])?.imm >>> 0) << 32n); pc += 2; break;
      case 'ldx': { const v = rd((reg[i.src] + BigInt(i.off)) & M, i.w); if (v === null) return done('fault', `it read ${i.w} bytes at 0x${((reg[i.src] + BigInt(i.off)) & M).toString(16)}, which is not mapped`); reg[i.dst] = v; pc++; break; }
      case 'stx': case 'st': { const a = (reg[i.dst] + BigInt(i.off)) & M; if (!wr(a, i.w, i.k === 'stx' ? reg[i.src] : BigInt.asUintN(64, BigInt(i.imm)))) return done('fault', `it wrote ${i.w} bytes at 0x${a.toString(16)}, which is not writable`); pc++; break; }
      case 'ja': pc += 1 + i.off; break;
      case 'jmp': pc += cnd(i.op, reg[i.dst], i.reg ? reg[i.src] : BigInt.asUintN(64, BigInt(i.imm))) ? 1 + i.off : 1; break;
      case 'jmp32': pc += cnd(i.op, sx32(reg[i.dst] & M32), sx32((i.reg ? reg[i.src] : BigInt.asUintN(64, BigInt(i.imm))) & M32)) ? 1 + i.off : 1; break;
      case 'call': case 'callx': { const t = i.k === 'call' ? pc + 1 + i.imm : Number(((reg[i.dst] - (1n << 32n)) & M) / 8n); if (t < 0 || t >= n) return done('fault', 'it called outside the code'); if (frames.length + 1 >= DEPTH) return done('fault', 'its calls went 64 deep'); frames.push([reg[6], reg[7], reg[8], reg[9], reg[10], pc + 1]); reg[10] = (reg[10] + FRAME) & M; pc = t; break; }
      case 'exit': { const f = frames.pop(); if (!f) return done('exit'); [reg[6], reg[7], reg[8], reg[9], reg[10], pc] = f; break; }
      case 'syscall': {
        sys++; const name = SYSCALLS.get(i.hash), [, a, b, c, d, e] = reg;
        if (name === 'abort') return done('abort', 'it called abort'); if (name === 'sol_panic_') return done('abort', 'it panicked');
        if (name === 'sol_log_') { const s = bytes(a, b); if (!s) return done('fault', 'it logged bytes that are not mapped'); logs.push(s.toString('utf8')); reg[0] = 0n; }
        else if (name === 'sol_log_64_') { logs.push([a, b, c, d, e].join(' ')); reg[0] = 0n; }
        else if (name === 'sol_log_pubkey') { const s = bytes(a, 32); if (!s) return done('fault', 'it logged a key that is not mapped'); logs.push(s.toString('hex')); reg[0] = 0n; }
        else if (name === 'sol_log_compute_units_' || name === 'sol_remaining_compute_units') { reg[0] = BigInt(budget - steps); }
        else if (name === 'sol_memcpy_' || name === 'sol_memmove_') { const to = bytes(a, c, true), from = bytes(b, c); if (!to || !from) return done('fault', 'it copied bytes that are not mapped'); Buffer.from(from).copy(to); reg[0] = 0n; }
        else if (name === 'sol_memset_') { const to = bytes(a, c, true); if (!to) return done('fault', 'it set bytes that are not mapped'); to.fill(Number(b & 0xffn)); reg[0] = 0n; }
        else if (name === 'sol_memcmp_') { const x = bytes(a, c), y = bytes(b, c); if (!x || !y || !wr(d, 4, BigInt.asUintN(32, BigInt(Math.sign(Buffer.compare(x, y)))))) return done('fault', 'it compared bytes that are not mapped'); reg[0] = 0n; }
        else if (o.world) { const r = play(name, [a, b, c, d, e], { bytes }, o.world); if (r === null) return done('blind', `it makes the syscall ${name ?? '0x' + i.hash.toString(16)}, which Charmer's machine does not play`); if (typeof r === 'object') return done(r.stop, r.why); reg[0] = r; }
        else return done('blind', `it makes the syscall ${name ?? '0x' + i.hash.toString(16)}, which Charmer's machine does not play`);
        pc++; break; }
      default: return done('fault', i.k === 'lddw2' ? 'it ran the second half of an lddw' : 'it ran a byte that is no instruction');
    }
  }
}
