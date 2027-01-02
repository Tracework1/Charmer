// A pre-registered bar, written as a Rattle program for Solana.
//
// The trouble in screening and trial work is rarely the arithmetic. It is that the bar moves after
// the data is in. Pre-registration fixes the rule first. This takes that literally: the rule is a
// program, its thresholds are constants in its bytes, and once it is deployed with no upgrade
// authority nobody can change it, including whoever wrote it. The hash of the program file is the
// registration. A result is then a set of counts that anyone can run through the same bytes.
//
// The statistic is the Wilson score bound, the one charmer screen reports, with no floating point.
// "The lower bound on k of n is at least p0" is exactly
//     k/n >= p0   and   n (k/n - p0)^2 >= z^2 p0 (1 - p0)
// and with p0 in ten-thousandths that is a comparison of whole numbers, which a contract can state
// and a machine can compute without rounding in anyone's favour.
import crypto from 'node:crypto'; import { readElf } from '../svm/elf.js'; import { Program, run } from '../svm/vm.js'; import { serialize } from '../svm/input.js'; import { wilson } from '../guard/measure.js';
export const Z2 = { 90: 27055, 95: 38416, 99: 66349 }, Z = { 90: 1.6448536, 95: 1.96, 99: 2.5758293 }, MOST = 1000000;
const bp = (v, what) => { const n = Number(v); if (!(n >= 0 && n <= 1)) throw new Error(`${what} is a rate between 0 and 1, such as 0.9. Got ${v}`); const b = Math.round(n * 10000); if (Math.abs(b - n * 10000) > 1e-6) throw new Error(`${what} can have at most four decimal places. Got ${v}`); return b; };
/** o: { recall, stray, confidence, name }. recall is the least acceptable catch rate, stray the most acceptable false-positive rate. */
export function rule(o = {}) {
  const conf = Number(o.confidence ?? 95); if (!Z2[conf]) throw new Error('confidence is 90, 95 or 99'); const recall = bp(o.recall ?? 0.9, 'recall'), stray = bp(o.stray ?? 0.05, 'stray'), name = String(o.name ?? 'a screen').replace(/[^\x20-\x7e]/g, '').slice(0, 80), pct = b => (b / 100).toFixed(2).replace(/\.?0+$/, '');
  const source = `#![dialect(Rust)]
//! A pre-registered bar for ${name}.
//!
//! It passes only when the data shows, at ${conf} percent confidence, that the screen
//! catches at least ${pct(recall)} percent of what it should, and flags at most ${pct(stray)} percent of
//! what it should not. "Shows" is the Wilson score bound, in whole numbers.
//!
//! Instruction 0 takes four little-endian u64 counts: hits, misses, strays, clean.
//! It logs the verdict (1 or 0) and the counts. The reporter signs.
//! Nothing here can be changed once the program is deployed without an upgrade authority.

const SCALE: u64 = 10_000;
// z squared in ten-thousandths, for ${conf} percent two-sided.
const Z2: u64 = ${Z2[conf].toLocaleString('en-US').replace(/,/g, '_')};
const MIN_RECALL: u64 = ${recall.toLocaleString('en-US').replace(/,/g, '_')};
const MAX_STRAY: u64 = ${stray.toLocaleString('en-US').replace(/,/g, '_')};
// The most items one side of a count may have, so that no product below can wrap.
const MOST: u64 = 1_000_000;

// Is the Wilson lower bound on k of n at least \`floor\`? A rate is in ten-thousandths.
fn at_least(k: u64, n: u64, floor: u64) -> bool
    requires counted { k <= n }
    requires sized { n <= MOST }
    requires a_rate { floor <= SCALE }
    ensures exact { result == (n > 0 && k * SCALE >= floor * n && (k * SCALE - floor * n) * (k * SCALE - floor * n) * SCALE >= Z2 * floor * (SCALE - floor) * n) }
    ensures never_on_nothing { n > 0 || !result }
    ensures never_below_the_bar { !result || k * SCALE >= floor * n }
{
    if n == 0 {
        return false;
    }
    let have = k as u128 * SCALE as u128;
    let need = floor as u128 * n as u128;
    if have < need {
        return false;
    }
    let gap = have - need;
    gap * gap * SCALE as u128 >= Z2 as u128 * floor as u128 * (SCALE - floor) as u128 * n as u128
}

// Is the Wilson upper bound on k of n at most \`ceiling\`?
fn at_most(k: u64, n: u64, ceiling: u64) -> bool
    requires counted { k <= n }
    requires sized { n <= MOST }
    requires a_rate { ceiling <= SCALE }
    ensures exact { result == (n > 0 && k * SCALE <= ceiling * n && (ceiling * n - k * SCALE) * (ceiling * n - k * SCALE) * SCALE >= Z2 * ceiling * (SCALE - ceiling) * n) }
    ensures never_on_nothing { n > 0 || !result }
    ensures never_above_the_bar { !result || k * SCALE <= ceiling * n }
{
    if n == 0 {
        return false;
    }
    let have = k as u128 * SCALE as u128;
    let room = ceiling as u128 * n as u128;
    if have > room {
        return false;
    }
    let gap = room - have;
    gap * gap * SCALE as u128 >= Z2 as u128 * ceiling as u128 * (SCALE - ceiling) as u128 * n as u128
}

// The bar itself. Both halves, or nothing.
fn passes(hits: u64, misses: u64, strays: u64, clean: u64) -> bool
    requires positives_sized { hits <= MOST && misses <= MOST && hits + misses <= MOST }
    requires negatives_sized { strays <= MOST && clean <= MOST && strays + clean <= MOST }
    ensures needs_the_recall { !result || hits * SCALE >= MIN_RECALL * (hits + misses) }
    ensures needs_the_selectivity { !result || strays * SCALE <= MAX_STRAY * (strays + clean) }
    ensures needs_evidence { !result || (hits + misses > 0 && strays + clean > 0) }
{
    at_least(hits, hits + misses, MIN_RECALL) && at_most(strays, strays + clean, MAX_STRAY)
}

#[accounts]
struct Report {
    #[signer]
    reporter: Account,
}

#[error]
enum BarError {
    /// A count is past one million on one side. Split the report.
    TooMany,
}

#[instruction(0)]
fn judge(a: &Report, hits: u64, misses: u64, strays: u64, clean: u64) -> u64 {
    // The compiler does not keep \`requires\`, so the entry checks it.
    if hits > MOST || misses > MOST || strays > MOST || clean > MOST {
        return BarError::TooMany;
    }
    if hits + misses > MOST || strays + clean > MOST {
        return BarError::TooMany;
    }
    let mut verdict = 0;
    if passes(hits, misses, strays, clean) {
        verdict = 1;
    }
    sol::log_u64(verdict, hits, misses, strays, clean);
    0
}
`;
  return { source, recall, stray, confidence: conf, name };
}
/** The registration: what to publish before the data exists. */
export const registration = so => crypto.createHash('sha256').update(so).digest('hex');
const big = (v, what) => { if (!/^\d+$/.test(String(v))) throw new Error(`${what} is a whole number. Got ${v}`); return BigInt(v); };
/** Runs counts through the compiled bar, in Charmer's sBPF machine, the way a transaction would. */
export function verdict(so, c) {
  const p = new Program(readElf(so)); if (p.at('judge') === undefined) throw new Error('this program has no judge instruction. Is this a bar made by charmer prereg?');
  const n = ['hits', 'misses', 'strays', 'clean'].map(k => big(c[k] ?? 0, k)), data = Buffer.alloc(33); n.forEach((v, i) => { if (v >= 1n << 64n) throw new Error(`${['hits', 'misses', 'strays', 'clean'][i]} does not fit 64 bits`); data.writeBigUInt64LE(v, 1 + 8 * i); });
  const x = run(p, { input: serialize([{ key: Buffer.alloc(32, 1), owner: Buffer.alloc(32), lamports: 1n, data: Buffer.alloc(0), signer: true, writable: false }], data, Buffer.alloc(32, 7)) });
  if (x.status !== 'exit') throw new Error(`the program did not finish: ${x.why}`); if (x.r0 === 6000n) return { status: 'too-many', steps: x.steps }; if (x.r0 !== 0n) throw new Error(`the program refused the report with error ${x.r0}. Is this a bar made by charmer prereg?`);
  const log = (x.logs.at(-1) ?? '').split(' ').map(BigInt); if (log.length !== 5 || log.slice(1).some((v, i) => v !== n[i])) throw new Error('the program did not log a verdict for these counts. Is this a bar made by charmer prereg?');
  return { status: log[0] === 1n ? 'passes' : 'fails', steps: x.steps, counts: { hits: n[0], misses: n[1], strays: n[2], clean: n[3] } };
}
/** The same bar in whole numbers, outside the program: what the contract's \`exact\` clauses say. */
export function byHand(r, c) {
  const S = 10000n, z2 = BigInt(Z2[r.confidence]), h = BigInt(c.hits), m = BigInt(c.misses), s = BigInt(c.strays), cl = BigInt(c.clean);
  const atLeast = (k, n, f) => n > 0n && k * S >= f * n && (k * S - f * n) ** 2n * S >= z2 * f * (S - f) * n, atMost = (k, n, f) => n > 0n && k * S <= f * n && (f * n - k * S) ** 2n * S >= z2 * f * (S - f) * n;
  return { recall: atLeast(h, h + m, BigInt(r.recall)), stray: atMost(s, s + cl, BigInt(r.stray)) };
}
export function render(r, v, c) {
  const pct = x => `${(100 * x).toFixed(1)}%`, h = Number(c.hits), m = Number(c.misses), s = Number(c.strays), cl = Number(c.clean), z = Z[r.confidence], out = [];
  if (v.status === 'too-many') return 'TOO MANY  a count is past one million on one side. The bar takes reports up to a million positives and a million negatives.';
  const by = byHand(r, c), a = h + m ? wilson(h, h + m, z) : null, b = s + cl ? wilson(s, s + cl, z) : null;
  out.push(`${v.status === 'passes' ? 'PASSES' : 'FAILS '}  the bar, as the compiled program judges it (${v.steps} instructions)`, '');
  out.push(`  recall   ${h} of ${h + m} caught${a ? `, ${pct(h / (h + m))}. At ${r.confidence}% it is at least ${pct(a.lo)}` : ''}. The bar is ${pct(r.recall / 10000)}: ${by.recall ? 'met' : 'not met'}`);
  out.push(`  strays   ${s} of ${s + cl} flagged${b ? `, ${pct(s / (s + cl))}. At ${r.confidence}% it is at most ${pct(b.hi)}` : ''}. The bar is ${pct(r.stray / 10000)}: ${by.stray ? 'met' : 'not met'}`);
  if ((by.recall && by.stray) !== (v.status === 'passes')) out.push('', 'DISAGREE  the program and the same rule worked by hand do not agree. Do not rely on either until this is understood.');
  out.push('', 'The bar judges the counts it is given. It cannot know whether the counts are true.'); return out.join('\n');
}
