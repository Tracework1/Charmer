// Two ways onto Solana, and what each one leaves unchecked.
// A Rattle program: the compilers that target Solana accept the contract and set it aside, so whatever the
// contract lets through is what ships. An Anchor program in Rust: a handful of patterns that have cost
// people money. Both are a reading of the source. Neither is a proof, and the output says so.
const lineOf = (src, i) => src.slice(0, i).split('\n').length;
// What rattlec v0.1.0 says it takes. Anything else is flagged as "check your compiler", never as wrong.
const TAKES = new Set(['u8', 'u16', 'u32', 'u64', 'bool', 'str']);
export function rattleOnSolana(src) {
  const bare = src.replace(/\/\/.*$/gm, m => ' '.repeat(m.length)), findings = [], seen = new Set();
  for (const m of bare.matchAll(/\b(u128|usize|i8|i16|i32|i64|i128|isize|f32|f64|char|String|Vec|Box|Option|Result)\b/g))
    if (!seen.has(m[1])) { seen.add(m[1]); findings.push({ kind: 'outside-subset', what: m[1], line: lineOf(bare, m.index) }); }
  for (const m of bare.matchAll(/^\s*(?:pub\s+)?(struct|enum|trait|impl|match)\b/gm))
    if (!seen.has(m[1])) { seen.add(m[1]); findings.push({ kind: 'outside-subset', what: m[1], line: lineOf(bare, m.index) }); }
  const contracts = (bare.match(/\b(requires|ensures)\s*\{/g) ?? []).length;
  return { findings, contracts, takes: [...TAKES] };
}
export function renderRattle(r, file) {
  const out = [`${file}, on its way to Solana`];
  out.push(r.contracts ? `          ${r.contracts} contract clause${r.contracts === 1 ? '' : 's'} here. A compiler to Solana reads them and sets them aside, so nothing above is enforced on chain. What a contract lets through is what ships.`
    : '          There is no contract in this file, so there is nothing for a proof to hold it to before it ships.');
  for (const f of r.findings) out.push(`          line ${f.line}: uses ${f.what}. rattlec 0.1.0 lists ${r.takes.join(', ')} and byte slices. Check that your compiler takes this.`);
  return out.join('\n');
}

const RULES = [
  { kind: 'unchecked-account', re: /\bpub\s+(\w+)\s*:\s*(AccountInfo|UncheckedAccount)\s*<\s*'info\s*>/g,
    say: m => `${m[1]} is an ${m[2]}, so Anchor checks nothing about it: not who owns it, not what it holds. Anyone can pass any account here.` },
  { kind: 'reinit', re: /\binit_if_needed\b/g, say: () => 'init_if_needed lets an account that already exists be set up again. Make sure a second call cannot reset what the first one stored.' },
  { kind: 'remaining-accounts', re: /\bremaining_accounts\b/g, say: () => 'remaining_accounts are passed in by the caller with no checks at all. Each one needs its owner and address checked by hand.' },
  { kind: 'wrapping-math', re: /\b[\w.]*\b(amount|balance|supply|total|lamports|shares|reserve)\w*\s*(\+=|-=|\*=)/g,
    say: m => `${m[0].trim()} is plain arithmetic on a balance. Unless overflow-checks is on in Cargo.toml it wraps silently in a release build. checked_add and friends say what happens at the edge.` },
  { kind: 'raw-invoke', re: /\binvoke(_signed)?\s*\(/g, say: () => 'A raw invoke calls whatever program account was passed in. Check that program id before the call, or the caller picks the program.' },
];
export function anchor(src) {
  const bare = src.replace(/\/\/(?!\/ CHECK).*$/gm, m => ' '.repeat(m.length)), findings = [];
  for (const rule of RULES) for (const m of bare.matchAll(rule.re)) {
    const line = lineOf(bare, m.index);
    if (rule.kind === 'unchecked-account' && /\/\/\/\s*CHECK/.test(src.split('\n').slice(Math.max(0, line - 4), line - 1).join('\n')) && !/authority|admin|owner|signer|payer/i.test(m[1])) continue;
    findings.push({ kind: rule.kind, line, text: rule.say(m) });
  }
  findings.sort((a, b) => a.line - b.line);
  return { findings, anchor: /anchor_lang|#\[program\]|#\[derive\(Accounts\)\]/.test(src) };
}
export function renderAnchor(r, file) {
  if (!r.findings.length) return `QUIET   ${file}\n          None of the patterns Charmer knows turned up. That is five patterns, not an audit.`;
  return [`LOOK    ${file}`, ...r.findings.map(f => `          line ${f.line}: ${f.text}`), '',
    `${r.findings.length} to look at. These are patterns read off the source, not a proof and not an audit.`].join('\n');
}
