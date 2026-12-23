import fs from 'node:fs';
import { say } from './explain.js';
import { RULES, GOALS } from '../data/rules.js';
const guide = JSON.parse(fs.readFileSync(new URL('../data/guide.json', import.meta.url), 'utf8'));

const strip = s => s.replace(/\x1b\[[0-9;]*m/g, '').replace(/\r/g, '');

/** Reads what `rattle` or `bazel` printed into a list of { message, file, line, column, notes, source }. */
export function parse(text) {
  const out = []; let cur = null;
  for (const line of strip(text).split('\n')) {
    let m;
    if ((m = /^(error|warning): (.*)$/.exec(line))) { cur = { severity: m[1], message: m[2], file: null, line: null, column: null, notes: [], source: [], body: [] }; out.push(cur); continue; }
    if (!cur) continue;
    if (/^found \d+ errors?$/.test(line)) { cur = null; continue; }
    if ((m = /^\s*--> (.+?):(\d+):(\d+)\s*$/.exec(line)) && cur.line === null) { cur.file = m[1]; cur.line = +m[2]; cur.column = +m[3]; continue; }
    if ((m = /^note: (.*)$/.exec(line))) { cur.notes.push(m[1]); continue; }
    if (cur.line !== null && (m = /^\s*\d* \| ?(.*)$/.exec(line))) { if (!cur.notes.length) cur.source.push(line); continue; }
    if (line.trim() && !/^\s*\|\s*$/.test(line)) cur.body.push(line);
  }
  return out;
}

export function ruleFor(message) { return RULES.find(x => x.re.test(message)) ?? null; }
export function goalFor(name) { return GOALS.find(x => x.re.test(name)) ?? null; }

/** Goals, which the compiler prints as `goal NAME, line N : CLAIM` below the error's first line. */
export function goalsIn(text) {
  const out = [];
  for (const line of strip(text).split('\n')) {
    const m = /^\s*goal ([^\s,:]+)(?:, line (\d+))? : (.*)$/.exec(line);
    if (m && !out.some(g => g.name === m[1])) out.push({ name: m[1], line: m[2] ? +m[2] : null, claim: m[3] });
  }
  return out;
}

const STOP = new Set('a an the of to in is it that this and or for on with has have be by not no as from at its if so can may but here type found expected record field goal open which some value name'.split(' '));
const words = s => new Set(strip(s).toLowerCase().match(/[a-z_][a-z_0-9]+|[≡∷ℕℤ𝓁]/gu)?.filter(w => !STOP.has(w)) ?? []);

/** Rows of Anthropic's own message guide that look like this text. */
export function guideFor(text, limit = 2) {
  const flat = strip(text).replace(/\s+/g, ' '); const mine = words(flat);
  return guide.rows.map(row => {
    // Each quoted message in the row, split at placeholders, is searched for word by word.
    const quoted = [...row.seen.matchAll(/`([^`]+)`/g)].map(m => m[1]).filter(q => q.length > 14);
    const exact = quoted.some(q => flat.includes(q));
    const theirs = words(row.seen); let hit = 0; for (const w of theirs) if (mine.has(w)) hit++;
    return { row, score: exact ? 10 : hit >= 4 ? hit / theirs.size : 0 };
  }).filter(x => x.score >= 0.6).sort((a, b) => b.score - a.score).slice(0, limit).map(x => x.row);
}

export function diagnose(text) {
  return parse(text).map(d => {
    const all = [d.message, ...d.body, ...d.notes].join('\n');
    return { ...d, rule: ruleFor(d.message), goals: goalsIn(d.body.join('\n')).map(g => ({ ...g, about: goalFor(g.name) })), guide: guideFor(all) };
  });
}

export function render(list, { beginner = true } = {}) {
  if (!list.length) return 'No Rattle errors found in that text. Paste the whole output, starting from the first line with "error:".';
  const byRule = new Map(); const out = [];
  list.forEach((d, i) => {
    const where = d.file ? `${d.file}:${d.line}:${d.column}` : 'no location';
    out.push(`${i + 1}. ${where}`, `   Compiler: ${d.message}`);
    if (d.source.length) out.push(...d.source.filter(s => !/^\s*\|\s*$/.test(s)).map(s => '     ' + s));
    if (d.rule) {
      out.push(`   ${d.rule.title}`);
      const first = byRule.get(d.rule.id);
      if (first) out.push(`   Same cause as number ${first}.`);
      else {
        byRule.set(d.rule.id, i + 1);
        if (beginner) out.push(`   Why: ${d.rule.why}`);
        out.push(`   Try: ${d.rule.fix}`);
        if (d.rule.rust) out.push(`   In Rust: ${d.rule.rust}`);
        out.push(`   Read: ${d.rule.see}`);
      }
    } else if (!d.guide.length && !d.goals.length) out.push('   Charmer has no explanation for this one yet. The compiler\'s own words are above.');
    for (const n of d.notes) out.push(`   Note: ${n}`);
    for (const g of d.goals) {
      out.push(`   Goal ${g.name}${g.line ? ` (line ${g.line})` : ''}: ${g.about?.title ?? 'a fact that you have to prove'}`, `     It says: ${say(g.claim)}`);
      if (g.about) { if (beginner) out.push(`     Why: ${g.about.why}`); out.push(`     Try: ${g.about.fix}`); }
    }
    for (const row of d.guide) out.push(`   Anthropic's guide, cause: ${row.cause}`, `     Write: ${row.write}`);
    out.push('');
  });
  return out.join('\n').trimEnd();
}
