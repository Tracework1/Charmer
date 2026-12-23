// Turns Anthropic's skills/rattle/references/errors.md (Apache-2.0) into data/guide.json.
// Usage: node scripts/import-guide.js PATH_TO_RATTLE_CHECKOUT
import fs from 'node:fs'; import path from 'node:path';
const text = fs.readFileSync(path.join(process.argv[2], 'skills/rattle/references/errors.md'), 'utf8');
const rows = [];
for (const line of text.split('\n')) {
  if (!line.startsWith('| ') || line.startsWith('| Seen')) continue;
  const cells = line.slice(1, -1).split(/(?<!\\)\|/).map(s => s.trim().replace(/\\\|/g, '|'));
  if (cells.length === 3) rows.push({ seen: cells[0], cause: cells[1], write: cells[2] });
}
fs.writeFileSync(new URL('../data/guide.json', import.meta.url), JSON.stringify({ source: 'anthropics/rattle skills/rattle/references/errors.md, Apache-2.0, Copyright 2026 Anthropic PBC', commit: '3237c1496bb7566637d2bacf51c67d8c984d4e56', rows }, null, 1));
console.log(rows.length, 'rows');
