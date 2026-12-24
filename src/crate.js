import fs from 'node:fs'; import path from 'node:path';
/** The crate around a file: its src/, specs/ and proofs/. A lone file is a crate by itself. */
export function crateOf(file) {
  const full = path.resolve(file); let d = path.dirname(full); while (path.dirname(d) !== d && path.basename(d) !== 'src') d = path.dirname(d); if (path.basename(d) !== 'src') return { files: { [path.basename(full)]: fs.readFileSync(full, 'utf8') }, main: path.basename(full), crate: 'CRATE', root: path.dirname(full) };
  const root = path.dirname(d), files = {}; const walk = x => { for (const e of fs.readdirSync(x, { withFileTypes: true })) { const f = path.join(x, e.name); if (e.isDirectory()) walk(f); else if (/\.(rt|rs|antt)$/.test(e.name)) files[path.relative(root, f).split(path.sep).join('/')] = fs.readFileSync(f, 'utf8'); } }; for (const s of ['src', 'specs', 'proofs']) if (fs.existsSync(path.join(root, s))) walk(path.join(root, s));
  return { files, main: path.relative(root, full).split(path.sep).join('/'), crate: path.basename(root), root };
}
