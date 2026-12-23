// Builds one program out of a crate's files: { 'src/lib.rt': text, 'specs/Lib.antt': text, 'proofs/Invariants.antt': text }.
import { parseFile, keyOf } from './parse.js'; import { Specs, Unknown } from './antt.js'; import { Machine } from './run.js';
const SAFE = new Set('Clone Default Iterator PartialEq Eq Ord PartialOrd From Into Hash Drop Debug Display'.split(' '));
export function load(files, main) {
  const rs = Object.keys(files).filter(f => /\.(rt|rs)$/.test(f)); main ??= rs.find(f => /(lib|main)\.rt$/.test(f)) ?? rs[0]; if (!main) throw new Error('no .rt file');
  const parsed = Object.fromEntries(rs.map(f => [f, parseFile(files[f])])); const spec = Object.fromEntries(Object.entries(files).filter(([f]) => /(^|\/)specs\/.*\.antt$/.test(f)));
  const p = { files, main, src: files[main], types: new Map(), variants: new Map(), fns: new Map(), methods: new Map(), consts: new Map(), assocConsts: new Map(), alias: new Map(), models: new Map(), handEq: new Set(), drops: new Set(), skipped: [], targets: [], marks: new Set(), ambiguous: new Set() };
  const traits = new Map(), ghosts = []; p.traits = traits; p.impls = new Map(); p.assocTypes = new Map(); const first = new Map();
  const put = (map, k, v, file) => { const id = map; const seen = first.get(id) ?? first.set(id, new Map()).get(id); if (map.has(k) && seen.get(k) !== file && file !== main) { map.delete(k); p.ambiguous.add(k); return; } if (p.ambiguous.has(k) && file !== main) return; map.set(k, v); seen.set(k, file); };
  const walk = (its, file, path, on) => {
    for (const x of its) {
      const attrs = x.attrs ?? []; if (attrs.some(a => /^cfg\s*\(\s*(not|test)/.test(a))) continue;
      switch (x.k) {
        case 'attr': if (file === main || /(lib|main)\.r[ts]$/.test(file)) { if (/^dialect\s*\(\s*Rust/.test(x.text)) { p.rust = true; } else p.marks.add(x.text.replace(/\s/g, '')); } break;
        case 'mod': if (x.items) walk(x.items, file, [...path, x.name], on); break; case 'ghost': ghosts.push([x.text, file]); break;
        case 'struct': put(p.types, x.name, x, file); break; case 'enum': put(p.types, x.name, x, file); x.variants.forEach((v, i) => put(p.variants, v.name, { ...v, of: x.name, i }, file)); break;
        case 'alias': if (x.ty) put(p.alias, x.name, x.ty, file); break; case 'const': x.file = file; put(p.consts, x.name, x, file); break; case 'trait': x.file = file; traits.set(x.name, x); break;
        case 'fn': x.file = file; x.path = path; put(p.fns, x.name, x, file); if (file === main) p.targets.push(x); break; case 'skip': if (file === main) p.skipped.push(x); break;
        case 'impl': on.push([x, file, path]); break;
      }
    }
  };
  const impls = []; for (const f of [...rs.filter(f => f !== main), main]) walk(parsed[f].items, f, [], impls); if (/\.rs$/.test(main)) p.rust = true;
  for (const [x, file, path] of impls) {
    const loose = x.g.some(g => g.name === x.ty.name); const n = loose ? '*' : keyOf(x.ty); if (!n) continue; if (x.trait) (p.impls.get(x.trait.name) ?? p.impls.set(x.trait.name, []).get(x.trait.name)).push({ ty: x.ty, g: x.g, loose }); if (x.trait?.name === 'Model') { const g = x.items.find(y => y.k === 'ghostmember' && y.name === n && y.text); if (g) p.models.set(n, g.text); else p.models.set(n, 'unreadable-model'); continue; }
    if (['PartialEq', 'Eq', 'Ord', 'PartialOrd'].includes(x.trait?.name) && x.items.some(y => y.k !== 'ghostmember')) p.handEq.add(n); if (x.trait?.name === 'Drop' && x.items.length) p.drops.add(n); if (x.trait?.name === 'Clone') p.handEq.add(`${n}!clone`);
    const m = p.methods.get(n) ?? p.methods.set(n, new Map()).get(n); const add = (f, mine) => { if (m.has(f.name) && (x.trait || x.named)) { m.set(f.name, { ...m.get(f.name), body: null }); return; } m.set(f.name, f); void mine; };
    for (const y of x.items) { if (y.k === 'fn') { y.owner = x.ty; y.implG = x.g; y.file = file; y.path = path; y.trait = x.trait; y.loose = loose; const from = x.trait && traits.get(x.trait.name)?.items.find(z => z.k === 'fn' && z.name === y.name); y.inherits = x.trait && (from ? from.clauses.some(c => c.k !== 'ghost') && x.trait.name : !traits.has(x.trait.name) && !SAFE.has(x.trait.name) && x.trait.name); if (from && y.inherits && !y.clauses.length && !from.clauses.some(c => c.k === 'spec') && traits.get(x.trait.name).file === file) { y.clauses = from.clauses; y.as = from.ps.map(q => q.pat.k === 'bind' ? q.pat.name : null); y.inherits = false; } add(y); if (file === main) p.targets.push(y); } else if (y.k === 'alias' && y.ty) p.assocTypes.set(`${n}::${y.name}`, y.ty); else if (y.k === 'const') p.assocConsts.set(`${n}::${y.name}`, y); else if (y.k === 'skip' && file === main) p.skipped.push({ ...y, name: `${n}::${y.name}` }); }
    for (const y of traits.get(x.trait?.name)?.items ?? []) if (y.k === 'fn' && y.body && !m.has(y.name)) m.set(y.name, { ...y, owner: x.ty, file, implG: x.g, loose });
  }
  const values = {}; for (const [n, c] of p.consts) values[n] = () => new Machine(p, {}).math(new Machine(p, {}).constant(n)); const ctors = {}; for (const [n, v] of p.variants) ctors[n] = v.fields.length;
  p.specs = new Specs(spec, { values, ctors }); for (const [g] of ghosts) p.specs.imports(g); p.invariants = files[Object.keys(files).find(f => /proofs\/Invariants\.antt$/.test(f))] ?? '';
  p.literals = new Set(); for (const m of p.src.matchAll(/\b(\d[\d_]{0,18})\b/g)) p.literals.add(BigInt(m[1].replace(/_/g, ''))); return p;
}
export function where(p, node, fn) { const file = fn?.file ?? p.main, src = p.files[file]; const at = node?.s ?? fn?.s ?? 0; const line = src.slice(0, at).split('\n').length; return { file, line, column: at - src.lastIndexOf('\n', at - 1), code: src.split('\n')[line - 1]?.trim() ?? '', text: node ? src.slice(node.s, node.e ?? node.s).replace(/\s+/g, ' ') : '' }; }
export { Unknown };
