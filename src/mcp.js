// An MCP server over stdio: one JSON-RPC message per line.
import readline from 'node:readline';
import { diagnose, render } from './diagnostics.js'; import { explain } from './explain.js'; import { TOPICS } from './topics.js'; import { audit, report } from './engine/index.js'; import { review, diff, renderReview, renderDiff } from './contract.js'; import { prove, findAntt, render as verdicts, HOW } from './prover.js';
const text = s => ({ content: [{ type: 'text', text: s }] });
const crate = a => { const files = { 'src/lib.rt': a.source }; if (a.specs) files['specs/Lib.antt'] = a.specs; if (a.lemmas) files['proofs/Charmer.antt'] = a.lemmas; return files; };
const CODE = { source: { type: 'string', description: 'The .rt file' }, specs: { type: 'string', description: 'specs/Lib.antt, if its contracts use specs.NAME' }, only: { type: 'string', description: 'One function, by name' } };
export const TOOLS = {
  rattle_audit: { description: 'Runs Rattle code without the compiler. For each function it hunts for inputs that break a contract or a safety goal, gives the smallest one, suggests a missing requires, works out loop invariants and measures ready to paste into proofs/Invariants.antt, and scores the contract by how many wrong versions of the body it would accept. Use it before you try a proof: a goal with a counterexample is false, so fix the code or the contract and don\'t try to prove it. Holding up is evidence and not a proof.',
    inputSchema: { type: 'object', properties: CODE, required: ['source'] }, run: a => report(audit(crate(a), 'src/lib.rt', { only: a.only })) },
  rattle_hunt: { description: 'Only the hunt from rattle_audit, with a step by step trace of each failure. Faster, for use after each edit.',
    inputSchema: { type: 'object', properties: CODE, required: ['source'] }, run: a => report(audit(crate(a), 'src/lib.rt', { only: a.only, shallow: true }), { trace: true }) },
  rattle_contract: { description: 'Says what each contract really allows, without trusting the body. LOOSE comes with a real input and a second answer that the contract also accepts, and often a clause that closes the gap. EXACT means that only one answer is accepted, and AnTT proves it if the antt program is here. EMPTY means that no input meets the requires. Use it as soon as a contract is written and before any proof: a proof of a loose contract also covers wrong code. Show the person a loose example and ask if both answers are fine. Don\'t decide that for them.',
    inputSchema: { type: 'object', properties: CODE, required: ['source'] }, run: a => { const f = findAntt(); const antt = f.why ? null : f; return renderReview(review(crate(a), 'src/lib.rt', { only: a.only, antt }), { antt, long: true }); } },
  rattle_diff: { description: 'Compares the contracts of two versions by what they mean and not by their text. WEAKER comes with a concrete input or answer that shows it. SAFE means that the new contract can stand in for the old one, and AnTT proves it if the antt program is here. It also sees a change to a definition in specs. Call it with the original before you hand back edited code. If anything is WEAKER, say so to the person first.',
    inputSchema: { type: 'object', properties: { before: { type: 'string', description: 'The .rt file before the edit' }, after: { type: 'string', description: 'The .rt file after the edit' }, specs_before: { type: 'string', description: 'specs/Lib.antt before the edit' }, specs_after: { type: 'string', description: 'specs/Lib.antt after the edit. Leave it out if it is the same' } }, required: ['before', 'after'] }, run: a => { const f = findAntt(); const antt = f.why ? null : f; return renderDiff(diff(crate({ source: a.before, specs: a.specs_before }), crate({ source: a.after, specs: a.specs_after ?? a.specs_before }), 'src/lib.rt', { antt }), { antt }); } },
  rattle_prove: { description: 'Writes the proof that a function is safe and keeps its contract, and has Anthropic\'s proof checker, AnTT, check it. Needs the antt program on this machine; if it is missing, the answer says how to build it. For each lemma that AnTT\'s automation can\'t prove, it shows the exact statement. Prove that by writing helper lemmas in AnTT and passing them as `lemmas`, then call this again. Run rattle_audit first: a goal with a counterexample can\'t be proved. "Proved" covers the maths that Charmer read out of the code. It isn\'t the Rattle compiler\'s theorem, so don\'t call it that.',
    inputSchema: { type: 'object', properties: { ...CODE, lemmas: { type: 'string', description: 'proofs/Charmer.antt: AnTT lemmas. Each one written `pub NAME : ...` is handed to the automation. Import the crate\'s own definitions with `from specs use ...`' } }, required: ['source'] }, run: a => { const antt = findAntt(); if (antt.why) throw new Error(`${antt.why}.\n\n${HOW}`); return verdicts(prove(crate(a), 'src/lib.rt', antt, { only: a.only })); } },
  rattle_explain_errors: { description: 'Explains what the Rattle compiler printed. Pass its whole output. Gives the cause and a fix for each error, the Rust equivalent, and matching rows of Anthropic\'s own message guide. Use it before you edit code in answer to a Rattle error.',
    inputSchema: { type: 'object', properties: { output: { type: 'string', description: 'What rattle or bazel printed' } }, required: ['output'] }, run: a => render(diagnose(a.output)) },
  rattle_explain_code: { description: 'Reads Rattle source (.rt) and says in plain English what each function promises, what callers must show, and which lines are likely to need a proof. It is a light reader and not the compiler.',
    inputSchema: { type: 'object', properties: { source: { type: 'string' }, filename: { type: 'string', description: 'Such as main.rt. A .rs name means the Rust dialect.' } }, required: ['source'] }, run: a => explain(a.source, a.filename ?? 'main.rt').text },
  rattle_topic: { description: 'A short, plain explanation of one Rattle idea, and which official document to read next.',
    inputSchema: { type: 'object', properties: { topic: { type: 'string', enum: Object.keys(TOPICS) } }, required: ['topic'] }, run: a => { const t = TOPICS[a.topic]; if (!t) throw new Error('Topics: ' + Object.keys(TOPICS).join(', ')); return `${t[0]}\n${t[1]}\nRead: ${t[2]}`; } },
};
export function handle(msg) {
  const { id, method, params } = msg; if (id === undefined) return null;
  const ok = result => ({ jsonrpc: '2.0', id, result });
  if (method === 'initialize') return ok({ protocolVersion: params?.protocolVersion ?? '2025-06-18', capabilities: { tools: {} }, serverInfo: { name: 'charmer', version: '0.4.0' } });
  if (method === 'ping') return ok({});
  if (method === 'tools/list') return ok({ tools: Object.entries(TOOLS).map(([name, { run, ...t }]) => ({ name, ...t })) });
  if (method === 'tools/call') {
    const tool = Object.hasOwn(TOOLS, params?.name) ? TOOLS[params.name] : null;
    if (!tool) return { jsonrpc: '2.0', id, error: { code: -32602, message: `no tool named ${params?.name}` } };
    const args = params.arguments ?? {}; const lacks = tool.inputSchema.required.find(k => typeof args[k] !== 'string');
    if (lacks) return ok({ ...text(`"${lacks}" has to be a string`), isError: true });
    try { return ok(text(tool.run(args))); } catch (e) { return ok({ ...text(e.message), isError: true }); }
  }
  return { jsonrpc: '2.0', id, error: { code: -32601, message: `unknown method ${method}` } };
}
export function serve() {
  readline.createInterface({ input: process.stdin }).on('line', line => {
    if (!line.trim()) return; let out;
    try { out = handle(JSON.parse(line)); } catch { out = { jsonrpc: '2.0', id: null, error: { code: -32700, message: 'that line is not JSON' } }; }
    if (out) process.stdout.write(JSON.stringify(out) + '\n');
  });
}
