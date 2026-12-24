// The live window: a small page that sits beside the editor. It checks on every save, shows one thing at a time, and has a few large
// buttons, so a person, Skydive, Claude in Chrome or any other agent that works by looking at the screen can use it.
import http from 'node:http'; import fs from 'node:fs'; import path from 'node:path'; import { randomBytes, timingSafeEqual } from 'node:crypto'; import { spawn } from 'node:child_process'; import { Worker } from 'node:worker_threads';
import { crateOf } from './crate.js'; import { answer, answers, insert } from './next.js'; import { findAntt } from './prover.js'; import { VERSION } from './version.js';
const SKIP = new Set(['node_modules', 'target', '.git', '.charmer', 'dist']); const LIMIT = 40000;
/** Every .rt file under a folder, without going into build output. */
export function filesUnder(dir, out = [], depth = 0) { if (depth > 8 || out.length > 400) return out; let list; try { list = fs.readdirSync(dir, { withFileTypes: true }); } catch { return out; } for (const e of list) { const f = path.join(dir, e.name); if (e.isDirectory()) { if (!SKIP.has(e.name) && !/^bazel-/.test(e.name)) filesUnder(f, out, depth + 1); } else if (/\.rt$/.test(e.name)) out.push(f); } return out; }
const mtime = f => { try { return fs.statSync(f).mtimeMs; } catch { return 0; } };
export class Live {
  constructor(target, o = {}) {
    this.top = path.resolve(target ?? '.'); const st = fs.statSync(this.top); this.one = st.isFile(); if (this.one && !/\.(rt|rs)$/.test(this.top)) throw new Error(`${target} isn't a Rattle file`); this.dir = this.one ? path.dirname(this.top) : this.top; this.o = o; this.watchers = new Set(); this.base = new Map(); this.undo = []; this.n = 0; this.token = randomBytes(24).toString('hex');
    this.antt = o.antt === undefined ? findAntt() : o.antt; if (this.antt?.why) this.antt = null; this.scan(); const list = [...this.list].sort((a, b) => mtime(b) - mtime(a)); this.file = this.one ? this.top : list.find(f => /(lib|main)\.rt$/.test(f)) ?? list[0] ?? null; for (const f of this.list) this.remember(f);
    this.state = { status: 'checking', note: '', cards: [], rows: [], proof: null }; this.check();
  }
  scan() { this.list = this.one ? [this.top] : filesUnder(this.top); this.scanned = Date.now(); }
  name(f) { return path.relative(this.dir, f).split(path.sep).join('/'); }
  remember(f) { if (this.base.has(f)) return; try { this.base.set(f, crateOf(f).files); } catch { /* it went away between the scan and the read */ } }
  signature() { if (!this.file) return ''; const c = this.crate; if (!c) return String(mtime(this.file)); return [this.file, ...Object.keys(c.files).map(k => path.join(c.root, k)), path.join(c.root, 'src'), path.join(c.root, 'specs'), path.join(c.root, 'proofs'), path.join(c.root, '.charmer', 'answers.json')].map(mtime).join(); }
  /** Called a few times a second. Saving a different file moves the window to that file. */
  tick() {
    if (!this.one && Date.now() - this.scanned > 3000) { const had = new Set(this.list); this.scan(); for (const f of this.list) if (!had.has(f)) { this.base.set(f, {}); this.times?.set(f, 0); } if (this.list.length !== had.size) this.send(); }
    const times = new Map(this.list.map(f => [f, mtime(f)])); let moved = null; if (this.times) for (const [f, t] of times) if (t && t !== this.times.get(f) && f !== this.file) moved = f; this.times = times; if (moved) { this.file = moved; this.say(''); this.check(); return; } if (this.file && this.signature() !== this.seen) { this.say(''); this.check(); }
  }
  check() {
    clearTimeout(this.timer); this.worker?.terminate(); this.worker = null; if (!this.file) { this.crate = null; this.state = { status: 'empty', note: this.state.note, cards: [], rows: [], proof: null }; this.send(); return; }
    let c; try { c = crateOf(this.file); } catch (e) { this.crate = null; this.seen = this.signature(); this.state = { ...this.state, status: 'stuck', why: `Charmer can't read this file: ${e.code ?? e.message}`, cards: [], rows: [], proof: null }; this.send(); return; }
    this.crate = c; this.seen = this.signature(); const id = ++this.n; this.state = { ...this.state, status: 'checking', proof: null }; this.send(); const base = this.base.get(this.file);
    this.run({ files: c.files, main: c.main, crate: c.crate, base, answers: answers(c.root), show: this.name(this.file) }, id, (ok, bad) => {
      if (bad) { this.state = { ...this.state, status: 'stuck', why: bad, cards: [], rows: [] }; this.send(); return; }
      if (this.approved) { const { fn, words } = this.approved; this.approved = null; const mine = ok.cards.filter(x => x.kind === 'weaker' && x.fn === fn && x.ask); if (mine.length) { for (const x of mine) answer(c.root, x, 'yes', 'window', words); this.check(); return; } }
      this.state = { ...this.state, status: 'ready', cards: ok.cards, rows: ok.rows }; this.send(); });
  }
  run(data, id, done) {
    const w = this.worker = new Worker(new URL('./live-worker.js', import.meta.url), { workerData: data }); let over = false; const end = (a, b) => { if (over) return; over = true; clearTimeout(this.timer); if (id === this.n) { this.worker = null; done(a, b); } w.terminate(); };
    const long = data.job === 'prove' ? 330000 : LIMIT; this.timer = setTimeout(() => end(null, `This took more than ${long / 1000} seconds, so Charmer stopped. Try "charmer next ${data.show ?? 'FILE'} NAME" for one function.`), long); w.on('message', m => end(m.ok, m.bad)); w.on('error', e => end(null, e.message)); }
  /** What the page and the agents see. */
  view() {
    const s = this.state; const person = s.cards.filter(c => c.ask).length; return { version: VERSION, folder: path.basename(this.dir), file: this.file ? this.name(this.file) : null, files: this.list.slice(0, 200).map(f => this.name(f)), status: s.status, why: s.why ?? null, note: s.note, cards: s.cards.map(({ edit, ...c }) => ({ ...c, change: edit ? { on: edit.on, clause: edit.clause } : null })), rows: s.rows, person, canUndo: this.undo.at(-1)?.file === this.file && this.undo.at(-1)?.after === this.crate?.files[this.crate.main], canProve: !!this.antt && s.status === 'ready' && !s.cards.some(c => c.kind === 'broken'), proof: s.proof, n: this.n }; }
  send() { const t = `data: ${JSON.stringify(this.view())}\n\n`; for (const r of this.watchers) r.write(t); }
  say(note) { this.state.note = note; }
  /** A button. Returns { ok } or { bad }, and never edits a file that changed since it was checked. */
  act({ action, key, file }) {
    if (action === 'file') { const f = this.list.find(x => this.name(x) === file); if (!f) return { bad: 'There is no such file here.' }; this.file = f; this.remember(f); this.say(''); this.check(); return { ok: true }; }
    if (action === 'check') { this.say(''); this.check(); return { ok: true }; }
    if (!this.crate || this.state.status !== 'ready') return { bad: 'Charmer is still checking. Try again in a moment.' }; const src = this.crate.files[this.crate.main]; const now = () => { try { return fs.readFileSync(this.file, 'utf8'); } catch { return null; } };
    if (action === 'undo') { const u = this.undo.at(-1); if (!u || u.file !== this.file) return { bad: 'There is nothing to undo.' }; if (now() !== u.after) return { bad: 'The file has changed since, so undo it in your editor.' }; this.undo.pop(); fs.writeFileSync(this.file, u.before); forget(this.crate.root, a => a.key === u.key || a.function === u.fn && a.words === `Added ${u.clause}`); this.say(`Took out ${u.clause}`); this.check(); return { ok: true }; }
    if (action === 'prove') { if (!this.view().canProve) return { bad: this.antt ? 'Fix what is broken first.' : 'AnTT isn\'t on this machine.' }; const id = ++this.n; this.state = { ...this.state, status: 'proving', proof: null }; this.send(); this.run({ job: 'prove', files: this.crate.files, main: this.crate.main, antt: this.antt }, id, (ok, bad) => { this.state = { ...this.state, status: 'ready', proof: ok ?? null }; if (bad) this.say(`The proof stopped: ${bad}`); this.send(); }); return { ok: true }; }
    if (action === 'yes' || action === 'no') {
      const c = this.state.cards.find(x => x.key === key); if (!c?.ask) return { bad: 'That question is gone. The code changed.' }; if (c.edit?.on === action) { if (now() !== src) { this.check(); return { bad: 'The file changed a moment ago. Look again before you choose.' }; } const after = insert(src, c.edit); fs.writeFileSync(this.file, after); this.undo.push({ file: this.file, before: src, after, clause: c.edit.clause, key: c.key, fn: c.fn }); this.approved = { fn: c.fn, words: `Added ${c.edit.clause}` }; this.say(`Added ${c.edit.clause} to ${c.fn}`); } else this.say(action === 'yes' ? `Noted. ${c.kind === 'weaker' ? 'The change stays' : 'That is fine'}` : 'Noted. This one is for your coding agent now');
      answer(this.crate.root, c, action, 'window'); this.check(); return { ok: true }; }
    return { bad: 'There is no such button.' };
  }
  close() { clearInterval(this.beat); clearTimeout(this.timer); this.worker?.terminate(); this.n++; for (const r of this.watchers) r.end(); this.server?.close(); this.server?.closeAllConnections?.(); }
}
function forget(root, gone) { const f = path.join(root, '.charmer', 'answers.json'); fs.writeFileSync(f, JSON.stringify(answers(root).filter(a => !gone(a)), null, 2) + '\n'); }
const PAGE = new URL('../web/live.html', import.meta.url);
/** Serves a Live on this machine only. */
export function serveLive(live, port = 4747) {
  const same = (a, b) => typeof a === 'string' && a.length === b.length && timingSafeEqual(Buffer.from(a), Buffer.from(b));
  const server = live.server = http.createServer((q, s) => {
    const at = server.address().port, hosts = [`127.0.0.1:${at}`, `localhost:${at}`]; const end = (code, body, type = 'application/json') => { s.writeHead(code, { 'content-type': `${type}; charset=utf-8`, 'cache-control': 'no-store', 'x-content-type-options': 'nosniff', 'content-security-policy': "default-src 'none'; style-src 'unsafe-inline'; script-src 'unsafe-inline'; connect-src 'self'; img-src data:; frame-ancestors 'none'; base-uri 'none'; form-action 'none'" }); s.end(typeof body === 'string' ? body : JSON.stringify(body)); };
    // A page on another site can point its own name at this address. Checking the name stops it from reading the code.
    if (!hosts.includes(q.headers.host)) return end(403, { bad: 'wrong host' }); const url = new URL(q.url, 'http://x').pathname;
    if (q.method === 'GET' && url === '/') return end(200, fs.readFileSync(PAGE, 'utf8').replace('__TOKEN__', live.token), 'text/html'); if (q.method === 'GET' && url === '/state') return end(200, live.view());
    if (q.method === 'GET' && url === '/events') { s.writeHead(200, { 'content-type': 'text/event-stream', 'cache-control': 'no-store', connection: 'keep-alive' }); s.write(`data: ${JSON.stringify(live.view())}\n\n`); live.watchers.add(s); q.on('close', () => live.watchers.delete(s)); return; }
    if (q.method === 'POST' && url === '/do') { if (q.headers.origin && !hosts.includes(q.headers.origin.replace(/^http:\/\//, '')) || !same(q.headers['x-charmer'], live.token)) return end(403, { bad: 'Reload the page.' }); let b = ''; q.on('data', d => { b += d; if (b.length > 1e4) q.destroy(); }); q.on('end', () => { let r; try { r = live.act(JSON.parse(b)); } catch (e) { r = { bad: `That didn't work: ${e.message}` }; } end(r.ok ? 200 : 409, r); }); return; }
    end(404, { bad: 'not found' }); });
  live.beat = setInterval(() => { try { live.tick(); } catch { /* a file vanished mid-look; the next beat sees the truth */ } }, 350);
  return new Promise((ok, no) => { let left = 20; server.on('error', e => { if (e.code === 'EADDRINUSE' && left-- > 0 && port) server.listen(++port, '127.0.0.1'); else { live.close(); no(e); } }); server.listen(port, '127.0.0.1', () => ok(`http://127.0.0.1:${server.address().port}/`)); });
}
/** Opens a page in the person's browser, if there is one. */
export function openPage(url) { const [c, a] = process.platform === 'darwin' ? ['open', [url]] : process.platform === 'win32' ? ['rundll32', ['url.dll,FileProtocolHandler', url]] : ['xdg-open', [url]]; try { const p = spawn(c, a, { stdio: 'ignore', detached: true }); p.on('error', () => {}); p.unref(); } catch { /* the address is printed as well */ } }
