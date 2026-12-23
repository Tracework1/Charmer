import { audit } from './engine/index.js';
onmessage = e => { const { id, files, crate } = e.data; try { postMessage({ id, ok: audit(files, 'src/lib.rt', { crate }) }); } catch (x) { postMessage({ id, bad: x.message }); } };
