// Checks run here, so the window keeps answering while a hard function is being tried.
import { parentPort, workerData } from 'node:worker_threads'; import { steps } from './next.js';
const { job, files, main, crate, base, answers, show, antt } = workerData;
try { if (job === 'prove') { const { prove } = await import('./prover.js'); const r = prove(files, main, antt, {}); parentPort.postMessage({ ok: r.functions.map(f => ({ fn: f.name, status: f.status })) }); } else parentPort.postMessage({ ok: steps(files, main, { crate, base, answers, show }) }); } catch (e) { parentPort.postMessage({ bad: e.message }); }
