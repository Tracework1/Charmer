// Says how to connect Charmer to each app, and does it if asked with --run.
import { spawnSync } from 'node:child_process';
const REPO = 'Tracework1/Charmer';
// Skydive has no plugins, skills or MCP of its own today. It reads the screen and one box of custom instructions, so this is all it gets.
export const SKYDIVE = `When I work on Rattle code (.rt files), a browser page titled "Charmer" may be open. It checks my code on every save and shows one thing at a time.
- After you save a .rt file, wait until the Charmer page stops saying "Checking", then read its heading out to me in a short sentence.
- If the page asks a question, read it to me and wait for my answer. Then press the button that matches what I said. Never pick for me.
- If the button says "Copy the task for your coding agent", press it, paste it into my open Codex or Claude chat, and send it only if I say so.
- If a change was wrong, press "Undo Charmer's last change".
- When it says "Nothing left to do", tell me. That means it found no problem. It isn't a proof.`;
const APPS = {
  codex: { name: 'Codex and the ChatGPT desktop app', cmd: 'codex', run: [['plugin', 'marketplace', 'add', REPO], ['plugin', 'add', 'charmer@charmer']], then: 'Start a new chat after that. The tools and the skill come with the plugin.' },
  claude: { name: 'Claude Code', cmd: 'claude', run: [['plugin', 'marketplace', 'add', REPO], ['plugin', 'install', 'charmer@charmer']], then: 'Start a new session after that. The tools and the skill come with the plugin.' } };
export function setup(app, run) {
  if (app && !APPS[app] && app !== 'skydive') throw new Error('Set up what? codex, claude or skydive'); let bad = 0;
  for (const k of app ? [app] : ['codex', 'claude', 'skydive']) {
    if (k === 'skydive') { console.log(`\nSkydive\n  1. Run: charmer live YOUR_FOLDER\n  2. In Skydive's settings, open Custom instructions and paste this:\n\n${SKYDIVE}\n`); continue; }
    const a = APPS[k]; console.log(`\n${a.name}`); for (const x of a.run) { console.log(`  ${a.cmd} ${x.join(' ')}`); if (run && !bad) { const r = spawnSync(a.cmd, x, { stdio: 'inherit', shell: process.platform === 'win32' }); if (r.error || r.status) { console.log(r.error ? `  ${a.cmd} isn't on this machine's PATH.` : `  That didn't work.`); bad = 1; } } } if (!run) console.log(`  Add --run and Charmer does this for you.`); console.log(`  ${a.then}`); } return bad;
}
