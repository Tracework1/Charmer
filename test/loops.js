// The second example on the page.
import fs from 'node:fs';
const t = fs.readFileSync(new URL('../web/examples.js', import.meta.url), 'utf8').replace(/^import.*\n/, 'const bank = null;\n').replace('export default', 'return');
export default new Function(t)()[1];
