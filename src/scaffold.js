import fs from 'node:fs'; import path from 'node:path';
/** A small crate that shows code, a contract, a spec and a proof. It follows the example in Anthropic's own guide. */
export function scaffold(dir) {
  const name = path.basename(path.resolve(dir));
  if (!/^[a-z][a-z0-9_]*$/.test(name)) throw new Error(`"${name}" can't be a crate name. Use lowercase letters, digits and _, starting with a letter.`);
  if (fs.existsSync(dir) && fs.readdirSync(dir).length) throw new Error(`${dir} already has files in it, so nothing was written.`);
  const files = {
    'BUILD.bazel': `load("@rattle//bazel:rules.bzl", "rattle_library")\n\nrattle_library(\n    name = "${name}",\n    deps = ["@rattle//library/std"],\n)\n`,
    'src/lib.rt': `//! Your first Rattle crate. Run \`charmer explain src/lib.rt\` to read it in plain English.\n\n#![targets("x86_64-linux")]\n\n/// Returns the larger number. The contract says so, and the build proves it.\n#[total]\npub fn max(x: u8, y: u8) -> u8\n    ensures { result ≡ specs.larger x y }\n{\n    if x < y { y } else { x }\n}\n`,
    'specs/Lib.antt': `-- What "larger" means, as mathematics. This never runs.\nfrom Prim.Native.Nat use ℕ\nfrom native.Bool use ltb\nfrom std.Bool use cond\n\nabbrev pub larger : ℕ → ℕ → ℕ\nlarger x y = cond (ltb x y) y x\n`,
    'proofs/Lib.antt': `from RattleGenerated.Prelude use ThisTarget\nmod proofs ⦃this_target : ThisTarget⦄ where\n\n-- Tries every goal that you haven't answered yourself.\npub from Rattle.core.specs.Lemmas.Auto use auto as default_tactic\n`,
  };
  for (const [f, text] of Object.entries(files)) { const p = path.join(dir, f); fs.mkdirSync(path.dirname(p), { recursive: true }); fs.writeFileSync(p, text); }
  return Object.keys(files);
}
