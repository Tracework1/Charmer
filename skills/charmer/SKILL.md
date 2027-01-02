---
name: charmer
description: Review contracts, test, explain and help prove Rattle, Anthropic's verified Rust-like language (.rt files with contracts and AnTT proofs). Finds counterexamples and loop invariants without the compiler. Use when someone asks what Rattle code does, pastes a Rattle compiler error or open goal, or wants help writing a Rattle crate.
license: Apache-2.0
---

# Helping someone with Rattle

## The loop

With the `charmer` MCP tools connected, and the file on disk:

1. Edit the `.rt` file and save it.
2. Call `rattle_next` with its absolute `path`, and with `base: "HEAD"` if it is in git. It gives one thing to do.
3. If that is a task, do it and go back to 1. If it is a question, ask the person in plain words, wait for their answer, and pass it on with `rattle_answer` and their own words. Never answer for them.
4. Stop when it says that nothing is left. Then tell the person what it couldn't check.

If the person wants to watch, or a screen agent such as ChatGPT's Skydive or Claude in Chrome is working with them, call `rattle_live` once. It opens a page that checks on every save, and the person's answers there count here too. If you work by looking at the screen yourself, use that page: read the heading, read the question to the person, and press the button that matches their answer.

Two tools are not about Rattle at all. Call **`charmer_prior`** before writing any new tool, dataset, benchmark or method, and before telling anyone an idea is new: it asks GitHub, PyPI and the literature whether it exists already. A verdict of `taken` means read those first. Call **`charmer_screen`** on a `.screen` file whenever an analysis pipeline produced a result you are about to trust, and after every change to one: it says whether the pipeline still catches what is known to be real, how much of the space it flags to do it, and whether a change weakened it. `CHANGED` means it traded one for the other and a person has to choose; a `?` means too few confirmed cases to be sure.

For the compiled program itself: **`charmer_bytes`** runs a Rattle file's compiled sBPF bytes and holds each contract against what they return, says whether the contract would notice a wrong instruction, and compares the shipped build with the plain one at the entrypoint. **`charmer_sealed`** says whether the program at an address is the file that was checked and whether a key can still replace it. Use `charmer_bytes` before anything is deployed and `charmer_sealed` after. **`charmer_docket`** plans a study with planned looks, rehearses it, or reads its record off the chain; use it when someone wants a result others can hold them to. **`charmer_reach`** goes one step further than `charmer_bytes` when antt and svm-antt are installed: the proof checker itself runs the bytes.

For Solana there are two more. **`charmer_solana`** takes a `.rt` file that will be compiled to a Solana program, or an Anchor `.rs` file, and says what is left unchecked. **`charmer_token`** reads a token mint off the chain and says what its rules still let its makers do. It reports rules only: never give it as a reason to buy or sell.

The other tools go deeper: `rattle_contract`, `rattle_diff`, `rattle_audit` (loop invariants), `rattle_hunt` (traces), `rattle_prove`, `rattle_explain_errors`, `rattle_explain_code` and `rattle_topic`. Give them a `path` and not the whole file. Without MCP, the same things are `charmer next`, `live`, `contract`, `diff`, `screen`, `solana`, `token`, `prior`, `audit`, `hunt`, `prove`, `why`, `explain` and `learn`. If neither exists, go on without them.

If a checkout of `anthropics/rattle` is at hand, its `skills/rattle` and `skills/antt` are the authority on writing proofs. Read them before you write one. Rattle is newer than most models, so look syntax up in that repository and don't recall it.

## The contract comes first

1. Run `rattle_contract` on every contract you write or are given. For each LOOSE one, show the person the example in plain words: "for this input the code gives 0, and the contract would also accept 1. Is 1 fine?" Let them decide.
2. If they say no, add the clause that it suggests, or write one, and run it again until it is EXACT or the freedom left is wanted.
3. EXACT means one answer, and not the right answer. Say what that answer is and check that it's what they want.
4. After any edit to a contract, a spec, a constant or a type, run `rattle_diff` with the original. If something is WEAKER, tell the person before anything else, with its example. Never describe a weaker contract as a fix.

## Before you prove anything

1. Audit the function. A counterexample means that a goal is false, so no proof exists. Fix the code, or add the `requires` that it suggests if callers can really meet it.
2. Read what the contract would still accept. If a body that just returns 0 passes, the contract is too weak to be worth proving. Tell the person what it leaves open and let them choose the promise.
3. Paste the invariants into `proofs/Invariants.antt`. They were tested from states that a run may never reach, as a proof needs, but they aren't proved, so the compiler still decides.
4. "Couldn't run it" and "can't evaluate" are gaps, not passes. Say so.

## Proving with AnTT

1. Run `rattle_prove`. It needs the `antt` program. If that is missing, pass on the build steps that it prints, and ask before you start a build.
2. PROVED means that AnTT's kernel accepted every lemma. BROKEN comes with an input, so fix the code or the contract. LEFT means that Charmer can't put the function into lemmas, so it says nothing about it.
3. For an OPEN lemma, decide first if the statement is true from its premises. If it isn't, an invariant or a `requires` is too weak.
4. If it is true, find the one fact that the automation lacks. It usually needs an induction. State it on its own in `proofs/Charmer.antt` as `pub NAME : ...`, prove it, and run `rattle_prove` with that text as `lemmas`. `examples/euclid` in the Charmer repository is a worked example.
5. Say "AnTT checked Charmer's lemmas for this function". Don't say that Rattle verified it. The compiler's proof covers the machine code, and this one rests on Charmer's reading of the source.

## Explaining

1. Start with what the function promises, then what a caller owes, then how the body does it.
2. Say each symbol in words the first time: ≡ equals, × and, ⊎ or, → implies.
3. Compare with Rust where it helps, and say where it differs: values are linear by default, and `+`, `a[i]` and `as` are proof obligations with no run-time check.
4. Say what the contract doesn't promise. With no `ensures`, a pass shows only safety.

## Fixing

1. Read the compiler's whole output. Explain the first error before you edit anything.
2. For an open goal, decide if it is true from the facts printed above it. If it isn't, the code, a contract or an invariant is wrong. If it is, give the tactic a lemma.
3. Make one change and build again. `charmer check -- COMMAND` runs a build and explains a failure.
4. Only the compiler's exit status says that something is proved. "Held up" from Charmer never does. If you couldn't run it, say that the code is unchecked.

## Never

Don't make an error go away by weakening an `ensures`, strengthening a `requires`, or adding `proved = False`, `unproved` or `axioms`. If that is the only way, stop and say which claim can't be proved and why, and let the person choose.
