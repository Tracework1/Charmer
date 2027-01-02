# Charmer

**A proof shows that something keeps its guarantee. Charmer shows what the guarantee lets through.**

It does that for two kinds of thing: a Rattle contract, and an analysis pipeline. They are the same problem. Something states what it promises, the promise is weaker than it reads, and an edit weakens it further without anyone noticing.

[Rattle](https://github.com/anthropics/rattle) is Anthropic's Rust-like language where code ships with its proof. That moves the review from the code to the contract, and a contract is easy to get wrong. This one is proved, and it reads well:

```rust
pub fn fee(amount: u32, most: u32) -> u32
    ensures { result ≤ most }
```

```
$ charmer contract examples/bank/src/lib.rt

EXACT   average  line 27
          Proved by AnTT: for every allowed input, this contract accepts one answer.
LOOSE   fee  line 35
          fee(0, 1) gives 0. The contract would also accept 1.
```

You don't need to read AnTT to answer "is 1 also fine?".

Charmer has its own engine for Rattle code and contracts, so you don't need the compiler, which takes hours and 32 GB of memory to build. It needs only Node 18 or later, has no dependencies, runs in a browser, and is tested on Windows and Linux. It should work on a Mac too, but that is not tested yet. For the proofs it uses AnTT, Anthropic's own proof checker, which builds in about 20 minutes.

Unofficial. Not made or endorsed by Anthropic or OpenAI.

[`examples/index`](examples/index) is a database lookup that promises every row it returns matches the key. Charmer finds the smallest index where that isn't enough, `lookup(&[0], 0)`, and AnTT will prove a version that always returns nothing.

## A buddy beside your editor

```sh
charmer live
```

<img src="docs/live.png" width="820" alt="The live window. On the left, a list of functions. On the right, an input that breaks average, the line where it happens, and a question with a yes button and a no button.">

A small window opens. Every time that you or an agent saves a `.rt` file, Charmer checks it and shows one thing: an input that breaks it, a contract that got weaker, or a second answer that the contract would accept. Questions have two buttons. If your answer adds a clause, Charmer adds it, and you can undo it. If the code has to change, one button copies the task for your coding agent. Your answers are kept in `.charmer/answers.json`, so nobody asks twice.

It runs on your computer only, and your code goes nowhere.

**With ChatGPT's Skydive.** Skydive can see and use your screen, but it can't load plugins, skills or MCP tools today. The live window is made for that: plain text, one question at a time, and buttons that say what they do. Run `charmer setup skydive` for a short text to paste into Skydive's custom instructions. It then reads each question to you and presses the button that you choose. It works for Claude in Chrome and other agents that use a screen too.

**With Codex and the ChatGPT desktop app:**

```sh
codex plugin marketplace add Tracework1/Charmer
codex plugin add charmer@charmer
```

**With Claude Code:**

```
/plugin install charmer --marketplace Tracework1/Charmer
```

Both plugins bring the same tools and skill. The agent edits, calls `rattle_next`, does what it says, and repeats until nothing is left. When a question is about what a contract should mean, it is told to ask you, and to write down your words. That is an instruction to a model and not a lock, so look at `.charmer/answers.json` if it matters.

They work together. Claude or Codex can write the code while Skydive reads you the window, because all of them use the same checks and the same answers.

What was tested: Codex 0.180.0 and Claude Code 2.1.358 install the plugin and connected to all 19 tools that Charmer had then, and Codex's own server runs one. The window was used from screenshots and clicks alone. **It hasn't been tried in Skydive itself yet.** If you try it, please tell us how it goes.

## Catch an edit that weakens a contract

An agent that can't prove a contract may change it. Charmer compares the two versions by what they mean:

```
$ charmer diff --base main

WEAKER  fee  line 35
          It promises less: for fee(2, 1) it now accepts 2, which the old contract refused.
SAFE    average  line 27
          Proved by AnTT: the new contract can stand in for the old one everywhere.
```

- A reworded contract that means the same passes, and AnTT proves it where its automation can.
- A weaker one fails, with an input or an answer that shows it.
- It looks past the contract's text, so it also sees a changed definition in `specs/`, a changed constant, and a type that promises less than before.

In a GitHub workflow:

```yaml
- uses: actions/checkout@v4
  with:
    fetch-depth: 0
- uses: Tracework1/Charmer@main
```

## Check a screen, not just a contract

An analysis pipeline makes a promise too. A variant screen says it finds the pathogenic ones. A detector says it catches the bad input. The promise is rarely written down, so nothing checks it, and the way these fail is not by crashing. They quietly start catching less, or they start flagging so much that catching everything means nothing.

Write the promise down in a `.screen` file:

```
screen "deep intronic hotspots" {
  run       python3 screen.py --gene ABCA4
  space     data/positions.txt     # everything it could have flagged
  catches   data/confirmed.txt     # what a wet lab says is real
  rejects   data/negatives.txt     # what a wet lab says is not
  runs      2
  requires  { catches >= 10 }
  ensures   { recall == 1.0 }
  ensures   { enrichment >= 20 }
}
```

```sh
charmer screen abca4.screen --save base.json   # keep this run
# ... change the pipeline ...
charmer screen abca4.screen --against base.json
```

```
CHANGED? deep intronic hotspots
          It catches less: 7 of the confirmed, was 10. On this few cases that could be chance
          (p=0.250), so it is a warning and not a verdict. Dropped: p8, p9, p10
          It flags less: 20 candidates, was 50.
          It catches less, but flags less, so neither is simply better. A person has to choose.
```

Four things it does that a test suite does not:

- **It will not call a trade an improvement.** Catching less while flagging less is the oldest way to make a screen look better. Charmer names it `CHANGED` and refuses to rank it.
- **It counts.** Ten confirmed cases cannot tell a real drop from noise, so a change in what gets caught goes through an exact McNemar test before it is called a change, and `?` marks a verdict the evidence cannot settle. Flagged size is observed whole, so a difference there is a fact and is never hedged.
- **It knows that catching everything can be worthless.** A screen that flags half the intron catches every known variant and tells you nothing. That is `LOOSE`, and it is reported even though nothing failed.
- **It refuses to answer on too little.** `requires { catches >= 10 }` means no verdict below ten confirmed cases. Judging a screen on four is how a bad screen gets believed.

It also reads `10 of 10` honestly. On ten confirmed cases that is recall somewhere above 72%, not 100%, and the output says so.

## On Solana

Five checks, from the source down to the address.

### The bytes are the contract

Solana does not run your source. It runs a file of sBPF instructions, and every tool above that file is a promise about something else. A compiler from Rattle to Solana reads your contracts and sets them aside. A solver that proves them proves the source: rattlec's own notes say a source proof does not verify the emitted bytecode or deployment. Anatoly Yakovenko's [svm-antt](https://github.com/aeyakovenko/svm-antt) closes that gap with a machine-checked compiler, and its README is exact about what is still taken on trust: the model of the sBPF machine, checked by differential tests.

`charmer bytes` is the cheap end of the same idea. It carries its own sBPF v3 machine, written against the solana-sbpf rules and read against `svm-antt`'s `Isa.antt`, and it holds the Rattle contract against the compiled file itself.

```sh
charmer bytes examples/solana/payout.rt
```

```
examples/solana/payout.rt: 6,512 bytes of sBPF v3, 621 instructions

HOLDS    payout  line 10  every ensures held on the bytes, for 3,816 inputs (plain build)
         wrong bytes: of 9 one-instruction changes that alter what it does, the contract catches 7, 2 crash
         outside its requires nothing is promised: payout(65536, 0, 3, 100) stops (it called abort). Every caller has to check first, because the compiler doesn't.

SAME     the shipped build and the plain build agree on 3,000 transactions through the entrypoint
         reached 67% of the shipped instructions. Outcomes: ok 1,196, InstructionDataLength 704, BadShares 650, MissingSignature 290, NotEnoughAccounts 160
```

It asks three things of the bytes.

1. **Does every `ensures` hold for what the bytes return?** Each function with a contract is called at its own address in the program file, with the edges of its types, the file's constants and their neighbours, and random values, kept to what `requires` allows. Contract arithmetic is mathematical, so a wrapped result cannot pass as a true one. A failure comes back as the smallest call that shows it: `payout(1, 2, 1, 1) returns 1`.
2. **Would the contract notice wrong bytes?** Charmer changes one instruction at a time (a `jgt` into a `jge`, an `add` into a `sub`, a constant by one) and runs the function again. A change the contract catches is a change it pins down. A change that alters the answer and still passes is an answer the contract does not care about, and it is listed with the call that shows it. On rattlec's own AMM example this reports that `k_never_falls` would accept a program charging a different fee, which is true: that clause is about safety and says nothing of the fee.
3. **Is the optimised build the same program?** Small functions are folded into their callers when a program is built to ship, so the contract is checked on a plain build, and then both builds are driven through the real entrypoint with the same transactions: every instruction the program declares, arguments at their edges, accounts with the wrong owner, a missing signature, no write access, short data, a repeat of another account. Outcome, log and accounts afterwards must match. New inputs are kept when they reach code no earlier input reached, and the share of instructions reached is printed, so a quiet result shows how much it covers.

With [rattlec](https://github.com/RattleSolana/rattlec) on your path or in `RATTLEC`, Charmer compiles the source both ways itself, and `--so program.so` then also checks that the file you are about to deploy is byte for byte what the source compiles to. Without it, give both files: `--so program.so --plain program-noopt.so`.

### Reaching SBF

The README of Anatoly Yakovenko's Percolator port to AnTT says of its own theorems that nothing there reaches SBF, and names what would: an sBPF machine in AnTT, and the deployed bytes run on it. He then wrote that machine, in [svm-antt](https://github.com/aeyakovenko/svm-antt). `charmer reach` takes a Rattle program all the way to it.

```sh
charmer reach examples/solana/payout.rt --svm ../svm-antt
```

```
examples/solana/payout.rt: 1,981 instruction slots written as a value of svm-antt's machine, 8 runs stated as theorems

REACHED  payout  8 of 8 runs: AnTT's kernel ran the bytes on svm-antt's machine and got what Charmer's machine got
         payout(65535, 4294967297, 18446744073709551614, 4294967295) = 4294967295, in 213 machine steps
```

The compiled program is written out, instruction for instruction, as a value of `svm.sBPF.Isa.Insn`. Each contract function is called through a four-line stub that loads its arguments and calls its address, and each run becomes a theorem of the form `outcome (run (cfg code) n (start [])) ≡ (halted, r0)`, closed by `refl`. So it is AnTT's kernel, running the machine the Solana proofs already trust, that says what those bytes compute. Charmer only says what it expects, and a wrong expectation is refused: change one result by one and that theorem, and only that one, is rejected.

This does two jobs. It is a Rattle-language program, compiled by rattlec, running on the proved machine model, which is the step that README says was missing. And it is a check of Charmer's own machine against an independent one, by a referee that neither of them wrote.

It needs `antt` and a checkout of svm-antt. `--out DIR` keeps the module so it can go into a proof library as fixtures.

### The duel

Every proof about a Solana program in svm-antt rests on one file taken on trust: its model of the sBPF machine. Its README says so, and says how that trust is earned, by differential tests against the real VM. Proofs get stacked on that model. `charmer duel` goes after the model itself.

```sh
charmer duel --programs 1000 --svm ../svm-antt
```

```
3,800 random sBPF programs, 97,053 machine steps, run on both machines. 2,262 ended, 1,538 faulted.

AGREED   on all 3,800: the same end, the same r0, in the same number of steps. AnTT's kernel checked each one.
```

Charmer has a second sBPF machine, written apart from that model, and `charmer duel --real` sets it against the Agave runtime itself (below). The duel makes random programs aimed at the places where two readings of one machine come apart: shifts past the register width, 32-bit results and their sign extension, division and remainder by zero, signed and unsigned compares in 64 and 32 bits, loads and stores at the edges of the stack, the heap and the input, calls by offset and by register, and running out of call depth. Each program runs on Charmer's machine, and the result is put to AnTT's kernel as a theorem about svm-antt's machine: it ends this way, with this in `r0`, after exactly this many steps. The kernel agrees or it does not.

A disagreement is a bug in one of the two machines. Charmer cuts the program down to the instructions that matter, asks svm-antt's machine what it computes, and prints both answers side by side. Which machine is wrong is for a person to decide.

Four runs with different seeds, 50,000 programs and 1,278,719 machine steps in all, found no disagreement. The duel itself is tested by planting a mistake: hand the other machine a logical shift where the program has an arithmetic one, and it is caught within a few hundred programs.

**Against the real VM.** With `pip install solders`, which carries the Agave runtime as a library, `charmer duel --real` runs the same kind of programs on Solana's own VM. One million programs, 34,653,363 machine steps: the same end, the same `r0` and the same compute units on every one. The first run found a real mistake that 50,000 agreements with the model had not: the loader refuses a constant shift past the register's width, and `charmer svm` had called such a file well formed. Both now refuse it. A job in CI repeats this on every push.

### A bar nobody can move

This is where the two halves of Charmer meet: the screens it checks for research, and the programs it checks for Solana.

The trouble in screening and trial work is rarely the arithmetic. It is that the bar moves after the data is in. Pre-registration fixes the rule first, on paper. `charmer prereg` fixes it in bytes.

```sh
charmer prereg --recall 0.9 --stray 0.05 --confidence 95 --name "a splice-variant screen" --out bar
```

It writes the bar as a Rattle program, with the thresholds as constants and a contract on every function, compiles it for Solana, holds the contract against the compiled bytes, and prints one line to publish before any data exists:

```
REGISTRATION  ec89b334d2e04da29321bdcb9721cc597910d731801da2a3595adcabc89f1f07
```

That is the hash of the program file. Deployed with no upgrade authority, the rule cannot be changed by anyone, including whoever wrote it, and `charmer sealed` shows that the program at an address is that file and is final. A result is then four counts that anyone can run through the same bytes:

```sh
charmer verdict bar/bar.so --hits 46 --misses 2 --strays 3 --clean 180
```

```
FAILS   the bar, as the compiled program judges it (630 instructions)

  recall   46 of 48 caught, 95.8%. At 95% it is at least 85.9%. The bar is 90.0%: not met
  strays   3 of 183 flagged, 1.6%. At 95% it is at most 4.8%. The bar is 5.0%: met
```

Forty-six of forty-eight looks like a pass and is not one: on 48 cases the data cannot yet rule out a recall of 86 percent. The same rate on 480 cases passes. That is the whole reason to fix the statistic as well as the threshold.

Before it writes the program, Charmer tests the bar itself, exactly and not by simulation:

```
  on the threshold  a screen exactly at 90% recall passes that half at most 2.50% of the time (worst at 127 cases), and one exactly at 5% strays at most 2.42%.
                    Worked out exactly for every sample size up to 3,000. The textbook constant let 2.64% through, so z squared is 3.9216, not 3.8416.
  how many cases    a screen truly half way between the bar and perfect needs about 255 positives and 517 negatives to pass four times in five.
  one report only   reported again after every new case, a screen exactly on the recall threshold would pass 12.45% of the time within 500 cases. The bar is for a single report.
```

The first line is why the constant in the program is not the one in the textbook. A 95 percent Wilson bound is meant to let a screen on its threshold through 2.5 percent of the time. Worked out exactly, it lets 2.64 percent through at 84 cases. So the constant is raised until the worst case, over every sample size checked, is inside the promise. The last line is the limit that matters most, and it is stated in the program's own header: a bar judged once is honest, and a bar judged again after every new case is not.

The statistic is the Wilson score bound, the one `charmer screen` reports, with no floating point. "The lower bound on k of n is at least p0" is exactly `k/n >= p0` and `n (k/n - p0)^2 >= z^2 p0 (1 - p0)`, and with rates in ten-thousandths that is a comparison of whole numbers. So the contract can state it exactly, the program computes it without rounding in anyone's favour, and Charmer checks three ways that they agree: every `ensures` on the compiled bytes, the shipped build against the plain build through the entrypoint, and the program against the same rule worked by hand and against the floating-point interval.

### The docket

`charmer prereg` fixes a rule in bytes. It leaves three holes, and its own tests found two of them: nothing stops a second look, nothing makes a failure public, and someone still reports the counts. The docket closes those three.

It is one Rattle program for Solana, [`src/docket/docket.rt`](src/docket/docket.rt), meant to be deployed once, made final, and used by anyone. A study is an account it owns, opened before the data and never closed, rewritten or reopened.

| Step | Who signs | What becomes permanent |
|---|---|---|
| `open` | sponsor and assessor | the protocol's hash, the thresholds, the statistic, every planned look, the deadline |
| `commit` | sponsor and assessor | for the look that is due, the hash of the sponsor's calls and the hash of the assessor's labels, before either has seen the other's |
| `judge` | anyone | the program checks both openings against the hashes, **counts them itself**, and applies the rule |
| `lapse` | anyone, after the deadline | a study that went quiet is marked as one |

```sh
charmer docket rehearse --look 150/300 --look 150/300 --look 200/400
```

```
  on the threshold   a screen exactly at 90% recall meets that half at some look 2.2% of the time, and one exactly at 5% strays 2.15%. The promise is 2.5%. Worked out exactly for these looks.
                     The textbook statistic would have let 4.28% through, so z squared is 4.7500 and not 3.8416.

  open       2,359 steps. The rule and 3 looks are fixed
  look 1     both sides seal 450 answers
             the sponsor now sees the labels and sends perfect calls instead: refused, WrongOpening
             the program counts 148 of 150 caught, 3 of 300 flagged wrongly, in 9,338 steps: passed
             judged a second time: refused, WrongState
```

**Looks are allowed, and paid for.** A study may plan up to four. Three looks with the textbook statistic pass a screen on its threshold 4.28 percent of the time where 2.5 was promised, so the statistic is raised until the chance of passing at *any* look, worked out exactly for those sizes, is inside the promise. `charmer docket read` works it out again from the record alone, so a study opened with a weak statistic is shown as one.

**Nobody reports a count.** Up to 3,000 items a look fit in one transaction with both openings (1,026 bytes of the 1,232 allowed). The two sides' openings carry different tags, so copying the other side's hash gains nothing.

**A failure stays visible.** `charmer docket list` shows every study a key has opened, whatever came of it.

Charmer holds no keys. Each step is written out as an instruction for a wallet to sign.

How it was tested: its contracts on its own bytes; 38 runs by AnTT's kernel on `svm-antt`'s machine; and 1,000 whole studies, 11,378 transactions of 56 kinds, most of them attempts to cheat, run on Charmer's machine and on the real Solana VM with every account compared byte for byte after every step. No difference, and no cheat got through. Changing one instruction of the program at a time shows which mistakes those attacks would miss; that turned up three missing attacks, which were added.

### Sealed

A verdict about a program is a verdict about one file. On Solana an upgradeable program belongs to whoever holds its upgrade authority, and that key can replace every byte in one transaction.

```sh
charmer sealed <PROGRAM ADDRESS> --elf program.so
```

`SEALED` means the program on chain is byte for byte the file that was checked and nobody can change it. `OPEN` names the key that can. `DIFFERS` gives the byte where they part ways. It also reads the deployed code and lists what it asks the runtime for, so a program that calls other programs says so.

### The twin

You have a Solana program, and a new version of it: an upgrade, a faster rewrite, or a port to Rattle. Does it still do the same thing?

```sh
pip install solders                                    # the real Solana VM, as a library
charmer twin old.so new.so --idl idl.json              # either can be an address on chain
charmer twin token                                     # the demo
```

`charmer twin` sends the same transactions to both, each in its own real Solana VM, and compares everything they leave behind: taken or refused, every account byte, every lamport, and the data returned. All it is given is the interface file, Codama's or Anchor's. Which accounts fit which instruction it learns from what the old program accepts.

Most of it runs in worlds that began as empty accounts, where everything since was written by the old program itself. So a difference found there comes with the whole way to it, cut down to the shortest list of transactions, and anyone can take that way. Differences that need a forged account are kept apart. `--out` keeps each one as a file, and `--replay` sends it again after a fix.

**The demo is SPL Token, written in Rattle.** [`examples/solana/token/token.rt`](examples/solana/token/token.rt) takes the same accounts and the same instruction bytes and gives the same errors. It has 22 of the 25 instructions; the other three answer with return data, which rattlec cannot set yet.

| | SPL Token 3.5.0 | in Rattle |
|---|---|---|
| Transfer, compute units | 4,744 | 536 |
| MintTo | 4,627 | 440 |
| CloseAccount | 3,048 | 363 |

The middle value over each run, and the middle run of five.

Five runs, 1,003,437 transactions, 207,549 of them accepted: no difference in what either did. When the data is cut short, SPL Token sometimes crashes where this one says InvalidInstruction. Both refuse.

**Would it notice?** Eighteen mistakes a person could make were planted in the Rattle source, one at a time: a frozen account that can receive, a multisig that counts one signer twice, a freeze authority that can bring itself back. One run of 100,000 transactions caught 16. The other two were caught with another seed, and one of those was missed by a third seed, so run more than one. `--mistakes 150` does the same to the compiled bytes: 119 noticed, 12 changed only the wording of a refusal, 19 went unnoticed.

**It was also pointed at p-token**, the official rewrite of SPL Token, in the build LiteSVM carries. Reachable from empty accounts, in up to 300,000 transactions:

- `Revoke`: p-token lets the delegate give up its own approval. SPL Token 3.5.0 wants the owner. p-token's source says this is meant.
- `SyncNative`: p-token reads a second account as the rent sysvar and refuses any other. SPL Token 3.5.0 ignores it.
- `UiAmountToAmount`: on a mint with 255 decimals, SPL Token takes "00000" and p-token refuses it.

None of these is a way to take anyone's money. They are what a program that calls the token program could trip over.

Agreement is evidence from transactions, not a proof, and instructions the old program never accepted are listed as not tested. Nobody has audited the Rattle token. Do not hold money in it.

### What a program file is

```sh
charmer svm program.so --asm
```

The sBPF version, the functions it names, its syscalls, and whether a loader would take it: every byte an instruction, every jump and call landing on one, no `lddw` split in two, no running off the end.

### The source, and the token


**A Rattle program bound for Solana.** Compilers from Rattle to Solana bytecode read your contracts and then set them aside. So on chain, nothing holds the program to its contract, and what the contract lets through is what ships.

```sh
charmer solana src/lib.rt
```

Reviews every contract in the file the usual way, then names anything outside the subset those compilers list.

**An Anchor program in Rust.** Five patterns that have cost people money: an account Anchor checks nothing about, `init_if_needed`, `remaining_accounts`, plain arithmetic on a balance, and a raw `invoke`. Each comes with its line.

```sh
charmer solana programs/vault/src/lib.rs
```

**A token.** A token makes a promise too: the supply is what it says, and what you hold stays yours to move. Whether that holds is written in the mint.

```sh
charmer token <MINT ADDRESS>
```

```
LOOSE   <mint>
          More can be minted. <address> holds the mint authority, so the supply is not fixed.
          Accounts can be frozen. <address> holds the freeze authority and can stop a holder from moving theirs.
```

`EXACT` means nobody can mint more, nobody can freeze an account, and no Token-2022 extension lets anyone take a fee or move your tokens. It reads rules off the chain. It says nothing about price, and it is not advice to buy or sell anything.

The public Solana node is rate limited. Set `CHARMER_RPC` to your own node if it refuses.

### The CHARMER token

Someone in the community launched a token named after this project:

```
Hd8tEA6exR8qDbVqvKWELvNTr15pUMVBpXQHoe3ypump
```

This project did not create it, does not control it and makes no promise about it. Charmer is Apache 2.0 and every feature is free for everyone, holder or not. What Charmer does with the token is check it like any other: `charmer token charmer` reads its rules off the chain, and `charmer holder <WALLET>` shows how much of it a wallet holds.

## Ask whether it exists before you build it

```sh
charmer prior "a numpy port of SpliceAI with no TensorFlow"
```

Asks GitHub, PyPI and the published literature at once, and ranks what comes back by the distinctive words rather than the ordinary ones. A source it cannot reach is reported as a gap, never counted as nothing found, and finding nothing is reported as weak evidence rather than a clear road.

This is the cheapest check there is and the one most often skipped, because a model that half recognises a field is confident in it. As an MCP tool it is the one an agent should call before writing anything new.

## What else it does

```sh
charmer audit examples/bank/src/lib.rt
```

**It hunts for inputs that break your code**, makes them as small as it can, and works out what `requires` would rule them out.

```
✗ average  line 27: found an input that breaks it
    average(1, u32::MAX)
    line 30: the number doesn't fit. 4294967296 doesn't fit in u32
      (a + b) / 2
    This rules it out: requires { a + b < 2 ^ 32 }
```

**It works out loop invariants**, which are the hardest part of most proofs, and writes the file for you.

```
abbrev pub total {𝓁} : total-given {𝓁, _}
total = record {
  loop-i = λ now. now.sum ≡ sum (take now.i now.entries.now);
  loop-i-measure = λ now. length now.entries.now - now.i;
}
```

**It writes proofs, and AnTT checks them.** Charmer turns a function into short statements of pure maths: this index is in bounds, this turn of the loop keeps the invariant, this result meets the contract. AnTT accepts or refuses each one.

```
$ charmer prove examples/bank/src/lib.rt --short
BROKEN   average  line 30  average(1, u32::MAX) breaks it: 4294967296 doesn't fit in u32
PROVED   fee  line 35  2 lemmas
PROVED   total  line 43  7 lemmas
```

When AnTT's automation gets stuck, Charmer shows the exact statement that is missing. You, or Claude, prove that one fact in `proofs/Charmer.antt` and run it again. [`examples/euclid`](examples/euclid) does this for the greatest common divisor, and shows that the loop always ends and gives the right answer.

**It explains compiler errors** in plain English, with a fix and the Rust equivalent: `bazel build //my:crate 2>&1 | charmer why`

## Install

```sh
git clone https://github.com/Tracework1/Charmer
cd Charmer
npm link
```

| Command | What you get |
|---|---|
| `charmer live [FOLDER]` | The live window |
| `charmer next FILE [NAME]` | The one thing to do next |
| `charmer setup [APP]` | How to connect `codex`, `claude` or `skydive`. `--run` does it |
| `charmer audit FILE [NAME]` | Broken inputs, loose contracts and loop invariants, for a file or one function |
| `charmer contract FILE [NAME]` | What each contract allows, with a second answer or a proof that there is none |
| `charmer diff --base REF` | Contracts that an edit weakened. `charmer diff OLD NEW` compares two files |
| `charmer screen FILE.screen` | What a pipeline still catches, and how much it flags to do it. `--save` keeps a run, `--against` compares with one |
| `charmer bytes FILE.rt` | Hold the contracts against the compiled Solana program: what the bytes return, what the contract would miss, shipped build against plain |
| `charmer reach FILE.rt` | Run the compiled bytes on svm-antt's sBPF machine inside AnTT, one kernel-checked theorem per run |
| `charmer duel` | Random sBPF programs on Charmer's machine and on svm-antt's, with AnTT's kernel as referee |
| `charmer prereg` | Write a pre-registered bar as a Rattle program for Solana, check its bytes, print the hash to publish |
| `charmer verdict BAR.so` | Judge counts with a compiled bar, in Charmer's machine |
| `charmer twin OLD NEW --idl F` | Two versions of a Solana program on the real Solana VM: the first transaction where they part |
| `charmer docket` | A public record of what a study promised and what it found, kept by one Rattle program on Solana |
| `charmer duel --real` | Random sBPF programs on Charmer's machine and on the real Solana VM |
| `charmer sealed PROGRAM` | Whether the program on chain is the file that was checked, and who can still replace it |
| `charmer svm FILE.so` | What a program file is, and whether a loader would take it |
| `charmer solana FILE` | A Rattle file bound for Solana, or an Anchor `.rs` file: what is left unchecked |
| `charmer token MINT` | What a Solana token's rules still let its makers do. `charmer holder WALLET` shows a holding |
| `charmer prior "WHAT"` | Whether the thing you are about to build already exists |
| `charmer hunt FILE [NAME]` | Only the hunt, with a step by step trace of each failure |
| `charmer prove FILE [NAME]` | The proof, written by Charmer and checked by AnTT |
| `charmer why [LOG]` | Compiler errors explained, from a file or a pipe |
| `charmer explain FILE` | What the code promises, in plain English |
| `charmer check -- COMMAND` | Runs your build and explains it if it fails |
| `charmer learn [TOPIC]` | Short lessons |
| `charmer new DIR` | A small crate to start from |
| `charmer mcp` | The same tools over MCP, for Codex, Claude and others |

`audit`, `hunt`, `diff`, `screen`, `solana`, `token` and `prior` exit with 1 if they find something, so they work in CI. `--json` gives the data.

**For `prove`**, build AnTT once, on Linux with Rust installed:

```sh
git clone https://github.com/anthropics/rattle
cd rattle/antt && cargo build --release -p antt
export ANTT=$PWD/target/release/antt
```

It needs about 9 GB of memory. `charmer prove` prints a slower build that gets by on 5 if you have less. Everything else works without it.

**With any other MCP client:** the command is `charmer mcp`. The skill is in `skills/charmer`.

**In a browser:** `npm run web` writes a static site to `dist/`. The code that people type stays on their machine.

## How do you know it's right?

Proved code has no counterexamples. So we run Charmer over every crate in Anthropic's repository that is built with proofs. If it reports one, Charmer has a bug.

At commit 3237c14:

| | |
|---|---|
| Proved functions run | 2,437 |
| Runs | 304,491 |
| False alarms | **0** |
| Loops given an invariant that is enough | 182 of 203 |
| Compiler errors explained, out of 1,822 in its tests | 1,754 |

Run it yourself with `npm run regress -- PATH_TO_RATTLE --loops`. It takes about a minute. The number of runs varies a little with the machine's speed.

`contract` and `diff` answer each question twice: by searching for a real answer, and by asking AnTT for a proof. The two share no code for judging, so if they ever disagree, one of them is wrong. For `diff`, the test takes contracts apart one clause at a time and compares both ways:

| | |
|---|---|
| Contracts that the search could judge | 390 |
| Proved to accept one answer | 178 |
| Found loose, with an example | 104 |
| Edits compared | 3,052 |
| Of those, found weaker with an example | 456 |
| Proved safe | 337 |
| Search and proof disagree | **0** |

The first release said that it could judge 570. It counted 180 contracts where a clause couldn't be evaluated, and those now come out as unknown.

Most of the loose ones are tests that only mean to check one thing, so loose isn't a bug in them.

`prove` gets its own checks, since a prover that can be fooled is worse than none:

| | |
|---|---|
| Functions in those crates with something to prove, that Charmer could put into lemmas | 137 |
| Proved by AnTT with no help | 101 |
| Functions broken on purpose, with a known counterexample | 275 |
| Of those, wrongly proved | **0** |
| Inputs to random programs, where the lemmas had to match what the code did | 80,250 |
| Disagreements | **0** |

Another 342 functions were so simple that there was nothing to show. The random programs don't have loops or calls in them. Run these with `npm run contract-regress -- PATH_TO_RATTLE`, `npm run prove-regress -- PATH_TO_RATTLE` and `npm run fuzz`. They have already earned their keep: they caught two mistakes in `prove` before its first release.

On the two examples in Anthropic's own guide to writing invariants, `small` and `find`, Charmer comes up with the same invariants as the guide.

## How it works

1. **It runs the code.** An interpreter checks each step that the compiler would ask you to prove: overflow, division, casts, indices, a callee's `requires` and a type's invariant.
2. **It evaluates the logic.** A second evaluator computes AnTT clauses and your `specs/` on real values. `(i : ℕ) →` ranges over infinitely many numbers, so an answer can also be "true as far as I looked", and that is never reported as a failure.
3. **It tests invariants the way a proof does.** It restates your `ensures` for the part of the input seen so far, and adds bounds between variables. Then it starts the loop from made-up states that satisfy the candidate, runs one turn, and drops whatever breaks. It keeps the shortest set that still gets you to the contract.

4. **It asks what a contract allows.** It takes a real input, makes many answers near the real one, and evaluates the clauses on each. It never uses the body to excuse an answer. For the proof, AnTT gets two answers that both meet the contract and has to show that they are equal.
5. **It writes lemmas for AnTT.** It follows every path through a function and states what has to be true on each. A counterexample always comes first, so it never asks AnTT to prove something that it already knows is false.

## Other tools

The Rattle community has built a lot in a short time. Charmer is for one gap, and these do things that it doesn't:

- [rattle-mutate](https://github.com/MacHatter1/rattle-mutate) breaks function bodies and runs the real compiler on them. Use it if you have the compiler built.
- [rattle-witness](https://github.com/burhankhatri/rattle-witness) checks contracts against tests that you already have.
- [rattle-assure](https://github.com/EuanSmith2/rattle-assure) and [rattle-guard](https://github.com/Krshs90/rattle-guard) scan for axioms, `unproved` code and other shortcuts, which Charmer doesn't look for.

## Limits

`charmer bytes` runs a program; it proves nothing. Every ensures holding on a few thousand inputs is not every input, and a function is called with whole numbers in registers, so functions that take accounts, slices or more than five words are reported as not judged. Its machine plays logging, memory copies, hashing, address derivation, the clock, rent and calls to the system program. A program that calls any other program stops there, and the report says where. It treats the whole input as readable and writable, which the real loader does not. The two builds are compared in the same machine, so a mistake in Charmer's reading of an instruction would hide in both; the machine's own tests pin each rule to `svm-antt`'s model, and `charmer reach` has AnTT's kernel run real programs on `svm-antt`'s machine and agree with it run by run, and `charmer duel --real` has run it against the Agave runtime. `charmer prereg` fixes a rule, not the data, and not the number of looks: nothing in it stops the same registration being reported twice, and reported after every new case a screen on its threshold passes about one time in eight. `charmer docket` is the answer to that. Its false-pass promise is worked out exactly for sample sizes up to 3,000 and is the textbook approximation past that. It judges the counts it is given and cannot know whether they are true, so who reports them and how they were counted still has to be settled some other way. It covers one design, a screen judged by recall and stray rate against fixed thresholds, with at most a million cases a side and z squared to four decimal places. It is an example of the method and not a validated statistical plan for a regulated trial. Its program is sBPF v3, which mainnet has accepted since epoch 993 (June 2026). `charmer docket` cannot know who is behind a key: a sponsor and an assessor who collude, or are one person with two keys, can seal whatever they like, and a sponsor can open studies under a key nobody knows is theirs. It proves the order of events and the counting, not that the labels are true. If one side refuses to open, the study lapses and the record does not say whose fault it was. The answers become public when they are judged, in the order of an item list that is not, so a study of people needs its own care over that list. It has not been deployed to a public cluster, audited by anyone else, or reviewed by a statistician or a regulator. `charmer duel` is random testing. It found no disagreement in 50,000 programs, which is evidence and not a proof that the machines are the same: it only reaches what its generator happens to make, it skips programs too long for the kernel's step limit, and it plays no syscalls, so calls into the runtime and into other programs are outside it. `charmer reach` proves single runs, by `refl`: it says nothing about inputs it did not run, it covers functions that take whole numbers and make no syscall, and the theorem for every input is still to be stated and proved. `charmer sealed` reads the upgradeable loader and the two fixed loaders, not loader v4, and has been tested against a stand-in node only.

`charmer solana` on an Anchor file is five patterns matched against the source. It finds those five and nothing else, and a quiet result is not an audit. `charmer token` reads what a mint's rules allow today. It cannot tell a pool from a person among the largest holders, and it knows nothing about liquidity, price or intent.

A screen's verdict is only as good as its confirmed cases. `TIGHT` means it caught the handful of things known to be real, not that it catches what is real. Published predictors routinely score confirmed pathogenic variants as no impact, so a screen can pass here and still be wrong in the ways that matter most; the confidence interval and the `requires` floor are there to keep that visible rather than to fix it. `charmer prior` searches four places in the words you give it, so it misses anything filed under other words, and a quiet verdict from it is not a clear road.


- **The window can't tell who pressed a button.** An agent that ignores its instructions could answer for you.
- **EXACT isn't "right".** It means that the contract allows one answer. A person still has to say that it's the answer they want.
- **EXACT? and SAFE? aren't proofs.** The question mark means that the search found nothing, and AnTT wasn't there or didn't find a proof.

- **Holding up isn't a proof.** It means that no input Charmer tried breaks the code.
- **`prove` isn't the Rattle compiler's theorem.** AnTT checks the maths. Charmer does the reading of the code into that maths, and it could have a bug. The compiler's proof goes all the way down to the machine code.
- **`prove` covers part of the language**: unsigned numbers, booleans, slices, arrays, `Vec`, `Option`, tuples, structs, `&mut`, `match`, loops and calls. It says why it leaves a function out. The main reasons are generics, the Rust dialect, signed numbers and enums.
- **It can't run everything.** In the crates above it couldn't run 1,910 functions, and it couldn't read some items at all. The main reasons are locks and atomics, `unsafe`, `async`, destructors and contracts that come from the standard library's traits. It says so for each one and never counts it as a pass.
- **The generated files haven't been through the real compiler.** AnTT accepts the invariants as maths, and the layout of `proofs/Invariants.antt` follows Anthropic's guide, but we haven't had a machine that can build all of Rattle. If you have one, please tell us how it goes.
- Generic functions are tried with one type for each parameter: `u8`, or a type in the crate that has the trait.
- Rattle is a research preview that its authors don't maintain. Don't use it in production.

## Contributing

`npm test` runs the tests. For a change to the engine, also run the regression, which has to stay at 0 false alarms. For a change to `src/engine/prove.js`, run `prove-regress` and `fuzz` too. New explanations go in `data/rules.js`.

## License

Apache 2.0. See [NOTICE](NOTICE) for the parts that come from Anthropic's repository.
