# Why a research bar belongs on Solana

A working note on where Charmer's research side and its Solana side meet, what already exists, and what does not.

## The problem is old and measured

Trials are meant to say in advance what they will measure and how they will judge it. Many do not keep to it. The COMPare project checked every trial in five leading journals over six weeks and found pre-specified primary outcomes correctly reported 76 percent of the time on average, secondary outcomes 55 percent, with a mean of 5.4 undeclared extra outcomes per trial ([Goldacre et al., Trials 2019](https://link.springer.com/article/10.1186/s13063-019-3173-2)). A review in the same paper puts the median share of trials with a discrepancy on a primary outcome at 31 percent. In oncology drug trials with a surrogate primary outcome, 18 percent switched it ([Sci Rep 2017](https://link.springer.com/10.1038/s41598-017-09553-y)).

## What has been tried on a chain

- **A hash of the protocol.** Carlisle (2014) and then Irving and Holden put the SHA-256 of a trial protocol into a Bitcoin transaction, so that anyone could later show the text had not changed ([F1000Research 2016](https://f1000research.com/articles/5-222/v3)).
- **Contracts as record keepers.** Nugent, Upton and Cimpoesu proposed Ethereum contracts on a private, permissioned network run by regulators, holding the registration, the protocol and the measurements ([F1000Research 2016](https://pmc.ncbi.nlm.nih.gov/articles/PMC5357027)). BlockTrial did similar with a web interface ([JMIR 2018](https://pmc.ncbi.nlm.nih.gov/articles/PMC6320404)).
- **Science on Solana today.** BIO Protocol, pump.science and Molecule fund research, tokenize it and launch communities around it ([Molecule](https://molecule.xyz/blog/accelerating-desci-on-solana-molecule-pump-science-bio-protocol-team-up), [solana.com/solutions/desci](https://solana.com/solutions/desci)).

## The gaps

1. **The rule is still prose.** A hash proves a document did not change. It does not make the document run. Someone still has to read the plan, do the analysis, and be believed.
2. **Nothing checks the analysis.** Science on Solana is about who pays and who owns. No project found in this search holds the decision itself to account.
3. **No contract on the rule.** The earlier work trusted its contract code as written. None stated what the code must compute, or checked the compiled program against that.
4. **The statistic is assumed.** A threshold with a textbook interval is taken to mean what it says. Worked out exactly, the textbook 95 percent Wilson bound passes a screen sitting on a 90 percent threshold 2.64 percent of the time, not 2.5.
5. **Looks are not counted.** A rule that can be asked again after every new case is a different, weaker rule. Asked after every case up to 500, a screen on its threshold passes about 12 percent of the time.

## Why Solana, and not just any chain

- **A program can be made final.** Remove the upgrade authority and the bytes at an address are the rule for good. `charmer sealed` shows it.
- **A verdict is cheap.** Each report is one small transaction, so every result, including the failures, can be public.
- **Its machine has been written down and proved against.** This is the one that is not true elsewhere. Solana's sBPF machine has a machine-checked model (`aeyakovenko/svm-antt`), and Rattle gives a language whose contracts say what a program must compute. So a rule can be stated, compiled, held to its own bytes (`charmer bytes`), run on the proved machine by a proof checker (`charmer reach`), and the second machine that does the checking has itself been set against the first on 50,000 programs (`charmer duel`).
- **The people are already there.** The funding and community side of science on Solana exists. What it lacks is the layer that says whether a result cleared the bar it set.

## What Charmer adds

`charmer prereg` writes the bar as a Rattle program, calibrates its statistic exactly, compiles it, checks the bytes, and prints the hash to publish. `charmer verdict` runs counts through the same bytes. Together with `bytes`, `reach`, `sealed` and `duel`, the chain of custody runs from the sentence a researcher agrees to, down to the instructions a validator executes.

## What is not done

- **The data.** The bar judges counts. It cannot know they are true. Signed reports from the source, several independent reporters, or a commitment to the data before it is unblinded are each a way in.
- **One report.** Nothing on chain yet records that a registration has been judged, so nothing stops a second look. A write-once record is the next piece.
- **More designs.** One design exists: recall and stray rate against fixed thresholds. Sequential designs that are allowed planned looks, time-to-event outcomes and more than one endpoint are not there.
- **Mainnet.** The program is sBPF v3, which Solana's public clusters did not run when this was written.
- **Standing.** This is a method and a working example. It is not a validated statistical plan for a regulated trial, and nothing here has been reviewed by a regulator.
