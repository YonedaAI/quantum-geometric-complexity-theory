# Quantum Geometric Complexity of Shared Circuits

**Partial results toward P ≠ NP** · Matthew Long (YonedaAI)

[Research website](https://yoneda-qgct.vercel.app/) · [Paper on alphaXiv](https://www.alphaxiv.org/abs/2612.quantum-geometric-complexity-shared-circuits) · [PDF](paper/main.pdf) · [Lean proofs](lean/QGCT.lean) · [Reproduce the results](#reproduce-the-proofs)

## What the results establish

Can a fast procedure find what a fast verifier can check? For SAT, a fast decision procedure would also let us recover an assignment by fixing one variable at a time. We study the decision problem through a table of programs and tests.

Each column sets a maximum input length. Each row sets a budget for how many polynomially clocked programs we consider. An entry is 1 if **one program** within that budget answers **every** SAT instance correctly through the chosen length.

| Question | Verified result | Why it matters |
| --- | --- | --- |
| What would prove separation? | [P ≠ NP if and only if the table rank grows without bound](lean/QGCT/Prefix/Table.lean), over every field. | A proof can focus on whether each fixed list eventually fails. |
| How far does the rank increase? | [Five distinct thresholds](verification/supplement/Fifth.lean) give rank at least five for all sufficiently large tables. [Through length five](verification/supplement/Steps.lean), enough rows give rank exactly four. | A finite rank bound alone allows the rank to stabilize. Separation requires exceeding every fixed bound. |
| Can small circuits decide every formula? | [Below a superlinear gate budget](verification/SatVolume.lean), every circuit makes exponentially many mistakes even on formulas with one literal per clause. | Polynomial-time programs can use larger circuits. The unit-clause promise itself admits a polynomial-time test. |
| What does quantum memory add? | [Answering later parity questions](lean/QGCT/NameGrowth/Price.lean) about a stored variable set forces a dimension cost. | A SAT decision asks for a single yes or no. The readout theorem quantifies the extra cost of retaining many possible answers. |

The key step for P ≠ NP is to prove that **no fixed finite list keeps passing as input length increases**. The [conclusion](https://yoneda-qgct.vercel.app/papers/shared-circuits/conclusion/) explains the quantifiers. The [interactive table](https://yoneda-qgct.vercel.app/#table) shows the five columns that certify the rank bound.

## Theorems in the paper

**Superlinear circuit cost.** In the fixed binary encoding, for some `a,c > 0` and all large input lengths `L`, every circuit with at most `c L (log₂ L)^a` gates of fan-in at most two makes at least **2^⌊L/9⌋ mistakes** on formulas with one literal per clause. Any two selected formulas have incomparable sets of variable names. Gates may have arbitrary truth tables, with unrestricted fan-out and depth. This holds even on a promise that admits a polynomial-time test. [The five closed theorems](verification/SatVolume.lean) use a pinned proof of the tagged-permutation bound. See [the reduction and its sources](paper/volume.tex) and [the separate comparison](#reproduce-the-superlinear-bounds).

**A polynomial fraction of variable sets.** For `L ≥ 431`, any circuit of fan-in at most two with at most `L − 426` gates errs on an antichain of supports covering at least `1/(2^118 (L+19)^3 (L+1)^4)` of all variable sets attainable on unit formulas. This [finite proof](lean/QGCT/Quantum/SatDensityTop.lean) uses just one unused interior position. [A sharp cutting lemma](lean/QGCT/Quantum/SatDensitySplit.lean) shows why a budget of 18 extra bits suffices for the two pieces of a name, even if they collide with other names.

**How many variable sets can occur?** For any linear-size circuit family in this model, the number of distinct sets of names among its mistakes on unit formulas has base-two logarithm `L/8 + o(L)`. The same exponent holds when counting all variable sets in the decoder. These are counts of supports, so a set of names appearing on many inputs counts once.

**The exact square-root term.** For unit formulas the log₂ count is `L/8 + κ(11)√L + O(log L)`, with `κ(c) = 2^(−c/16)/(2 ln 2)`. This also holds for the maximum number of pairwise incomparable error supports with at most `L − 426` gates. For arbitrary decoder inputs, `κ(1) ≈ 0.691` replaces `κ(11) ≈ 0.448`. The [exact decoding criterion](lean/QGCT/NameGrowth/Raw.lean) accounts for incomplete frames and the variable zero. See [the proof](paper/growth.tex) and [Lean limits](lean/QGCT/NameGrowth/Rates.lean).

**Quantum memory for the errors.** The distribution of name lengths concentrates exponentially, even in any largest antichain under the `L − 426` bound. Fix finitely many length cutoffs and keep only typical supports. If `N` remain, reading a uniformly random parity with average success at least `(1+b)/2` requires total dimension [strictly above `b²N`](verification/supplement/Readout.lean#L321) for `0 ≤ b < 1`. At 75% accuracy on 256 possible sets this gives at least 65 dimensions. Dimension `N` suffices for perfect answers. The [proof](paper/profile.tex) charges classical labels and mixed states together. The [combined Lean theorem](lean/QGCT/NameGrowth/Price.lean) gives the exact logarithmic expansion at fixed `0 < b ≤ 1`. The parity is chosen after encoding, an extra demand beyond SAT decision.

**Equivalent criterion in Lean.** For a fixed binary SAT verifier, P ≠ NP holds if and only if the ranks of its comparison tables tend to infinity. The theorem [`QGCT.Prefix.sat_rank`](lean/QGCT/Prefix/Table.lean) holds over every field.

**The five thresholds.** The [proof](paper/fifth.tex) compares columns 0, 2, 4, 5 and 118. The first two thresholds repeat at the next length. Select a length in the [interactive table](https://yoneda-qgct.vercel.app/#table) to see the resulting triangular minor.

| Words tested through length | Smallest passing list in the fixed enumeration | Lean proof |
| --- | --- | --- |
| 0 and 1 | `6434027381` | [First two columns](verification/supplement/Three.lean#L1063) |
| 2 and 3 | `2143535781198407307336898788443777419426918266741` | [Next two columns](verification/supplement/Three.lean#L986) |
| 4 | At least `2^161` and below `2^397` | [396-bit program](lean/QGCT/Fourth/Table.lean) |
| 5 | At least `2^397` and below `2^493` | [Lower bound](verification/supplement/Threshold.lean#L1108) and [492-bit program](verification/supplement/Five.lean#L35) |
| 118 | At least `2^493` | [Two cuts](verification/supplement/Compact.lean#L1258) and [case split](verification/supplement/Fifth.lean) |

The table counts programs in a specified order. A large list size can describe a very short computation. The first passing program for the empty input executes a single instruction.

**Try a counterexample.** The 492-bit program passes all 63 words through length five. On both `10100` and `101000` it prints one and halts at the third bit. The final zero of the second word adds an empty clause, so only the first formula is satisfiable. This rules out that one program at length six. A new threshold would require ruling out every program in the relevant list.

Run `python3 -B -m unittest verification.test_witnesses -v` from the repository root with Python alone. The [examples](verification/test_witnesses.py) decode the first two list sizes, reconstruct the 396-bit and 492-bit programs from the printed tables and compare their answers with exhaustive assignment search. The Lean proofs supply the lower bounds on all competing programs.

The [Lean example](verification/BlockExamples.lean) goes further. After `101` or `111` the displayed program accepts every continuation. On a uniform tail of `n` bits its error probability is at least `1 − (7/8)^⌊n/3⌋`. Any three consecutive zeros force an empty clause. This also explains why sampling uniform words can make a rule that always rejects look accurate. Run `make block-examples` to check this separate example in Lean.

**A general bound for limited programs.** If a program has no work tape, never writes a nonblank work symbol, or lacks one direction of work-head motion, it [makes a SAT error](verification/supplement/Linear.lean) by length `⌊L/2⌋ + 50`, where `L` is the number of bits describing the program. The bound holds for every description length. A general program can write marks, leave them and later return to read them.

**A bit and a qubit.** Choose two uniform bits. After encoding, sample one of four parities uniformly, including the empty question. The [optimal success rates](verification/supplement/Readout.lean#L864) are 13/16 for one classical bit and (5 + √3)/8 for one qubit. The qubit encoder uses four states arranged as a regular tetrahedron. This gives a finite separation between two memory models for the same experiment.

**One error forces many local failures.** Fix a clause count and any proposed answer function on the raw words. If it errs on an encoding with at least one literal, then there are offsets p < q for which the two lengths p+4d and q+4d contain at least **2^d** distinct parents failing a local equation, for every d ≥ 0. The [two-length theorem](lean/QGCT/Consistency/Duplicate.lean) allows the parents to encode the same formula. The [uniform version](lean/QGCT/Certified.lean) asks whether this happens at arbitrarily large clause counts for each polynomially clocked program.

**Synchronized failures.** The [common-length criterion](lean/QGCT/Consistency/BandSync.lean) is equivalent to P ≠ NP. It asks that every polynomial-time rule have, beyond every cutoff, more than any prescribed polynomial number of failed tests at a common parent length. Different tests use disjoint names. They share the three predicted answers and either all fail at leaves or all fail at the same adjacent deletions.

**Three fixed bit positions.** Take the [binary SAT decoder](lean/QGCT/Prefix/Complete.lean). Allow a swap between any two of positions 8, 16 and 24, counting from one. Swap a 1 on the left with a 0 on the right, leaving every other bit unchanged. The [fixed-position theorem](lean/QGCT/Triples/Window.lean) proves that P ≠ NP is equivalent to the following statement.

> Every polynomial-time Boolean function on the whole input gives the same label to some unsatisfiable input and its satisfiable partner under one of these swaps.

[All three swaps are necessary](lean/QGCT/Triples/Minimal.lean). With only two swaps, a classifier can read the bit they have in common. Lean uses zero-based indices 7, 15 and 23. The [combined transfer](lean/QGCT/Triples/Transfer.lean) connects the criterion to disjoint witness supports, query lower bounds, boundary prices and independent clause-deletion conflicts after edits. The universal collision statement remains to be proved.

**Exact degree on a family of three-way tests.** For each `d ≥ 1`, the [test family](lean/QGCT/Swap/Truth.lean) has one triple of actual SAT words for every `d`-bit string. The three answers are false, the parity of the string and true. A common flip may reverse all three labels independently for each string. Even with this freedom, the [minimum polynomial threshold degree](lean/QGCT/Swap/Exact.lean) of a label that avoids every collision on these triples is `⌊d/2⌋ + 1`. A matching construction splits the bits into two groups. The [query tradeoff](lean/QGCT/Swap/Budget.lean) also bounds how many collisions a quantum observer can repair after arbitrary edits. Efficient programs can compute parity, so the degree bound leaves the unrestricted case open.

**Explicit gate count.** For the same decoder, [gate elimination](lean/QGCT/Consistency/ImprovedRate.lean) gives `2m + ⌊m/37⌋ − 72` at every length `m`, with subtraction truncated at zero. CSLib counts constants, negations, two-input AND and two-input OR. Gates can feed several later gates. A linear bound allows polynomial-size circuits.

**The quantum query criterion.** The [query theorem](lean/QGCT/Relay/Dichotomy.lean) gives a dichotomy on the same verifier. A polynomial-time classical program sees the entire input and returns one bit. An observer chosen by that bit and the input length has arbitrary finite workspace and coherent access to the witness oracle. Polynomially many queries suffice for bounded error on every input if and only if P = NP. In that case zero queries suffice. The [packing criterion](lean/QGCT/Relay/Cloud.lean) characterizes the opposite outcome by arbitrarily large groups with disjoint accepting witnesses and a common label shared with a negative input. The required sizes exceed every polynomial.

**Joint result on binary SAT inputs.** Fix `N = 2^d`. The [test words](lean/QGCT/Walsh/Panel.lean) encode the inner product of two d-bit strings, with an extra bit that can reverse the answer. A classical label permitting an accurate t-query verifier with `72t² < N` must reproduce the sign table up to one global flip on all but at most `36t²` **whole columns**, simultaneously for both controls. [The transfer theorem](lean/QGCT/Walsh/Combined.lean) combines rank, a Euclidean factorization budget and approximation error. It forces disjoint witness supports, reconstruction costs and separate deletion conflicts even after edits. The [real matrix optimum](lean/QGCT/Frames/Criterion.lean) attains the joint bound for every positive rank when d is even. When d is odd and `0 < B√N ≤ k`, exactly ranks 1 and N−1 have a positive gap. [Compression to matrix rank](lean/QGCT/Factorization/Compression.lean) proves that arbitrary finite factor dimensions cannot remove it. With [complex phases](lean/QGCT/WalshComplex/Model.lean), every admissible positive rank attains the bound, including those two exceptional ranks. A [quantitative penalty](lean/QGCT/WalshGap/Quantitative.lean) extends the strict complex advantage at ranks 1 and N−1 to the range `0 < B² < k²/N + N⁻³` when d is odd and at least 3. On this test family a fast program can compute a high-rank table. This distinguishes the result from the unbounded machine-table rank required above.

**Boundary reconstruction.** Group witnesses by their responses to all inputs of one length and color. If there are `r` distinct patterns, an [exact reconstruction](lean/QGCT/Joint/Prices.lean) of their odd-degree Frobenius operators needs at least `r` boundary dimensions. Preserving one additional [coherent projector](lean/QGCT/Holography/Character.lean) forces recovery of every operator. The [mean square theorem](lean/QGCT/Joint/Approximate.lean) gives the minimum dimension `max(1, ceil((1−ε)r))` and the minimum network price of the cut, distance times the base-two logarithm of that dimension. The tolerance averages squared reconstruction errors over sign products and distinct patterns. It is a different quantity from classification error.

The [robust transfer](lean/QGCT/Joint/Robust.lean) holds even when the retained fraction shrinks at an inverse polynomial rate. A [compressed experiment](lean/QGCT/Joint/Compressed.lean) uses at most `r−1` original readings and `r²` products. The [quadratic examples](lean/QGCT/Resilience/Quadratic.lean) show that exact cancellation sometimes requires `(r+1)²/4` products. A list polynomial in the number of patterns can still be exponential in the input length.

**Why query hardness alone falls short.** In a family of [actual SAT encodings](lean/QGCT/Sight/Panels.lean), a polynomial-time test [reads the answer](lean/QGCT/Sight/Public.lean) from the formula. With only the verifier oracle, an observer with error at most one third needs [at least 2^((n+1)/2)/6 queries](lean/QGCT/Sight/Queries.lean) for n+1 hidden bits. The full formula length is larger. These bounds describe different access to the same inputs.

**From five thresholds to separation.** The criterion requires these particular ranks to tend to infinity. Equivalently, for every finite list of polynomially clocked machines, find a length by which each machine has made at least one mistake on SAT. Different machines may fail on different inputs. [`fixed_test`](lean/QGCT/Prefix/Complete.lean) proves this equivalence.

The [verification targets](verification/Targets.lean) print the definitions, theorem statements and axiom dependencies. A successful replay checks those statements, including their hypotheses.

## Testing a new idea

Run `make screen` to look for small counterexamples before formalization. The [finite test cases](research/screen.py) use rational arithmetic and print the first violating input for each rule. They include two deliberately false conjectures to check that the search can find errors. One fails when a column is out of range. The other fails for unequal sampling weights. A rule that survives still needs a proof.

The proof of the [unique worst sampling law](lean/QGCT/Contrast/Unique.lean) concerns the signed order matrix. Its [rank](lean/QGCT/Contrast/Rank.lean) is n for odd n and n − 1 for even n. This rank measures the sampling law. It differs from the rank of an approximation and from the number of visible SAT thresholds.

### Test supplied answers without an answer key

The [three-answer test](lean/QGCT/Deletion/Executable.lean) checks a unit-clause equation or compares a word with two shorter words. Each shorter word deletes a contiguous block of bits. A failed check proves that the three answers cannot all be correct. The [coverage theorem](lean/QGCT/Deletion/Records.lean) also certifies answers supported by a complete set of shorter checks, even when the whole table is incomplete.

Use a nonempty JSON object with binary strings as keys and integer answers 0 or 1. The empty string is a valid input. The [example](research/observations.json) includes a deliberate error and one missing supporting answer.

```sh
make observations
python3 -B research/observations.py research/observations.json --lean Observed.lean
(cd lean && lake env lean ../Observed.lean)
```

Choose a fresh output path each time. The screen groups observations by their role as the parent of a check. It proposes a supported subset, the shortest contradiction it found and a count of pending words. Missing answers stay unknown. Only the last command checks the generated theorems. A contradiction concerns the stated answers. Connecting them to a specific machine needs a proof that the machine gave those answers.

The [fixed-length criterion](lean/QGCT/Deletion/Cofinal.lean) is stronger in form. Separation is equivalent to finding, for every polynomial-time candidate and every polynomial budget, arbitrarily large common lengths for three-word tests that still expose a contradiction after any budgeted erasures. The equivalence leaves the existence of those tests open.

## Where to look

* [Paper](paper/main.pdf) and [LaTeX source](paper/main.tex). For the main argument read *Five measurements of one return operator*, *One verifier and the order of two limits*, *Rank and noise on the table of comparisons*, *Superlinear cost on unit clauses*, *Five thresholds and the first six columns* and *From five thresholds to unbounded rank*.
* [Exact statements](verification/Targets.lean) print the goals and the types and axioms of their proof contracts. [Claim index](verification/Claims.lean) selects the main mathematical declarations. The root [QGCT.lean](lean/QGCT.lean) imports the proof library.
* [The decision bit](lean/QGCT/Alignment/Costs.lean) is one output of an exact matching for two lists of witness sets. [The paired trace](lean/QGCT/Pairing/Euler.lean) gives the decision by a threshold on a first Euler coefficient. [The two-order theorem](lean/QGCT/Quadrature/Rigidity.lean) and [the single-order optimum](lean/QGCT/Quadrature/Sharp.lean) instead quantify the cost of exact linear reconstruction.
* [The two-array control](lean/QGCT/TraceRank/Observer.lean) has linear Boolean cost in its input length but exponential cost in the affine reconstruction model. [The general obstruction](lean/QGCT/TraceRank/Barrier.lean) covers every legal gate price on this family. This is why the arithmetic correspondence alone cannot certify circuit hardness.
* [The optional local monitor](jobs.py) distinguishes research notes, successful builds and independent kernel replays. All proof checks work without the monitor.

## What the formal results say

* [One fixed SAT language](lean/QGCT/Prefix/Complete.lean) has a concrete verifier. A table entry asks if some machine among the first c polynomially clocked machines is correct on all inputs of length at most m. [An odd-degree Frobenius comparison](lean/QGCT/Prefix/Euler.lean) and [a fixed unitary transition](lean/QGCT/Prefix/Single.lean) recover the same bit.
* The [rank over every field](lean/QGCT/Prefix/Table.lean) counts distinct visible machine thresholds. At positive distance the minimum [two-site tensor price](lean/QGCT/Prefix/Networks.lean) diverges under fixed nonnegative entrywise error precisely when P ≠ NP and the error is below one half. [Repeated measurements](lean/QGCT/Prefix/Stability.lean) give the same criterion at positive error, with a repetition count exponential in the stage count.
* [Hilbert factorization](lean/QGCT/Prefix/Factor.lean) gives logarithmic vector budgets in the number of visible thresholds. [The noisy rank lower bound](lean/QGCT/Prefix/SquareRank.lean) grows as the square of that logarithm for fixed error below one half. The rank bound scales with the number of distinct machine thresholds.
* [Directed Hamiltonicity](lean/QGCT/Quantum/TideRatio.lean) on the full m²-bit adjacency matrix eventually requires at least r m² gates for every fixed r < 23/6. The shared Boolean basis charges one per binary AND, binary OR, unary NOT and constant. This bound is linear in input length.

## Reproduce the proofs

Start in this directory with Git, [Elan](https://github.com/leanprover/elan), Python 3 (tested on 3.9.6) and Make. The first build needs network access to fetch the toolchain and pinned dependencies. The sandboxed checker must be supported on the host. No account with an AI service is required. Allow substantial disk space for mathlib and compiled Lean objects. Set `LEAN_NUM_THREADS` to limit concurrent work.

```sh
make cache
make check
```

The cache target fetches upstream mathlib build artifacts. It is optional. The build target works from the committed manifest, so do not run a dependency update for reproduction. To see the verification commands separately, use

```sh
cd lean
lake build QGCT
lake env lean ../verification/Targets.lean
lake env lean ../verification/Claims.lean
lake env lean ../verification/Examples.lean
cd ..
python3 -B -m unittest discover -s verification -p 'test_*.py'
```

The default toolchain is Lean 4.38.0-rc2. [Lake's lock file](lean/lake-manifest.json) fixes CSLib Frontier, CSLib, mathlib and their transitive dependencies. The paper refers to other proof projects for comparison. They are absent from the dependency graph.

To repeat the four sandboxed checks recorded in this release, run each target from the repository root.

```sh
make verify
make compare-verify
make matrix-verify
make supplement-verify
```

The first command repeats the ordinary checks and runs `lake check --paranoid --json` through [the replay driver](verification/replay.py). It expects Lean default, Lean paranoid, con-ron and con-leche to accept. The driver compares the result and the library source digest to the receipt. On a development checkout without a release receipt, or to check a changed library, run `python3 -B verification/replay.py` directly. A different source tree is a different proof run. The receipt is a report, and the fresh replay is the check.

## Compare the exact statements

`make compare` runs `lake comparator --paranoid` in a fresh directory with no pre-existing Lake build. It tests [twenty-four statements](verification/challenges/Transfer.lean) against [their proofs](lean/QGCT/Certified.lean). The statements use only upstream definitions. They express the SAT transfer, two explicit finite catalog bounds, eventual rank at least 3 and at least 4, the witness packing criterion, the exact three-swap criterion, three linear circuit bounds, the even-dimensional Walsh optimum, Euclidean rank compression, the real Walsh attainment criterion, the complex Walsh minimum, a criterion counting failed literal deletions, a real factorization penalty, bounds on the number of variable sets, a polynomial lower bound on the proportion represented among errors, the exact raw input support criterion, the two growth theorems, concentration of name lengths, parity readout cost and its asymptotics. To compare a new run with the released `verification/transfer-receipt.json`, use `make compare-verify`. The check needs network access for a fresh dependency resolution. It can take much longer than an incremental build.

`make supplement-verify` builds a fresh project from the [16 supplementary modules](verification/supplement) and their imports. It compares [eight independent statements](verification/challenges/Extension.lean) against the [solutions](verification/supplement/Results.lean) and checks the [receipt](verification/extension-receipt.json). The statements cover the first four columns, both finite failure lengths, two rank bounds, the error horizon for limited programs and two quantum readout results. The proof of the strict dimension bound allows a different quantum register for each classical label.

`make inventory` compares the types of imported project theorems with both P ≠ NP and P = NP using Lean's kernel. It finds direct matches up to definitional equality. It does not search for deductions from several lemmas.

`make separation` is a separate **test for unconditional separation**. It requires a theorem named `YonedaAI.separation` of the exact type in [Separation.lean](verification/challenges/Separation.lean). It is expected to fail until the library contains this proof. The four trusted statement files use `sorry` only to declare the questions, following the comparator convention. They are outside the solution tree. A placeholder in a solution cannot pass the axiom check.

## Reproduce the superlinear bounds

Run `make matrix` to build the five [closed SAT bounds](verification/SatVolume.lean) and print their axioms. This is a separate check from `make check`. The [driver](verification/matrix.py) uses [CSLib Frontier’s comparison](https://github.com/cslib-community/cslib-frontier/tree/a707f42e512d94c132c09c5cf1ee4c08bc44863f/comparisons/MatrixExponent) to obtain the 489-file closure from [OpenAI’s pinned proof](https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6/lean). It checks the digest before applying the Frontier compatibility patch and thirteen changes of proof steps for the pinned toolchain. The receipt’s `openai_sources_sha256` identifies the original, unmodified dependency. Its `source_sha256` covers the adjusted files actually checked, local proofs and package pins. For an offline comparison the [file hashes](verification/volume-upstream.json) record those adjusted dependencies. The external sources stay under `.work/matrix/`. You can supply the matching local checkout via `make matrix MATRIX_ARGS="--source /path/to/math"`.

For an independent comparison of the five statements against [definitions from the dependencies](verification/challenges/Volume.lean), run `make matrix-compare`. To require that the fresh result also matches the released receipt, use `make matrix-verify`. After the first download, `MATRIX_ARGS=--reuse` rechecks the retained sources and avoids downloading that closure again. The clean comparator itself may still fetch dependencies.

## Typeset the paper

With a TeX Live installation including latexmk, pdfLaTeX, Latin Modern, microtype, TikZ and cleveref, use `make paper`. The output is `paper/main.pdf`. The bibliography is included in the LaTeX source. Nothing is fetched while typesetting.

## Build the paper reader

From a **Git checkout** containing the committed paper and matching PDF, run `make website-test`. This requires Node 22.14 or newer, npm, Pandoc, Poppler, unzip, a TeX installation and Chrome. Run `cd website && npm run preview` to open the export at [127.0.0.1:8776](http://127.0.0.1:8776/). The reader exports the source archive from HEAD. To rebuild it from a downloaded zip, initialize a local Git repository and commit the extracted sources and matching PDF first. The ordinary Lean checks work directly in the extracted directory.

## Local monitoring

For an existing research checkout, `python3 -B jobs.py --checkpoint` prints a compact status and `python3 -B jobs.py --watch` follows jobs in a terminal. The browser view is available from `python3 -B jobs.py --serve` on the local loopback interface. Run records under `.work/` are ephemeral and excluded from distribution. A fresh clone has no running research jobs. Each local replay identifies its source commit. The worker and receipt commands serialize replays in the same checkout. The five-minute branch counters measure recorded tokens and cannot be used to infer credits charged.
