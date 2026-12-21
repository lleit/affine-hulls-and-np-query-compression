# Functional NP Query Compression Is Equivalent to P&nbsp;=&nbsp;NP

*Naik and Selman’s Hypothesis B in Lean 4*

**Paper:** [preprint on Zenodo (v2, 21 Dec 2026)](https://doi.org/10.5281/zenodo.25503603) ·
[v1 (26 Nov 2026)](https://doi.org/10.5281/zenodo.24570685) ·
[PDF in this repository](paper/functional-np-query-compression.pdf) ·
[LaTeX source, readable as plain text](paper/main.tex) ·
[summary page](https://lleit.github.io/affine-hulls-and-np-query-compression/)

The paper contains the complete proof, a self-contained linear-algebra
argument over the binary field. The Lean development in this repository is
an additional machine check of that argument.

For total functions on binary strings, we prove

$$
\mathrm{FP}_{\parallel}^{\mathrm{NP}} = \mathrm{FP}^{\mathrm{NP}[O(\log n)]}
\quad\Longleftrightarrow\quad
\mathrm{P} = \mathrm{NP}.
$$

In words, parallel NP queries can be replaced by logarithmically many
adaptive NP queries exactly when P = NP. Consequently, the first five
hypotheses of Buhrman, Fortnow and Torenvliet's *Six Hypotheses in Search
of a Theorem* (CCC 1997) are all equivalent to P = NP. Besides P = NP and
the equality above, they are: SAT is truth-table reducible to a
P-selective set (Naik and Selman's Hypothesis A), SAT is truth-table
reducible to a k-approximable set, and SAT is O(log n)-approximable, also
called O(log n)-membership comparable.

The proof uses affine hulls of verifier witnesses over the binary field.
Given a polynomial-size list of candidate hulls that includes the true hull
whenever a witness exists, the search can make progress without identifying
which candidate is correct. Lean verifies both directions in an explicit
binary register-machine model. The main theorem is
`ComplexityImplication.classEquality_iff_pEqualsNP`.

## The theorem and its immediate corollaries

Naik and Selman asked whether Hypothesis A or Hypothesis B implies P = NP. They proved that A implies B. Here we prove that B implies P = NP. Conversely, if P = NP, each NP query can be answered in polynomial time, and even the singleton `{1}` is P-selective and NP-hard under polynomial-time many-one reductions. [Naik and Selman, p. 2](https://cse.buffalo.edu/documents/selman/note.pdf#page=2)

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="implications-dark.svg">
  <source media="(prefers-color-scheme: light)" srcset="implications.svg">
  <img src="implications.svg" alt="Implication diagram. Hypothesis A implies truth-table hardness for a fixed-k approximable set, which implies logarithmic approximability of SAT, which implies Hypothesis B. This work proves that B implies P = NP. P = NP implies both A and polynomial-time Promise-Unique-SAT.">
</picture>

The diagram shows why the first five hypotheses in *Six Hypotheses in Search of a Theorem* are equivalent. Each implies the sixth: SAT is decidable in polynomial time on formulas promised to have at most one satisfying assignment. The truth-table reductions in the figure run in polynomial time. Lean checks the central equivalence in the binary register-machine model. The other implications draw on the cited results. [Buhrman, Fortnow, and Torenvliet, §3](https://lance.fortnow.com/papers/files/six.pdf) · [Arvind and Torán](https://doi.org/10.1016/S0020-0190(99)00008-3)

**Sparse sets.** If an NP-complete or coNP-complete set has a polynomial-time disjunctive truth-table reduction to a sparse set, then P = NP. Arvind and Torán proved that such a reduction implies the query-class equality. The theorem above gives the conclusion. This settles open problem 6 of *Six Hypotheses*, §8. [Arvind and Torán](https://doi.org/10.1016/S0020-0190(99)00008-3)

**Two more open problems from *Six Hypotheses*.** Problem 3 asks whether P = NP follows if functions computable with ω(log n) nonadaptive NP queries can also be computed with O(log n) adaptive ones. It does. Running the adaptive machine on all its possible answer strings yields polynomially many candidate answer vectors. Padding the queries with known satisfiable formulas then makes SAT O(log n)-approximable, which gives P = NP by the theorem above. Problem 4 asks whether P = NP follows if some Σ₂ᵖ-complete set is O(log n)-approximable. It does, because such a set is NP-hard, so SAT reduces to it by a polynomial-time many-one reduction, and approximability survives such reductions. Of the six hypotheses, only the sixth, Unique-SAT in P, is not known to imply P = NP. Beigel, Buhrman and Fortnow gave an oracle relative to which it holds while P ≠ NP. [Buhrman, Fortnow, and Torenvliet, §8](https://lance.fortnow.com/papers/files/six.pdf#page=8)

## Proof in brief

The paper gives the full argument. It has two lemmas.

**Search from a list of hulls.** Suppose a deterministic polynomial-time
algorithm returns, for each circuit $C$, a list of $K$ affine spaces over
$\mathbb{F}_2$ that contains the affine hull of the satisfying assignments
whenever $C$ is satisfiable. Then satisfying assignments can be found in
deterministic polynomial time. Let $D = \lceil \log_2(K+1) \rceil$ and test
every point of each candidate of dimension at most $D$. If none satisfies
$C$, the true hull has dimension greater than $D$. A uniformly random parity
$z \cdot x$ is constant on a space of dimension $d$ with probability $2^{-d}$,
so in expectation fewer than one remaining candidate makes it constant.
Conditional expectations fix a mask $z$ that is nonconstant on every
remaining candidate. If all solutions had the same parity, so would their
hull, hence both parities occur among actual solutions. Adding the
constraint $z \cdot x = 0$ keeps $C$ satisfiable and lowers the dimension of
the true hull. Recompute the list and repeat for at most $m+1$ rounds,
where $m$ is the number of inputs. The search never needs to know which
candidate is the true hull.

**The hull from one parallel batch.** Lift each satisfying assignment $a$ to
$(a,1)$ and let $W$ be the span of the lifts. Slicing $W$ at last coordinate
$1$ gives the affine hull. In one batch, ask for each $r$ whether $r$
satisfying assignments have independent lifts. For each $r$ and each
matrix entry, also ask whether some such tuple has a $1$ in that entry of
its reduced row-echelon basis. At the largest feasible $r$ every such tuple
spans $W$. The answers at that rank therefore spell out the unique echelon
basis of $W$. This uses $O((m+1)^3)$ NP queries.

**The theorem.** If the hull function can also be computed with $O(\log n)$
adaptive NP queries, run that machine under a polynomial clock on all
$2^{O(\log n)}$ possible answer strings. The genuine run is among them.
The decoded outputs form a polynomial-size list that contains the true
hull, and the first lemma decides Circuit-SAT. Conversely, if P = NP,
every query can be answered in polynomial time.

The forward direction assumes compression only for this single total
function. Any version of Hypothesis B that covers it, whether stated for
total or partial functions, therefore already implies P = NP.

**A variant with the linear span.** The ordinary span of the satisfying
assignments also works, without the lift. Choose the mask as above, so that
$z \cdot x$ is not identically zero on any large candidate. Some solution
then has $z \cdot x = 1$, since otherwise the parity would vanish on their
whole span. Unlike in the affine version, only this side is guaranteed to
keep a solution. Cutting at $z \cdot x = 1$ need not shrink the span. In the
affine version the hull itself shows both that the cut is safe and that it
makes progress, because the hull shrinks. Here the span only shows that the
cut is safe, and progress comes from shrinking the surrounding space
instead: solve the equation for one variable and substitute it into $C$,
leaving one input fewer. After at most $m$ rounds no inputs remain. The Lean
search for the affine version also counts progress this way, by eliminating
a coordinate per cut. The span variant itself is not part of the paper or
the Lean development.

## Build

Run `lake build` with Lean 4.35.0, pinned in `lean-toolchain`. The build
uses Lean's standard library and needs no external Lean packages.
Run the separate finite checks with `python3 check_affine.py`.

For Palomar verification, run `lake comparator` from a clean checkout
on Linux with Bubblewrap. [Challenge.lean](Challenge.lean) states the two
results using only Lean core. [Solution.lean](Solution.lean) exposes the
proved declarations selected by [comparator.json](comparator.json). The
two `sorry` proofs in the Challenge are intentional. They are the placeholders
Comparator checks against the proved declarations in the Solution. [formalization.yaml](formalization.yaml)
records the scope, provenance, attribution, and review history.

## What Lean checks

- `HullQueryLanguage.lean` proves that a single batch of Boolean answers
  determines the correct affine hull. `HullBatchProducer.lean` and
  `HullBatchPrograms.lean` implement the batch and assembly with proved
  machine-time bounds. `ComplexityModel/BatchCode.lean` collects the
  replies in order.
- `HullVerifierCode.lean` implements the full query verifier for any
  polynomial-time input checker. Lean verifies the runtime and the
  output for every encoded query and certificate. The proof includes
  witness reconstruction and Gaussian elimination.
- `ReplayParameters.lean`, `ReplayListCode.lean`, and `CandidatePipeline.lean`
  verify a deterministic polynomial-time machine that computes the replay
  clock, enumerates hypothetical answer tapes, and decodes the resulting
  hull candidates. The genuine hull appears when the restriction has a
  solution.
- `CandidateClassifyCode.lean` tests all points of the low-rank candidates
  and prepares the remaining candidates for `GreedySplitterCode.lean`.
  `RoundSemantics.lean` proves that a cut preserves the existence of a
  witness and that a zero mask after failed probes certifies emptiness.
- `SearchRoundProgram.lean` combines those components into a complete
  deterministic machine. `SearchInitCode.lean` and `SearchLoopCode.lean`
  verify initialization, the full sequence of rounds, and its polynomial
  time bound. `ComplexityImplication.lean` connects the resulting decider to
  every NP verifier and checks the reverse direction.

## Correspondence with the standard oracle classes

The paper's proof works directly with standard oracle Turing machines. The
correspondence below is needed only to transfer the Lean result to those
classes.

The Lean statement uses the finite register program model in
[ComplexityModel/Machine.lean](ComplexityModel/Machine.lean). A program
has finitely many fixed register addresses. Each register holds a binary
word, and the instructions read a head bit, remove or prepend a bit,
copy a word, and manipulate a stack of query words. An oracle step receives
one bit from a fixed language. `FPParallelNP` fixes the stack using an
oracle-free producer, then runs a consumer that can query or discard
entries already on the stack. `FPLogNP` allows adaptive queries and
bounds their number by a fixed multiple of the binary logarithm of the
input length plus a constant, using `n + 2` to cover short inputs.
Both definitions also impose a polynomial time bound for all inputs.
This is the one-batch versus logarithmic-adaptive comparison in
Definition 2 of [Naik and Selman](https://cse.buffalo.edu/documents/selman/note.pdf#page=5).

A tape machine can store all registers, the query stack, and the active
call frames as delimited binary strings. In a run of at most `T` steps,
words have length at most the total input and witness length plus `T`, and
the stack grows by at most one entry per step. Call depth is bounded by the
fixed syntax.
Even copying entire words and scanning this storage at every simulated
step therefore costs polynomial time. For an adaptive run, each successful
query instruction needs exactly one tape-machine oracle call. For a
one-batch run, the tape machine obtains answers for the entire producer
stack together, then runs the consumer using those stored bits.

In the other direction, each tape can be represented by two registers
containing fixed-width symbol codes. One stores the symbols to the left
of the head, and the other starts with the current symbol and continues
to the right. A head move transfers a symbol between registers and treats
an empty register as a blank. Reading or adding a fixed-width symbol takes
a fixed number of register instructions. Finite control is implemented with
tests inside a loop. Input, output, and witness encodings can be converted
by scans. For an adaptive oracle machine, copy the query into a register
and invoke one query instruction. For a batch machine, the producer
stores its query words on the stack, and the consumer retrieves their
answers before running the original deterministic postprocessing. A stack
reversal or an equivalent reordering of the answers costs polynomial
time. The same simulations, without queries, preserve the polynomial
time bounds for P and for NP verifiers.

These simulations justify the conventional notation in the paper.
The simulations between the register and tape models are a mathematical
argument outside the Lean development.

## Research background

The [paper](paper/main.tex) gives the argument and discusses prior work.
Buhrman, Fortnow, and
Torenvliet used adaptive transcript enumeration and studied the class equality.
Arvind and Torán connected the equality to sparse reductions and
logarithmic approximability. The distinguishing step here uses a
polynomial-size list of possible affine hulls to find a witness or cut one
coordinate while preserving satisfiability. Publication priority remains
unverified. [Naik and Selman](https://cse.buffalo.edu/documents/selman/note.pdf#page=2) ·
[Buhrman, Fortnow, and Torenvliet](https://ir.cwi.nl/pub/1902) ·
[Arvind and Torán](https://doi.org/10.1016/S0020-0190(99)00008-3)

The paper describes the batch on Boolean circuits using a padded
row-echelon matrix. The Lean construction applies to any fixed NP verifier.
It recovers the canonical linear normal form whose kernel is the span of
the lifted witnesses. The maximal feasible rank determines the bits of
that form. The decider checks low-rank candidates directly and uses a
greedy parity mask for the remaining ones. A nonzero mask removes one
free coordinate and keeps the existence of a witness unchanged.

**Archived verification note (26 November 2026).** An earlier
verification note, *An affine-hull route from compressed NP queries to
P = NP*, was removed from `main` when the paper was added to the
repository, and remains archived at the pinned release commit
[`e85f6bc`](https://github.com/lleit/affine-hulls-and-np-query-compression/blob/e85f6bc8df28ed8a215849c0966d8c4f394d3de8/output/pdf/affine-hull-verification.pdf)
(linked from reference 7 of the paper). Its Section 3 sketches an
unformalized argument from linear threshold reductions
($`\mathrm{SAT} \le_m^p \mathrm{LT}_1`$) to P = NP via Forster's sign-rank
bound and linear programming; that argument is not part of the paper or
the Lean development, and is now expanded into a standalone companion
preprint ([Zenodo](https://doi.org/10.5281/zenodo.25502284) ·
[GitHub](https://github.com/lleit/threshold-reductions-sat)).

Ludwig Leitmeir proposed studying the affine hull (span) of the
witnesses across a list of candidates, and directed verification and
packaging. ChatGPT developed the argument from this idea, including the
search lemma over candidate hulls. Codex produced and checked the Lean
development and drafted the manuscript. The current review record covers machine checks and finite
tests. Independent expert assessment remains open.

The code is covered by the [MIT license](LICENSE).
The paper in [paper/](paper/) is licensed under CC BY 4.0, as on Zenodo.
