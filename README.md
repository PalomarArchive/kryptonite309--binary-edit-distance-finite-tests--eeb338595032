# Finite tests and signed potentials for mean binary edit distance

Read the [mathematical note](note/criteria.pdf) or its [editable source](note/criteria.tex). [Challenge.lean](Challenge.lean) gives the fifteen complete statements of record. The proofs start at [Solution.lean](Solution.lean). The target is the limiting mean over ordered pairs, including equal words. It differs from a median or a worst case. The probability statements use the same product measure.

## What the tests add

Concatenating two alignments bounds the limiting cost from above using any one finite mean. For the reverse direction this note gives two explicit tests, each necessary and sufficient for a strict rational lower bound. The first needs a discounted sum at one length. The second separates a size condition from the ordinary average at that length. This distinction matters when distance samples are available but exhaustive enumeration is out of reach. It also gives a way of approximating the limit to any prescribed positive tolerance, including when a proposed threshold equals the limit.

There is a complementary question about the signed potentials used for lower bounds. If one allows all word pairs, can the signs lower the optimal budget, or change the threshold that can be proved? The solution below identifies the optimum for every nonnegative source with bounded triangular sums. It also isolates the unresolved restriction in the numerical method, namely dependence on a bounded amount of history.

The [catalogue snapshot](https://github.com/teorth/optimizationproblems/blob/35cc8aa3c80a7d950d2c5b0ba3cc6c052a82a359/constants/91a.md) lists a larger provisional lower bound of $0.2821$ by the same project. The four-letter witness here proves a smaller threshold with a substantially smaller table and no native decision axioms. It is included to give a complete test of the definitions and the unrestricted criterion. No priority claim is made for a numerical record.

## Finite tests

Each insertion, deletion or substitution has cost one. Write $S_n$ for the sum of minimum alignment costs over all $4^n$ ordered pairs of length-$n$ binary strings. Let $e_n=S_n/4^n$, $Z_{ij}(t)$ be the expected value of $t^d$ for independent uniform strings of lengths $i,j$ and $d$ their edit distance. The constant in [problem 91a](https://github.com/teorth/optimizationproblems/blob/35cc8aa3c80a7d950d2c5b0ba3cc6c052a82a359/constants/91a.md) is $C_{91}=\inf_{n\ge1}e_n/n$.

- [BinaryInput.script_minimum](Solution/Script91.lean) proves that the minimum alignment cost is the least number of single edits, with no restriction on the order of positions or the intermediate lengths. An alignment gives a script that edits just after the completed prefix. Conversely each single operation can increase the minimum cost to a fixed target by at most one.
- [BinaryInput.uniform](Solution/Base91.lean) shows that the enumeration contains each length-$n$ word once and gives $2^{2n}$ ordered pairs. The list of pairs uses the Cartesian product without deleting the diagonal.
- [Edit91.converges](Solution/Base91.lean) proves convergence of the mean per letter to this infimum by concatenation. Lean totalizes division at zero, which does not affect the limit.
- [Grid91.Dual.moment_iff](Solution/Finite91.lean) characterizes $p/q<C_{91}$ for integers $p\ge0$, $q>0$. There must exist a positive length $k$ and a rational $0<t\le1$ with

$$
\big((k+1)^2 Z_{kk}(t)\big)^q < t^{pk+4q}.
$$

- [Grid91.Dual.error_bound](Solution/Size91.lean) gives $0\le e_k/k-C_{91}\le 1/s$ for positive integers $s,k$ satisfying the following inequality with $m=2s(s+1)$.

$$
 (k+1)(s+1)^4(m-1)^k\le s^4m^k .
$$

- [Grid91.Dual.length_exists](Solution/Finite91.lean) proves that for every positive $s$ and every natural cutoff some greater length passes. [Grid91.Dual.finite_iff](Solution/Finite91.lean) shows that $p/q<C_{91}$ holds exactly when some such positive $s,k$ also satisfy $(ps+q)k4^k<qsS_k$. The [length script](note/lengths.py) illustrates the size condition only. Exhaustive evaluation of the distance sum may be impractical.

A path can jump over a fixed total length. [Split91](Solution/Split91.lean) replaces the jumping diagonal by two gaps at an extra cost of at most two. [Block91](Solution/Block91.lean) uses the sum over possible cuts, and [Square91](Solution/Square91.lean) reduces the layer to a square using an independent transposed rectangle. [Reverse91](Solution/Reverse91.lean) and [Precision91](Solution/Precision91.lean) use neighbouring vertices of the binary cube to control the moment by the mean. Earlier work on convergence rates for optimal alignment is discussed on page 4. There is no priority claim for the convergence order.

## Inferring the limit from repeated observations

[Grid91.Dual.confidence](Solution/Confidence91.lean) uses the same size test. Take $r$ independent pairs, each consisting of two fresh independent uniform words of length $k$. Let $Y$ be the sum of the distances. In the Lean theorem, `m` denotes the number $r$ of pairs. For an integer $u\ge0$, $0<t\le1$ and $c>0$ satisfying $(1+t)^2\le4tc^2$, the probability that the following interval misses $C_{91}$ is at most $2c^{2kr}t^u$.

$$
\left[\frac{Y-u}{kr}-\frac{1}{s},\ \frac{Y+u}{kr}\right].
$$

[Grid91.Dual.design](Solution/Example91.lean) specializes this result to $k=2^{22}$, $r=8$, $s=370$ and $u=24576$. The interval has width $1579/378880$. The chance of a miss under the product law is strictly below $1/30000000$. The [definition of the repeated experiment](Solution/Problem91.lean) averages over all choices, including equal words and repetitions. The [moment proof](Solution/Trials91.lean) and [rational rounding bounds](Solution/Rounding91.lean) use no observed distances.

The [reproducible example](confidence/README.md) illustrates the rule using a single retained draw. The generator, measured distances, C++ implementations and reported numerical interval are outside the Lean claims. Neither observed endpoint is asserted as a deterministic bound. The probability statement applies to the rule under its assumptions.

## Potentials on all finite words

For a nonnegative field $A(a,b)$, allow real fields $L,R$ on pairs of finite words. A plan of budget $K$ has $L+R\ge0$, satisfies the local inequality

$$
 A(a,b)+\frac{L(0a,b)+L(1a,b)}2+
 \frac{R(a,0b)+R(a,1b)}2\le L(a,b)+R(a,b),
$$

and has cumulative expected inflow $\sum_{j=0}^n(E_{0j}L+E_{j0}R)\le K$ at every $n$, with both components counted at the empty pair. Here $E_{ij}$ is uniform expectation over independent words at the two indicated lengths.

- [Grid91.Dual.plan_iff](Solution/Optimum91.lean) says that a plan exists exactly when every triangular sum $\sum_{i+j\le n}E_{ij}A$ is at most $K$.
- [Grid91.Dual.optimum](Solution/Optimum91.lean) shows that if bounded, the supremum of these sums is the least budget. Every routing $0\le w\le1$ realizes it. Here $H$ is pointwise least among the nonnegative functions for which the left side of the displayed inequality is at most $H$ after the stated split. Off the root, set $w=0$ if the first word is empty and $w=1$ if the second is empty. Split a nonnegative field $H$ into $L=wH$ and $R=(1-w)H$. This $H$ solves the local equality. Its root value is the optimum, independent of the routing.
- [Grid91.Dual.signed_iff](Solution/Dual91.lean) characterizes $p/q<C_{91}$ by some $x>0$, $0<t\le1$ with $x^{2q}t^p>1$ and a finite-budget plan for the source $x^{|a|+|b|}t^{d(a,b)} f(a)f(b)$. The same nonnegative weight $f$ is used on both words and its product over each length class is one.
- [Grid91.Dual.routing_iff](Solution/Dual91.lean) gives an equivalent criterion. One can choose $x,t$ under the same restrictions **before** choosing the routing. For every routing, the unweighted source with $f=1$ has a least nonnegative solution in the preceding sense, with a common root value. This allows the full history. Completeness of the square-window hierarchy remains open in this work.

## Finite example and verification

[Edit91.witness](Solution.lean) proves signed feasibility at $x=108946200391151/10^{14}$ and $t=53794443759467/10^{14}$. [Edit91.strict](Solution.lean) then gives $C_{91}>691/2500$. The [table](Solution/K4Data.lean) covers $7\,242$ three-letter cores with five integer entries per orientation. [Coverage](Solution/K4Full.lean) and [the transition to an unpadded source](Solution/BookDual91.lean) are part of the proof. This is a smaller example than the [width-seven paper](https://github.com/kryptonite309/binary-edit-distance-squares/releases/tag/v1.0). The large seven- and eight-letter bounds are outside these claims.

### Direct replay of all four-letter states

Run `python3 -IB note/four.py` from the extracted project root using Python 3.10 or later. The [short script](note/four.py) reads the decimal constants directly from the pinned Lean file. It ignores the lookup directory. It builds a table indexed by the two complete arms, expands both colours and all $6^2$ fourth-entry pairs, and evaluates all seven incoming scenarios for each state. It never uses swap representatives or minimizes separately over the two fourth entries.

The [recorded results](note/four-result.json) give $521\,424$ oriented full states and $3\,128\,544$ transitions. Among them $40\,368$ oriented states have a negative potential. The smallest paired sum is $64$. The minimum of $2^{48}(P(S)+P(S^*))-W(S)-W(S^*)$ is $5020478209880538$ using the signed ceilings on page 7. This separate internal implementation checks the finite conditions. It provides neither an external replication nor a proof of the implication for the limit.

## Relation to previous results

[Lember, Matzinger and Torres, Theorem 1.1](https://arxiv.org/abs/1011.2688) and [Hauser, Matzinger and Popescu, Lemma 2.2](https://arxiv.org/abs/1409.7713) give convergence-rate results for optimal alignment scores. Our use of partitions and concentration is related. The tests here make the one-length generating-function inequality and an integral bound on the size error explicit. [Bilardi and Schimd, Section 4.1](https://doi.org/10.3390/info17070685) study Monte Carlo error at a fixed length. The one-sided correction in the interval here controls the additional error in passing to the limit. [Eberle, Theorem 1.3](https://wt.iam.uni-bonn.de/fileadmin/WT/Inhalt/people/Andreas_Eberle/MarkovProcesses1920/MarkovProcesses1920.pdf) gives a related use of positive iteration for a least nonnegative solution. Our local coefficients can have sum greater than one. The layer sums provide the required bounds in this setting.

The [earlier signed-square manuscript](https://github.com/kryptonite309/binary-edit-distance-squares/blob/a9fa94ce55ac85e8afd9989c2aadbc6ce96d9557/paper/main.pdf) motivates the finite construction. [Du's Lean project](https://github.com/math-optimization-problems/c91a-edit-distance/tree/cc2bfb4d318b90aceafba6fbae9d3acdb6af6180/upper-bound-lean) treats an upper bound. Neither the earlier numerical claim nor that upper bound is assumed. Sections 4 and 6 of the note discuss the comparisons. The source relationships and the limits of the literature review are recorded to distinguish this work from a claim of priority.

## Reproducing the formal claims

With Lean 4.36.0 and the pinned dependencies, run the following from the extracted project root.

```sh
lake exe cache get
lake build Challenge Solution
python3 -IB note/lengths.py
python3 -B confidence/verify.py
```

The first command may use the network. The last two are optional checks of the illustrations. For the sampling scripts use Python 3.11 or later. The fifteen deliberate placeholders in the statement file produce expected warnings. The solution contains no admitted proof, native decision axiom or custom axiom. Its permitted axioms are `propext`, `Quot.sound` and `Classical.choice`. With the [Comparator](https://github.com/leanprover/comparator) tooling and its export dependencies installed, use the root [configuration](comparator.json). The local check compared exports for all fifteen names with Lean, con-ron in verified mode and NanoDa. This does not establish editorial acceptance or independent human verification.

This repository contains the proof development itself. [Metadata](formalization.yaml) records sources, predecessors and automation. The companion note was prepared together with this formalization. The finite instance adapts the project's earlier signed-square argument and the five-column representation in the width-eight working draft.

## Contributions and checks

Jiarui Xu directed the project. ChatGPT and OpenAI Codex were used for proof discovery, parameter selection, Lean formalization, arithmetic and computational checks, literature comparison and writing. Jiarui Xu recompiled the Lean project and checked the lower-bound statement against the definition of problem 91a. He also checked the information and references in the earlier 91a catalogue submission. See [formalization.yaml](formalization.yaml) for the roles of the tools and the scope of review. No step-by-step human verification of the proof or independent third-party replication is claimed.
