# What survives?

**Irek** · A Lean 4 library on information, inference and decisions

[Proofs by subject](#proofs-by-subject) · [Survey example](#when-do-four-detections-tell-the-same-story) · [Three tosses](#how-much-does-choosing-the-next-coin-help) · [Browse by question](guide/Questions.md) · [Check it](#check-it)

How much information can we discard without changing a decision? These [57 modules](guide/Modules.md) study that question in finite experiments, statistical inference, sequential testing and quantum measurement.

## Exact on every pair, yet 99/101 error in the worst case

Hide a point on a 101 × 101 grid, with arithmetic modulo 101. One instrument reports a uniformly random nonvertical line through the point. The other reports a uniformly random monic parabola through it. A converter sees only the first report and must reproduce the distribution of the second.

* **Choose the two possible points first.** For each of the 52,025,100 pairs, a reversible relabeling specific to that pair converts one instrument's reports into the other's exactly.
* **Choose one converter for all 10,201 points.** Even with randomization, the smallest possible worst-case total variation error is **99/101** in either direction.

For points with horizontal coordinates a and b, add (x − a)(x − b) to the reported line. The resulting parabola agrees with the line at both coordinates. Subtract the same polynomial to reverse the conversion. Over a field, no line and monic parabola can agree at three distinct coordinates.

[Read the 101 × 101 statement](Statements/TwoGraphs.lean#L225) · [proof](Results/TwoGraphs.lean#L508) · [Try the interactive example](https://yavkanade.github.io/lines-and-parabolas/)

## Proofs by subject

Expand a subject to find a result and jump to its statement or proof. The selections cover all 57 modules. The [index of 1,489 named theorems and lemmas](guide/Declarations.md) includes supporting calculations and earlier formulations.

<details>
<summary><strong>Comparing experiments</strong> · Local agreement, global error and finite rings</summary>

* **Finite fields.** On a field of size q, the optimal worst-case error for line–parabola conversion is 1 − 2/q. The proof constructs a converter and supplies a matching lower bound. [statement](Statements/TwoGraphs.lean#L203) · [proof](Results/TwoGraphs.lean#L455)
* **Arbitrary randomization.** With nonnegative real transition weights summing to one in each row, there is a state at which the converted graph contains the hidden point with probability at most m/q. Here m is the largest line–parabola intersection size. The formal inequality uses unnormalized weights. [statement](Statements/TwoGraphs.lean#L296) · [proof](Results/TwoGraphs.lean#L647)
* **Finite commutative rings.** For a nontrivial ring of size q, let m be the largest number of roots of x(x − v) = 0 as v varies. The optimal error is 1 − m/q. Modulo 6, the roots for v = 1 are 0, 1, 3 and 4, giving error 1/3. [General result](Statements/TwoGraphs.lean#L192) · [proof](Results/TwoGraphs.lean#L420) · [Modulo 6](Statements/TwoGraphs.lean#L236) · [proof](Results/TwoGraphs.lean#L527)
* **The intersection argument.** Three common points of a line and a monic parabola modulo 101 force two of the horizontal coordinates to coincide. [statement](Statements/BatchA.lean#L26) · [proof](Results/BatchA.lean#L67)
* **A general guarantee.** Suppose each source output is possible in exactly r states and each target output in at most r. In the finite integer model, exact conversion on every k-state subset with a common denominator gives one converter of worst-case error at most 1 − k/r for 0 < k < r. [statement](Statements/Balance.lean#L199) · [proof](Results/Balance.lean#L462)
* **Direction matters.** In the three-state example with four source outputs and three target outputs, the minimum event errors are 4n and 6n in opposite directions on a total mass of 24n, for every positive integer scale n. [statement](Statements/Decks.lean#L86) · [proof](Results/Decks.lean#L146)
* **Three-way error.** If three integer masses sum to n, at least one leaves a complement of size at least 2n/3. [statement](Statements/Envelope.lean#L66) · [proof](Results/Envelope.lean#L128)

</details>

<details>
<summary><strong>Inference from observations</strong> · Survey corrections, identification and missing information</summary>

* **Where the survey summaries come from.** With false positives excluded, the log likelihood splits into a design term, a contribution from sites with detections and two terms for detection counts and covariates. If two likelihoods are proportional for every parameter, their ratio is one. [Decomposition](Statements/Occupancy/Basic.lean#L133) · [proof](Results/Occupancy/Basic.lean#L207) · [Equality](Statements/Occupancy/Thm1.lean#L24) · [proof](Results/Occupancy/Thm1.lean#L162)
* **Separating designs.** There is one parameter choice for which the site linear predictor plus the log probability of missing every visit distinguishes all design classes. [statement](Statements/Occupancy/Generic.lean#L62) · [proof](Results/Occupancy/Generic.lean#L156)
* **Correcting a record.** In the model without false positives, to preserve the joint likelihood up to a constant for every parameter and latent occupancy pattern, edits must preserve which sites have a detection, the total count and the detected covariate sum. Those conditions also suffice. [statement](Statements/Occupancy/Basic.lean#L226) · [proof](Results/Occupancy/Basic.lean#L445)
* **Permuting sites.** A changed covariate vector changes the fitted logistic probability exactly when its change has nonzero dot product with the slope vector. [statement](Statements/Occupancy/Prop1.lean#L51) · [proof](Results/Occupancy/Prop1.lean#L128)
* **Two explanations of the same data.** One 2 × 2 table of counts, (59, 51, 51, 39), admits two mixtures with the same first component. Its weight can be 1/2 or 3/4 if the rank-one second component is allowed to change. [statement](Statements/VolIID.lean#L386) · [proof](Results/VolIID.lean#L799)
* **An exact range.** In the six-step count model, equal five-step count masses of 70r allow every integer value from 7r to 14r for the second weight p(1), and no others. [statement](Statements/BatchE.lean#L152) · [proof](Results/BatchE.lean#L349)
* **From sets to points.** Under the compactness, locality and admissibility assumptions of `LocalModel`, exact separation of sets is equivalent to a uniform test budget at each distance scale. Each point can use its own test against all sufficiently distant alternatives. [statement](Statements/Recovery.lean#L55) · [proof](Results/Recovery.lean#L87)

</details>

<details>
<summary><strong>Sequential experiments</strong> · Moment matching, observation budgets and six-step policies</summary>

* **How many moments?** For a nonempty list of integer moment sequences sharing a positive zeroth moment with a reference, the one-switch tests at budget T are equivalent to matching the reference on average through order T and individually through order ⌊T/2⌋. At budget six, those orders are six and three. [statement](Statements/VolIIE.lean#L318) · [proof](Results/VolIIE.lean#L783)
* **Which paths?** The same tests are equivalent to agreement in aggregate on every block path of cost at most T. Here each block contributes a finite difference of the moment sequence. [Equivalence](Statements/VolIIE.lean#L309) · [proof](Results/VolIIE.lean#L765) · [Sufficient conditions](Statements/Schedules.lean#L60) · [proof](Results/Schedules.lean#L142)
* **The Jacobi threshold.** For r ≥ 1, an integer-weighted score from the specified walks can rank parameter 0 strictly above both −1 and 1 exactly when the limits on block length and cost per term reach either (2r − 1, 4r − 2) or (2r, 2r). For r = 3 the thresholds are (5, 10) and (6, 6). [statement](Statements/Jacobi.lean#L180) · [proof](Results/Jacobi.lean#L381)
* **Which perturbations stay hidden?** On 0,…,N + h, an integer vector annihilates every polynomial of degree at most N exactly when, after nonzero integer scaling, its entries are alternating binomial weights times a polynomial with at most h integer coefficients. [statement](Statements/Parity.lean#L144) · [proof](Results/Parity.lean#L441)
* **A common null direction.** Any list of at most n integer rows in n + 1 coordinates admits a single nonzero integer vector on which every weighted Gram quadratic form from those rows vanishes. [statement](Statements/Moments.lean#L54) · [proof](Results/Moments.lean#L150)
* **Six observations.** The fixed schedules are indexed by the 11 partitions of six. The normalized score is below 0.50979859941 for adaptive plans on table `ad` and below 0.50856894036 for fixed schedules on table `mix`. The inputs differ, so the gap between these bounds cannot measure the benefit of adapting. [Partitions](Statements/Six.lean#L733) · [proof](Results/Six.lean#L1065) · [Adaptive](Statements/Six.lean#L711) · [proof](Results/Six.lean#L1028) · [Fixed](Statements/Six.lean#L739) · [proof](Results/Six.lean#L1073)
* **Preview scores.** The four-entry absolute discrepancy `previewScaledL1` divided by `previewDen` is exactly 8(n + 2)/((n + 4)(n + 5)). [statement](Statements/BatchD.lean#L58) · [proof](Results/BatchD.lean#L105)

</details>

<details>
<summary><strong>Comparisons and reconstruction</strong> · Permutations, errors and erasures</summary>

* **A permutation versus its inverse.** Split n positions into two contiguous groups of sizes k and n − k. Compare every pair within each group. If a permutation and its inverse give identical answers, they are equal. No cross-group comparison is needed. [Separation](Statements/Halves.lean#L46) · [proof](Results/Halves.lean#L158) · [Query count](Statements/Halves.lean#L44) · [proof](Results/Halves.lean#L154)
* **Can one comparison do it?** On four positions two fixed comparisons suffice. Every single comparison misses at least one permutation different from its inverse. [Upper bound](Statements/BatchF.lean#L15) · [proof](Results/BatchF.lean#L16) · [Counterexamples](Statements/BatchF.lean#L37) · [proof](Results/BatchF.lean#L38)
* **Adaptive lower bound.** Any comparison tree distinguishing each permutation from its inverse whenever they differ must have worst-case depth d satisfying $2^d \ge \lfloor n/2 \rfloor!$. [statement](Statements/Rectangle.lean#L98) · [proof](Results/Rectangle.lean#L204)
* **Errors and erasures.** Two words can explain the same received word with at most e erasures and respective error budgets s and t exactly when their Hamming distance is at most e + s + t. [statement](Statements/BatchB.lean#L38) · [proof](Results/BatchB.lean#L60)
* **Returning walks.** A unit-step walk on the nonnegative integers that starts and ends at zero and visits 2n needs at least 4n steps. The only shortest walk goes straight up and straight down. [Bound and uniqueness](Statements/Walks.lean#L13) · [proof](Results/Walks.lean#L26) · [Construction](Statements/Walks.lean#L18) · [proof](Results/Walks.lean#L45)
* **Overlapping supports.** Each new set of size at most k that intersects the current union can introduce at most k − 1 new elements. Lean turns this into a lower bound on the number of steps required to exceed a target size. [statement](Statements/VolIA.lean#L177) · [proof](Results/VolIA.lean#L378)

</details>

<details>
<summary><strong>Decisions and evaluation</strong> · Reviewer scores, label changes and confidence bounds</summary>

* **Allowing abstention.** For finite nonnegative integer scores, the optimal compulsory reviewer collects the sum of the larger score in each pair. A fallback replaces each maximum with the best of all three scores. Both optima are attained. [statement](Statements/VolIID.lean#L45) · [proof](Results/VolIID.lean#L81)
* **A sharp sensitivity bound.** For positive integer p and q and integers a, v, w in [0, d], the score change q(v − a) + p(a − w) lies between −d max(p, q) and d max(p, q). Both extremes are attainable. [Bound](Statements/VolIA.lean#L320) · [proof](Results/VolIA.lean#L730) · [Extremes](Statements/VolIA.lean#L326) · [proof](Results/VolIA.lean#L741)
* **When two score bounds cross.** In the worked example the inequality 5009 − 8b ≤ 4779 + 12b first holds at b = 12 for integer edit budgets. [statement](Statements/Sensitivity.lean#L40) · [proof](Results/Sensitivity.lean#L83)
* **Feasible priors.** In the binary allocation model, with affine error counts and valid endpoints, an allocation meeting the same total at two integer parameter values exists at every integer in between. [statement](Statements/VolIB.lean#L129) · [proof](Results/VolIB.lean#L328)
* **What agreement reveals.** For two binary decisions with positive-response rates p and q and agreement probability A, the joint positive rate is (p + q + A − 1)/2. [statement](Statements/DecisionAlgebra.lean#L15) · [proof](Results/DecisionAlgebra.lean#L15)
* **Selection under uncertainty.** Assume all gain estimates are within their stated radii. If a nonnegative allocation selects only nonnegative lower bounds and beats or ties a nonnegative comparator on those bounds, its true gain is nonnegative. Its shortfall is at most twice the comparator's weighted sum of radii. [statement](Statements/Knapsack.lean#L12) · [proof](Results/Knapsack.lean#L23)
* **Paying for a fallback.** Suppose s ≥ (1 − c)f − e and mixing in a fallback a with weight h covers the error, ha ≥ e. For nonnegative f, c, e and 0 ≤ h ≤ 1, the mixture scores at least (1 − c − h)f. [statement](Statements/Replacement.lean#L31) · [proof](Results/Replacement.lean#L53)

</details>

<details>
<summary><strong>Optimization and learning models</strong> · Allocations, budgets and exact loss formulas</summary>

* **Balanced groups.** Split a fixed integer total among groups, with a lower bound on one group. The sum of pairwise products is maximized by balancing the groups as evenly as possible, fixing the constrained group at its minimum if necessary. [statement](Statements/BatchC.lean#L144) · [proof](Results/BatchC.lean#L251)
* **Capped allocation.** With nonincreasing nonnegative integer weights, a common cap and an integer budget, filling the highest weights first attains the largest weighted sum. [Optimality](Statements/VolIC.lean#L203) · [proof](Results/VolIC.lean#L330) · [Attainment](Statements/VolIC.lean#L197) · [proof](Results/VolIC.lean#L306)
* **Vocabulary size.** In the continuous loss model A²/(N − c²V) + B²/V with positive constants and 0 < c²V < N, the minimizing V is BN/(c(A + cB)). The proof gives the excess loss as a square divided by a positive denominator. [statement](Statements/DualScale.lean#L33) · [proof](Results/DualScale.lean#L52)
* **Best response.** The quadratic stage utility has a unique maximizer at 1 − r/2 given previous choice r. The loss from any other choice is its squared distance to that maximizer. [statement](Statements/Compilation.lean#L47) · [proof](Results/Compilation.lean#L98)
* **Repeating the update.** Starting at 1 and iterating r ↦ 1 − r/2 gives $\frac{2}{3}+\frac{1}{3}(-\frac{1}{2})^L$ after L steps. The squared distance to 2/3 falls by a factor of four per step. [Real recurrence](Statements/Development.lean#L52) · [proof](Results/Development.lean#L158) · [Integer form](Statements/Dyadic.lean#L15) · [proof](Results/Dyadic.lean#L15)
* **A star-shaped constraint.** For m ≥ 1 and q ≥ 0, the two constraints mt ≤ 1 − q and t ≤ mp + q imply t ≤ min(1/m, (1 + mp)/(m + 1)). [statement](Statements/StarRepair.lean#L16) · [proof](Results/StarRepair.lean#L26)
* **Strict separation by a chord.** For integers N, S, k, C with N, S positive and 0 ≤ k ≤ N, kS < NC holds exactly when dk − pC < max(0, dN − pS) for every pair of positive integers d and p. [statement](Statements/Tree.lean#L36) · [proof](Results/Tree.lean#L65)

</details>

<details>
<summary><strong>Quantum and matrix calculations</strong> · Three qubits, rigidity and spectral bounds</summary>

* **Three-qubit chirality.** Let S be the alternating sum of the six tensor products obtained by permuting Pauli X, Y and Z. The 8 × 8 matrix is Hermitian, S³ = 12S and tr(S²) = 48. [Hermiticity](Statements/QuantumMatrices.lean#L113) · [proof](Results/QuantumMatrices.lean#L126) · [Cubic](Statements/QuantumMatrices.lean#L115) · [proof](Results/QuantumMatrices.lean#L129) · [Trace](Statements/QuantumMatrices.lean#L118) · [proof](Results/QuantumMatrices.lean#L133)
* **Partial transpose.** Transpose any one of the three qubits in S. The resulting matrix P is still Hermitian and satisfies P³ = 12P. [Hermiticity](Statements/QuantumMatrices.lean#L121) · [proof](Results/QuantumMatrices.lean#L137) · [Cubic](Statements/QuantumMatrices.lean#L124) · [proof](Results/QuantumMatrices.lean#L151)
* **A three-qubit readout.** Set G = Y ⊗ Z ⊗ Z and R = I + iG. The exact matrix identity is R(−Z ⊗ Z ⊗ Z)(I − iG) = 2(X ⊗ I ⊗ I). [statement](Statements/QuantumMatrices.lean#L207) · [proof](Results/QuantumMatrices.lean#L250)
* **Rigidity at equality.** For a list of 2 × 2 integer matrices, suppose each column has total squared norm n across the list. The specified two-sign score is at most 30n, with equality exactly when every matrix is a scalar multiple of the identity. [statement](Statements/VolIIE.lean#L96) · [proof](Results/VolIIE.lean#L204)
* **Cyclic products.** For a product of at least two square integer matrices of the same size, the squared trace of the product is bounded by the product of their squared Frobenius norms. [statement](Statements/VolIIF.lean#L141) · [proof](Results/VolIIF.lean#L306)
* **Half-threshold counts.** For integers 0 ≤ xᵢ ≤ d, the number with 2xᵢ ≥ d, multiplied by d², is at most d Σxᵢ + 2 Σxᵢ(d − xᵢ). The argument works for any positive linear summation rule. [statement](Statements/Cutoff.lean#L31) · [proof](Results/Cutoff.lean#L49)
* **A tail estimate.** Writing M = ‖x‖² + T and g ≥ 0, a bound on g(M‖y‖² − ⟨x,y⟩²) also bounds gT‖y‖² for integer vectors. [statement](Statements/Tails.lean#L48) · [proof](Results/Tails.lean#L114)

</details>

<details>
<summary><strong>Polynomials and arithmetic</strong> · Positivity, rotations, factorials and binomial coefficients</summary>

* **Bernstein certificates.** A finite tree of coordinate rotations and subdivisions ending in nonnegative coefficient arrays certifies that the encoded tensor polynomial is nonnegative on all nonnegative integer inputs. [statement](Statements/Bernstein.lean#L85) · [proof](Results/Bernstein.lean#L177)
* **Laguerre polynomials.** After the specified homogeneous substitution, the four differences L₃ − Lⱼ for j = 0, 1, 2, 4 are strictly positive on nonnegative integer pairs other than (0, 0). [statement](Statements/Photon.lean#L66) · [proof](Results/Photon.lean#L93)
* **Quaternion words.** Each letter multiplies the squared norm by five. If a word of odd length L has all three imaginary coordinates divisible by q, then $q^2 \le 5^L$. [Norm](Statements/Words.lean#L30) · [proof](Results/Words.lean#L50) · [Odd length](Statements/Words.lean#L39) · [proof](Results/Words.lean#L84)
* **A rotation of infinite order.** No positive power of the Gaussian integer −3 + 4i equals the same power of 5. Thus the unit complex number (−3 + 4i)/5 never returns to 1 in a positive number of steps. [statement](Statements/BatchB.lean#L58) · [proof](Results/BatchB.lean#L129)
* **Factorial ratios.** Write P(a, j) for the product of the next j integers after a. For every nonnegative integer k, 3⁶ P(2k, 2) P(4k, 4) < 2¹⁰ P(3k, 3)². [statement](Statements/Poisson.lean#L67) · [proof](Results/Poisson.lean#L87)
* **A binomial bound.** For r ≥ 1, the estimate $r^q \binom{N}{r+q-1} \le N^q \binom{N-q}{r-1}$ is proved both with and without the assumption r + q − 1 ≤ N. Here subtraction on natural numbers stops at zero. [Restricted](Statements/Bounds.lean#L17) · [proof](Results/Bounds.lean#L31) · [General](Statements/Case09Ineq.lean#L17) · [proof](Results/Case09Ineq.lean#L25)
* **A factored cubic.** The chord excess factors as 2x(d − 2x)(11(s − t)x + (20s − 21t)d). It is nonnegative for t > 0, 20s ≥ 21t and 0 ≤ 2x ≤ d. [Identity](Statements/Chord.lean#L8) · [proof](Results/Chord.lean#L8) · [Bound](Statements/Chord.lean#L12) · [proof](Results/Chord.lean#L20)

</details>

<details>
<summary><strong>Finite certificates</strong> · Checked ranges, tables and integer thresholds</summary>

These proofs check the indicated cases or inequalities. Their numerical ranges are part of the statements.

* **Polynomial comparisons for 2 ≤ n < 100.** Lean checks the scaled square-root floors and the strict coefficient inequalities in degrees 1 through 4n − 2 for the two specified polynomials. [statement](Statements/Small.lean#L331) · [proof](Results/Small.lean#L449)
* **Interval coverage.** The lower table contains 98 entries and 318 intervals. For each entry the intervals cover every fraction x/d in [0, 2¹⁸] with natural numerator and positive denominator. [Counts](Statements/Intervals.lean#L139) · [proof](Results/Intervals.lean#L153) · [Coverage](Statements/Intervals.lean#L160) · [proof](Results/Intervals.lean#L175)
* **Upper table.** For the seven listed pairs (n, k) with n from 2 to 8, each row has positive denominator b and satisfies (n + k + 1)a² < (n + 1)b². [Indices](Statements/Trace24.lean#L146) · [proof](Results/Trace24.lean#L160) · [Bounds](Statements/Trace24.lean#L157) · [proof](Results/Trace24.lean#L171)
* **Cubic crossings.** Four explicit comparisons change sign between consecutive integers on a grid of scale 10¹³. The ordering lemma rules out a positive sign followed by a negative one. [Brackets](Statements/Switch.lean#L12) · [proof](Results/Switch.lean#L12) · [Ordering](Statements/Switch.lean#L27) · [proof](Results/Switch.lean#L29)
* **Integer feasibility.** For natural numbers B and q, the simultaneous inequalities 100q ≤ 249B < 121q force B ≥ 3 and q ≥ 7. [statement](Statements/Simulation.lean#L6) · [proof](Results/Simulation.lean#L6)
* **A rational margin.** If 11,499,640,000d < 11,248,096,840d + (406 × 658 × 39,347)j for positive integer d and nonnegative integer j, then j/d > 0.02393. [statement](Statements/Direction.lean#L10) · [proof](Results/Direction.lean#L9)

</details>

## When do four detections tell the same story?

Two sites have identical covariates. At each site we make three visits, all with the same visit covariates. Compare two exact records, with `1` for a detection.

| Record | Site A | Site B | Sites with detections | Total detections |
|---|:---:|:---:|:---:|:---:|
| First | `100` | `111` | 2 | 4 |
| Second | `110` | `110` | 2 | 4 |

**Without false positives**, both records require two occupied sites, four detections and two misses. Their likelihoods are identical for every parameter choice.

**With false positives**, the split of detections between sites can matter. For example, take occupancy probability 1/2, detection probability 3/4 at occupied sites and 1/4 at empty sites. The probabilities of these exact records are **21/1024** and **9/1024**.

Here is the general result for a fixed finite logistic occupancy model. Group sites by their site covariates and multiset of visit covariates. Two records have proportional likelihoods across the entire parameter family **if and only if** the summaries in the corresponding row agree.

| Model | What must agree | Lean |
|---|---|---|
| No false positives | The number of detected sites in each group, the total detections across all sites and the sum of visit covariates over all detections. | [statement](Statements/Occupancy/Thm1.lean#L18) · [proof](Results/Occupancy/Thm1.lean#L122) |
| Separate logistic rates for true and false detections | Within each group, the multiset of per-site pairs consisting of the detection count and the sum of covariates on detected visits. | [statement](Statements/Occupancy/Thm2.lean#L210) · [proof](Results/Occupancy/Thm2.lean#L633) |

## How much does choosing the next coin help?

Two hypotheses agree on the bias distribution of each coin separately but differ in how the biases are related. The biases are drawn once. Given those biases, tosses are independent. In the finite model with both biases in [1/4, 3/4], choosing coins in response to earlier tosses can increase the total variation distance between the two outcome laws by **at most a factor of 5/4** over the best fixed schedule.

The bound is sharp. In the example, toss each coin once, then repeat a coin that showed heads if possible. Total variation rises from **1/128** to **5/512**. With equal prior odds, the best probability of a correct decision is (1 + TV)/2. The gain is **1/1024**. [Worked calculations](guide/Examples.md)

[Upper bound](Statements/ThreeTosses.lean#L124) · [proof](Results/ThreeTosses.lean#L183) · [Attaining example](Statements/ThreeTosses.lean#L135) · [proof](Results/ThreeTosses.lean#L211)

## Check it

The [challenge](Challenge.lean) imports the [statements](Statements/). Each target has an intentional `sorry`. The [solution](Results/All.lean) imports the [proofs](Results/). Open one side at a time. They define the same names.

With [Elan](https://github.com/leanprover/elan) and Python 3.10 or later, run the standard-library part without Mathlib.

```sh
python verify.py --core
```

For the complete library, fetch the pinned dependencies and check both trees.

```sh
lake exe cache get
python verify.py
```

The core contains **1,286 named theorems and lemmas** in 42 modules. Mathlib adds 203 declarations in 15 modules. The [index](Theorems.csv) flags 21 repeated signatures out of 1,489 names. Counts include auxiliary lemmas, arithmetic checks and earlier formulations. They measure the size of the formalization.

[Verification procedure and limits](guide/Verification.md) · [Axiom audit](Audit.lean) · [Target list](comparator.json)

## Scope and credit

These are working formalizations. The precise hypotheses and conclusions are in the Lean statements. Some entries cover only one step in a larger argument. No claim of novelty, complete paper verification, peer review or institutional endorsement is made.

I used AI agents extensively in developing the mathematics, writing Lean proofs, preparing the library and checking the results. [Sources and attribution](guide/Sources.md) describe earlier work and the scope of reuse.
