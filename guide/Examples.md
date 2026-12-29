# Reading the statements

**Irek** · [Home](../README.md) · [Full index](Declarations.md)

## A different converter for every pair

The distinction is the order of the quantifiers. First choose two possible points. A line and a monic parabola can be matched at both abscissae by shifting by a quadratic that vanishes there. That choice depends on the pair. A common rule must work before anyone specifies the pair.

Over a field, one line and one monic parabola agree in at most two columns. Under a uniform prior the hidden point is uniform over the reported graph. Even a randomized rule cannot average more than two successful columns per graph. The matching construction spreads those two columns across possible points.

* [`TwoGraphs.fieldGap`](../Statements/TwoGraphs.lean#L203) · [proof](../Results/TwoGraphs.lean#L455) covers the field calculation in scaled integer weights.
* [`TwoGraphs.example101`](../Statements/TwoGraphs.lean#L225) · [proof](../Results/TwoGraphs.lean#L508) checks the 101-element example, including its 52,025,100 unordered pairs.
* [`TwoGraphs.arbitraryWeights`](../Statements/TwoGraphs.lean#L296) · [proof](../Results/TwoGraphs.lean#L647) bounds the average and exhibits a state with small hit weight for more general stochastic weights.

The field assumption matters. Over the integers modulo 6 the polynomial `x(x − 1)` vanishes at 0, 1, 3 and 4. That changes the best attainable error. See [`TwoGraphs.example6`](../Statements/TwoGraphs.lean#L236) · [proof](../Results/TwoGraphs.lean#L527).

## A relative improvement can look large

Draw a pair of coin biases once and keep the pair fixed throughout three independent tosses conditional on the biases. The hypotheses have the same marginal law for each coin. The two joint laws differ. After tossing each coin once, use the third toss on a coin that showed heads if possible.

| Schedule | Total variation | Optimal success with equal prior odds |
|---|---:|---:|
| Best fixed schedule | 1/128 | 129/256 |
| Best adaptive policy on this example | 5/512 | 517/1024 |

The ratio in total variation is 5/4. The gain in success probability is 1/1024. Both descriptions refer to the same witness. Success uses the usual equal-prior conversion `(1 + TV)/2`.

* [`ThreeTosses.upper`](../Statements/ThreeTosses.lean#L124) · [proof](../Results/ThreeTosses.lean#L183) bounds every adaptive policy in the formal model by comparison with a fixed schedule.
* [`ThreeTosses.sharp`](../Statements/ThreeTosses.lean#L135) · [proof](../Results/ThreeTosses.lean#L211) gives the witness and optimal scores.

The result concerns three observations. Larger horizons require separate arguments.

## What a survey can forget

Consider two detection histories whose likelihood functions are proportional for every parameter. Proportionality is a strong hypothesis. The argument varies the parameters while keeping the histories fixed.

* [`Occupancy.thm1_class_counts`](../Statements/Occupancy/Thm1.lean#L13) · [proof](../Results/Occupancy/Thm1.lean#L13) recovers counts within each design class.
* [`Occupancy.thm2_keys_of_prop`](../Statements/Occupancy/Thm2.lean#L207) · [proof](../Results/Occupancy/Thm2.lean#L490) concerns equality of the formal key in the model with false positives.

The definitions of the sampling design and the likelihood control both implications. Neither implication by itself establishes that a particular field survey satisfies those assumptions.

## How much can one lemma certify?

[`Sensitivity.minimumEdits`](../Statements/Sensitivity.lean#L40) · [proof](../Results/Sensitivity.lean#L83) proves the equivalence between a pair of linear bounds crossing and a budget of at least twelve. To apply it to a new evaluation one still needs to establish the two bounds, their interpretation and their attainability.

[`QuantumMatrices.star_n3_outer_conj_exact_reveal`](../Statements/QuantumMatrices.lean#L207) · [proof](../Results/QuantumMatrices.lean#L250) checks a particular matrix identity entry by entry. The identity alone does not establish an experimental protocol or a claim about all system sizes.
