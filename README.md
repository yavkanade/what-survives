# What survives?

**Irek** · A Lean 4 library on information, inference and decisions

Can two experiments tell you exactly the same thing about **every pair** of possible states, yet be almost impossible to translate between when all states are in play?

Hide a point on a 101 × 101 grid. One instrument reports a random line through the point. A second reports a random monic parabola through it. With any two possible points specified in advance, a converter works perfectly in either direction. Ask for a single converter across all 10,201 points and its best worst-case total variation error is **99/101**.

[Read the statement](Statements/TwoGraphs.lean#L225) · [Follow the proof](Results/TwoGraphs.lean#L508) · [Try the example](https://yavkanade.github.io/lines-and-parabolas/)

## Five ways into the library

| Question | What the formal result gives | Statement and proof |
|---|---|---|
| What if the converter can use arbitrary real probabilities? | A bound on valid outputs for stochastic weights in an ordered ring. | [`TwoGraphs.arbitraryWeights`](Statements/TwoGraphs.lean#L296) · [proof](Results/TwoGraphs.lean#L647) |
| How much does choosing the last coin after two tosses help? | A sharp factor of 5/4 in total variation in the stated model. The example goes from 1/128 to 5/512. | [`ThreeTosses.sharp`](Statements/ThreeTosses.lean#L135) · [proof](Results/ThreeTosses.lean#L211) |
| When do short moment checks suffice? | Under the stated mean and paired identities, all admissible block paths have the same aggregate mass as the reference. | [`NewE.oneSwitch`](Statements/VolIIE.lean#L146) · [proof](Results/VolIIE.lean#L319) |
| What do proportional likelihoods force two surveys to share? | The counts of detected sites within each design class coincide under the specified occupancy model. | [`Occupancy.thm1_class_counts`](Statements/Occupancy/Thm1.lean#L13) · [proof](Results/Occupancy/Thm1.lean#L13) |
| What changes if a reviewer can abstain? | Exact attainable scores for two choices and for three, including a fallback, on any finite list of integer masses. | [`NewD.reviewerOptima`](Statements/VolIID.lean#L45) · [proof](Results/VolIID.lean#L81) |

[Read the examples](guide/Examples.md) · [Browse by question](guide/Questions.md) · [Find a module](guide/Modules.md) · [Find a declaration](guide/Declarations.md)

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
