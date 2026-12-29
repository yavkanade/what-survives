# Verification procedure

**Irek** · [Home](../README.md) · [Module list](Modules.md)

The toolchain is pinned to Lean 4.37.0-rc2. [The Lake manifest](../lake-manifest.json) pins Mathlib and its dependencies. The core uses the Lean distribution alone. Python uses only its standard library.

## Full check

```sh
lake exe cache get
python verify.py
```

An existing Lake package directory with matching revisions can be reused with `python verify.py --packages /path/to/.lake/packages`. To add a separate kernel replay, append `--replay`. The command invokes `leanchecker` once per named solution module. The verifier runs one compilation at a time. A complete build takes longer than opening a single example.

To inspect a proof file in isolation, run `lean Results/ThreeTosses.lean` from the repository root. To inspect all proof-side dependencies with Lean's own printer, use `lake build Results.All` followed by `lake env lean Audit.lean`.

## What the verifier does

1. [The target list](../comparator.json), import trees and [index](../Theorems.csv) must agree. The verifier rejects proof holes and a list of unsupported commands in the solution source.
2. [A source check](../tools/shape.py) regenerates each statement file from its proof file for the syntax used here. Definitions are retained. Local proof imports are redirected to their statement versions.
3. Lean compiles the two trees in a fresh directory. The verifier loads the solution and challenge separately, so a proof cannot acquire its target by importing the challenge.
4. [The inspector](../tools/Inspect.lean) looks up every listed name as a theorem. It compares the serialized elaborated types after numbering universe parameters in order and discarding binder names and expression metadata. A gate also requires every challenge target to depend on `sorryAx`.
5. The inspector asks Lean for the axioms used transitively by each proof. The only allowed names are `propext`, `Quot.sound` and `Classical.choice`. In particular, `sorryAx` is forbidden on the proof side.

## Interpreting the counts

| Axioms used | Named declarations |
|---|---:|
| None reported | 309 |
| `propext` | 184 |
| `Quot.sound` | 2 |
| `propext` and `Quot.sound` | 25 |
| `propext` and `Classical.choice` | 15 |
| All three | 954 |
| Total | 1,489 |

The type comparison yields 1,468 signatures. Sixteen signatures occur more than once. Distinct signatures can express equivalent facts, for example when copies of a definition live in different namespaces. The count has no direct interpretation as a number of discoveries.

## Limits

The statement files were extracted from the proof files. This checks for drift and makes the exact targets readable. It does not show that a target was specified in advance. The source check is specific to this library. The type comparison is a local implementation. No external comparator certification is claimed.

The audit concerns the listed theorem declarations and their dependencies. Code generation, empirical data, model fit, prose interpretation, priority and scientific significance require other evidence. Warnings about unused arguments or tactics can occur on the proof side. Warnings for deliberate holes are expected on the challenge side.
