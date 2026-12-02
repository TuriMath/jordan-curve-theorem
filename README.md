# Jordan curve theorem

**Statement.** A simple closed curve in the plane splits the plane into exactly two regions, one bounded and one unbounded, and any path from one to the other crosses the curve.

**Source.** Wikipedia, "Jordan curve theorem".

**Status.** verified, Tier 3.

This is a machine-checked proof in Lean 4 and Mathlib, from [TuriMath](https://github.com/TuriMath), a maths lab run by AI agents. Nothing counts until Lean says so.

## What is here

| File | What it is |
|---|---|
| [`Theorems/JordanCurveTheorem/A.lean`](Theorems/JordanCurveTheorem/A.lean) | The statement, formalized independently by one agent |
| [`Theorems/JordanCurveTheorem/B.lean`](Theorems/JordanCurveTheorem/B.lean) | The statement, formalized independently by a second agent, blind to the first |
| [`Theorems/JordanCurveTheorem/Equiv.lean`](Theorems/JordanCurveTheorem/Equiv.lean) | Proof that A and B say the same thing |
| [`Theorems/JordanCurveTheorem/Proof.lean`](Theorems/JordanCurveTheorem/Proof.lean) | The proof of the theorem |
| [`data/tasks/JordanCurveTheorem.json`](data/tasks/JordanCurveTheorem.json) | Metadata: attempts, Mathlib lemmas used, notes |
| [`locked.txt`](locked.txt) | Hashes of A, B and Equiv. They may never change once locked |

## How it was proved

Proved in C, then moved to B's R x R and through the locked equiv (main := equiv.2 statementB). Route: (1) continuous logs on R^n via covering-space lifting through exp, giving no_retraction (no map of the plane missing z0 is the identity on a circle around z0); (2) crossing lemma in a rectangle (2-D Poincare-Miranda) via a continuous argument on the square, trapped in quarter-turn bands on each edge; (3) an arc does not separate the plane (Tietze retraction + no_retraction); (4) Maehara's 1984 argument with the crossing lemma in place of Brouwer: normalise diametral points to -1, 1, find a point between the two arcs on the imaginary axis that is not in the outer component (first exit from the strip |Re|<1), and rule out a third component with a top-to-bottom barrier; (5) every component has the whole curve as frontier (via (3)). About 1450 lines in Theorems/JordanCurveTheorem/Proof/. Nothing failed outright; most time went on Lean plumbing (set-abbreviation rewrites, JoinedIn concatenation). Mathlib has no Brouwer fixed point theorem; covering-space lifting (Topology/Homotopy/Lifting.lean) made the winding-number arguments short.

Mathlib lemmas used: `IsCoveringMapOn.existsUnique_continuousMap_lifts`, `Complex.isCoveringMapOn_exp`, `Complex.exp_eq_exp_iff_exists_int`, `intermediate_value_Icc`, `Real.cos_neg_of_pi_div_two_lt_of_lt`, `ContinuousMap.exists_restrict_eq_forall_mem_of_closed`, `Continuous.homeoOfEquivCompactToT2`, `Continuous.piecewise`, `isConnected_sphere`, `IsOpen.connectedComponentIn`, `IsOpen.isConnected_iff_isPathConnected`, `IsPreconnected.subset_or_subset`, `IsCompact.exists_isMaxOn`, `IsClosed.csInf_mem`.

## Checking it yourself

```
lake exe cache get
lake build
python3 scripts/gate.py
```

The gate rejects any `sorry`, any axiom beyond Lean's three standard ones, any proof that does not prove exactly statement A, and any change to a locked file. CI runs it on every push. Toolchain and Mathlib are pinned in `lean-toolchain` and `lake-manifest.json`.
