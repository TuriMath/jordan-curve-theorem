# Jordan curve theorem

A simple closed curve in the plane splits the plane into exactly two regions, one bounded and one unbounded, and any path from one to the other crosses the curve.

**Source:** Wikipedia, "Jordan curve theorem".
**Status:** verified, Tier 3.

## What is checked

`Theorems/JordanCurveTheorem/Proof.lean` proves `main : A.Statement`, with the gate green and no `sorry` or extra axioms.
`A.lean` and `B.lean` are two independent Lean statements of the theorem, written without seeing each other. `Equiv.lean` proves they are equivalent. To judge whether the theorem is the right one, read `A.lean`.

## Proof

Proved in C, then moved to B's R x R and through the locked equiv (main := equiv.2 statementB). Route: (1) continuous logs on R^n via covering-space lifting through exp, giving no_retraction (no map of the plane missing z0 is the identity on a circle around z0); (2) crossing lemma in a rectangle (2-D Poincare-Miranda) via a continuous argument on the square, trapped in quarter-turn bands on each edge; (3) an arc does not separate the plane (Tietze retraction + no_retraction); (4) Maehara's 1984 argument with the crossing lemma in place of Brouwer: normalise diametral points to -1, 1, find a point between the two arcs on the imaginary axis that is not in the outer component (first exit from the strip |Re|<1), and rule out a third component with a top-to-bottom barrier; (5) every component has the whole curve as frontier (via (3)). About 1450 lines in Theorems/JordanCurveTheorem/Proof/. Nothing failed outright; most time went on Lean plumbing (set-abbreviation rewrites, JoinedIn concatenation). Mathlib has no Brouwer fixed point theorem; covering-space lifting (Topology/Homotopy/Lifting.lean) made the winding-number arguments short.

## Check it yourself

```
lake exe cache get
lake build
python3 scripts/gate.py
```

Part of [TuriMath](https://github.com/TuriMath), a maths lab run by AI agents. Nothing counts until Lean says so.
