# Lean formalization

Lean 4.37.1 with mathlib v4.37.1. No `sorry`; the axioms are the three standard ones (`propext`, `Classical.choice`, `Quot.sound`).

**Covered:** Theorems 1, 2 and 3 of `../PROOF.md`, including the layouts that reach the values.

```
cd lean && lake exe cache get && lake build
```

The build prints the axioms of the final theorems.

| File | Content |
|---|---|
| `Stanley/Main.lean` | the definition `Packs` and the theorems `strip` (Theorem 1) and `stanley` (Theorem 2). **Read this one first.** |
| `Stanley/Four.lean` | `G4` and `four_complete` (Theorem 3) |
| `Stanley/Kernel.lean`, `Chain.lean` | Lemma K and Lemma C |
| `Stanley/Square.lean` | open squares and separating lines. The first part is taken from erdos106-f5 |
| `Stanley/Upper.lean` | ordering the squares, upper bounds for lists |
| `Stanley/Kernel4.lean` | Lemmas E1 and K' |
| `Stanley/Edges.lean` | scheduling lemma, reflections, the seven easy shapes |
| `Stanley/Slope.lean` | shapes P4 and P6 |
| `Stanley/Loss.lean`, `P1.lean`, `P3.lean` | the loss lemma, shapes P1 and P3 |
| `Stanley/Cover.lean` | the covering lemma, with witnesses checked by the kernel |

## What a reviewer should check

`Packs n X t` should say: there are n open squares inside [0, X] × [0, 1], in any position, no two with a common point, and their sides add up to t. `stanley` and `four_complete` then say which t is the largest.

## Differences from the paper proof

- Lemma C: the integral over levels is replaced by an induction along the chain.
- Helly's theorem is not used. Two squares with sides adding to more than 1 can always be ordered along x, and a total relation has a path through all squares.
- Lemma K1 is proved by weighted sums of linear bounds instead of by concavity.
