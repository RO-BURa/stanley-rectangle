# Lean formalization

Lean 4.37.1 with mathlib v4.37.1. No `sorry`; the axioms are the three standard ones (`propext`, `Classical.choice`, `Quot.sound`).

**Covered:** Theorems 1 and 2 of `../PROOF.md`, including the layouts that reach the values.
**Not covered:** Theorem 3 (n = 4 and x < 2).

```
cd lean && lake exe cache get && lake build
```

The build prints the axioms of the three final theorems.

| File | Content |
|---|---|
| `Stanley/Main.lean` | the definition `Packs` and the final theorems `strip`, `stanley`, `four`. **Read this one first.** |
| `Stanley/Kernel.lean` | Lemma K |
| `Stanley/Chain.lean` | Lemma C |
| `Stanley/Square.lean` | open squares and separating lines. The first part is taken from erdos106-f5 |
| `Stanley/Upper.lean` | ordering the squares, upper bounds for lists |

## What a reviewer should check

`Packs n X t` should say: there are n open squares inside [0, X] × [0, 1], in any position, no two with a common point, and their sides add up to t. `stanley` then says which t is the largest.

## Differences from the paper proof

- Lemma C: the integral over levels is replaced by an induction along the chain.
- Helly's theorem is not used. Two squares with sides adding to more than 1 can always be ordered along x, and a total relation has a path through all squares.
- Lemma K1 is proved by weighted sums of linear bounds instead of by concavity.
