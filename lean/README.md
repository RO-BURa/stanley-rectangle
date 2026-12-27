# Lean formalization

Lean 4.37.1 with mathlib v4.37.1. No `sorry`; the axioms are the three standard ones (`propext`, `Classical.choice`, `Quot.sound`).

**Covered:** Theorems 1 to 12 of `../PROOF.md`, including the layouts that reach the values. Theorem 5 and `five_complete` have the hypothesis f(5) ≤ 2 here; `../lean-f5` removes it with the theorem of erdos106-f5 (`cd lean-f5 && lake exe cache get && lake build`).

```
cd lean && lake exe cache get && lake build
```

The build prints the axioms of the final theorems.

| File | Content |
|---|---|
| `Stanley/Main.lean` | the definition `Packs` and the theorems `strip` (Theorem 1) and `stanley` (Theorem 2). **Read this one first.** |
| `Stanley/Four.lean` | `G4` and `four_complete` (Theorem 3) |
| `Stanley/More.lean` | `int_bound`, `three_less` (Theorem 4), `five_start` (Theorem 5), lower bounds for n = 5 |
| `Stanley/Strong.lean` | `chain_strong` (Lemma C⁺), `triangle_list` (Theorem 6), `plus_one` |
| `Stanley/Cut.lean`, `Collapse.lean` | the cut lemma, removing big squares, `top_value` (Theorem 7) |
| `Stanley/Half.lean` | `chain_half` (Lemma C⁺⁺), `triangle_half` (Theorem 8) |
| `Stanley/Steps.lean`, `Wide.lean`, `Low.lean` | chains with chosen potentials: with a big square between two small ones, with a broken joint, and below a third small square |
| `Stanley/Mid.lean` | the case distinction, `mid_upper` and `mid_value` (Theorem 9) |
| `Stanley/Quarter.lean`, `Between.lean` | `K4`, the chain lemma with the factor 1/4, chains with exact deficits |
| `Stanley/Last.lean` | `last_upper` and **`all_values`** (Theorem 10): every value for X ≥ n − 3 |
| `Stanley/Five.lean`, `FiveTop.lean` | first version of Theorem 11, for 13/7 ≤ X ≤ 2; its combinatorial lemmas are used below |
| `Stanley/Row.lean`, `Free.lean` | the row lemma `row_free` |
| `Stanley/Graph5.lean`, `FiveWide.lean` | the graphs for five squares; `five_upper2`, `five_wide` (Theorem 11) |
| `Stanley/Loss5.lean`, `Side5.lean`, `Conf5.lean`, `Dir5.lean` | loss lemmas for Theorem 12, in all four directions |
| `Stanley/Cover5.lean` | the covering lemma for five squares; the kernel checks a table of 494 rows |
| `Stanley/Pat5a.lean` to `Pat5d.lean` | generated: 14 graphs in three ranges of X, 600 cases |
| `Stanley/FiveAll.lean` | Theorem 12 (`five_a`, `five_b`), `G5`, **`five_from`** and **`five_complete`**: all values for five squares |
| `Stanley/Kernel.lean`, `Chain.lean` | Lemma K and Lemma C |
| `Stanley/Square.lean` | open squares and separating lines. The first part is taken from erdos106-f5 |
| `Stanley/Upper.lean` | ordering the squares, upper bounds for lists |
| `Stanley/Kernel4.lean` | Lemmas E1 and K' |
| `Stanley/Edges.lean` | scheduling lemma, reflections, the seven easy shapes |
| `Stanley/Slope.lean` | shapes P4 and P6 |
| `Stanley/Loss.lean`, `P1.lean`, `P3.lean` | the loss lemma, shapes P1 and P3 |
| `Stanley/Cover.lean` | the covering lemma, with witnesses checked by the kernel |

## What a reviewer should check

`Packs n X t` should say: there are n open squares inside [0, X] × [0, 1], in any position, no two with a common point, and their sides add up to t. `stanley`, `four_complete`, `all_values`, `five_wide`, `five_from` and `five_complete` then say which t is the largest.

## Differences from the paper proof

- Lemma C: the integral over levels is replaced by an induction along the chain.
- Helly's theorem is not used. Two squares with sides adding to more than 1 can always be ordered along x, and a total relation has a path through all squares.
- Lemma K1 is proved by weighted sums of linear bounds instead of by concavity.
