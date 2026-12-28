# stanley-rectangle

**n squares in a 1 × x rectangle: a question of Richard Stanley**

Let Gₙ(x) be the largest total side length of n interior-disjoint squares, each rotated by any angle, inside a 1 × x rectangle.

**Status: checked by Lean, not reviewed by anyone outside this project.** Theorems 1 to 12 are formalized in Lean 4 with mathlib, without `sorry` and without extra axioms. **Theorems 13, 14 (six squares) and 15 (seven squares) are not in Lean yet:** they are hand proofs with a computer check of cases in exact fractions. Lean checks the proofs for the statements in `Main.lean`, `Four.lean`, `More.lean`, `Strong.lean`, `Collapse.lean`, `Half.lean`, `Mid.lean`, `Last.lean`, `FiveWide.lean` and `FiveAll.lean` in `lean/Stanley/`. Nobody outside this project has confirmed yet that those statements say what they should. Reports of errors are welcome.

AI Assistant was used for the proofs, the calculations, the computer checks and the writing.

## Main result

**For every n ≥ 4 and every x ≥ n − 3, the value is Gₙ(x) = n − 4 + G₄(x − n + 4):**

| x | Gₙ(x) |
|---|---|
| n − 3 ≤ x ≤ n − 8/3 | n − 2 |
| n − 8/3 ≤ x ≤ n − 7/3 | x + 2/3 |
| n − 7/3 ≤ x ≤ n − 2 | (x + n − 1)/2 |
| n − 2 ≤ x ≤ n − 3/2 | x + 1/2 |
| n − 3/2 ≤ x ≤ n − 1 | n − 1 |
| n − 1 ≤ x ≤ n | x |
| x ≥ n | n |

In Lean this is `all_values` in `lean/Stanley/Last.lean`. In words: from x = n − 3 on, an optimal layout consists of n − 4 unit squares and an optimal layout of four squares.

**For n ≤ 5 the answer is complete for every x ≥ 1.** For five squares:

| x | G₅(x) |
|---|---|
| 1 ≤ x ≤ 6/5 | 2x |
| 6/5 ≤ x ≤ 3/2 | 2 + x/3 |
| 3/2 ≤ x ≤ 2 | x + 1 |
| x ≥ 2 | the table above with n = 5 |

In Lean this is `five_from` (x ≥ 6/5) and `five_complete` (x ≥ 1, assuming f(5) ≤ 2) in `lean/Stanley/FiveAll.lean`. `five_all` in `lean-f5/Bridge.lean` removes the assumption with the theorem of [erdos106-f5](https://github.com/RO-BURa/erdos106-f5), an earlier project by the same author.

## Steps

**Theorem 1 (strip theorem for all n).** If H ≥ n − 1, then n such squares in a 1 × H rectangle have total side length at most H.

**Theorem 2.** For every n ≥ 3:

| x | Gₙ(x) |
|---|---|
| n − 2 ≤ x ≤ n − 3/2 | x + 1/2 |
| n − 3/2 ≤ x ≤ n − 1 | n − 1 |
| n − 1 ≤ x ≤ n | x |
| x ≥ n | n |

For n = 3 this is the theorem of H. Yang.

**Theorem 3.** For four squares the answer is complete for every x ≥ 1:

| x | G₄(x) |
|---|---|
| 1 ≤ x ≤ 4/3 | 2 |
| 4/3 ≤ x ≤ 5/3 | x + 2/3 |
| 5/3 ≤ x ≤ 2 | (x + 3)/2 |
| 2 ≤ x ≤ 5/2 | x + 1/2 |
| 5/2 ≤ x ≤ 3 | 3 |
| 3 ≤ x ≤ 4 | x |
| x ≥ 4 | 4 |

**Theorem 4.** Gₙ(m) ≤ (m + n − 1)/2 for integers 1 ≤ m < n. In particular Gₙ(n − 3) = n − 2 for every n ≥ 4.

**Theorem 5.** G₅(x) = 2x for 1 ≤ x ≤ 6/5. This uses f(5) ≤ 2 from [erdos106-f5](https://github.com/RO-BURa/erdos106-f5).

**Theorem 6.** If x ≤ n − 2, then the total is at most (x + n − 1)/2, unless three of the squares have pairwise sums at most 1. Corollary: Gₙ(x) ≤ x + 1 for n − 3 ≤ x ≤ n − 2.

**Theorem 7.** Gₙ(x) = (x + n − 1)/2 for every n ≥ 4 and n − 7/3 ≤ x ≤ n − 2. Hence Gₙ(x) ≤ n − 5/3 for x ≤ n − 7/3.

**Theorem 8.** If x ≤ n − 2, then the total is at most (4x + 2n − 1)/6, unless three of the squares have pairwise sums at most 1.

**Theorem 9.** Gₙ(x) = x + 2/3 for every n ≥ 4 and n − 5/2 ≤ x ≤ n − 7/3.

**Theorem 10.** Gₙ(x) = x + 2/3 for every n ≥ 4 and n − 8/3 ≤ x ≤ n − 7/3, and Gₙ(x) = n − 2 for n − 3 ≤ x ≤ n − 8/3. With Theorems 2 and 7 this gives the table above. Theorem 9 is a special case with a shorter proof.

**Theorem 11.** G₅(x) = x + 1 for 5/3 ≤ x ≤ 2. This is the first range below x = n − 3.

**Theorem 12.** G₅(x) = 2 + x/3 for 6/5 ≤ x ≤ 3/2 and G₅(x) = x + 1 for 3/2 ≤ x ≤ 5/3. With Theorems 5, 10 and 11 this settles five squares. The proof has 14 graphs and three ranges of x; a program chose the case splits and Lean checks all of them.

**Theorem 13 (not in Lean yet).** G₆(70/41) ≤ 3. Hence G₆(x) = 3 for 3/2 ≤ x ≤ 70/41, and G₆(x) ≤ (3x + 1)/2 for 5/3 ≤ x ≤ 1.944.

**Theorem 14 (not in Lean yet).** G₆(4/3) = 8/3. Hence G₆(x) ≤ 8/3 for x ≤ 4/3, and G₆(x) = 2x for 4/3 ≤ x ≤ 3/2. Both proofs use hand-proved lemmas about tilted squares and a finite check: 182 cases for Theorem 13 and 3681 for Theorem 14 (`code/six.py`). The constants in the lemmas are checked exactly (`code/lemmas.py`). A second, shorter proof of both theorems uses only linear facts and 124 and 702 cases (`PROOF.md`, section 7B, `code/exact_search.py`, about 20 seconds).

**Theorem 15 (not in Lean yet).** 3 ≤ G₇(3/2) ≤ 3.01. Same method as the second proof, 289 graphs and 211,289 cases, each checked in exact fractions. The expected value is 3; that is not proved.

**Warning.** For small x axis-parallel layouts are not always best. For x = 1 this is Erdős problem 106, and f(k² + 1) = k is false for every k ≥ 4: [17 squares](https://github.com/Sprite143/erdos-106-counterexample) with total above 4 are known, and [all k ≥ 4](https://github.com/hsthanb4/jsp-000118-all-k) follow. So nothing is conjectured here for large n and small x.

**Open here:** n ≥ 6 and x < n − 3, except for the ranges in Theorems 13 and 14. The next target is G₇(3/2) ≤ 3 without the 0.01, see `NOTES.md`.

## Files

| File | Content |
|---|---|
| `PROOF.md` | all proofs (in Korean) |
| `NOTES.md` | remarks on the open range and failed attempts (in Korean, not proofs) |
| `lean/` | Lean formalization, see `lean/README.md` |
| `lean-f5/` | a small Lean project that joins `lean/` with erdos106-f5 (Theorem 5 and all of n = 5) |
| `code/cover.py` | recomputes the table of cases used in `lean/Stanley/Cover.lean` |
| `code/table5.py` | recomputes the table used in `lean/Stanley/Cover5.lean` |
| `code/cases5.py` | writes `lean/Stanley/Pat5a.lean` to `Pat5d.lean` (needs numpy and scipy) |
| `code/six.py`, `six_graphs_13.json`, `six_graphs_14.json` | case check for Theorems 13 and 14 (needs numpy, scipy, python-sat) |
| `code/exact_search.py`, `flp.cpp`, `graphs.json` | second proof of Theorems 13 and 14, and Theorem 15 (needs numpy, scipy, python-sat, g++) |
| `code/lemmas.py` | exact check of the constants in the lemmas (needs sympy) |
| `code/polish.py`, `start.c` | sharper numerical search with six and seven squares (evidence only) |
| `code/search.c` | numerical search for good layouts (evidence only, not used in the proofs) |

## Running the checks

Lean (needs an internet connection and several GB of disk space for mathlib):

```
cd lean && lake exe cache get && lake build
```

The build should end with `Build completed successfully` and list only the axioms `propext`, `Classical.choice` and `Quot.sound`.

Optional:

```
python3 code/cover.py
python3 code/table5.py
python3 code/lemmas.py
python3 code/six.py                # about ten minutes
python3 code/exact_search.py 6      # Theorems 13 and 14, second proof, about 20 seconds
python3 code/exact_search.py 7 1/100    # Theorem 15, about 17 minutes on two cores
python3 code/cases5.py out5         # writes the four generated files to out5/
gcc -O3 -march=native -ffast-math code/search.c -o search -lm
./search 1.5 4 150 0 1        # x, n, restarts, minimum tilt of one square (radians), seed
```

## What is new and what is not

- The question is Stanley's (MathOverflow comment, 2021). The case n = 3 is due to Yang.
- Adding up the separating-line inequalities, and the enclosing-rectangle estimate behind Lemma K, come from Yang's paper.
- Lemma P and the scheduling graphs come from [erdos106-f5](https://github.com/RO-BURa/erdos106-f5).
- The step to all n (Lemma C) and Theorems 2 to 15 were worked out here. A web search found no earlier result for n ≥ 4, but that search was not exhaustive.

## References

- H. Yang, Three Squares in a Rectangle, arXiv 2608.13595.
- MathOverflow question 396776.

## License

CC BY 4.0, see `LICENSE`.

---

## 한국어 요약

1×x 직사각형에 정사각형 n개를 기울여도 되게 넣을 때, 변 길이 합의 최댓값 Gₙ(x)를 구하는 문제입니다.

- **상태:** 정리 1~12는 Lean 검증을 통과했습니다(`sorry`와 추가 공리 없음). 정리 13, 14(정사각형 여섯 개)와 정리 15(일곱 개, G₇(3/2) ≤ 3.01)는 손증명과 컴퓨터 경우 검사이고, 아직 Lean으로 확인하지 않았습니다. 외부 검토는 아직 없습니다. 계산과 문서 작성에 AI Assistant를 사용했습니다.
- **증명한 것:** 모든 n ≥ 4, x ≥ n − 3에서 Gₙ(x) = n − 4 + G₄(x − n + 4). 즉 단위 정사각형 n − 4개를 놓고 나머지에 네 개짜리 최적 배치를 쓰는 것이 최선입니다. n = 3, 4, 5는 x ≥ 1 전체가 끝났습니다(n = 5의 x < 6/5 부분은 erdos106-f5의 f(5) ≤ 2를 씁니다).
- **남은 것:** n ≥ 6에서 x < n − 3입니다.
- **주의:** x = 1인 경우(Erdős 문제 106)는 k ≥ 4에서 반례가 있습니다(정사각형 17개, 합 > 4). 여기의 정리는 이 반례와 관계없고, n이 크고 x가 작은 경우는 추측하지 않습니다.
- **읽는 순서:** `PROOF.md`의 보조정리 K, 보조정리 C, 정리 1, 정리 2, 그리고 §6. Lean은 `Main.lean`의 `Packs`와 `stanley`, `Four.lean`의 `four_complete`, `Last.lean`의 `all_values`, `FiveAll.lean`의 `five_from`부터 보세요.
