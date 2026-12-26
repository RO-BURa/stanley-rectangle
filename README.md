# stanley-rectangle

**n squares in a 1 × x rectangle: a question of Richard Stanley**

Let Gₙ(x) be the largest total side length of n interior-disjoint squares, each rotated by any angle, inside a 1 × x rectangle.

**Status: not reviewed by anyone outside this project.**
- Theorems 1 and 2 are checked by Lean 4 with mathlib, without `sorry` and without extra axioms.
- Theorem 3 is a candidate proof on paper, with exact computer checks. It is not in Lean yet.

Lean checks the proofs for the statements in `lean/Stanley/Main.lean`. Nobody outside this project has confirmed yet that those statements say what they should. Reports of errors are welcome.

AI Assistant was used for the proofs, the calculations, the computer checks and the writing.

## Results

**Theorem 1 (strip theorem for all n).** If H ≥ n − 1, then n such squares in a 1 × H rectangle have total side length at most H.

**Theorem 2.** For every n ≥ 3:

| x | Gₙ(x) |
|---|---|
| n − 2 ≤ x ≤ n − 3/2 | x + 1/2 |
| n − 3/2 ≤ x ≤ n − 1 | n − 1 |
| n − 1 ≤ x ≤ n | x |
| x ≥ n | n |

For n = 3 this is the theorem of H. Yang.

**Theorem 3 (computer-assisted).** G₄(x) = 2 for 1 ≤ x ≤ 4/3, and G₄(x) = x + 2/3 for 4/3 ≤ x ≤ 5/3.

**Open here:** G₄(x) for 5/3 < x < 2. The conjectured value is (x + 3)/2. The lower bound is proved. For the upper bound, 44 of 46 classes of layouts are closed.

## Files

| File | Content |
|---|---|
| `PROOF.md` | all proofs (in Korean) |
| `lean/` | Lean formalization of Theorems 1 and 2, see `lean/README.md` |
| `code/check_n4.py` | exact rational certificates and polynomial checks for Theorem 3 |
| `code/check_cases.py` | random attack on the hand case analysis for n = 4 (sanity check only) |
| `code/check_stanley.py` | shared code, random tests of the lemmas for all n, and an older exact certificate for G₄(1.27) ≤ 2 |
| `code/search.c` | numerical search for good layouts (evidence only) |

## Running the checks

Lean (needs an internet connection and several GB of disk space for mathlib):

```
cd lean && lake exe cache get && lake build
```

Python and C:

```
pip install numpy scipy sympy
python3 code/check_n4.py
python3 code/check_cases.py
python3 code/check_stanley.py
gcc -O3 -march=native -ffast-math code/search.c -o search -lm
./search 1.5 4 150 0 1        # x, n, restarts, minimum tilt of one square (radians), seed
```

`check_n4.py` should print `42 classes certified` and `not certified: []` twice, and `True` everywhere in Part B.

## What is new and what is not

- The question is Stanley's (MathOverflow comment, 2021). The case n = 3 is due to Yang.
- Adding up the separating-line inequalities, and the enclosing-rectangle estimate behind Lemma K, come from Yang's paper.
- Lemma P and the scheduling graphs come from [erdos106-f5](https://github.com/RO-BURa/erdos106-f5).
- The step to all n (Lemma C) and Theorems 2 and 3 were worked out here. A web search found no earlier result for n ≥ 4, but that search was not exhaustive.

## References

- H. Yang, Three Squares in a Rectangle, arXiv 2608.13595.
- MathOverflow question 396776.

## License

CC BY 4.0, see `LICENSE`.

---

## 한국어 요약

1×x 직사각형에 정사각형 n개를 기울여도 되게 넣을 때, 변 길이 합의 최댓값 Gₙ(x)를 구하는 문제입니다.

- **상태:** 외부 검토는 아직 없습니다. 정리 1과 2는 Lean 검증을 통과했고(`sorry`와 추가 공리 없음), 정리 3은 아직 Lean으로 옮기지 않았습니다. 계산과 문서 작성에 AI Assistant를 사용했습니다.
- **증명한 것:** n ≥ 3, x ≥ n − 2에서 Gₙ(x)의 값 전부. n = 4는 1 ≤ x ≤ 5/3도 포함합니다.
- **남은 것:** n = 4, 5/3 < x < 2의 상한.
- **읽는 순서:** `PROOF.md`의 보조정리 K, 보조정리 C, 정리 1, 정리 2.
