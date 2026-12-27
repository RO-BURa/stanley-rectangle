/- Joins this project with RO-BURa/erdos106-f5: the hypothesis f(5) ≤ 2 is a theorem there. -/
import F5.Statement
import Stanley.FiveAll

/-- five squares in the unit square, from erdos106-f5 -/
theorem five_square (t : ℝ) (h : Stanley.Packs 5 1 t) : t ≤ 2 := by
  obtain ⟨x, y, s, c, m, hs, hcm, inside, disj, rfl⟩ := h
  exact F5.erdos_106_five x y s c m hs hcm inside disj

/-- **Theorem 5 without hypothesis.** `G_5(X) = 2X` for `1 ≤ X ≤ 6/5`. -/
theorem five_start {X : ℝ} (h1 : 1 ≤ X) (h2 : X ≤ 6 / 5) : IsGreatest {t | Stanley.Packs 5 X t} (2 * X) :=
  Stanley.five_start five_square h1 h2

/-- **All values for five squares and X ≥ 1, without hypothesis.** -/
theorem five_all {X : ℝ} (h : 1 ≤ X) : IsGreatest {t | Stanley.Packs 5 X t} (Stanley.G5 X) :=
  Stanley.five_complete five_square h

#print axioms five_start
#print axioms five_all
