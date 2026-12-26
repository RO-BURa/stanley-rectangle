/- Lemma K of PROOF.md, in the exact form used by the chain argument. -/
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic
namespace Stanley

/-- width of the unit square with side direction `(c, m)` along `(1, z)` -/
def rho (c m z : ℝ) : ℝ := |c + z * m| + |z * c - m|

/-- the coefficient `K` of a square between separators with normals `(1, a)` and `(1, b)` -/
noncomputable def K (c m a b : ℝ) : ℝ := (rho c m a + rho c m b + |a - b| * (c + m)) / 2

theorem rho1 (c m z : ℝ) : (c - m) + z * (c + m) ≤ rho c m z := by
  unfold rho; have := le_abs_self (c + z * m); have := le_abs_self (z * c - m); linarith
theorem rho2 (c m z : ℝ) : (c + m) - z * (c - m) ≤ rho c m z := by
  unfold rho; have := le_abs_self (c + z * m); have := neg_abs_le (z * c - m); linarith
theorem rho3 (c m z : ℝ) : -(c - m) - z * (c + m) ≤ rho c m z := by
  unfold rho; have := neg_abs_le (c + z * m); have := neg_abs_le (z * c - m); linarith

theorem rho_swap (c m z : ℝ) : rho m c (-z) = rho c m z := by
  unfold rho
  rw [show m + -z * c = -(z * c - m) by ring, show -z * m - c = -(c + z * m) by ring, abs_neg, abs_neg, add_comm]

theorem K_swap (c m a b : ℝ) : K m c (-a) (-b) = K c m a b := by
  unfold K; rw [rho_swap, rho_swap, show -a - -b = -(a - b) by ring, abs_neg, add_comm m c]

theorem K_comm (c m a b : ℝ) : K c m a b = K c m b a := by
  unfold K; rw [abs_sub_comm a b]; ring

/-- the length `|a - b|/2 + ||a| - |b||/2` -/
noncomputable def ell (a b : ℝ) : ℝ := |a - b| / 2 + |(|a| - |b|)| / 2

theorem u_ge {c m : ℝ} (hc : 0 ≤ c) (hm : 0 ≤ m) (h : c ^ 2 + m ^ 2 = 1) : 1 ≤ c + m := by
  nlinarith [mul_nonneg hc hm]

theorem K1_aux {c m : ℝ} (hc : 0 ≤ c) (hm : 0 ≤ m) (h : c ^ 2 + m ^ 2 = 1) (hcm : m ≤ c) (a b : ℝ) (hab : |b| ≤ |a|) :
    1 + ell a b ≤ K c m a b := by
  have hu := u_ge hc hm h
  have c1 : c ≤ 1 := by nlinarith
  have m1 : m ≤ 1 := by nlinarith
  have id : (1 - c) * (1 - m) = (c + m - 1) ^ 2 / 2 := by nlinarith
  have a1 := rho1 c m a; have a2 := rho2 c m a; have a3 := rho3 c m a
  have b1 := rho1 c m b; have b2 := rho2 c m b; have b3 := rho3 c m b
  have e : |(|a| - |b|)| = |a| - |b| := abs_of_nonneg (by linarith)
  unfold ell K
  rw [e]
  rcases hm.lt_or_eq with m0 | m0
  swap
  · have : c = 1 := by subst m0; nlinarith
    subst m0; subst this
    unfold rho
    have := le_abs_self ((1:ℝ) + a * 0); have := le_abs_self ((1:ℝ) + b * 0)
    have e1 : a * 1 - 0 = a := by ring
    have e2 : b * 1 - 0 = b := by ring
    rw [e1, e2]
    have := abs_nonneg b; have := abs_nonneg (a - b)
    linarith
  have hu' : 0 < c + m - 1 := by nlinarith
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
  · rw [abs_of_nonneg ha, abs_of_nonneg hb] at *
    rw [abs_of_nonneg (by linarith : 0 ≤ a - b)]
    have hD : 0 ≤ a - b := by linarith
    -- weights (u-1), (1-c), total m
    have key : m * (2 + 2 * (a - b)) ≤ m * (rho c m a + rho c m b + (a - b) * (c + m)) := by
      have f1 := mul_le_mul_of_nonneg_left (add_le_add a1 b2) hu'.le
      have f2 := mul_le_mul_of_nonneg_left (add_le_add a2 b2) (show 0 ≤ 1 - c by linarith)
      have p1 : 0 ≤ (a - b) * ((c + m - 1) ^ 2 / 2) := by positivity
      have p2 : 0 ≤ b * (m * (1 - c)) := by have : 0 ≤ 1 - c := by linarith
                                            positivity
      have p3 : 0 ≤ b * ((c + m - 1) * (c + m - (c - m))) := by have : 0 ≤ c + m - (c - m) := by linarith
                                                                positivity
      nlinarith
    have := le_of_mul_le_mul_left key m0
    linarith
  · rw [abs_of_nonneg ha, abs_of_nonpos hb] at *
    rw [abs_of_nonneg (by linarith : 0 ≤ a - b)]
    have key : m * (2 + 2 * a) ≤ m * (rho c m a + rho c m b + (a - b) * (c + m)) := by
      have f1 := mul_le_mul_of_nonneg_left (add_le_add a1 b2) hu'.le
      have f2 := mul_le_mul_of_nonneg_left (add_le_add a2 b2) (show 0 ≤ 1 - c by linarith)
      have p1 : 0 ≤ (a + b) * ((c + m - 1) ^ 2 / 2) := by have : 0 ≤ a + b := by linarith
                                                          positivity
      have p2 : 0 ≤ -b * (m * (c + m - 1)) := by have : 0 ≤ -b := by linarith
                                                 positivity
      have p3 : 0 ≤ -b * (c * (c + m - 1)) := by have : 0 ≤ -b := by linarith
                                                 positivity
      nlinarith
    have := le_of_mul_le_mul_left key m0
    linarith
  · rw [abs_of_nonpos ha, abs_of_nonneg hb] at *
    rw [abs_of_nonpos (by linarith : a - b ≤ 0)]
    have key : m * (2 + 2 * (-a)) ≤ m * (rho c m a + rho c m b + -(a - b) * (c + m)) := by
      have f1 := mul_le_mul_of_nonneg_left (add_le_add a3 b2) (show 0 ≤ 1 - c by linarith)
      have f2 := mul_le_mul_of_nonneg_left (add_le_add a2 b2) hu'.le
      have p0 : 0 ≤ (c + m - 1) ^ 2 := sq_nonneg _
      have hc1 : 0 ≤ 1 - c := by linarith
      have hm1 : 0 ≤ 1 - m := by linarith
      have hv : 0 ≤ c - m := by linarith
      have r0 : 0 ≤ -a - b := by linarith
      have p1 : 0 ≤ (-a - b) * (c + m - 1) ^ 2 := by positivity
      have p2 : 0 ≤ b * ((c + m - 1) * m) := by positivity
      nlinarith
    have := le_of_mul_le_mul_left key m0
    linarith
  · rw [abs_of_nonpos ha, abs_of_nonpos hb] at *
    rw [abs_of_nonpos (by linarith : a - b ≤ 0)]
    have key : m * (2 + 2 * (b - a)) ≤ m * (rho c m a + rho c m b + -(a - b) * (c + m)) := by
      have f1 := mul_le_mul_of_nonneg_left (add_le_add a3 b2) (show 0 ≤ 1 - c by linarith)
      have f2 := mul_le_mul_of_nonneg_left (add_le_add a2 b2) hu'.le
      have p0 : 0 ≤ (c + m - 1) ^ 2 := sq_nonneg _
      have hc1 : 0 ≤ 1 - c := by linarith
      have hm1 : 0 ≤ 1 - m := by linarith
      have hv : 0 ≤ c - m := by linarith
      have r0 : 0 ≤ b - a := by linarith
      have q0 : 0 ≤ -b := by linarith
      have p1 : 0 ≤ (b - a) * (c + m - 1) ^ 2 := by positivity
      have p2 : 0 ≤ -b * ((1 - c) * c) := by positivity
      have p3 : 0 ≤ -b * ((c + m - 1) * (c - m)) := by positivity
      nlinarith
    have := le_of_mul_le_mul_left key m0
    linarith

theorem ell_comm (a b : ℝ) : ell a b = ell b a := by
  unfold ell; rw [abs_sub_comm a b, abs_sub_comm |a| |b|]

/-- Lemma K1 -/
theorem K1 {c m : ℝ} (hc : 0 ≤ c) (hm : 0 ≤ m) (h : c ^ 2 + m ^ 2 = 1) (a b : ℝ) : 1 + ell a b ≤ K c m a b := by
  have sym : ∀ a b : ℝ, |b| ≤ |a| → 1 + ell a b ≤ K c m a b := by
    intro a b hab
    rcases le_total m c with g | g
    · exact K1_aux hc hm h g a b hab
    · have := K1_aux hm hc (by linarith) g (-a) (-b) (by rwa [abs_neg, abs_neg])
      rw [K_swap] at this
      have e : ell (-a) (-b) = ell a b := by
        unfold ell; rw [abs_neg, abs_neg, show -a - -b = -(a - b) by ring, abs_neg]
      rwa [e] at this
  rcases le_total |b| |a| with g | g
  · exact sym a b g
  · rw [ell_comm, K_comm]; exact sym b a g

/-- Lemma K2 -/
theorem K2 {c m : ℝ} (hc : 0 ≤ c) (hm : 0 ≤ m) (h : c ^ 2 + m ^ 2 = 1) {a b : ℝ} (hab : a * b ≤ 0) :
    |a| + |b| ≤ K c m a b := by
  have hu := u_ge hc hm h
  have pos : ∀ a b : ℝ, 0 ≤ a → b ≤ 0 → |a| + |b| ≤ K c m a b := by
    intro a b ha hb
    rw [abs_of_nonneg ha, abs_of_nonpos hb]
    unfold K
    rw [abs_of_nonneg (by linarith : 0 ≤ a - b)]
    have := rho1 c m a; have := rho3 c m b
    have := mul_nonneg (show 0 ≤ a - b by linarith) (show 0 ≤ c + m - 1 by linarith)
    nlinarith
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
  · rcases ha.lt_or_eq with g | g
    · have : b = 0 := by nlinarith
      exact pos a b ha this.le
    · rw [K_comm, add_comm]; exact pos b a hb g.ge
  · exact pos a b ha hb
  · rw [K_comm, add_comm]; exact pos b a hb ha
  · rcases ha.lt_or_eq with g | g
    · have : b = 0 := by nlinarith
      rw [K_comm, add_comm]; exact pos b a this.ge ha
    · exact pos a b g.ge hb
end Stanley
