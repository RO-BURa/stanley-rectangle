/- Stronger bounds for `K`, used only for four squares: Lemmas E, K' of PROOF.md. -/
import Stanley.Kernel
namespace Stanley

theorem c_le {c m : ℝ} (hc : 0 ≤ c) (h : c ^ 2 + m ^ 2 = 1) : c ≤ 1 := by nlinarith [sq_nonneg m]

/-- opposite signs: half of the smaller slope is gained (`p ≥ 0`, `q ≥ 0`, no order needed) -/
theorem E1_aux {c m : ℝ} (hc : 0 ≤ c) (hm : 0 ≤ m) (h : c ^ 2 + m ^ 2 = 1) {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    1 + p + q / 2 ≤ K c m (-p) q := by
  have hu := u_ge hc hm h
  have c1 := c_le hc h
  have m1 := c_le hm (by linarith : m ^ 2 + c ^ 2 = 1)
  unfold K
  rw [show -p - q = -(p + q) by ring, abs_neg, abs_of_nonneg (by linarith : 0 ≤ p + q)]
  have a2 := rho2 c m (-p); have a3 := rho3 c m (-p)
  have b1 := rho1 c m q; have b2 := rho2 c m q
  have hc0 : 0 < 1 + c := by linarith
  have f1 := mul_le_mul_of_nonneg_left a3 hm
  have f2 := mul_le_mul_of_nonneg_left a2 (show 0 ≤ 1 + c - m by linarith)
  have f3 := mul_le_mul_of_nonneg_left b1 (show 0 ≤ 1 - m by linarith)
  have f4 := mul_le_mul_of_nonneg_left b2 (show 0 ≤ c + m by linarith)
  have g : 0 ≤ q * (c + 2 * m - 1) := mul_nonneg hq (by linarith)
  have key : (1 + c) * (2 + 2 * p + q) ≤ (1 + c) * (rho c m (-p) + rho c m q + (p + q) * (c + m)) := by nlinarith
  have := le_of_mul_le_mul_left key hc0
  linarith

theorem E1 {c m : ℝ} (hc : 0 ≤ c) (hm : 0 ≤ m) (h : c ^ 2 + m ^ 2 = 1) {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    1 + p + q / 2 ≤ K c m (-p) q ∧ 1 + p + q / 2 ≤ K c m p (-q) ∧ 1 + q + p / 2 ≤ K c m (-p) q ∧ 1 + q + p / 2 ≤ K c m p (-q) := by
  have h' : m ^ 2 + c ^ 2 = 1 := by linarith
  refine ⟨E1_aux hc hm h hp hq, ?_, ?_, ?_⟩
  · have := E1_aux hm hc h' hp hq
    rwa [← K_swap, neg_neg] at this
  · have := E1_aux hm hc h' hq hp
    rwa [K_comm, ← K_swap, neg_neg] at this
  · have := E1_aux hc hm h hq hp
    rwa [K_comm] at this

/-- the coefficient of an end of a chain when only the inner window is available -/
noncomputable def Ke (c m q : ℝ) : ℝ := (c + m + rho c m q + |q| / (c + m)) / 2

theorem Ke_swap (c m q : ℝ) : Ke m c (-q) = Ke c m q := by
  unfold Ke; rw [rho_swap, abs_neg, add_comm m c]

theorem inv_ge {u : ℝ} (hu : 1 ≤ u) : 2 - u ≤ 1 / u := by
  rw [le_div_iff₀ (by linarith)]; nlinarith [sq_nonneg (u - 1)]

theorem Ke1_aux {c m : ℝ} (hc : 0 ≤ c) (hm : 0 ≤ m) (h : c ^ 2 + m ^ 2 = 1) {q : ℝ} (hq : 0 ≤ q) :
    1 + 3 / 4 * q ≤ Ke c m q := by
  have hu := u_ge hc hm h
  have c1 := c_le hc h
  have m1 := c_le hm (by linarith : m ^ 2 + c ^ 2 = 1)
  have b1 := rho1 c m q; have b2 := rho2 c m q
  unfold Ke
  rw [abs_of_nonneg hq]
  have e : q / (c + m) = q * (1 / (c + m)) := by ring
  rw [e]
  obtain ⟨i, hi⟩ : ∃ i, i = 1 / (c + m) := ⟨_, rfl⟩
  rw [← hi]
  have iu : i * (c + m) = 1 := by rw [hi]; field_simp
  -- weights: `(1 + c - m)` on rho1 and `m` on rho2, total `1 + c`
  have f1 := mul_le_mul_of_nonneg_left b1 (show 0 ≤ 1 + c - m by linarith)
  have f2 := mul_le_mul_of_nonneg_left b2 hm
  have hc0 : 0 < 1 + c := by linarith
  have cf : 0 ≤ (1 + c) * (c + m) - 2 * c * m + (1 + c) * i - 3 / 2 * (1 + c) := by
    have i1 : 0 < i := by rw [hi]; positivity
    have : 0 ≤ ((1 + c) * (c + m) - 2 * c * m - 3 / 2 * (1 + c)) * (c + m) + (1 + c) := by
      nlinarith [sq_nonneg (c - m), mul_nonneg hc hm, sq_nonneg (c + m - 3/2), sq_nonneg (5 * m - 3), sq_nonneg (5 * c - 4), mul_nonneg hc (sq_nonneg (c + m - 7/5)), mul_nonneg hm (sq_nonneg (c + m - 7/5))]
    have := mul_nonneg i1.le this
    nlinarith
  have g := mul_nonneg hq cf
  have key : (1 + c) * (2 + 3 / 2 * q) ≤ (1 + c) * (c + m + rho c m q + q * i) := by nlinarith
  have := le_of_mul_le_mul_left key hc0
  linarith

theorem Ke2_aux {c m : ℝ} (hc : 0 ≤ c) (hm : 0 ≤ m) (h : c ^ 2 + m ^ 2 = 1) {q : ℝ} (hq : 0 ≤ q) :
    1 + q - q ^ 2 / 2 ≤ Ke c m q := by
  have hu := u_ge hc hm h
  have c1 := c_le hc h
  have m1 := c_le hm (by linarith : m ^ 2 + c ^ 2 = 1)
  have b1 := rho1 c m q; have b2 := rho2 c m q
  unfold Ke
  rw [abs_of_nonneg hq]
  have i1 := mul_le_mul_of_nonneg_left (inv_ge hu) hq
  have e : q / (c + m) = q * (1 / (c + m)) := by ring
  rw [e]
  rcases le_total m (c * q) with g | g
  · have k : m ^ 2 ≤ (c * q) ^ 2 := by nlinarith [mul_nonneg hc hq]
    have : 1 - c ≤ q ^ 2 / 2 := by nlinarith [sq_nonneg q, mul_nonneg (sq_nonneg q) (show 0 ≤ (1 - c) * (1 + 2 * c) by nlinarith)]
    nlinarith
  · have : 0 ≤ c + m - 1 + q ^ 2 / 2 - q * c := by
      rcases le_total (c ^ 2) m with r | r
      · nlinarith [sq_nonneg (q - c), mul_nonneg hc hm]
      · rcases hc.lt_or_eq with c0 | c0
        · have : 0 ≤ c ^ 2 * (c + m - 1 + q ^ 2 / 2 - q * c) := by
            nlinarith [mul_nonneg (sub_nonneg.mpr g) (show 0 ≤ 2 * c ^ 2 - m - c * q by nlinarith), mul_nonneg (mul_nonneg hm hm) (sub_nonneg.mpr c1)]
          by_contra hh
          rw [not_le] at hh
          have := mul_neg_of_pos_of_neg (pow_pos c0 2) hh
          linarith
        · subst c0; nlinarith [sq_nonneg q]
    nlinarith

theorem Ke1 {c m : ℝ} (hc : 0 ≤ c) (hm : 0 ≤ m) (h : c ^ 2 + m ^ 2 = 1) (q : ℝ) : 1 + 3 / 4 * |q| ≤ Ke c m q := by
  rcases le_total 0 q with g | g
  · rw [abs_of_nonneg g]; exact Ke1_aux hc hm h g
  · rw [abs_of_nonpos g, ← Ke_swap]; exact Ke1_aux hm hc (by linarith) (by linarith)

theorem Ke2 {c m : ℝ} (hc : 0 ≤ c) (hm : 0 ≤ m) (h : c ^ 2 + m ^ 2 = 1) (q : ℝ) : 1 + |q| - q ^ 2 / 2 ≤ Ke c m q := by
  rcases le_total 0 q with g | g
  · rw [abs_of_nonneg g]; exact Ke2_aux hc hm h g
  · rw [abs_of_nonpos g, ← Ke_swap, show q ^ 2 = (-q) ^ 2 by ring]; exact Ke2_aux hm hc (by linarith) (by linarith)

/-- the loss of a middle square when only the inner window is available -/
theorem inner_loss {c m : ℝ} (hc : 0 ≤ c) (hm : 0 ≤ m) (h : c ^ 2 + m ^ 2 = 1) : (c + m) - 1 / (c + m) ≤ 354 / 500 := by
  have hu := u_ge hc hm h
  have u2 : c + m ≤ 14143 / 10000 := by nlinarith [sq_nonneg (c - m)]
  have : 1 / (14143 / 10000 : ℝ) ≤ 1 / (c + m) := one_div_le_one_div_of_le (by linarith) u2
  norm_num at this ⊢
  linarith

/-- `s - s/u ≤ min (293/1000 s) (s - s²)` when `s u ≤ 1` -/
theorem beta1 {c m s : ℝ} (hc : 0 ≤ c) (hm : 0 ≤ m) (h : c ^ 2 + m ^ 2 = 1) (hs : 0 ≤ s) : s - s / (c + m) ≤ 293 / 1000 * s := by
  have hu := u_ge hc hm h
  have u2 : c + m ≤ 1000 / 707 := by nlinarith [sq_nonneg (c - m)]
  have : 707 / 1000 * s ≤ s / (c + m) := by rw [le_div_iff₀ (by linarith)]; nlinarith
  linarith
theorem beta2 {u s : ℝ} (hu : 1 ≤ u) (hs : 0 ≤ s) (h : s * u ≤ 1) : s - s / u ≤ s - s ^ 2 := by
  have : s ^ 2 ≤ s / u := by rw [le_div_iff₀ (by linarith)]; nlinarith
  linarith
end Stanley
