/- The row lemma with its natural conditions. -/
import Stanley.FiveTop
set_option linter.unusedVariables false
namespace Stanley

set_option maxHeartbeats 2000000 in
/-- the neighbour `A` ends at the square above it, the other neighbour leaves the free height `r`; everything divided by the side -/
theorem cap_core {c m A w r q V lo : ℝ} (hc : 0 ≤ c) (hm : 0 ≤ m) (h : c ^ 2 + m ^ 2 = 1) (w0 : 0 ≤ w) (w1 : w ≤ 1 / 2) (hA : A ≤ 2 - w) (hr : r ≤ 1 - w) (hq : 0 ≤ q)
    (h1 : rho c m (-q) / 2 + q * ((c + m) / 2 - w - A / 4) ≤ V) (h2 : rho c m (-q) / 2 + q * ((c + m) / 2 - w) - A * q ^ 2 / 2 ≤ V)
    (cap : lo * (c + m) ≤ c * m) (hl : m * lo ≤ c * max 0 (r - c) ∨ c * lo ≤ m * max 0 (r - m)) :
    (c + m) / 2 - V + lo ≤ c + m - 1 + w / 2 := by
  have hu := u_ge hc hm h
  have c1 := c_le hc h
  have m1 : m ≤ 1 := c_le hm (show m ^ 2 + c ^ 2 = 1 by linarith)
  have r2 := rho2 c m (-q)
  have r3 := rho3 c m (-q)
  have P := mul_nonneg (sub_nonneg.mpr m1) (sub_nonneg.mpr c1)
  have a1 : q * (w + A / 4) ≤ q * (1 / 2 + 3 / 4 * w) := mul_le_mul_of_nonneg_left (by linarith) hq
  have a2 : A * q ^ 2 ≤ (2 - w) * q ^ 2 := mul_le_mul_of_nonneg_right hA (sq_nonneg q)
  -- the four bounds for the loss of `A`
  have A1 : (c + m) / 2 - V ≤ q * (1 / 2 + 3 / 4 * w - c) := by linarith
  have B1 : (c + m) / 2 - V ≤ c - q * (c + m - 1 / 2 - 3 / 4 * w) := by linarith
  have A2 : (c + m) / 2 - V ≤ q * (w - c) + (1 - w / 2) * q ^ 2 := by linarith
  have B2 : (c + m) / 2 - V ≤ c - q * (c + m - w) + (1 - w / 2) * q ^ 2 := by linarith
  obtain ⟨l, hl'⟩ : ∃ l, l = (c + m) / 2 - V := ⟨_, rfl⟩
  rw [← hl'] at A1 B1 A2 B2 ⊢
  -- the second neighbour
  have ceil : c * lo ≤ m * max 0 (r - m) → lo ≤ c / 2 ∧ c * lo ≤ m * (1 - m) := by
    intro k
    have k2 : c * lo ≤ m * (1 - m) := k.trans (mul_le_mul_of_nonneg_left (max_le (by linarith) (by linarith)) hm)
    refine ⟨?_, k2⟩
    rcases hc.lt_or_eq with c0 | c0
    · have : c * lo ≤ c * (c / 2) := by nlinarith [mul_nonneg (sub_nonneg.mpr m1) (sub_nonneg.mpr m1)]
      exact le_of_mul_le_mul_left this c0
    · subst c0
      have : m = 1 := by nlinarith
      subst this; linarith
  rcases le_total c (2 / 5) with t | t
  · -- steep: the quadratic bound
    have m9 : 9165 / 10000 ≤ m := by nlinarith
    have m0 : 0 < m := by linarith
    obtain ⟨k, hk⟩ : ∃ k, k = c / m := ⟨_, rfl⟩
    have km : k * m = c := by rw [hk]; field_simp
    have k0 : 0 ≤ k := by rw [hk]; positivity
    have k1 : k ≤ 1092 / 1000 * c := by nlinarith
    have k2 : k ≤ 1 / 2 := by linarith
    have ck : c ≤ k := by nlinarith
    have w2 : 0 ≤ 1 - w / 2 := by linarith
    have lb : l ≤ 0 ∨ l ≤ k * (w - c) + (1 - w / 2) * k ^ 2 ∨ l ≤ c / 2 - m / 2 + 1 / 4 + 3 / 8 * w := by
      rcases le_total (q * m) c with g | g
      · have qk : q ≤ k := by rw [← km] at g; exact le_of_mul_le_mul_right g m0
        rcases le_total ((w - c) + (1 - w / 2) * q) 0 with e | e
        · left; have := mul_nonneg hq (neg_nonneg.mpr e); linarith
        · right; left
          have e1 := mul_nonneg (sub_nonneg.mpr qk) e
          have e2 := mul_nonneg k0 (mul_nonneg w2 (sub_nonneg.mpr qk))
          linarith
      · have qk : k ≤ q := by rw [← km] at g; exact le_of_mul_le_mul_right g m0
        rcases le_total (1 / 2) q with e | e
        · right; right
          have := mul_nonneg (sub_nonneg.mpr e) (show 0 ≤ c + m - 1 / 2 - 3 / 4 * w by linarith)
          linarith
        · right; left
          have e1 := mul_nonneg (sub_nonneg.mpr qk) (show 0 ≤ (c + m - w) - (1 - w / 2) * (q + k) by
            have := mul_le_mul_of_nonneg_left (show q + k ≤ 1 / 2 + 1092 / 1000 * c by linarith) w2
            have := mul_nonneg w0 hc
            linarith)
          have e3 : k * (c + m) = k * c + c := by linear_combination km
          linarith
    have kk : k ^ 2 * m = k * c := by linear_combination k * km
    rcases hl with hl | hl
    · -- the other neighbour at the bottom
      have lo1 : lo ≤ k * (1 - w - c) := by
        have : m * lo ≤ m * (k * (1 - w - c)) := by
          refine hl.trans ?_
          have : m * (k * (1 - w - c)) = c * (1 - w - c) := by rw [← km]; ring
          rw [this]
          exact mul_le_mul_of_nonneg_left (max_le (by linarith) (by linarith)) hc
        exact le_of_mul_le_mul_left this m0
      have kw := mul_nonneg k0 w0
      have E0 : k * (1 - c) ≤ c + m - 1 := by
        refine le_of_mul_le_mul_right ?_ m0
        have : k * (1 - c) * m = c * (1 - c) := by rw [← km]; ring
        rw [this]; nlinarith
      rcases lb with e | e | e
      · linarith
      · have E1 : k * (1 - 2 * c) + k ^ 2 ≤ c + m - 1 := by
          refine le_of_mul_le_mul_right ?_ m0
          have : (k * (1 - 2 * c) + k ^ 2) * m = c * (1 - 2 * c) + k * c := by linear_combination (1 - 2 * c) * km + kk
          rw [this]
          -- `k c - c² = k c (1 - m) ≤ (1 - m)(1 - c)`
          have e5 : k * c - c ^ 2 = k * c * (1 - m) := by linear_combination c * km
          have e6 : k * c ≤ 1 - c := by nlinarith
          have e7 := mul_le_mul_of_nonneg_right e6 (sub_nonneg.mpr m1)
          linarith
        have := mul_nonneg w0 (sq_nonneg k)
        linarith
      · have : k * (1 - c) ≤ 1092 / 1000 * c * (1 - c) := mul_le_mul_of_nonneg_right k1 (by linarith)
        have := sq_nonneg (c - 271 / 1000)
        linarith
    · obtain ⟨lo1, -⟩ := ceil hl
      have mc : 1 - m ≤ c / 5 * 2 := by nlinarith
      rcases lb with e | e | e
      · linarith
      · have kw : k * w ≤ 1 / 2 * w := mul_le_mul_of_nonneg_right k2 w0
        have e5 : k ^ 2 - k * c = k ^ 2 * (1 - m) := by linear_combination kk
        have e6 : k ^ 2 * (1 - m) ≤ 1 / 4 * (1 - m) := mul_le_mul_of_nonneg_right (by nlinarith) (sub_nonneg.mpr m1)
        have := mul_nonneg w0 (sq_nonneg k)
        linarith
      · linarith
  · -- flat: the linear bound
    have lb : m * l ≤ c * max 0 (1 / 2 + 3 / 4 * w - c) := by
      have x0 := le_max_left 0 (1 / 2 + 3 / 4 * w - c)
      have x1 := le_max_right 0 (1 / 2 + 3 / 4 * w - c)
      rcases le_total (q * m) c with g | g
      · have e1 : l ≤ q * max 0 (1 / 2 + 3 / 4 * w - c) := A1.trans (mul_le_mul_of_nonneg_left x1 hq)
        have := mul_le_mul_of_nonneg_left e1 hm
        have := mul_le_mul_of_nonneg_right g x0
        linarith
      · have := mul_le_mul_of_nonneg_left B1 hm
        have Y : 0 ≤ c + m - 1 / 2 - 3 / 4 * w := by linarith
        have := mul_le_mul_of_nonneg_right g Y
        have := mul_le_mul_of_nonneg_left x1 hc
        linarith
    rcases hm.lt_or_eq with m0 | m0
    swap
    · subst m0
      have : c = 1 := by nlinarith
      subst this
      have : lo ≤ 0 := by linarith
      have := mul_nonneg hq (show 0 ≤ 1 - 1 / 2 - 3 / 4 * w by linarith)
      linarith
    have mw := mul_nonneg hm w0
    have cw := mul_nonneg hc w0
    rcases hl with hl | hl
    · have hl2 : m * lo ≤ c * max 0 (1 - w - c) := hl.trans (mul_le_mul_of_nonneg_left (max_le_max le_rfl (by linarith)) hc)
      have key : c * max 0 (1 / 2 + 3 / 4 * w - c) + c * max 0 (1 - w - c) ≤ m * (c + m - 1 + w / 2) := by
        rcases le_total (1 / 2 + 3 / 4 * w - c) 0 with g | g <;> rcases le_total (1 - w - c) 0 with g' | g'
        · rw [max_eq_left g, max_eq_left g']; nlinarith
        · rw [max_eq_left g, max_eq_right g']; nlinarith
        · rw [max_eq_right g, max_eq_left g']
          nlinarith [mul_nonneg hc g, mul_nonneg hm hc, mul_nonneg cw (sub_nonneg.mpr w1), mul_nonneg hc (sub_nonneg.mpr w1), mul_nonneg hm (sub_nonneg.mpr w1)]
        · rw [max_eq_right g, max_eq_right g']
          have : 0 ≤ 1 + c ^ 2 + m * c - m - 3 / 2 * c := by
            have m92 : m ≤ 9166 / 10000 := by nlinarith
            nlinarith [mul_nonneg (sub_nonneg.mpr t) (sub_nonneg.mpr m92), sq_nonneg (c - 2 / 5), mul_nonneg (sub_nonneg.mpr t) hm]
          nlinarith
      have : m * (l + lo) ≤ m * (c + m - 1 + w / 2) := by linarith
      exact le_of_mul_le_mul_left this m0
    · obtain ⟨lo1, lo2⟩ := ceil hl
      have c0 : 0 < c := by linarith
      rcases le_total (1 / 2 + 3 / 4 * w - c) 0 with g | g
      · rw [max_eq_left g, mul_zero] at lb
        have l0 : l ≤ 0 := by by_contra n; rw [not_le] at n; have := mul_pos m0 n; linarith
        have : c * lo ≤ c * (c + m - 1) := by nlinarith
        have := le_of_mul_le_mul_left this c0
        linarith
      · rw [max_eq_right g] at lb
        have key : c * (1 / 2 + 3 / 4 * w - c) + m * (c / 2) ≤ m * (c + m - 1 + w / 2) := by
          have e1 : m * (c + m - 1 + w / 2) - c * (1 / 2 + 3 / 4 * w - c) - m * (c / 2)
              = (1 - 2 * w) * ((1 - m) * (1 - c / 2)) + 2 * w * (1 - 3 / 4 * m - 7 / 8 * c + m * c / 2) := by linear_combination h
          have e2 : 0 ≤ (1 - m) * (1 - c / 2) := mul_nonneg (by linarith) (by linarith)
          have e3 : 0 ≤ 1 - 3 / 4 * m - 7 / 8 * c + m * c / 2 := by nlinarith [sq_nonneg (c - m), sq_nonneg (c + m - 14 / 10), mul_nonneg hc hm]
          have := mul_nonneg (show 0 ≤ 1 - 2 * w by linarith) e2
          have := mul_nonneg (show 0 ≤ 2 * w by linarith) e3
          linarith
        have := mul_le_mul_of_nonneg_left lo1 hm
        have : m * (l + lo) ≤ m * (c + m - 1 + w / 2) := by linarith
        exact le_of_mul_le_mul_left this m0

/-- one neighbour alone, free height at most the side -/
theorem one_loss {c m l r s : ℝ} (hs : 0 ≤ s) (hc : 0 ≤ c) (hm : 0 ≤ m) (h : c ^ 2 + m ^ 2 = 1) (h0 : m = 0 → l ≤ 0) (hr : r ≤ s)
    (hl : m * l ≤ c * max 0 (r - s * c)) : l ≤ s * (c + m - 1) := by
  have hu := u_ge hc hm h
  have c1 := c_le hc h
  have m1 : m ≤ 1 := c_le hm (show m ^ 2 + c ^ 2 = 1 by linarith)
  have nn := mul_nonneg hs (show 0 ≤ c + m - 1 by linarith)
  rcases hm.lt_or_eq with m0 | m0
  swap; · linarith [h0 m0.symm]
  have e : max 0 (r - s * c) ≤ s * (1 - c) := max_le (mul_nonneg hs (by linarith)) (by linarith)
  have k := hl.trans (mul_le_mul_of_nonneg_left e hc)
  have P : c * (1 - c) ≤ m * (c + m - 1) := by nlinarith [mul_nonneg (sub_nonneg.mpr m1) (sub_nonneg.mpr c1)]
  have := mul_le_mul_of_nonneg_left P hs
  exact le_of_mul_le_mul_left (by linarith : m * l ≤ m * (s * (c + m - 1))) m0

theorem one_half {c m l r s : ℝ} (hs : 0 ≤ s) (hc : 0 ≤ c) (hm : 0 ≤ m) (h : c ^ 2 + m ^ 2 = 1) (h0 : m = 0 → l ≤ 0) (hr : r ≤ s / 2)
    (hl : m * l ≤ c * max 0 (r - s * c)) : l ≤ s * (c + m - 1) / 2 := by
  have hu := u_ge hc hm h
  have c1 := c_le hc h
  have m1 : m ≤ 1 := c_le hm (show m ^ 2 + c ^ 2 = 1 by linarith)
  have nn := mul_nonneg hs (show 0 ≤ c + m - 1 by linarith)
  rcases hm.lt_or_eq with m0 | m0
  swap; · linarith [h0 m0.symm]
  rcases le_total (r - s * c) 0 with g | g
  · rw [max_eq_left g, mul_zero] at hl
    have : l ≤ 0 := by by_contra n; rw [not_le] at n; have := mul_pos m0 n; linarith
    linarith
  · rw [max_eq_right g] at hl
    have k := hl.trans (mul_le_mul_of_nonneg_left (show r - s * c ≤ s * (1 / 2 - c) by linarith) hc)
    have P : c * (1 / 2 - c) ≤ m * (c + m - 1) / 2 := by nlinarith [mul_nonneg (sub_nonneg.mpr m1) (sub_nonneg.mpr c1), sq_nonneg c]
    have := mul_le_mul_of_nonneg_left P hs
    exact le_of_mul_le_mul_left (by linarith : m * l ≤ m * (s * (c + m - 1) / 2)) m0
end Stanley
