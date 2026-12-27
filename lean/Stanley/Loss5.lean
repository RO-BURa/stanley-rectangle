/- Losses of a middle square in a row, in the form used for five squares with `6/5 ≤ X ≤ 5/3`. -/
import Stanley.FiveWide
set_option linter.unusedVariables false
namespace Stanley

theorem u_le {c m : ℝ} (h : c ^ 2 + m ^ 2 = 1) : c + m ≤ 14143 / 10000 := by nlinarith [sq_nonneg (c - m)]

/-- `(u - 1)^2 / (2 u)` from below -/
theorem bud_low {c m : ℝ} (hc : 0 ≤ c) (hm : 0 ≤ m) (h : c ^ 2 + m ^ 2 = 1) : 7 / 10 * ((1 - c) * (1 - m)) ≤ (c + m - 1) ^ 2 / (2 * (c + m)) := by
  have hu := u_ge hc hm h
  have u2 := u_le h
  have e : (c + m - 1) ^ 2 = 2 * ((1 - c) * (1 - m)) := by linear_combination h
  have c1 := c_le hc h
  have m1 := c_le hm (show m ^ 2 + c ^ 2 = 1 by linarith)
  have P := mul_nonneg (sub_nonneg.mpr c1) (sub_nonneg.mpr m1)
  rw [le_div_iff₀ (by linarith), e]; nlinarith

set_option maxHeartbeats 3000000 in
/-- a neighbour that ends at the square above it; `w` is the free height of its column -/
theorem cap_small {c m A R w wc lam q V : ℝ} (hc : 0 ≤ c) (hm : 0 ≤ m) (h : c ^ 2 + m ^ 2 = 1) (w0 : 0 ≤ w) (w1 : w ≤ wc) (hA : A ≤ R) (hq : 0 ≤ q)
    (hp : (wc = 1 / 2 ∧ R = 6 / 5 ∧ lam = 1 / 3) ∨ (wc = 1 / 5 ∧ R = 4 / 3 ∧ lam = 3 / 20))
    (h1 : rho c m (-q) / 2 + q * ((c + m) / 2 - w - A / 4) ≤ V) (h2 : rho c m (-q) / 2 + q * ((c + m) / 2 - w) - A * q ^ 2 / 2 ≤ V) :
    (c + m) / 2 - V ≤ (c + m - 1) ^ 2 / (2 * (c + m)) + lam * w := by
  have hu := u_ge hc hm h
  have c1 := c_le hc h
  have m1 : m ≤ 1 := c_le hm (show m ^ 2 + c ^ 2 = 1 by linarith)
  have r2 := rho2 c m (-q)
  have r3 := rho3 c m (-q)
  have P := mul_nonneg (sub_nonneg.mpr c1) (sub_nonneg.mpr m1)
  refine le_trans ?_ (add_le_add_left (bud_low hc hm h) _)
  have a1 : q * A ≤ q * R := mul_le_mul_of_nonneg_left hA hq
  have a2 : A * q ^ 2 ≤ R * q ^ 2 := mul_le_mul_of_nonneg_right hA (sq_nonneg q)
  have A1 : (c + m) / 2 - V ≤ q * (w + R / 4 - c) := by linarith
  have B1 : (c + m) / 2 - V ≤ c - q * (c + m - w - R / 4) := by linarith
  have A2 : (c + m) / 2 - V ≤ q * (w - c) + R / 2 * q ^ 2 := by linarith
  have B2 : (c + m) / 2 - V ≤ c - q * (c + m - w) + R / 2 * q ^ 2 := by linarith
  obtain ⟨l, hl'⟩ : ∃ l, l = (c + m) / 2 - V := ⟨_, rfl⟩
  rw [← hl'] at A1 B1 A2 B2 ⊢
  have R0 : 0 ≤ R := by rcases hp with ⟨-, h, -⟩ | ⟨-, h, -⟩ <;> rw [h] <;> norm_num
  have R1 : R ≤ 4 / 3 := by rcases hp with ⟨-, h, -⟩ | ⟨-, h, -⟩ <;> rw [h] <;> norm_num
  have R2 : wc + R / 4 ≤ 80 / 100 := by rcases hp with ⟨h', h, -⟩ | ⟨h', h, -⟩ <;> rw [h, h'] <;> norm_num
  have lam0 : 0 ≤ lam := by rcases hp with ⟨-, -, h⟩ | ⟨-, -, h⟩ <;> rw [h] <;> norm_num
  have lw := mul_nonneg lam0 w0
  rcases hm.lt_or_eq with m0 | m0
  swap
  · subst m0
    have : c = 1 := by nlinarith
    subst this
    have := mul_nonneg hq (show 0 ≤ 1 - w - R / 4 by linarith)
    linarith
  obtain ⟨k, hk⟩ : ∃ k, k = c / m := ⟨_, rfl⟩
  have km : k * m = c := by rw [hk]; field_simp
  have k0 : 0 ≤ k := by rw [hk]; positivity
  -- the linear bound at the kink
  have lin : l ≤ 0 ∨ l ≤ k * (w + R / 4 - c) := by
    rcases le_total (q * m) c with g | g
    · have qk : q ≤ k := by rw [← km] at g; exact le_of_mul_le_mul_right g m0
      rcases le_total (w + R / 4 - c) 0 with e | e
      · left; have := mul_nonneg hq (neg_nonneg.mpr e); linarith
      · right; exact A1.trans (mul_le_mul_of_nonneg_right qk e)
    · have qk : k ≤ q := by rw [← km] at g; exact le_of_mul_le_mul_right g m0
      right
      have := mul_nonneg (sub_nonneg.mpr qk) (show 0 ≤ c + m - w - R / 4 by linarith)
      linarith
  -- the quadratic bound
  have quad : c ≤ 447 / 1000 → l ≤ 0 ∨ l ≤ k * (w - c) + R / 2 * k ^ 2 ∨ l ≤ c / 2 - m / 2 + w / 2 + R / 8 := by
    intro t
    have m8 : 894 / 1000 ≤ m := by nlinarith
    have k9 := mul_le_mul_of_nonneg_left m8 k0
    have k2 : k ≤ 1 / 2 := by linarith
    have k1 : k ≤ 1119 / 1000 * c := by linarith
    have Rk : R / 2 * k ≤ c := by
      have := mul_le_mul_of_nonneg_right R1 k0; linarith
    rcases le_total (q * m) c with g | g
    · have qk : q ≤ k := by rw [← km] at g; exact le_of_mul_le_mul_right g m0
      rcases le_total ((w - c) + R / 2 * q) 0 with e | e
      · left; have := mul_nonneg hq (neg_nonneg.mpr e); linarith
      · right; left
        have e1 := mul_nonneg (sub_nonneg.mpr qk) e
        have e2 := mul_nonneg (mul_nonneg k0 (show 0 ≤ R / 2 by linarith)) (sub_nonneg.mpr qk)
        linarith
    · have qk : k ≤ q := by rw [← km] at g; exact le_of_mul_le_mul_right g m0
      rcases le_total (1 / 2) q with e | e
      · right; right
        have := mul_nonneg (sub_nonneg.mpr e) (show 0 ≤ c + m - w - R / 4 by linarith)
        linarith
      · right; left
        have e1 := mul_nonneg (sub_nonneg.mpr qk) (show 0 ≤ (c + m - w) - R / 2 * (q + k) by
          have := mul_le_mul_of_nonneg_left e (show 0 ≤ R / 2 by linarith)
          linarith)
        have e3 : k * (c + m) = k * c + c := by linear_combination km
        linarith
  rcases le_total c (447 / 1000) with t | t
  · have m8 : 894 / 1000 ≤ m := by nlinarith
    have k9 := mul_le_mul_of_nonneg_left m8 k0
    have k1 : k ≤ 1119 / 1000 * c := by linarith
    have k2 : k ≤ 1 / 2 := by linarith
    have bb : 19 / 100 * c ^ 2 ≤ 7 / 10 * ((1 - c) * (1 - m)) := by
      have e : c ^ 2 / 2 ≤ 1 - m := by nlinarith
      have := mul_le_mul e (show 553 / 1000 ≤ 1 - c by linarith) (by norm_num) (by linarith)
      nlinarith [sq_nonneg c]
    rcases quad t with e | e | e
    · linarith
    · have x1 : k * k ≤ k * (1119 / 1000 * c) := mul_le_mul_of_nonneg_left k1 k0
      have x2 : k ^ 2 ≤ (1119 / 1000 * c) ^ 2 := pow_le_pow_left₀ k0 k1 2
      rcases hp with ⟨h', h'', h3⟩ | ⟨h', h'', h3⟩ <;> rw [h'] at w1 <;> rw [h''] at e <;> rw [h3]
      · rcases le_total k (1 / 3) with g | g
        · have := mul_nonneg w0 (sub_nonneg.mpr g); have := mul_nonneg k0 hc; linarith
        · have := mul_nonneg (sub_nonneg.mpr w1) (sub_nonneg.mpr g)
          nlinarith [mul_nonneg (sub_nonneg.mpr g) (sub_nonneg.mpr k2)]
      · rcases le_total k (3 / 20) with g | g
        · have := mul_nonneg w0 (sub_nonneg.mpr g); have := mul_nonneg k0 hc; linarith
        · have := mul_nonneg (sub_nonneg.mpr w1) (sub_nonneg.mpr g)
          nlinarith [sq_nonneg (k - 4 / 10), sq_nonneg (k - 3 / 10)]
    · rcases hp with ⟨h', h'', h3⟩ | ⟨h', h'', h3⟩ <;> rw [h'] at w1 <;> rw [h''] at e <;> rw [h3]
      · nlinarith [sq_nonneg (c - 447 / 1000)]
      · nlinarith [sq_nonneg (c - 447 / 1000)]
  · rcases lin with e | e
    · linarith
    · have : l * m ≤ (7 / 10 * ((1 - c) * (1 - m)) + lam * w) * m := by
        have e1 := mul_le_mul_of_nonneg_right e hm
        have e2 : k * (w + R / 4 - c) * m = c * (w + R / 4 - c) := by rw [← km]; ring
        rw [e2] at e1
        refine e1.trans ?_
        have m9 : m ≤ 895 / 1000 := by nlinarith
        rcases hp with ⟨h', h'', h3⟩ | ⟨h', h'', h3⟩ <;> rw [h'] at w1 <;> rw [h'', h3]
        · rcases le_total c (m / 3) with g | g
          · exfalso; nlinarith
          · have a := mul_nonneg (sub_nonneg.mpr w1) (sub_nonneg.mpr g)
            have b : c * (4 / 5 - c) ≤ (7 / 10 * ((1 - c) * (1 - m)) + 1 / 6) * m := by
              rcases le_total c (6 / 10) with y | y
              · have : 8 / 10 ≤ m := by nlinarith
                nlinarith [mul_nonneg (sub_nonneg.mpr y) (sub_nonneg.mpr t), mul_nonneg hm P]
              · rcases le_total c (4 / 5) with y' | y'
                · have : 6 / 10 ≤ m := by nlinarith
                  nlinarith [mul_nonneg (sub_nonneg.mpr y) (sub_nonneg.mpr y'), mul_nonneg hm P]
                · nlinarith [mul_nonneg hm P, mul_nonneg hc (sub_nonneg.mpr y')]
            linarith
        · have a := mul_nonneg (sub_nonneg.mpr w1) (show 0 ≤ c - 3 / 20 * m by linarith)
          have b : c * (8 / 15 - c) ≤ (7 / 10 * ((1 - c) * (1 - m)) + 3 / 100) * m := by
            rcases le_total c (8 / 15) with y | y
            · have : 84 / 100 ≤ m := by nlinarith
              nlinarith [mul_nonneg (sub_nonneg.mpr y) (sub_nonneg.mpr t), mul_nonneg hm P, mul_nonneg (sub_nonneg.mpr this) P, mul_nonneg (sub_nonneg.mpr m9) (sub_nonneg.mpr y)]
            · nlinarith [mul_nonneg hm P, mul_nonneg hc (sub_nonneg.mpr y)]
          linarith
      exact le_of_mul_le_mul_right this m0

/-- the plain kind of loss for a small free height `k` -/
theorem plain_small {c m k l : ℝ} (hc : 0 ≤ c) (hm : 0 ≤ m) (h : c ^ 2 + m ^ 2 = 1) (h0 : c = 0 → l ≤ 0) (k1 : k ≤ 1 / 2)
    (hl : c * l ≤ m * max 0 (k - m ^ 2 / (c + m))) : l ≤ (c + m - 1) ^ 2 / (2 * (c + m)) + 3 / 5 * (max 0 k) ^ 2 := by
  have hu := u_ge hc hm h
  have u0 : 0 < c + m := by linarith
  have c1 := c_le hc h
  have m1 : m ≤ 1 := c_le hm (show m ^ 2 + c ^ 2 = 1 by linarith)
  have P := mul_nonneg (sub_nonneg.mpr c1) (sub_nonneg.mpr m1)
  have b0 : 0 ≤ (c + m - 1) ^ 2 / (2 * (c + m)) := by positivity
  have x0 := le_max_left 0 k
  have x1 := le_max_right 0 k
  have x2 : max 0 k ≤ 1 / 2 := max_le (by norm_num) k1
  obtain ⟨x, hx⟩ : ∃ x, x = max 0 k := ⟨_, rfl⟩
  rw [← hx] at x0 x1 x2 ⊢
  rcases hc.lt_or_eq with c0 | c0
  swap; · have := h0 c0.symm; have := sq_nonneg x; linarith
  have mu : 0 ≤ m ^ 2 / (c + m) := by positivity
  have hl2 : c * l ≤ m * max 0 (x - m ^ 2 / (c + m)) := hl.trans (mul_le_mul_of_nonneg_left (max_le_max le_rfl (by linarith)) hm)
  rcases le_total (x - m ^ 2 / (c + m)) 0 with g | g
  · rw [max_eq_left g, mul_zero] at hl2
    have : l ≤ 0 := by by_contra n; rw [not_le] at n; have := mul_pos c0 n; linarith
    have := sq_nonneg x
    linarith
  rw [max_eq_right g] at hl2
  have e : (c + m - 1) ^ 2 / (2 * (c + m)) = (1 - c) * (1 - m) / (c + m) := by
    rw [div_eq_div_iff (by linarith) (by linarith)]; linear_combination (c + m) * h
  rw [e]
  have key : 0 ≤ c * ((1 - c) * (1 - m) + 3 / 5 * x ^ 2 * (c + m)) - m * x * (c + m) + m ^ 3 := by
    rcases le_total m (3 / 5) with t | t
    · have c8 : 8 / 10 ≤ c := by nlinarith
      -- complete the square
      have d : m ^ 2 * (c + m) ≤ 12 / 5 * c * (c * ((1 - c) * (1 - m)) + m ^ 3) := by
        have e1 : (1 - c) * (1 + c) = m ^ 2 := by linarith
        have e2 : 10 / 18 * m ^ 2 ≤ m ^ 2 / 2 * (10 / 9) := by linarith
        have e3 : m ^ 2 / 2 ≤ 1 - c := by nlinarith
        have a := mul_le_mul_of_nonneg_right e3 (sub_nonneg.mpr m1)
        have a' := mul_le_mul_of_nonneg_left a (mul_nonneg hc hc)
        have b : c + m ≤ 6 / 5 * c ^ 2 * (1 - m) + 12 / 5 * c * m := by nlinarith [mul_nonneg hm (sub_nonneg.mpr t), mul_nonneg (sub_nonneg.mpr c8) (sub_nonneg.mpr c1)]
        have := mul_le_mul_of_nonneg_left b (sq_nonneg m)
        nlinarith
      have sq := sq_nonneg (6 / 5 * c * x - m)
      have := mul_nonneg u0.le sq
      have : 0 ≤ 12 / 5 * c * (c * ((1 - c) * (1 - m) + 3 / 5 * x ^ 2 * (c + m)) - m * x * (c + m) + m ^ 3) := by nlinarith
      exact nonneg_of_mul_nonneg_right this (by linarith)
    · have a := mul_nonneg (sub_nonneg.mpr x2) (mul_nonneg u0.le (show 0 ≤ m - 3 / 5 * c * (x + 1 / 2) by
        have : c * (x + 1 / 2) ≤ 1 * 1 := mul_le_mul c1 (by linarith) (by linarith) (by norm_num)
        linarith))
      have b : 0 ≤ c * (1 - 27 / 20 * m) + (-17 / 20 + 7 / 20 * m ^ 2 + m) := by
        rcases le_total m (20 / 27) with g | g
        · have c6 : 67 / 100 ≤ c := by nlinarith
          have := mul_le_mul_of_nonneg_right c6 (show 0 ≤ 1 - 27 / 20 * m by linarith)
          nlinarith
        · have c6 : c ≤ 68 / 100 := by nlinarith
          have := mul_le_mul_of_nonneg_right c6 (show 0 ≤ 27 / 20 * m - 1 by linarith)
          nlinarith
      have b2 : 3 / 20 * c * (c + m) - 1 / 2 * m * (c + m) + m ^ 3 + c * ((1 - c) * (1 - m)) = c * (1 - 27 / 20 * m) + (-17 / 20 + 7 / 20 * m ^ 2 + m) := by
        linear_combination (-17 / 20 + m) * h
      linarith
  have : c * l ≤ c * ((1 - c) * (1 - m) / (c + m) + 3 / 5 * x ^ 2) := by
    refine hl2.trans ?_
    have e1 : c * ((1 - c) * (1 - m) / (c + m) + 3 / 5 * x ^ 2) - m * (x - m ^ 2 / (c + m))
        = (c * ((1 - c) * (1 - m) + 3 / 5 * x ^ 2 * (c + m)) - m * x * (c + m) + m ^ 3) / (c + m) := by field_simp; ring
    have := div_nonneg key u0.le
    rw [← e1] at this; linarith
  exact le_of_mul_le_mul_left this c0

/-- the loss of two plain neighbours, whatever their sides: it only needs both free heights to be at most the side -/
theorem two_plain {c m : ℝ} (hc : 0 ≤ c) (hm : 0 ≤ m) (h : c ^ 2 + m ^ 2 = 1) :
    m ^ 2 * (1 - m) + c ^ 2 * (1 - c) ≤ c * m * ((c + m - 1) + (c + m - 1) / (2 * (c + m)) + (c + m - 1) ^ 2 / (4 * (c + m))) := by
  have hu := u_ge hc hm h
  have u0 : 0 < c + m := by linarith
  obtain ⟨u, hu'⟩ : ∃ u, u = c + m := ⟨_, rfl⟩
  have cm : c * m = (u ^ 2 - 1) / 2 := by rw [hu']; linear_combination -1 / 2 * h
  have L : m ^ 2 * (1 - m) + c ^ 2 * (1 - c) = (u - 1) ^ 2 * (u + 2) / 2 := by
    have : m ^ 2 * (1 - m) + c ^ 2 * (1 - c) = (c ^ 2 + m ^ 2) - ((c + m) * (c ^ 2 + m ^ 2) - (c * m) * (c + m)) := by ring
    rw [this, h, cm, ← hu']; ring
  rw [L, cm, ← hu']
  rw [← hu'] at hu u0
  have : (u ^ 2 - 1) / 2 * (u - 1 + (u - 1) / (2 * u) + (u - 1) ^ 2 / (4 * u)) - (u - 1) ^ 2 * (u + 2) / 2 = (u - 1) ^ 4 / (8 * u) := by
    field_simp; ring
  have : 0 ≤ (u - 1) ^ 4 / (8 * u) := by positivity
  linarith
end Stanley
