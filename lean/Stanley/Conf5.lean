/- Rows with a third square above or below the middle one, and the corner case of four halves. -/
import Stanley.Side5
set_option linter.unusedVariables false
namespace Stanley

theorem right_kind {B O : Sq} {L : ℝ} (iO : O.In L) (iB : B.In L) (e : XE B O) :
    B.m * LR B O L ≤ B.c * max 0 ((1 - O.s) - B.s * B.c) ∨ B.c * LR B O L ≤ B.m * max 0 ((1 - O.s) - B.s * B.m) := by
  rcases (side_right iO e).kind with k | k
  · exact Or.inl (k.trans (mul_le_mul_of_nonneg_left (max_le_max le_rfl (by linarith [iB.top])) B.c_nonneg))
  · exact Or.inr (k.trans (mul_le_mul_of_nonneg_left (max_le_max le_rfl (by linarith [iB.bot])) B.m_nonneg))

/-- if `x * l ≤ y * max 0 r` and `r ≤ 0` then `l ≤ 0` -/
theorem neg_loss {x y l r : ℝ} (hx : 0 ≤ x) (h0 : x = 0 → l ≤ 0) (hr : r ≤ 0) (h : x * l ≤ y * max 0 r) : l ≤ 0 := by
  rw [max_eq_left hr, mul_zero] at h
  rcases hx.lt_or_eq with c0 | c0
  · by_contra n; rw [not_le] at n; have := mul_pos c0 n; linarith
  · exact h0 c0.symm

theorem sum_same {x y s a b l l' : ℝ} (hx : 0 < x) (hy : 0 ≤ y) (hs : 0 ≤ s) (y1 : y ≤ 1) (x1 : x ≤ 1) (h : x ^ 2 + y ^ 2 = 1) (h1 : x * l ≤ y * a) (h2 : x * l' ≤ y * b) (hab : a + b ≤ s * (1 - y)) :
    l + l' ≤ s * (x + y - 1) := by
  have P := mul_nonneg (sub_nonneg.mpr x1) (sub_nonneg.mpr y1)
  have a1 := mul_le_mul_of_nonneg_left hab hy
  have Q : y * (1 - y) ≤ x * (x + y - 1) := by nlinarith
  have := mul_le_mul_of_nonneg_left Q hs
  exact le_of_mul_le_mul_left (by linarith : x * (l + l') ≤ x * (s * (x + y - 1))) hx

section conf
variable {A B O D : Sq} {L : ℝ}

theorem conf0 (iA : A.In L) (iB : B.In L) (iO : O.In L) (e1 : XE A B) (e2 : XE B O) (h : 2 ≤ A.s + O.s + B.s) : A.s + B.s + O.s ≤ L := by
  have hc := B.c_nonneg; have hm := B.m_nonneg; have hu := B.unit; have b0 := B.s_pos.le
  have hu' : B.m ^ 2 + B.c ^ 2 = 1 := by linarith
  have u1 := B.u1
  have c1 := c_le hc hu; have m1 := c_le hm hu'
  have cA := (side_left iA e1).cap; have cO := (side_right iO e2).cap
  have aA := s_le_one iA; have aO := s_le_one iO
  change LL A B ≤ B.F at cA; change LR B O L ≤ B.F at cO
  suffices H : LL A B + LR B O L ≤ B.s * (B.c + B.m - 1) by
    unfold LL LR Sq.h at H; linarith
  have nn := mul_nonneg b0 (show 0 ≤ B.c + B.m - 1 by linarith)
  have sA : LL A B ≤ B.s * (B.c + B.m - 1) := by
    rcases left_kind iA iB e1 with k | k
    · have := one_loss b0 hm hc hu' (zero_c B cA) (show 1 - A.s ≤ B.s by linarith) k; rwa [add_comm B.m] at this
    · exact one_loss b0 hc hm hu (zero_m B cA) (show 1 - A.s ≤ B.s by linarith) k
  have sO : LR B O L ≤ B.s * (B.c + B.m - 1) := by
    rcases right_kind iO iB e2 with k | k
    · exact one_loss b0 hc hm hu (zero_m B cO) (show 1 - O.s ≤ B.s by linarith) k
    · have := one_loss b0 hm hc hu' (zero_c B cO) (show 1 - O.s ≤ B.s by linarith) k; rwa [add_comm B.m] at this
  have uu := mul_le_mul_of_nonneg_left u1 b0
  rcases left_kind iA iB e1 with k | k <;> rcases right_kind iO iB e2 with k' | k'
  · rcases le_total ((1 - A.s) - B.s * B.m) 0 with g | g
    · linarith [neg_loss hc (zero_c B cA) g k]
    · linarith [neg_loss hm (zero_m B cO) (show (1 - O.s) - B.s * B.c ≤ 0 by linarith) k']
  · rcases le_total ((1 - A.s) - B.s * B.m) 0 with g | g
    · linarith [neg_loss hc (zero_c B cA) g k]
    rcases le_total ((1 - O.s) - B.s * B.m) 0 with g' | g'
    · linarith [neg_loss hc (zero_c B cO) g' k']
    rw [max_eq_right g] at k; rw [max_eq_right g'] at k'
    rcases hc.lt_or_eq with c0 | c0
    · have := mul_nonneg b0 hm
      exact sum_same c0 hm b0 m1 c1 hu k k' (by linarith)
    · linarith [zero_c B cA c0.symm]
  · rcases le_total ((1 - A.s) - B.s * B.c) 0 with g | g
    · linarith [neg_loss hm (zero_m B cA) g k]
    rcases le_total ((1 - O.s) - B.s * B.c) 0 with g' | g'
    · linarith [neg_loss hm (zero_m B cO) g' k']
    rw [max_eq_right g] at k; rw [max_eq_right g'] at k'
    rcases hm.lt_or_eq with c0 | c0
    · have := mul_nonneg b0 hc
      have := sum_same c0 hc b0 c1 m1 hu' k k' (by linarith)
      rwa [add_comm B.m] at this
    · linarith [zero_m B cA c0.symm]
  · rcases le_total ((1 - A.s) - B.s * B.c) 0 with g | g
    · linarith [neg_loss hm (zero_m B cA) g k]
    · linarith [neg_loss hc (zero_c B cO) (show (1 - O.s) - B.s * B.m ≤ 0 by linarith) k']

/-- `B` lies below `D` -/
theorem conf_up (iA : A.In L) (iB : B.In L) (iO : O.In L) (iD : D.In L) (e1 : XE A B) (e2 : XE B O) (y : YE B D)
    (h : 2 ≤ A.s + O.s + B.s + D.s) (hA : 1 - A.s ≤ B.s) (hO : 1 - O.s ≤ B.s) : A.s + B.s + O.s ≤ L + B.b / 2 + (1 - B.s - D.s) / 2 := by
  have hc := B.c_nonneg; have hm := B.m_nonneg; have hu := B.unit; have b0 := B.s_pos.le
  have hu' : B.m ^ 2 + B.c ^ 2 = 1 := by linarith
  have u1 := B.u1
  have u0 : 0 < B.c + B.m := by linarith
  have c1 := c_le hc hu; have m1 := c_le hm hu'
  have cA := (side_left iA e1).cap; have cO := (side_right iO e2).cap
  change LL A B ≤ B.F at cA; change LR B O L ≤ B.F at cO
  have dy := Y2 iB iD y
  have by' := below iD y
  have bb := Stanley.b0 B
  suffices H : LL A B + LR B O L ≤ B.s * (B.c + B.m - 1) + B.b / 2 + (1 - B.s - D.s) / 2 by
    unfold LL LR Sq.h at H; linarith
  have nn := mul_nonneg b0 (show 0 ≤ B.c + B.m - 1 by linarith)
  have sA : LL A B ≤ B.s * (B.c + B.m - 1) := by
    rcases left_kind iA iB e1 with k | k
    · have := one_loss b0 hm hc hu' (zero_c B cA) hA k; rwa [add_comm B.m] at this
    · exact one_loss b0 hc hm hu (zero_m B cA) hA k
  have sO : LR B O L ≤ B.s * (B.c + B.m - 1) := by
    rcases right_kind iO iB e2 with k | k
    · exact one_loss b0 hc hm hu (zero_m B cO) hO k
    · have := one_loss b0 hm hc hu' (zero_c B cO) hO k; rwa [add_comm B.m] at this
  -- both neighbours at different heights: two plain losses
  have two : ∀ l l' : ℝ, l ≤ B.F → l' ≤ B.F → l ≤ B.s * (B.c + B.m - 1) → l' ≤ B.s * (B.c + B.m - 1) → B.c * l ≤ B.m * (B.s * (1 - B.m)) → B.m * l' ≤ B.c * (B.s * (1 - B.c)) →
      l + l' ≤ B.s * (B.c + B.m - 1) + B.b / 2 + (1 - B.s - D.s) / 2 := by
    intro l l' f f' g g' k k'
    rcases hc.lt_or_eq with c0 | c0
    swap; · linarith [zero_c B f c0.symm]
    rcases hm.lt_or_eq with m0 | m0
    swap; · linarith [zero_m B f' m0.symm]
    have T := mul_le_mul_of_nonneg_left (two_plain hc hm hu) b0
    have a1 := mul_le_mul_of_nonneg_left k hm
    have a2 := mul_le_mul_of_nonneg_left k' hc
    have cm : 0 < B.c * B.m := mul_pos c0 m0
    have : B.c * B.m * (l + l') ≤ B.c * B.m * (B.s * ((B.c + B.m - 1) + (B.c + B.m - 1) / (2 * (B.c + B.m)) + (B.c + B.m - 1) ^ 2 / (4 * (B.c + B.m)))) := by linarith
    have := le_of_mul_le_mul_left this cm
    have hh : B.g + B.h = B.s + B.s * ((B.c + B.m - 1) ^ 2 / (2 * (B.c + B.m))) := by unfold Sq.g Sq.h; field_simp; ring
    have hb : B.b = B.s * ((B.c + B.m - 1) / (B.c + B.m)) := by rw [b_eq]; field_simp
    have hf := iB.bot
    have hh2 : B.h = B.s * (B.c + B.m) / 2 := rfl
    have e : B.s * ((B.c + B.m - 1) + (B.c + B.m - 1) / (2 * (B.c + B.m)) + (B.c + B.m - 1) ^ 2 / (4 * (B.c + B.m)))
        = B.s * (B.c + B.m - 1) + B.b / 2 + B.s * ((B.c + B.m - 1) ^ 2 / (2 * (B.c + B.m))) / 2 := by rw [hb]; field_simp; ring
    rw [e] at this
    linarith
  -- the confined kinds
  obtain ⟨i, hi⟩ : ∃ i, i = 1 / (B.c + B.m) := ⟨_, rfl⟩
  have iu : i * (B.c + B.m) = 1 := by rw [hi]; field_simp
  have i0 : 0 ≤ i := by rw [hi]; positivity
  have g1 : B.g = B.s * i / 2 := by unfold Sq.g; rw [hi]; ring
  have eg : B.s * (B.c - B.m) / 2 - B.g = -(B.s * (B.m ^ 2 * i)) := by rw [g1]; linear_combination (B.s * i / 2) * hu - B.s / 2 * (B.c - B.m) * iu
  have eg' : -(B.s * (B.c - B.m) / 2) - B.g = -(B.s * (B.c ^ 2 * i)) := by rw [g1]; linear_combination (B.s * i / 2) * hu + B.s / 2 * (B.c - B.m) * iu
  have n1 := mul_nonneg b0 (mul_nonneg (sq_nonneg B.m) i0)
  have n2 := mul_nonneg b0 (mul_nonneg (sq_nonneg B.c) i0)
  have PB := mul_nonneg b0 hm; have PC := mul_nonneg b0 hc
  have mA : max 0 ((1 - A.s) - B.s * B.m) ≤ B.s * (1 - B.m) := max_le (mul_nonneg b0 (by linarith)) (by linarith)
  have mA' : max 0 ((1 - A.s) - B.s * B.c) ≤ B.s * (1 - B.c) := max_le (mul_nonneg b0 (by linarith)) (by linarith)
  have mO : max 0 ((1 - O.s) - B.s * B.m) ≤ B.s * (1 - B.m) := max_le (mul_nonneg b0 (by linarith)) (by linarith)
  have mO' : max 0 ((1 - O.s) - B.s * B.c) ≤ B.s * (1 - B.c) := max_le (mul_nonneg b0 (by linarith)) (by linarith)
  rcases (side_left iA e1).kind with k | k <;> rcases (side_right iO e2).kind with k' | k'
  · exact two _ _ cA cO sA sO ((k.trans (mul_le_mul_of_nonneg_left (max_le_max le_rfl (by linarith [iB.top])) hm)).trans (mul_le_mul_of_nonneg_left mA hm))
      ((k'.trans (mul_le_mul_of_nonneg_left (max_le_max le_rfl (by linarith [iB.top])) hc)).trans (mul_le_mul_of_nonneg_left mO' hc))
  · -- same coefficient `m / c`
    have k1 : B.c * LL A B ≤ B.m * max 0 ((1 - A.s - D.s) - B.s * (B.m ^ 2 * i)) := k.trans (mul_le_mul_of_nonneg_left (max_le_max le_rfl (by linarith)) hm)
    have k2 : B.c * LR B O L ≤ B.m * max 0 ((1 - O.s) - B.s * B.m) := k'.trans (mul_le_mul_of_nonneg_left (max_le_max le_rfl (by linarith [iB.bot])) hm)
    rcases le_total ((1 - A.s - D.s) - B.s * (B.m ^ 2 * i)) 0 with g | g
    · linarith [neg_loss hc (zero_c B cA) g k1]
    rcases le_total ((1 - O.s) - B.s * B.m) 0 with g' | g'
    · linarith [neg_loss hc (zero_c B cO) g' k2]
    rw [max_eq_right g] at k1; rw [max_eq_right g'] at k2
    rcases hc.lt_or_eq with c0 | c0
    · linarith [sum_same c0 hm b0 m1 c1 hu k1 k2 (by linarith)]
    · linarith [zero_c B cA c0.symm]
  · have k1 : B.m * LL A B ≤ B.c * max 0 ((1 - A.s) - B.s * B.c) := k.trans (mul_le_mul_of_nonneg_left (max_le_max le_rfl (by linarith [iB.bot])) hc)
    have k2 : B.m * LR B O L ≤ B.c * max 0 ((1 - O.s - D.s) - B.s * (B.c ^ 2 * i)) := k'.trans (mul_le_mul_of_nonneg_left (max_le_max le_rfl (by linarith)) hc)
    rcases le_total ((1 - A.s) - B.s * B.c) 0 with g | g
    · linarith [neg_loss hm (zero_m B cA) g k1]
    rcases le_total ((1 - O.s - D.s) - B.s * (B.c ^ 2 * i)) 0 with g' | g'
    · linarith [neg_loss hm (zero_m B cO) g' k2]
    rw [max_eq_right g] at k1; rw [max_eq_right g'] at k2
    rcases hm.lt_or_eq with c0 | c0
    · linarith [sum_same c0 hc b0 c1 m1 hu' k1 k2 (by linarith)]
    · linarith [zero_m B cA c0.symm]
  · have := two _ _ cO cA sO sA ((k'.trans (mul_le_mul_of_nonneg_left (max_le_max le_rfl (by linarith [iB.bot])) hm)).trans (mul_le_mul_of_nonneg_left mO hm))
      ((k.trans (mul_le_mul_of_nonneg_left (max_le_max le_rfl (by linarith [iB.bot])) hc)).trans (mul_le_mul_of_nonneg_left mA' hc))
    linarith

theorem conf_dn (iA : A.In L) (iB : B.In L) (iO : O.In L) (iD : D.In L) (e1 : XE A B) (e2 : XE B O) (y : YE D B)
    (h : 2 ≤ A.s + O.s + B.s + D.s) (hA : 1 - A.s ≤ B.s) (hO : 1 - O.s ≤ B.s) : A.s + B.s + O.s ≤ L + B.b / 2 + (1 - B.s - D.s) / 2 := by
  have := conf_up (In.fy iA) (In.fy iB) (In.fy iO) (In.fy iD) e1.fy e2.fy y.fy h hA hO
  rw [b_fy] at this; exact this
end conf

/-- **four squares near 1/2, one pair crossing** -/
theorem corner {A B C D O : Sq} {L : ℝ} (iA : A.In L) (iB : B.In L) (iC : C.In L) (iD : D.In L) (iO : O.In L)
    (y1 : YE A B) (y2 : YE C D) (x1 : XE A C) (x2 : XE B D) (x3 : XE B C) (x4 : XE C O) (x5 : XE D O)
    (h1 : 2 - A.s - B.s - C.s - D.s ≤ 4 / 25 * C.s) (h2 : 1 - B.s ≤ C.s) (h3 : 1 - A.s - D.s ≤ 1 / 2 * C.s) (h4 : 1 - A.s - B.s ≤ 2 / 5 * D.s)
    (h5 : 1 - A.s - B.s ≤ 2 / 5 * C.s) (h6 : A.s ≤ 6 / 5 * C.s) (h7 : B.s ≤ 6 / 5 * D.s) (h8 : 1 - O.s ≤ C.s) (h9 : 2 ≤ B.s + C.s + D.s + O.s) :
    A.s + B.s + C.s + D.s + O.s ≤ L + 1 := by
  have c0 := C.s_pos; have d0 := D.s_pos
  have p1 := Y2 iA iB y1; have p2 := Y2 iC iD y2
  have r1 := comb (A := A) (B := C) (O := O) (L := L) (p := -(C.b / 2) + 1 / 3 * (1 - A.s - B.s) + 3 / 5 * (max 0 (1 - A.s - D.s)) ^ 2 / C.s)
    (by have := lT iA iC iB iD x1 y1 y2 (Or.inl ⟨rfl, rfl, rfl⟩) h6 (by linarith) (by linarith); linarith)
    (r := C.b / 2) (by have := (side_right iO x4).cap; rw [F_half] at this; exact this)
  have r2 : B.s + D.s + O.s ≤ L + 1 / 3 * (1 - A.s - B.s) := by
    have k := lT (In.fy iB) (In.fy iD) (In.fy iA) (In.fy iC) x2.fy y1.fy y2.fy (Or.inl ⟨rfl, rfl, rfl⟩) (show B.s ≤ 6 / 5 * D.s from h7) (show 1 - B.s - A.s ≤ 1 / 2 * D.s by linarith)
      (show 1 - B.s - C.s ≤ D.s / 2 by linarith)
    rw [LL_fy, q_fy, b_fy] at k
    have e : max 0 (1 - B.fy.s - C.fy.s) = 0 := max_eq_left (by show 1 - B.s - C.s ≤ 0; linarith)
    rw [e] at k
    have := comb (A := B) (B := D) (O := O) (L := L) (p := -(D.b / 2) + 1 / 3 * (1 - A.s - B.s)) (by
        change LL B D ≤ D.q - D.b / 2 + 1 / 3 * (1 - B.s - A.s) + 3 / 5 * (0:ℝ) ^ 2 / D.s at k
        norm_num at k ⊢; linarith) (r := D.b / 2) (by have := (side_right iO x5).cap; rw [F_half] at this; exact this)
    linarith
  have r3 := conf_up iB iC iO iD x3 x4 y2 (by linarith) h2 h8
  rcases le_total (1 - A.s - D.s) 0 with g | g
  · rw [max_eq_left g] at r1
    norm_num at r1; linarith
  rw [max_eq_right g] at r1
  by_contra T; rw [not_le] at T
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = B.s + C.s - 1 := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p, p = 2 - A.s - B.s - C.s - D.s := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = 1 - A.s - B.s := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = 1 - C.s - D.s := ⟨_, rfl⟩
  have k : 1 - A.s - D.s = δ + p := by rw [hδ, hp]; ring
  rw [k] at r1
  have δ0 : 0 ≤ δ := by linarith
  have w0 : 0 ≤ w := by linarith
  have z0 : 0 ≤ z := by linarith
  have pz : p = w + z := by linarith
  -- `C.s * (p - 2 w / 3) < 3/5 (δ + p)²`
  have m1 : C.s * (p - 2 / 3 * w) < 3 / 5 * (δ + p) ^ 2 := by
    have : p - 2 / 3 * w < 3 / 5 * (δ + p) ^ 2 / C.s := by linarith
    rw [lt_div_iff₀ c0] at this; linarith
  have m3 : p ^ 2 ≤ 4 / 25 * (C.s * p) := by nlinarith
  have m2 : 3 / 2 * δ ^ 2 ≤ C.s * z := by
    rcases δ0.lt_or_eq with d | d
    · have t := tyd iC iD (t := δ / C.s) (div_pos d c0) y2
      have e1 : (1 - C.s - D.s) / (δ / C.s) = C.s * z / δ := by rw [← hz]; field_simp
      have e2 : δ / C.s / 2 * C.s = δ / 2 := by field_simp
      rw [e1, e2] at t
      have : 3 / 2 * δ ≤ C.s * z / δ := by linarith
      rw [le_div_iff₀ d] at this; linarith
    · rw [← d]; have := mul_nonneg c0.le z0; linarith
  have m4 : (δ + p) ^ 2 ≤ 2 * δ ^ 2 + 2 * p ^ 2 := by nlinarith [sq_nonneg (δ - p)]
  rw [pz] at m1 m3 m4
  have := mul_nonneg c0.le z0; have := mul_nonneg c0.le w0
  nlinarith
end Stanley
