/- The row lemma. -/
import Stanley.Row
set_option linter.unusedVariables false
namespace Stanley

/-- the losses of two stacked squares on the right of `B` -/
theorem right_pair2 {B C D : Sq} {L : ℝ} (iB : B.In L) (iC : C.In L) (iD : D.In L) (e2 : XE B C) (e3 : XE B D) (e4 : YE C D)
    (hc : C.s ≤ 1293 / 1000 * B.s) (hd : D.s ≤ 1293 / 1000 * B.s) :
    (C.s + B.h - (L - B.x)) + (D.s + B.h - (L - B.x)) ≤ B.s * (B.c + B.m - 1) + (1 - C.s - D.s) := by
  have f3 := Y2 iC iD e4
  have hu := B.u1
  have b0 := B.s_pos
  have cs := s_le_one iC
  have c0 : B.c = 0 → B.F ≤ 0 := by intro z; have := F_eq B; rw [z] at this; have := B.m_nonneg; have := B.unit; rw [z] at this hu; nlinarith
  have m0 : B.m = 0 → B.F ≤ 0 := by intro z; have := F_eq B; rw [z] at this hu; nlinarith
  obtain ⟨w, hw⟩ : ∃ w, w = 1 - C.s - D.s := ⟨_, rfl⟩
  have w0 : 0 ≤ w := by linarith
  have sC := side_right iC e2
  have sD := side_right iD e3
  have F1 := F_le B
  have F2 := F_quot B
  have F0 := F_nonneg B
  rcases le_total w (3 / 10 * B.s) with q | q
  swap
  · linarith [sC.cap, sD.cap]
  have rD := right_upper iB iC iD e3 e4 hd (by linarith) (by linarith)
  have rC := right_upper (L := L) (In.fy iB) (In.fy iD) (In.fy iC) e2.fy e4.fy hc (by show 0 ≤ 1 - D.s - C.s; linarith) (by show 1 - D.s - C.s ≤ 3 / 10 * B.s; linarith)
  have eh : B.fy.h = B.h := by unfold Sq.h Sq.fy; simp only; ring
  rw [eh] at rC
  simp only [Sq.fy] at rC
  rcases rD with rD | rD
  · linarith [sC.cap]
  rcases rC with rC | rC
  · linarith [sD.cap]
  obtain ⟨y, hy⟩ : ∃ y, y = B.y - B.s * (B.c - B.m) / 2 := ⟨_, rfl⟩
  rw [← hy] at rD
  rw [show 1 - C.s - (1 - B.y - B.s * (B.m - B.c) / 2) = y - C.s by rw [hy]; ring] at rC
  rcases le_total (1 - D.s - y) 0 with g | g
  · rw [max_eq_left g, mul_zero] at rD
    rcases B.c_nonneg.lt_or_eq with cp | cp
    · have : D.s + B.h - (L - B.x) ≤ 0 := by by_contra n; rw [not_le] at n; have := mul_pos cp n; linarith
      linarith [sC.cap]
    · have := c0 cp.symm; linarith [sC.cap, sD.cap]
  rcases le_total (y - C.s) 0 with g' | g'
  · rw [max_eq_left g', mul_zero] at rC
    rcases B.m_nonneg.lt_or_eq with cp | cp
    · have : C.s + B.h - (L - B.x) ≤ 0 := by by_contra n; rw [not_le] at n; have := mul_pos cp n; linarith
      linarith [sD.cap]
    · have := m0 cp.symm; linarith [sC.cap, sD.cap]
  rw [max_eq_right g] at rD
  rw [max_eq_right g'] at rC
  rcases le_total B.m B.c with k | k
  · have := cancel (by linarith : 0 < B.c) B.m_nonneg k g rD
    linarith [sC.cap]
  · have := cancel (by linarith : 0 < B.m) B.c_nonneg k g' rC
    linarith [sD.cap]

/-- two stacked squares on each side of `O` -/
theorem two_two2 {O A B C D : Sq} {L : ℝ} (iO : O.In L) (iA : A.In L) (iB : B.In L) (iC : C.In L) (iD : D.In L) (hA : A.s ≤ 1293 / 1000 * O.s) (hB : B.s ≤ 1293 / 1000 * O.s) (hC : C.s ≤ 1293 / 1000 * O.s) (hD : D.s ≤ 1293 / 1000 * O.s)
    (a : XE A O) (b : XE B O) (c : XE O C) (d : XE O D) (y1 : YE A B) (y2 : YE C D) : A.s + B.s + C.s + D.s + O.s ≤ L + 1 := by
  have r := right_pair2 iO iC iD c d y2 hC hD
  have l := right_pair2 (In.fx iO) (In.fx iA) (In.fx iB) (a.fx L) (b.fx L) (y1.fx L) hA hB
  have e1 : (O.fx L).h = O.h := by unfold Sq.h Sq.fx; simp only; ring
  rw [e1] at l
  simp only [Sq.fx] at l
  have hh : O.h = O.s * (O.c + O.m) / 2 := rfl
  linarith

/-- the upper of two stacked squares on the right of `B`; only the upper one has to be joined to `B` -/
theorem right_upper3 {B C D : Sq} {L : ℝ} (iB : B.In L) (iC : C.In L) (iD : D.In L) (h : XE B D) (hy : YE C D)
    :
    (∃ q : ℝ, 0 ≤ q ∧ B.s * rho B.c B.m (-q) / 2 + q * (B.s * (B.c + B.m) / 2 - (1 - C.s - D.s) - D.s / 4) ≤ L - B.x - D.s ∧
      B.s * rho B.c B.m (-q) / 2 + q * (B.s * (B.c + B.m) / 2 - (1 - C.s - D.s)) - D.s * q ^ 2 / 2 ≤ L - B.x - D.s) ∨
      B.c * (D.s + B.h - (L - B.x)) ≤ B.m * max 0 (1 - D.s - (B.y - B.s * (B.c - B.m) / 2)) := by
  obtain ⟨z, hz⟩ := h.2
  rcases le_total 0 z with g | g
  · right
    have k := end_full D z
    rw [abs_of_nonneg g] at k
    have p := mul_le_mul_of_nonneg_left iD.top g
    have := iD.right; have w1 := h.1; have := D.gh
    have lc := loss_core (V := L - B.x - D.s) (off := 1 - D.s - B.y) (c := B.m) (m := B.c) B.s_pos.le B.m_nonneg B.c_nonneg (by linarith [B.unit]) g
      (by rw [rho_swap]; unfold Sq.h at *; linarith) (by rw [add_comm]; unfold Sq.g Sq.h at *; linarith)
    unfold Sq.h
    convert lc using 2 <;> ring_nf
  · left
    have g' := neg_nonneg.mpr g
    have yD : C.s + D.g ≤ D.y := by
      have := hy.1; have := C.gh; have := iC.bot
      rw [g_sw, g_sw] at *; simp only [Sq.sw] at *; unfold Sq.h at *; linarith
    have p := mul_le_mul_of_nonneg_left yD g'
    have t := mul_le_mul_of_nonneg_left iB.top g'
    have k1 := end_core D z
    have k2 := mul_le_mul_of_nonneg_left (Ke2 D.c_nonneg D.m_nonneg D.unit z) D.s_pos.le
    have e : D.s * Ke D.c D.m z = D.s * (D.c + D.m + rho D.c D.m z) / 2 + |z| * D.g := by unfold Ke Sq.g; ring
    rw [e] at k2
    rw [abs_of_nonpos g] at k1 k2
    have := iD.right
    exact ⟨-z, g', by rw [neg_neg]; linarith, by rw [neg_neg]; linarith⟩

theorem tri_poly {c m : ℝ} (hc : 0 ≤ c) (hm : 0 ≤ m) (h : c ^ 2 + m ^ 2 = 1) :
    3 / 4 * m * c + 3 / 4 * m ^ 2 - m ^ 3 ≤ c - c ^ 2 - c * m + 2 * m - 2 * m ^ 3 := by
  have hu := u_ge hc hm h
  have c1 := c_le hc h
  have m1 : m ≤ 1 := c_le hm (show m ^ 2 + c ^ 2 = 1 by linarith)
  -- `c (1 - c) - 7/4 c m + 2 m - 3/4 m² - m³ ≥ 0`
  suffices H : 0 ≤ c * (1 - 7 / 4 * m) + (2 * m - 1 + m ^ 2 / 4 - m ^ 3) by
    have : c - c ^ 2 = c - 1 + m ^ 2 := by linarith
    linarith
  rcases le_total m (4 / 7) with g | g
  · have c8 : 82 / 100 ≤ c := by nlinarith
    have e : 1 - 11 / 20 * m ^ 2 ≤ c := by nlinarith
    have a := mul_le_mul_of_nonneg_right e (show 0 ≤ 1 - 7 / 4 * m by linarith)
    have b : 0 ≤ m * (1 / 4 - 3 / 10 * m - 3 / 80 * m ^ 2) := mul_nonneg hm (by nlinarith)
    linarith
  · have e : c ≤ (1 - 4 / 5 * m) * (5 / 3) := by nlinarith [sq_nonneg (c - 3 / 5), sq_nonneg (m - 4 / 5)]
    have a := mul_le_mul_of_nonneg_right e (show 0 ≤ 7 / 4 * m - 1 by linarith)
    have b : 0 ≤ (1 - m) * (m ^ 2 - 19 / 12 * m + 2 / 3) := mul_nonneg (by linarith) (by nlinarith [sq_nonneg (m - 19 / 24)])
    linarith

set_option maxHeartbeats 1000000 in
/-- **The row lemma.** `w = 1 - A - U` and `p = 1 - B - D` are the free heights of the two columns. -/
theorem row_free {A B O U D : Sq} {L : ℝ} (iA : A.In L) (iB : B.In L) (iO : O.In L) (iU : U.In L) (iD : D.In L)
    (e1 : XE A B) (e2 : XE B O) (y1 : YE A U) (y2 : YE B D)
    (hA : A.s ≤ 2 * B.s - (1 - A.s - U.s)) (hr : 1 - O.s ≤ B.s - (1 - A.s - U.s)) (hk : (1 - A.s - D.s) + (1 - O.s) ≤ B.s)
    (hk2 : 1 - A.s - D.s ≤ 3 / 4 * B.s ∨ 3 / 10 * B.s ≤ 1 - B.s - D.s) :
    A.s + B.s + O.s ≤ L + ((1 - A.s - U.s) + (1 - B.s - D.s)) / 2 := by
  have w0 := Y2 iA iU y1
  have p0 := Y2 iB iD y2
  have o1 := s_le_one iO
  obtain ⟨w, hw⟩ : ∃ w, w = 1 - A.s - U.s := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p, p = 1 - B.s - D.s := ⟨_, rfl⟩
  rw [← hw] at hA hr ⊢; rw [← hp] at hk2 ⊢
  have hc := B.c_nonneg; have hm := B.m_nonneg; have hu := B.unit; have b0 := B.s_pos
  have hu' : B.m ^ 2 + B.c ^ 2 = 1 := by linarith
  have u1 := B.u1
  have c1 := c_le hc hu
  have m1 := c_le hm hu'
  have F0 := F_eq B
  have F1 := F_quot B
  have hh : B.h = B.s * (B.c + B.m) / 2 := rfl
  have nn := mul_nonneg b0.le (show 0 ≤ B.c + B.m - 1 by linarith)
  have P := mul_nonneg (sub_nonneg.mpr m1) (sub_nonneg.mpr c1)
  have sO := side_right iO e2
  have capA := (side_left iA e1).cap
  obtain ⟨lo, hlo⟩ : ∃ lo, lo = O.s + B.h - (L - B.x) := ⟨_, rfl⟩
  obtain ⟨la, hla⟩ : ∃ la, la = A.s + B.h - B.x := ⟨_, rfl⟩
  have capO := sO.cap
  rw [← hlo] at capO; rw [← hla] at capA
  have kO : B.m * lo ≤ B.c * max 0 ((1 - O.s) - B.s * B.c) ∨ B.c * lo ≤ B.m * max 0 ((1 - O.s) - B.s * B.m) := by
    rcases sO.kind with k | k <;> rw [← hlo] at k
    · exact Or.inl (k.trans (mul_le_mul_of_nonneg_left (max_le_max le_rfl (by linarith [iB.top])) hc))
    · exact Or.inr (k.trans (mul_le_mul_of_nonneg_left (max_le_max le_rfl (by linarith [iB.bot])) hm))
  have zc : ∀ l, l ≤ B.F → B.c = 0 → l ≤ 0 := fun l h z => h.trans (by rw [z] at F0 u1; nlinarith)
  have zm : ∀ l, l ≤ B.F → B.m = 0 → l ≤ 0 := fun l h z => h.trans (by rw [z] at F0 u1; nlinarith)
  have lo1 : lo ≤ B.s * (B.c + B.m - 1) := by
    rcases kO with k | k
    · exact one_loss b0.le hc hm hu (zm lo capO) (by linarith) k
    · have := one_loss b0.le hm hc hu' (zc lo capO) (show 1 - O.s ≤ B.s by linarith) k
      rwa [add_comm B.m] at this
  suffices H : la + lo ≤ B.s * (B.c + B.m - 1) + (w + p) / 2 by linarith
  have k := right_upper3 (L := L) (B := (B.fx L).fy) (C := (U.fx L).fy) (D := (A.fx L).fy) (In.fy (In.fx iB)) (In.fy (In.fx iU)) (In.fy (In.fx iA))
    (e1.fx L).fy ((y1.fx L).fy)
  have eh : ((B.fx L).fy).h = B.h := by unfold Sq.h Sq.fy Sq.fx; simp only
  rw [eh] at k
  simp only [Sq.fy, Sq.fx] at k
  rcases k with ⟨q, q0, h1, h2⟩ | k
  · -- `A` ends at `U`
    rw [show 1 - U.s - A.s = w by rw [hw]; ring, show L - (L - B.x) - A.s = B.x - A.s by ring] at h1 h2
    rcases le_total (B.s / 2) w with g | g
    · have : lo ≤ B.s * (B.c + B.m - 1) / 2 := by
        rcases kO with k | k
        · exact one_half b0.le hc hm hu (zm lo capO) (by linarith) k
        · have := one_half b0.le hm hc hu' (zc lo capO) (show 1 - O.s ≤ B.s / 2 by linarith) k
          rwa [add_comm B.m] at this
      linarith
    · have key := cap_core (c := B.c) (m := B.m) (A := A.s / B.s) (w := w / B.s) (r := (1 - O.s) / B.s) (q := q) (V := (B.x - A.s) / B.s) (lo := lo / B.s)
        hc hm hu (div_nonneg (by linarith) b0.le) (by rw [div_le_iff₀ b0]; linarith)
        (by rw [show 2 - w / B.s = (2 * B.s - w) / B.s by field_simp]; exact div_le_div_of_nonneg_right hA b0.le)
        (by rw [show 1 - w / B.s = (B.s - w) / B.s by field_simp]; exact div_le_div_of_nonneg_right hr b0.le) q0
        (by have := div_le_div_of_nonneg_right h1 b0.le
            refine le_trans (le_of_eq ?_) this
            field_simp)
        (by have := div_le_div_of_nonneg_right h2 b0.le
            refine le_trans (le_of_eq ?_) this
            field_simp)
        (by rw [div_mul_eq_mul_div, div_le_iff₀ b0]
            have := mul_le_mul_of_nonneg_right capO (show 0 ≤ B.c + B.m by linarith)
            linarith)
        (by have e : ∀ t : ℝ, max 0 ((1 - O.s) / B.s - t) = max 0 ((1 - O.s) - B.s * t) / B.s := by
              intro t
              rw [show (1 - O.s) / B.s - t = ((1 - O.s) - B.s * t) / B.s by field_simp]
              rcases le_total 0 ((1 - O.s) - B.s * t) with g | g
              · rw [max_eq_right g, max_eq_right (div_nonneg g b0.le)]
              · rw [max_eq_left g, max_eq_left (div_nonpos_of_nonpos_of_nonneg g b0.le), zero_div]
            rw [e, e]
            rcases kO with k | k
            · left; have := div_le_div_of_nonneg_right k b0.le
              rw [mul_div_assoc, mul_div_assoc] at this; exact this
            · right; have := div_le_div_of_nonneg_right k b0.le
              rw [mul_div_assoc, mul_div_assoc] at this; exact this)
      have := mul_le_mul_of_nonneg_left key b0.le
      have e1 : B.s * ((B.c + B.m) / 2 - (B.x - A.s) / B.s + lo / B.s) = B.s * (B.c + B.m) / 2 - (B.x - A.s) + lo := by field_simp
      have e2 : B.s * (B.c + B.m - 1 + w / B.s / 2) = B.s * (B.c + B.m - 1) + w / 2 := by field_simp
      rw [e1, e2] at this
      linarith
  · have by' := below iD y2
    have u0 : 0 < B.c + B.m := by linarith
    obtain ⟨i, hi⟩ : ∃ i, i = 1 / (B.c + B.m) := ⟨_, rfl⟩
    have iu : i * (B.c + B.m) = 1 := by rw [hi]; field_simp
    have i0 : 0 ≤ i := by rw [hi]; positivity
    have g1 : B.g = B.s * i / 2 := by unfold Sq.g; rw [hi]; ring
    have eg : B.s * (B.c - B.m) / 2 - B.g = -(B.s * (B.m ^ 2 * i)) := by
      rw [g1]; linear_combination (B.s * i / 2) * hu - B.s / 2 * (B.c - B.m) * iu
    have kA : B.c * la ≤ B.m * max 0 ((1 - A.s - D.s) - B.s * (B.m ^ 2 * i)) := by
      rw [hla, show A.s + B.h - B.x = A.s + B.h - (L - (L - B.x)) by ring]
      refine k.trans (mul_le_mul_of_nonneg_left (max_le_max le_rfl ?_) hm)
      linarith
    have mi : 0 ≤ B.m ^ 2 * i := mul_nonneg (sq_nonneg _) i0
    -- `A` alone
    have la1 : la ≤ B.s * (B.c + B.m - 1) + p / 2 := by
      rcases hk2 with g | g
      swap; · linarith
      rcases hc.lt_or_eq with c0 | c0
      swap; · linarith [zc la capA c0.symm]
      have e : max 0 ((1 - A.s - D.s) - B.s * (B.m ^ 2 * i)) ≤ max 0 (B.s * (3 / 4 - B.m ^ 2 * i)) := max_le_max le_rfl (by linarith)
      have k := kA.trans (mul_le_mul_of_nonneg_left e hm)
      have Q : B.m * (3 / 4 - B.m ^ 2 * i) ≤ B.c * (B.c + B.m - 1) := by
        have : B.m * (3 / 4 - B.m ^ 2 * i) * (B.c + B.m) ≤ B.c * (B.c + B.m - 1) * (B.c + B.m) := by
          have e1 : B.m * (3 / 4 - B.m ^ 2 * i) * (B.c + B.m) = 3 / 4 * B.m * B.c + 3 / 4 * B.m ^ 2 - B.m ^ 3 := by linear_combination -B.m ^ 3 * iu
          have e2 : B.c * (B.c + B.m - 1) * (B.c + B.m) = B.c - B.c ^ 2 - B.c * B.m + 2 * B.m - 2 * B.m ^ 3 := by linear_combination (B.c + 2 * B.m) * hu
          rw [e1, e2]
          exact tri_poly hc hm hu
        exact le_of_mul_le_mul_right this u0
      have : B.c * la ≤ B.c * (B.s * (B.c + B.m - 1)) := by
        rcases le_total (B.s * (3 / 4 - B.m ^ 2 * i)) 0 with g | g
        · rw [max_eq_left g, mul_zero] at k; have := mul_nonneg hc nn; linarith
        · rw [max_eq_right g] at k; have := mul_le_mul_of_nonneg_left Q b0.le; linarith
      have := le_of_mul_le_mul_left this c0
      linarith
    rcases le_total la 0 with z | z
    · linarith
    rcases le_total lo 0 with z' | z'
    · linarith
    rcases le_total ((1 - A.s - D.s) - B.s * (B.m ^ 2 * i)) 0 with g | g
    · rw [max_eq_left g, mul_zero] at kA
      rcases hc.lt_or_eq with c0 | c0
      · have : la ≤ 0 := by by_contra n; rw [not_le] at n; have := mul_pos c0 n; linarith
        linarith
      · linarith [zc la capA c0.symm]
    rw [max_eq_right g] at kA
    rcases kO with k | k
    · rcases le_total ((1 - O.s) - B.s * B.c) 0 with g' | g'
      · rw [max_eq_left g', mul_zero] at k
        rcases hm.lt_or_eq with c0 | c0
        · have : lo ≤ 0 := by by_contra n; rw [not_le] at n; have := mul_pos c0 n; linarith
          linarith
        · linarith [zm lo capO c0.symm]
      · -- impossible: the two free heights would exceed the side
        have E : 1 ≤ B.c + B.m ^ 2 * i := by
          have e1 : (B.c + B.m ^ 2 * i) * (B.c + B.m) = 1 + B.c * B.m := by linear_combination hu + B.m ^ 2 * iu
          refine le_of_mul_le_mul_right ?_ u0
          rw [e1]; linarith
        have := mul_le_mul_of_nonneg_left E b0.le
        have x1 : (1 - A.s - D.s) - B.s * (B.m ^ 2 * i) = 0 := by linarith
        rw [x1, mul_zero] at kA
        rcases hc.lt_or_eq with c0 | c0
        · have : la ≤ 0 := by by_contra n; rw [not_le] at n; have := mul_pos c0 n; linarith
          linarith
        · linarith [zc la capA c0.symm]
    · rcases le_total ((1 - O.s) - B.s * B.m) 0 with g' | g'
      · rw [max_eq_left g', mul_zero] at k
        rcases hc.lt_or_eq with c0 | c0
        · have : lo ≤ 0 := by by_contra n; rw [not_le] at n; have := mul_pos c0 n; linarith
          linarith
        · linarith [zc lo capO c0.symm]
      · rw [max_eq_right g'] at k
        rcases hc.lt_or_eq with c0 | c0
        swap; · linarith [zc lo capO c0.symm]
        have a1 := mul_le_mul_of_nonneg_left (show (1 - A.s - D.s) + (1 - O.s) - B.s * B.m - B.s * (B.m ^ 2 * i) ≤ B.s * (1 - B.m) by
          have := mul_nonneg b0.le mi; linarith) hm
        have Q : B.m * (1 - B.m) ≤ B.c * (B.c + B.m - 1) := by nlinarith
        have := mul_le_mul_of_nonneg_left Q b0.le
        have : B.c * (la + lo) ≤ B.c * (B.s * (B.c + B.m - 1)) := by linarith
        have := le_of_mul_le_mul_left this c0
        linarith

end Stanley
