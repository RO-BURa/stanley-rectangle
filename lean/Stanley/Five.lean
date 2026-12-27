/- Five squares: `G_5(X) = X + 1` for `13/7 ≤ X ≤ 2`. -/
import Stanley.Last
set_option linter.unusedVariables false
namespace Stanley

set_option maxHeartbeats 800000 in
/-- a band that ends at the neighbour above it still pushes the square away by half its side -/
theorem half_core {b c m d w q V : ℝ} (hb : 0 < b) (hc : 0 ≤ c) (hm : 0 ≤ m) (h : c ^ 2 + m ^ 2 = 1) (hd : 0 ≤ d) (hd2 : d ≤ 4 / 3 * b)
    (hw2 : w ≤ b / 3) (hq : 0 ≤ q)
    (h1 : b * rho c m (-q) / 2 + q * (b * (c + m) / 2 - w - d / 4) ≤ V)
    (h2 : b * rho c m (-q) / 2 + q * (b * (c + m) / 2 - w) - d * q ^ 2 / 2 ≤ V) : b / 2 ≤ V := by
  have hu := u_ge hc hm h
  have c1 := c_le hc h
  have r2 := mul_le_mul_of_nonneg_left (rho2 c m (-q)) hb.le
  have r3 := mul_le_mul_of_nonneg_left (rho3 c m (-q)) hb.le
  have bu : 0 ≤ b * (c + m - 1) := mul_nonneg hb.le (by linarith)
  have q1 : q * (w + d / 4) ≤ q * (2 / 3 * b) := mul_le_mul_of_nonneg_left (by linarith) hq
  have q2 : q * w ≤ q * (b / 3) := mul_le_mul_of_nonneg_left hw2 hq
  have q3 : d * q ^ 2 ≤ 4 / 3 * b * q ^ 2 := mul_le_mul_of_nonneg_right hd2 (sq_nonneg q)
  -- divide by `b`
  suffices H : ∃ v : ℝ, 1 / 2 ≤ v ∧ b * v ≤ V by obtain ⟨v, v1, v2⟩ := H; have := mul_le_mul_of_nonneg_left v1 hb.le; linarith
  have A1 : b * ((c + m) / 2 + q * (c - 2 / 3)) ≤ V := by linarith
  have A2 : b * ((c + m) / 2 + q * (c - 1 / 3) - 2 / 3 * q ^ 2) ≤ V := by linarith
  have B1 : b * ((m - c) / 2 + q * (c + m - 2 / 3)) ≤ V := by linarith
  have B2 : b * ((m - c) / 2 + q * (c + m - 1 / 3) - 2 / 3 * q ^ 2) ≤ V := by linarith
  rcases le_total (2 / 3) c with k | k
  · exact ⟨_, by nlinarith [mul_nonneg hq (sub_nonneg.mpr k)], A1⟩
  have m7 : 7 / 10 ≤ m := by nlinarith
  rcases le_total (1 / 2) c with t | t
  · rcases le_total (q * m) c with g | g
    · refine ⟨_, ?_, A1⟩
      have : q ≤ 1 := by nlinarith
      nlinarith [mul_nonneg hq (sub_nonneg.mpr k)]
    · refine ⟨_, ?_, B1⟩
      have q0 : 1 / 2 ≤ q := by nlinarith [c_le hm (by linarith : m ^ 2 + c ^ 2 = 1)]
      nlinarith [mul_nonneg (sub_nonneg.mpr q0) (show 0 ≤ c + m - 2 / 3 by linarith)]
  · have m8 : 866 / 1000 ≤ m := by nlinarith
    rcases le_total (1 / 2) q with p | p
    · refine ⟨_, ?_, B1⟩
      nlinarith [mul_nonneg (sub_nonneg.mpr p) (show 0 ≤ c + m - 2 / 3 by linarith)]
    · rcases le_total (q * m) c with g | g
      · refine ⟨_, ?_, A2⟩
        -- `c ≥ q m`
        have m1 : m ≤ 1 := c_le hm (show m ^ 2 + c ^ 2 = 1 by linarith)
        have e0 := mul_nonneg (sub_nonneg.mpr m1) (sub_nonneg.mpr m8)
        have e : 1 - m ≤ c ^ 2 / 18 * 10 := by linarith
        have g2 : 866 / 1000 * q ≤ c := by have := mul_le_mul_of_nonneg_left m8 hq; linarith
        nlinarith [mul_nonneg hq (sub_nonneg.mpr g2), mul_nonneg hc (sub_nonneg.mpr t), mul_nonneg hq (sub_nonneg.mpr p), mul_nonneg hc hq, mul_nonneg hc (sub_nonneg.mpr p)]
      · refine ⟨_, ?_, B2⟩
        have m1 : m ≤ 1 := c_le hm (show m ^ 2 + c ^ 2 = 1 by linarith)
        have e0 := mul_nonneg (sub_nonneg.mpr m1) (sub_nonneg.mpr m8)
        have e : 1 - m ≤ c ^ 2 / 18 * 10 := by linarith
        have g2 : c ≤ q := by have := mul_le_mul_of_nonneg_left m1 hq; linarith
        have t1 := mul_nonneg (sub_nonneg.mpr g2) (show 0 ≤ c + m - 1 / 3 - 2 / 3 * (q + c) by linarith)
        have t2 := mul_nonneg hc (sub_nonneg.mpr m8)
        have t3 := sq_nonneg c
        linarith

/-- the plain kind of loss, when the free height is at most a third of the side -/
theorem plain_half {b c m l κ : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (hm : 0 ≤ m) (h : c ^ 2 + m ^ 2 = 1) (h0 : c = 0 → l ≤ 0)
    (hκ : κ ≤ b / 3) (hl : c * l ≤ m * max 0 (κ - b * (m ^ 2 / (c + m)))) : l ≤ b * (c + m - 1) / 2 := by
  have hu := u_ge hc hm h
  have u0 : 0 < c + m := by linarith
  have nn : 0 ≤ b * (c + m - 1) := mul_nonneg hb (by linarith)
  rcases hc.lt_or_eq with c0 | c0
  swap
  · have := h0 c0.symm; linarith
  have key : m * (1 / 3 - m ^ 2 / (c + m)) ≤ c * (c + m - 1) / 2 := by
    have e : m * (1 / 3 - m ^ 2 / (c + m)) = m * ((c + m) / 3 - m ^ 2) / (c + m) := by field_simp
    rw [e, div_le_iff₀ u0]
    have c1 := c_le hc h
    have m1 : m ≤ 1 := c_le hm (show m ^ 2 + c ^ 2 = 1 by linarith)
    have e2 : c * (c + m - 1) / 2 * (c + m) = c * (1 + 2 * c * m - c - m) / 2 := by linear_combination c / 2 * h
    rw [e2]
    have e3 : m * ((c + m) / 3 - m ^ 2) = c * m / 3 + m ^ 2 / 3 - m ^ 3 := by ring
    rw [e3]
    have e4 : c * (1 + 2 * c * m - c - m) / 2 = c * (1 - c) / 2 + c ^ 2 * m - c * m / 2 := by ring
    rw [e4]
    have e5 : c ^ 2 * m = m - m ^ 3 := by linear_combination m * h
    rw [e5]
    -- `0 ≤ c(1-c)/2 + m - 5cm/6 - m²/3`
    nlinarith [mul_nonneg hc (sub_nonneg.mpr c1), mul_nonneg hm (sub_nonneg.mpr m1), mul_nonneg hm (sub_nonneg.mpr c1)]
  have : c * l ≤ c * (b * (c + m - 1) / 2) := by
    refine hl.trans ?_
    rcases le_total (κ - b * (m ^ 2 / (c + m))) 0 with g | g
    · rw [max_eq_left g, mul_zero]; positivity
    · rw [max_eq_right g]
      have a1 := mul_le_mul_of_nonneg_left key hb
      have a2 := mul_le_mul_of_nonneg_left hκ hm
      linarith
  exact le_of_mul_le_mul_left this c0

theorem sq_le_u {c m : ℝ} (hc : 0 ≤ c) (hm : 0 ≤ m) (h : c ^ 2 + m ^ 2 = 1) : m ^ 2 / (c + m) ≤ m := by
  have hu := u_ge hc hm h
  rw [div_le_iff₀ (by linarith)]; nlinarith [mul_nonneg hc hm]

/-- a neighbour that nearly fills the height costs at most half of `b (u - 1)` -/
theorem big_loss {B R : Sq} {l : ℝ} {L : ℝ} (iB : B.In L) {y : ℝ} (s : Side B R.s l B.c B.m y) (y1 : B.s * B.c ≤ 1 - y) (y2 : B.s * B.m ≤ y) (hR : 1 - R.s ≤ B.s / 3) :
    l ≤ B.s * (B.c + B.m - 1) / 2 := by
  have hc := B.c_nonneg; have hm := B.m_nonneg; have hu := B.unit; have b0 := B.s_pos.le
  have F0 := F_eq B
  have u1 := B.u1
  rcases s.kind with k | k
  · have := plain_half (c := B.m) (m := B.c) (l := l) (κ := 1 - R.s) b0 hm hc (by linarith) (fun z => s.cap.trans (by rw [z] at F0 u1; nlinarith)) hR
      (k.trans (mul_le_mul_of_nonneg_left (max_le_max le_rfl (by
        have := mul_le_mul_of_nonneg_left (sq_le_u hm hc (by linarith)) b0; linarith)) hc))
    rwa [add_comm B.m] at this
  · exact plain_half (κ := 1 - R.s) b0 hc hm hu (fun z => s.cap.trans (by rw [z] at F0 u1; nlinarith)) hR
      (k.trans (mul_le_mul_of_nonneg_left (max_le_max le_rfl (by
        have := mul_le_mul_of_nonneg_left (sq_le_u hc hm hu) b0; linarith)) hm))

/-- the upper of two stacked squares on the right of `B`; only the upper one has to be joined to `B` -/
theorem right_upper2 {B C D : Sq} {L : ℝ} (iB : B.In L) (iC : C.In L) (iD : D.In L) (h : XE B D) (hy : YE C D)
    (hd : D.s ≤ 4 / 3 * B.s) (hw2 : 1 - C.s - D.s ≤ B.s / 3) :
    D.s + B.h - (L - B.x) ≤ B.s * (B.c + B.m - 1) / 2 ∨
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
    have := half_core (V := L - B.x - D.s) (q := -z) (w := 1 - C.s - D.s) (d := D.s) B.s_pos B.c_nonneg B.m_nonneg B.unit D.s_pos.le hd hw2 g'
      (by rw [neg_neg]; linarith) (by rw [neg_neg]; linarith)
    unfold Sq.h; linarith

/-- **A row `A, B, O` with `A` below `U` and `B` below `D`** has total at most `L` when the sizes are close. -/
theorem row_low {A B O U D : Sq} {L : ℝ} (iA : A.In L) (iB : B.In L) (iO : O.In L) (iU : U.In L) (iD : D.In L)
    (e1 : XE A B) (e2 : XE B O) (y1 : YE A U) (y2 : YE B D)
    (h1 : A.s ≤ 4 / 3 * B.s) (h2 : 1 - A.s - U.s ≤ B.s / 3) (h3 : 1 - A.s - D.s ≤ B.s / 3) (h4 : 1 - O.s ≤ B.s / 3) : A.s + B.s + O.s ≤ L := by
  have hc := B.c_nonneg; have hm := B.m_nonneg; have hu := B.unit; have b0 := B.s_pos.le
  have u1 := B.u1
  have F0 := F_eq B
  have hh : B.h = B.s * (B.c + B.m) / 2 := rfl
  have right := big_loss iB (side_right iO e2) (by linarith [iB.top]) (by linarith [iB.bot]) h4
  have left : A.s + B.h - B.x ≤ B.s * (B.c + B.m - 1) / 2 := by
    have k := right_upper2 (L := L) (B := (B.fx L).fy) (C := (U.fx L).fy) (D := (A.fx L).fy) (In.fy (In.fx iB)) (In.fy (In.fx iU)) (In.fy (In.fx iA))
      (e1.fx L).fy ((y1.fx L).fy) h1 (by show 1 - U.s - A.s ≤ B.s / 3; linarith)
    have eh : ((B.fx L).fy).h = B.h := by unfold Sq.h Sq.fy Sq.fx; simp only
    rw [eh] at k
    simp only [Sq.fy, Sq.fx] at k
    rcases k with k | k
    · linarith
    · have by' := below iD y2
      have cap := (side_left iA e1).cap
      refine plain_half (κ := 1 - A.s - D.s) b0 hc hm hu (fun z => cap.trans (by rw [z] at F0 u1; nlinarith)) h3 ?_
      rw [show A.s + B.h - B.x = A.s + B.h - (L - (L - B.x)) by ring]
      refine k.trans (mul_le_mul_of_nonneg_left (max_le_max le_rfl ?_) hm)
      have u0 : 0 < B.c + B.m := by linarith
      have eg : B.s * (B.c - B.m) / 2 - B.g = -(B.s * (B.m ^ 2 / (B.c + B.m))) := by
        obtain ⟨i, hi⟩ : ∃ i, i = 1 / (B.c + B.m) := ⟨_, rfl⟩
        have iu : i * (B.c + B.m) = 1 := by rw [hi]; field_simp
        have g1 : B.g = B.s * i / 2 := by unfold Sq.g; rw [hi]; ring
        have g2 : B.m ^ 2 / (B.c + B.m) = B.m ^ 2 * i := by rw [hi]; ring
        rw [g1, g2]
        linear_combination (B.s * i / 2) * hu - B.s / 2 * (B.c - B.m) * iu
      linarith
  linarith

/-- the losses of two stacked squares on the right of `B` -/
theorem right_pair {B C D : Sq} {L : ℝ} (iB : B.In L) (iC : C.In L) (iD : D.In L) (e2 : XE B C) (e3 : XE B D) (e4 : YE C D)
    (dB : D.s ≤ 1) (hB : 78 / 100 ≤ B.s) :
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
  have hd : D.s ≤ 1293 / 1000 * B.s := by linarith
  have hc : C.s ≤ 1293 / 1000 * B.s := by linarith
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
theorem two_two {O A B C D : Sq} {L : ℝ} (iO : O.In L) (iA : A.In L) (iB : B.In L) (iC : C.In L) (iD : D.In L) (hO : 78 / 100 ≤ O.s)
    (a : XE A O) (b : XE B O) (c : XE O C) (d : XE O D) (y1 : YE A B) (y2 : YE C D) : A.s + B.s + C.s + D.s + O.s ≤ L + 1 := by
  have r := right_pair iO iC iD c d y2 (s_le_one iD) hO
  have l := right_pair (In.fx iO) (In.fx iA) (In.fx iB) (a.fx L) (b.fx L) (y1.fx L) (s_le_one (In.fx iB)) hO
  have e1 : (O.fx L).h = O.h := by unfold Sq.h Sq.fx; simp only; ring
  rw [e1] at l
  simp only [Sq.fx] at l
  have hh : O.h = O.s * (O.c + O.m) / 2 := rfl
  linarith

theorem X5 {A B C D E : Sq} {L : ℝ} (a : A.In L) (e : E.In L) (h : XE A B) (h' : XE B C) (h'' : XE C D) (h3 : XE D E) :
    A.s + B.s + C.s + D.s + E.s ≤ L + B.b + C.b + D.b := by
  have := h.1; have := h'.1; have := h''.1; have := h3.1; have := A.gh; have := E.gh; have := a.left; have := e.right
  unfold Sq.b Sq.h at *; linarith

theorem b_max {S : Sq} {L : ℝ} (i : S.In L) : S.b ≤ 2072 / 10000 := by
  have := b1 S; have := b2 i; nlinarith [sq_nonneg (S.s - 707 / 1000)]
end Stanley
