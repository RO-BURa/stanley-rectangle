/- The shape P1: A before B, B before C and D, C below D. -/
import Stanley.Loss
namespace Stanley

theorem imp_core {b c m d w q V : ℝ} (hb : 0 < b) (hc : 0 ≤ c) (hm : 0 ≤ m) (h : c ^ 2 + m ^ 2 = 1) (hd : 0 ≤ d) (hd2 : d ≤ 1293 / 1000 * b)
    (hw : 0 ≤ w) (hw2 : w ≤ 3 / 10 * b) (hq : 0 ≤ q)
    (h1 : b * rho c m (-q) / 2 + q * (b * (c + m) / 2 - w - d / 4) ≤ V)
    (h2 : b * rho c m (-q) / 2 + q * (b * (c + m) / 2 - w) - d * q ^ 2 / 2 ≤ V) : b * (c + m) / 2 - w ≤ V := by
  have hu := u_ge hc hm h
  have c1 := c_le hc h
  have r2 := mul_le_mul_of_nonneg_left (rho2 c m (-q)) hb.le
  have r3 := mul_le_mul_of_nonneg_left (rho3 c m (-q)) hb.le
  have X0 : 0 < b * (c + m) - w - d / 4 := by nlinarith
  rcases le_total m c with k | k
  · have c7 : 7 / 10 ≤ c := by nlinarith
    have bc := mul_le_mul_of_nonneg_left c7 hb.le
    have Y0 : 0 ≤ b * c - w - d / 4 := by linarith
    rcases le_total (q * m) c with g | g
    · have := mul_nonneg hq Y0; linarith
    · have m0 : 0 < m ∨ m = 0 := by rcases hm.lt_or_eq with r | r; exact Or.inl r; exact Or.inr r.symm
      rcases m0 with m0 | m0
      · have g' := mul_le_mul_of_nonneg_right g X0.le
        have := mul_nonneg hc Y0
        have : m * (b * (c + m) / 2 - w) ≤ m * V := by nlinarith
        exact le_of_mul_le_mul_left this m0
      · subst m0; linarith
  · have m7 : 707 / 1000 ≤ m := by nlinarith
    have m0 : 0 < m := by linarith
    have bm := mul_le_mul_of_nonneg_left m7 hb.le
    have d2 : d ≤ 2 * (b * m) := by linarith
    rcases le_total (q * m) c with g | g
    · have q1 : q ≤ 1 := by nlinarith
      have a1 := mul_nonneg hw (sub_nonneg.mpr q1)
      have a2 : 0 ≤ q * (2 * (b * c) - d * q) := by
        apply mul_nonneg hq
        have : d * q ≤ 2 * (b * m) * q := mul_le_mul_of_nonneg_right d2 hq
        have := mul_le_mul_of_nonneg_left g (show 0 ≤ 2 * b by linarith)
        nlinarith
      nlinarith
    · -- beyond the kink
      rcases le_total (2 * c) m with t | t
      · have m8 : 89 / 100 ≤ m := by nlinarith
        have E : b * c - w ≤ (b * (c + m) - w - d / 4) / 2 := by nlinarith
        rcases le_total (1 / 2) q with p | p
        · have := mul_le_mul_of_nonneg_right p X0.le
          linarith
        · -- concave on `[c/m, 1/2]`
          obtain ⟨r, hr⟩ : ∃ r, r = c / m := ⟨_, rfl⟩
          have cr : c = r * m := by rw [hr]; field_simp
          have r0 : 0 ≤ r := by rw [hr]; positivity
          have rq : r ≤ q := by rw [cr] at g; exact le_of_mul_le_mul_right g m0
          have e0 : 0 ≤ r * (b * (c + m) - w) - d * r ^ 2 / 2 - (b * c - w) := by
            have s1 : 0 ≤ w * (1 - r) := mul_nonneg hw (by linarith)
            have s2 : 0 ≤ r ^ 2 * (2 * (b * m) - d) := mul_nonneg (sq_nonneg r) (by linarith)
            rw [cr]; nlinarith
          have e1 : 0 ≤ (b * (c + m) - w) / 2 - d / 8 - (b * c - w) := by linarith
          rcases rq.lt_or_eq with rq' | rq'
          · have s3 := mul_nonneg (sub_nonneg.mpr p) e0
            have s4 := mul_nonneg (sub_nonneg.mpr rq) e1
            have s5 : 0 ≤ d * ((q - r) * (1 / 2 - q) * (1 / 2 - r)) := by
              have : 0 ≤ q - r := by linarith
              have : 0 ≤ 1 / 2 - q := by linarith
              have : 0 ≤ 1 / 2 - r := by linarith
              positivity
            have pos : 0 < 1 / 2 - r := by linarith
            have key : 0 ≤ (1 / 2 - r) * (q * (b * (c + m) - w) - d * q ^ 2 / 2 - (b * c - w)) := by nlinarith
            have := nonneg_of_mul_nonneg_right key pos
            linarith
          · subst rq'; linarith
      · have c4 : 44 / 100 ≤ c := by nlinarith
        have bc := mul_le_mul_of_nonneg_left c4 hb.le
        have g' := mul_le_mul_of_nonneg_right g X0.le
        have a1 := mul_nonneg hc (show 0 ≤ b * c - d / 4 by linarith)
        have a2 := mul_nonneg hw (sub_nonneg.mpr k)
        have : m * (b * (c + m) / 2 - w) ≤ m * V := by nlinarith
        exact le_of_mul_le_mul_left this m0

/-- the upper of two stacked squares on the right of `B` -/
theorem right_upper {B C D : Sq} {L : ℝ} (iB : B.In L) (iC : C.In L) (iD : D.In L) (h : XE B D) (hy : YE C D)
    (hd : D.s ≤ 1293 / 1000 * B.s) (hw : 0 ≤ 1 - C.s - D.s) (hw2 : 1 - C.s - D.s ≤ 3 / 10 * B.s) :
    D.s + B.h - (L - B.x) ≤ 1 - C.s - D.s ∨
      B.c * (D.s + B.h - (L - B.x)) ≤ B.m * max 0 (1 - D.s - (B.y - B.s * (B.c - B.m) / 2)) := by
  obtain ⟨z, hz⟩ := h.2
  rcases le_total 0 z with g | g
  · -- slope of the plain kind
    right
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
    have := imp_core (V := L - B.x - D.s) (q := -z) (w := 1 - C.s - D.s) (d := D.s) B.s_pos B.c_nonneg B.m_nonneg B.unit D.s_pos.le hd hw hw2 g'
      (by rw [neg_neg]; linarith) (by rw [neg_neg]; linarith)
    unfold Sq.h; linarith

theorem F_quot (S : Sq) : S.F ≤ S.s * (S.c + S.m - 1) / 2 + 147 / 1000 * S.s := by
  have := F_eq S; have hu := S.u1; have e := S.unit; have := S.s_pos
  have u2 : S.c + S.m ≤ 14143 / 10000 := by nlinarith [sq_nonneg (S.c - S.m)]
  have : S.F * (S.c + S.m) ≤ (S.s * (S.c + S.m - 1) / 2 + 147 / 1000 * S.s) * (S.c + S.m) := by
    rw [F_eq]
    have : S.c * S.m = ((S.c + S.m) ^ 2 - 1) / 2 := by nlinarith
    rw [this]; nlinarith
  exact le_of_mul_le_mul_right this (by linarith)

theorem cancel {c m x y : ℝ} (c0 : 0 < c) (hm : 0 ≤ m) (k : m ≤ c) (hy : 0 ≤ y) (h : c * x ≤ m * y) : x ≤ y := by
  have : c * x ≤ c * y := h.trans (mul_le_mul_of_nonneg_right k hy)
  exact le_of_mul_le_mul_left this c0

set_option maxHeartbeats 800000 in
theorem shP1 {A B C D : Sq} {L : ℝ} (hL : 4 / 3 ≤ L) (hL2 : L ≤ 2) (iA : A.In L) (iB : B.In L) (iC : C.In L) (iD : D.In L)
    (hT : Big L (A.s + B.s + C.s + D.s))
    (e1 : XE A B) (e2 : XE B C) (e3 : XE B D) (e4 : YE C D) : False := by
  have f1 := X3 iA iC e1 e2
  have f2 := X3 iA iD e1 e3
  have f3 := Y2 iC iD e4
  have f4 := s_le_one iA
  have f5 := b1 B
  have hu := B.u1
  have b0 := B.s_pos
  have hbu : B.s * (B.c + B.m) ≤ 1 := by linarith [iB.bot, iB.top]
  have bb : B.b * (B.c + B.m) = B.s * (B.c + B.m - 1) := by
    rw [b_eq]; have : B.c + B.m ≠ 0 := by linarith
    field_simp
  obtain ⟨ε, he, hε0, hTε, H, hbε⟩ : ∃ ε : ℝ, L + 1 / 2 + ε < A.s + B.s + C.s + D.s ∧ 0 ≤ ε ∧ ε ≤ B.b ∧
      ((1 - A.s ≤ B.s - 1 / 2 + ε ∧ ε * (B.c + B.m) ≤ B.s * (B.c + B.m - 1)) ∨ (1 - A.s ≤ B.s ∧ 1 / 6 ≤ ε)) ∧ 1 / 2 - ε ≤ B.s := by
    rcases hT with ⟨x, y⟩ | ⟨x, y⟩
    · exact ⟨1 / 6, by linarith, by norm_num, by linarith, Or.inr ⟨by linarith, le_rfl⟩, by linarith⟩
    · have q : (2 - L) / 2 ≤ B.b := by linarith
      refine ⟨(2 - L) / 2, by linarith, by linarith, q, Or.inl ⟨by linarith, ?_⟩, by linarith⟩
      rw [← bb]; exact mul_le_mul_of_nonneg_right q (by linarith)
  -- left loss
  have sl := side_left iA e1
  have c0 : B.c = 0 → B.F ≤ 0 := by intro z; have := F_eq B; rw [z] at this; have := B.m_nonneg; have := B.unit; rw [z] at this hu; nlinarith
  have m0 : B.m = 0 → B.F ≤ 0 := by intro z; have := F_eq B; rw [z] at this hu; nlinarith
  have left : A.s + B.h - B.x ≤ B.s * (B.c + B.m - 1) / 2 + ε := by
    rcases sl.kind with k | k
    · refine left_bound b0.le B.c_nonneg B.m_nonneg B.unit hbu (fun z => sl.cap.trans (c0 z)) (k.trans ?_) hε0 H
      apply mul_le_mul_of_nonneg_left _ B.m_nonneg
      exact max_le_max le_rfl (by linarith [iB.top])
    · have := left_bound (c := B.m) (m := B.c) b0.le B.m_nonneg B.c_nonneg (by linarith [B.unit]) (by rwa [add_comm]) (fun z => sl.cap.trans (m0 z))
        (k.trans (mul_le_mul_of_nonneg_left (max_le_max le_rfl (by linarith [iB.bot] : _ ≤ (1 - A.s) - B.s * B.c)) B.c_nonneg)) hε0
        (by rwa [add_comm B.m B.c])
      rwa [add_comm B.m B.c] at this
  -- right losses
  obtain ⟨w, hw⟩ : ∃ w, w = 1 - C.s - D.s := ⟨_, rfl⟩
  have w0 : 0 ≤ w := by linarith
  have sC := side_right iC e2
  have sD := side_right iD e3
  have F1 := F_le B
  have F2 := F_quot B
  have F0 := F_nonneg B
  have right : (C.s + B.h - (L - B.x)) + (D.s + B.h - (L - B.x)) ≤ B.s * (B.c + B.m - 1) + w := by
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
    -- both plain: C at the bottom, D at the top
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
  have : 2 * B.h = B.s * (B.c + B.m) := by unfold Sq.h; ring
  linarith
end Stanley
