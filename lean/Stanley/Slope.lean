/- The shapes P4 and P6: one chain of three squares, all signs of the two slopes. -/
import Stanley.Edges
namespace Stanley

theorem rho0 (S : Sq) : rho S.c S.m 0 = S.c + S.m := rho_zero

theorem end_full (S : Sq) (z : ℝ) : S.s * (1 + |z|) ≤ S.s * (S.c + S.m + rho S.c S.m z) / 2 + |z| * S.h := by
  have k := mul_le_mul_of_nonneg_left (K1 S.c_nonneg S.m_nonneg S.unit 0 z) S.s_pos.le
  unfold ell K at k
  rw [rho0, abs_zero, zero_sub, zero_sub, abs_neg, abs_neg, abs_abs] at k
  unfold Sq.h; linarith

theorem end_core (S : Sq) (z : ℝ) : S.s * (1 + 3 / 4 * |z|) ≤ S.s * (S.c + S.m + rho S.c S.m z) / 2 + |z| * S.g := by
  have k := mul_le_mul_of_nonneg_left (Ke1 S.c_nonneg S.m_nonneg S.unit z) S.s_pos.le
  have e : S.s * Ke S.c S.m z = S.s * (S.c + S.m + rho S.c S.m z) / 2 + |z| * S.g := by unfold Ke Sq.g; ring
  linarith

theorem mid_full (S : Sq) (a b : ℝ) : S.s * K S.c S.m a b = S.s * (rho S.c S.m a + rho S.c S.m b) / 2 + |a - b| * S.h := by
  unfold K Sq.h; ring

theorem mid_core (S : Sq) (a b : ℝ) :
    S.s * (K S.c S.m a b - 354 / 1000 * |a - b|) ≤ S.s * (rho S.c S.m a + rho S.c S.m b) / 2 + |a - b| * S.g := by
  have k := inner_loss S.c_nonneg S.m_nonneg S.unit
  have e : S.s * K S.c S.m a b - S.s * |a - b| / 2 * ((S.c + S.m) - 1 / (S.c + S.m)) = S.s * (rho S.c S.m a + rho S.c S.m b) / 2 + |a - b| * S.g := by
    unfold K Sq.g; ring
  have := mul_le_mul_of_nonneg_left k (show 0 ≤ S.s * |a - b| / 2 by have := S.s_pos; positivity)
  linarith

/-- `K` in the two sign patterns, linear form -/
theorem K_same (S : Sq) {a b : ℝ} (h : 0 ≤ a * b) : 1 + |a - b| ≤ K S.c S.m a b := by
  have k := K1 S.c_nonneg S.m_nonneg S.unit a b
  unfold ell at k
  have e : |(|a| - |b|)| = |a - b| := by
    rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
    · rw [abs_of_nonneg ha, abs_of_nonneg hb]
    · have : a = 0 ∨ b = 0 := by rw [← mul_eq_zero]; nlinarith [mul_nonneg ha (neg_nonneg.mpr hb)]
      rcases this with r | r <;> subst r <;> simp
    · have : a = 0 ∨ b = 0 := by rw [← mul_eq_zero]; nlinarith [mul_nonneg hb (neg_nonneg.mpr ha)]
      rcases this with r | r <;> subst r <;> simp
    · rw [abs_of_nonpos ha, abs_of_nonpos hb, show -a - -b = -(a - b) by ring, abs_neg]
  rw [e] at k; linarith

theorem below {S R : Sq} {L : ℝ} (r : R.In L) (h : YE S R) : S.y ≤ 1 - R.s - S.g := by
  have := h.1; have := R.gh; have := r.top
  rw [g_sw, g_sw] at *; simp only [Sq.sw] at *; unfold Sq.h at *; linarith

set_option maxHeartbeats 1600000 in
theorem shP4 {A B C D : Sq} {L : ℝ} (hL : 4 / 3 ≤ L) (hL2 : L ≤ 2) (iA : A.In L) (iB : B.In L) (iC : C.In L) (iD : D.In L)
    (hT : Big L (A.s + B.s + C.s + D.s))
    (e1 : XE A B) (e2 : XE A D) (e3 : XE B C) (e4 : YE B D) (e5 : YE C D) : False := by
  have f1 := X2 iA iD e2
  have f2 := Y2 iB iD e4
  have f3 := Y2 iC iD e5
  have f4 := X3 iA iC e1 e3
  have f5 := b1 B
  have f6 := s_le_one iA
  -- it is enough to bound the three squares by `L`
  suffices q : A.s + B.s + C.s ≤ L by rcases hT with ⟨a, b⟩ | ⟨a, b⟩ <;> linarith
  have yB := below iD e4
  have yC := below iD e5
  obtain ⟨z, hz⟩ := e1.2
  obtain ⟨w, hw⟩ := e3.2
  have a0 := A.s_pos; have b0 := B.s_pos; have c0 := C.s_pos
  have al := iA.left; have cr := iC.right
  have aA := end_full A z
  have aB := iA.bot; have aT := iA.top; have bB := iB.bot; have cB := iC.bot
  -- facts about the sides
  have T2 : 2 < A.s + B.s + C.s + D.s := by rcases hT with ⟨a, b⟩ | ⟨a, b⟩ <;> linarith
  have g1 : A.s + B.s ≥ 1 := by linarith
  have g2 : A.s + C.s ≥ 1 := by linarith
  have g3 : B.s + C.s + D.s - 1 ≥ 354 / 1000 * B.s ∧ B.s + C.s + D.s - 1 ≥ C.s / 4 ∧ 2 - (A.s + B.s + C.s + D.s) - B.s / 2 + C.s / 4 ≤ 0 ∧
      D.s ≥ 354 / 1000 * B.s ∧ D.s ≥ C.s / 4 := by
    rcases hT with ⟨a, b⟩ | ⟨a, b⟩ <;> refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  obtain ⟨g3, g4, g5, g6, g7⟩ := g3
  have mf := mid_full B z w
  have mc := mid_core B z w
  have sum : A.s * (A.c + A.m + rho A.c A.m z) / 2 + B.s * (rho B.c B.m z + rho B.c B.m w) / 2 + C.s * (C.c + C.m + rho C.c C.m w) / 2
      + z * A.y + (w - z) * B.y - w * C.y ≤ L := by nlinarith
  unfold Sq.h at *
  rcases le_total w 0 with hw0 | hw0
  · -- C low
    have cc := end_full C w
    unfold Sq.h at cc
    rw [abs_of_nonpos hw0] at cc
    have c1 := mul_le_mul_of_nonneg_left cB (neg_nonneg.mpr hw0)
    rcases le_total z w with hzw | hzw
    · -- A high, B low
      have hz0 : z ≤ 0 := hzw.trans hw0
      rw [abs_of_nonpos hz0] at aA
      have ks := K_same B (mul_nonneg_of_nonpos_of_nonpos hz0 hw0)
      rw [abs_of_nonpos (sub_nonpos.mpr hzw)] at ks mf
      have k' := mul_le_mul_of_nonneg_left ks b0.le
      have p1 := mul_le_mul_of_nonneg_left aT (neg_nonneg.mpr hz0)
      have p2 := mul_le_mul_of_nonneg_left bB (sub_nonneg.mpr hzw)
      have p3 := mul_nonneg (sub_nonneg.mpr hzw) (sub_nonneg.mpr g1)
      have p4 := mul_nonneg (neg_nonneg.mpr hw0) (sub_nonneg.mpr g2)
      linarith
    · have p2 := mul_le_mul_of_nonneg_left yB (sub_nonneg.mpr hzw)
      rcases le_total z 0 with hz0 | hz0
      · rw [abs_of_nonpos hz0] at aA
        have ks := K_same B (mul_nonneg_of_nonpos_of_nonpos hz0 hw0)
        rw [abs_of_nonneg (sub_nonneg.mpr hzw)] at ks mc
        have k' := mul_le_mul_of_nonneg_left ks b0.le
        have p1 := mul_le_mul_of_nonneg_left aT (neg_nonneg.mpr hz0)
        have p3 := mul_nonneg (sub_nonneg.mpr hzw) (sub_nonneg.mpr g3)
        have p4 := mul_nonneg (neg_nonneg.mpr hz0) (sub_nonneg.mpr g2)
        linarith
      · rw [abs_of_nonneg hz0] at aA
        rw [abs_of_nonneg (sub_nonneg.mpr hzw)] at mc
        have p1 := mul_le_mul_of_nonneg_left aB hz0
        obtain ⟨-, k1, -, k2⟩ := E1 B.c_nonneg B.m_nonneg B.unit hz0 (neg_nonneg.mpr hw0)
        rw [neg_neg] at k1 k2
        rcases le_total (-w) z with r | r
        · have k' := mul_le_mul_of_nonneg_left k1 b0.le
          have p3 := mul_nonneg (sub_nonneg.mpr r) (show 0 ≤ A.s + B.s + D.s - 1 - 354 / 1000 * B.s by linarith)
          have p4 := mul_nonneg (neg_nonneg.mpr hw0) (show 0 ≤ A.s + B.s + C.s + D.s - 2 + D.s + B.s / 2 - 708 / 1000 * B.s by linarith)
          linarith
        · have k' := mul_le_mul_of_nonneg_left k2 b0.le
          have p3 := mul_nonneg (sub_nonneg.mpr r) (sub_nonneg.mpr g3)
          have p4 := mul_nonneg hz0 (show 0 ≤ A.s + B.s + C.s + D.s - 2 + D.s + B.s / 2 - 708 / 1000 * B.s by linarith)
          linarith
  · -- C high
    have cc := end_core C w
    rw [abs_of_nonneg hw0] at cc
    have c1 := mul_le_mul_of_nonneg_left yC hw0
    rcases le_total z w with hzw | hzw
    · have p2 := mul_le_mul_of_nonneg_left bB (sub_nonneg.mpr hzw)
      rw [abs_of_nonpos (sub_nonpos.mpr hzw)] at mf
      rcases le_total z 0 with hz0 | hz0
      · rw [abs_of_nonpos hz0] at aA
        have p1 := mul_le_mul_of_nonneg_left aT (neg_nonneg.mpr hz0)
        obtain ⟨k1, -, k2, -⟩ := E1 B.c_nonneg B.m_nonneg B.unit (neg_nonneg.mpr hz0) hw0
        rw [neg_neg] at k1 k2
        rcases le_total w (-z) with r | r
        · have k' := mul_le_mul_of_nonneg_left k1 b0.le
          have p3 := mul_nonneg (sub_nonneg.mpr r) (sub_nonneg.mpr g1)
          have p4 := mul_nonneg hw0 (sub_nonneg.mpr g5)
          linarith
        · have k' := mul_le_mul_of_nonneg_left k2 b0.le
          have p3 := mul_nonneg (sub_nonneg.mpr r) (sub_nonneg.mpr g4)
          have p4 := mul_nonneg (neg_nonneg.mpr hz0) (sub_nonneg.mpr g5)
          linarith
      · rw [abs_of_nonneg hz0] at aA
        have p1 := mul_le_mul_of_nonneg_left aB hz0
        have ks := K_same B (mul_nonneg hz0 hw0)
        rw [abs_of_nonpos (sub_nonpos.mpr hzw)] at ks
        have k' := mul_le_mul_of_nonneg_left ks b0.le
        have p3 := mul_nonneg (sub_nonneg.mpr hzw) (sub_nonneg.mpr g4)
        have p4 := mul_nonneg hz0 (show 0 ≤ A.s + C.s + D.s - 1 - C.s / 4 by linarith)
        linarith
    · have hz0 : 0 ≤ z := hw0.trans hzw
      have p2 := mul_le_mul_of_nonneg_left yB (sub_nonneg.mpr hzw)
      rw [abs_of_nonneg (sub_nonneg.mpr hzw)] at mc
      rw [abs_of_nonneg hz0] at aA
      have p1 := mul_le_mul_of_nonneg_left aB hz0
      have ks := K_same B (mul_nonneg hz0 hw0)
      rw [abs_of_nonneg (sub_nonneg.mpr hzw)] at ks
      have k' := mul_le_mul_of_nonneg_left ks b0.le
      have p3 := mul_nonneg (sub_nonneg.mpr hzw) (show 0 ≤ A.s + B.s + D.s - 1 - 354 / 1000 * B.s by linarith)
      have p4 := mul_nonneg hw0 (show 0 ≤ A.s + C.s + D.s - 1 - C.s / 4 by linarith)
      linarith

/-- right of `A` -/
theorem beyond {A S : Sq} {L : ℝ} (a : A.In L) (h : XE A S) : A.s + S.g ≤ S.x := by
  have := h.1; have := A.gh; have := a.left
  unfold Sq.h at *; linarith

set_option maxHeartbeats 1600000 in
theorem shP6 {A B C D : Sq} {L : ℝ} (hL : 4 / 3 ≤ L) (iA : A.In L) (iB : B.In L) (iC : C.In L) (iD : D.In L)
    (hT : Big L (A.s + B.s + C.s + D.s))
    (e1 : XE A B) (e2 : XE A C) (e3 : XE A D) (e4 : YE B C) (e5 : YE C D) : False := by
  have f1 := X2 iA iB e1
  have f2 := X2 iA iC e2
  have f3 := X2 iA iD e3
  have f4 := Y3 iB iD e4 e5
  have f5 := b1 C
  have f7 := b2 iC
  have f6 := s_le_one iA
  rcases hT with ⟨hx, hT⟩ | ⟨hx, hT⟩
  swap
  · nlinarith [sq_nonneg (C.s - 1 / 2)]
  suffices q : B.s + C.s + D.s ≤ 1 by linarith
  have xB := beyond iA e1
  have xC := beyond iA e2
  have xD := beyond iA e3
  obtain ⟨z, hz⟩ := e4.2
  obtain ⟨w, hw⟩ := e5.2
  have b0 := B.s_pos; have c0 := C.s_pos; have d0 := D.s_pos
  -- the chain in exchanged coordinates
  obtain ⟨B', hB⟩ : ∃ Q, Q = B.sw := ⟨_, rfl⟩
  obtain ⟨C', hC⟩ : ∃ Q, Q = C.sw := ⟨_, rfl⟩
  obtain ⟨D', hD⟩ : ∃ Q, Q = D.sw := ⟨_, rfl⟩
  rw [← hB, ← hC] at hz; rw [← hC, ← hD] at hw
  have bs : B'.s = B.s := by rw [hB]; rfl
  have cs : C'.s = C.s := by rw [hC]; rfl
  have ds : D'.s = D.s := by rw [hD]; rfl
  have gB : B'.g = B.g := by rw [hB, g_sw]
  have gC : C'.g = C.g := by rw [hC, g_sw]
  have gD : D'.g = D.g := by rw [hD, g_sw]
  have bL : B'.h ≤ B'.x ∧ B'.y + B'.h ≤ L ∧ A.s + B'.g ≤ B'.y := by
    rw [gB, hB]; have := iB.bot; have := iB.right; simp only [Sq.sw, Sq.h]; exact ⟨by linarith, by linarith, xB⟩
  have cL : C'.y + C'.h ≤ L ∧ A.s + C'.g ≤ C'.y := by
    rw [gC, hC]; have := iC.right; simp only [Sq.sw, Sq.h]; exact ⟨by linarith, xC⟩
  have dL : D'.x + D'.h ≤ 1 ∧ D'.y + D'.h ≤ L ∧ A.s + D'.g ≤ D'.y := by
    rw [gD, hD]; have := iD.top; have := iD.right; simp only [Sq.sw, Sq.h]; exact ⟨by linarith, by linarith, xD⟩
  clear hB hC hD e4 e5
  obtain ⟨b1, b2, b3⟩ := bL; obtain ⟨c1, c2⟩ := cL; obtain ⟨d1, d2, d3⟩ := dL
  have sum : B'.s * (B'.c + B'.m + rho B'.c B'.m z) / 2 + C'.s * (rho C'.c C'.m z + rho C'.c C'.m w) / 2 + D'.s * (D'.c + D'.m + rho D'.c D'.m w) / 2
      + z * B'.y + (w - z) * C'.y - w * D'.y ≤ 1 := by unfold Sq.h at b1 d1; linarith
  simp only [← bs, ← cs, ← ds] at b0 c0 d0 hT f1 f2 f3 f4 ⊢
  have f5 : C.b ≤ 293 / 1000 * C'.s := by rw [cs]; exact f5
  clear f7 xB xC xD gB gC gD bs cs ds hz hw iA iB iC iD e1 e2 e3 b1 d1
  have mf := mid_full C' z w
  have mc := mid_core C' z w
  -- V = L - a
  have v1 : B'.s + C'.s + D'.s > L - A.s + 2 / 3 := by linarith
  have v2 : L - A.s < 472 / 1000 := by linarith
  have h1 : 0 ≤ B'.s + C'.s - B'.s / 4 - (L - A.s) := by linarith
  have h2 : 0 ≤ B'.s + C'.s - 354 / 1000 * C'.s - (L - A.s) := by linarith
  have h3 : 0 ≤ B'.s + D'.s - B'.s / 4 - (L - A.s) := by linarith
  have h4 : 0 ≤ B'.s + D'.s - D'.s / 4 - (L - A.s) := by linarith
  have h5 : 0 ≤ C'.s + D'.s - D'.s / 4 - (L - A.s) := by linarith
  have h6 : 0 ≤ C'.s + D'.s - 354 / 1000 * C'.s - (L - A.s) := by linarith
  have h7 : 0 ≤ B'.s + C'.s + D'.s + C'.s / 2 - 708 / 1000 * C'.s - 2 * (L - A.s) := by linarith
  have h8 : 0 ≤ B'.s + C'.s + D'.s + C'.s / 2 - B'.s / 4 - D'.s / 4 - 2 * (L - A.s) := by linarith
  rcases le_total 0 z with hz0 | hz0 <;> rcases le_total 0 w with hw0 | hw0
  · -- same sign, B left, D right
    have eB := end_core B' z; have eD := end_full D' w
    rw [abs_of_nonneg hz0] at eB; rw [abs_of_nonneg hw0] at eD
    have p1 := mul_le_mul_of_nonneg_left b3 hz0
    have p2 := mul_le_mul_of_nonneg_left d2 hw0
    have ks := mul_le_mul_of_nonneg_left (K_same C' (mul_nonneg hz0 hw0)) c0.le
    rcases le_total z w with r | r
    · rw [abs_of_nonpos (sub_nonpos.mpr r)] at ks mc
      have p3 := mul_le_mul_of_nonneg_left c2 (sub_nonneg.mpr r)
      have q1 := mul_nonneg (sub_nonneg.mpr r) h6
      have q2 := mul_nonneg hz0 h3
      linarith
    · rw [abs_of_nonneg (sub_nonneg.mpr r)] at ks mf
      have p3 := mul_le_mul_of_nonneg_left c1 (sub_nonneg.mpr r)
      have q1 := mul_nonneg (sub_nonneg.mpr r) h1
      have q2 := mul_nonneg hw0 h3
      linarith
  · -- z ≥ 0 ≥ w : B left, D left, C right
    have eB := end_core B' z; have eD := end_core D' w
    rw [abs_of_nonneg hz0] at eB; rw [abs_of_nonpos hw0] at eD
    have p1 := mul_le_mul_of_nonneg_left b3 hz0
    have p2 := mul_le_mul_of_nonneg_left d3 (neg_nonneg.mpr hw0)
    have r0 : 0 ≤ z - w := by linarith
    rw [abs_of_nonneg r0] at mf
    have p3 := mul_le_mul_of_nonneg_left c1 r0
    obtain ⟨-, k1, -, k2⟩ := E1 C'.c_nonneg C'.m_nonneg C'.unit hz0 (neg_nonneg.mpr hw0)
    rw [neg_neg] at k1 k2
    rcases le_total (-w) z with r | r
    · have k' := mul_le_mul_of_nonneg_left k1 c0.le
      have q1 := mul_nonneg (sub_nonneg.mpr r) h1
      have q2 := mul_nonneg (neg_nonneg.mpr hw0) h8
      linarith
    · have k' := mul_le_mul_of_nonneg_left k2 c0.le
      have q1 := mul_nonneg (sub_nonneg.mpr r) h5
      have q2 := mul_nonneg hz0 h8
      linarith
  · -- z ≤ 0 ≤ w : B right, D right, C left
    have eB := end_full B' z; have eD := end_full D' w
    rw [abs_of_nonpos hz0] at eB; rw [abs_of_nonneg hw0] at eD
    have p1 := mul_le_mul_of_nonneg_left b2 (neg_nonneg.mpr hz0)
    have p2 := mul_le_mul_of_nonneg_left d2 hw0
    have r0 : 0 ≤ w - z := by linarith
    rw [abs_of_nonpos (by linarith : z - w ≤ 0)] at mc
    have p3 := mul_le_mul_of_nonneg_left c2 r0
    obtain ⟨k1, -, k2, -⟩ := E1 C'.c_nonneg C'.m_nonneg C'.unit (neg_nonneg.mpr hz0) hw0
    rw [neg_neg] at k1 k2
    rcases le_total w (-z) with r | r
    · have k' := mul_le_mul_of_nonneg_left k1 c0.le
      have q1 := mul_nonneg (sub_nonneg.mpr r) h2
      have q2 := mul_nonneg hw0 h7
      linarith
    · have k' := mul_le_mul_of_nonneg_left k2 c0.le
      have q1 := mul_nonneg (sub_nonneg.mpr r) h6
      have q2 := mul_nonneg (neg_nonneg.mpr hz0) h7
      linarith
  · -- same sign, B right, D left
    have eB := end_full B' z; have eD := end_core D' w
    rw [abs_of_nonpos hz0] at eB; rw [abs_of_nonpos hw0] at eD
    have p1 := mul_le_mul_of_nonneg_left b2 (neg_nonneg.mpr hz0)
    have p2 := mul_le_mul_of_nonneg_left d3 (neg_nonneg.mpr hw0)
    have ks := mul_le_mul_of_nonneg_left (K_same C' (mul_nonneg_of_nonpos_of_nonpos hz0 hw0)) c0.le
    rcases le_total z w with r | r
    · rw [abs_of_nonpos (sub_nonpos.mpr r)] at ks mc
      have p3 := mul_le_mul_of_nonneg_left c2 (sub_nonneg.mpr r)
      have q1 := mul_nonneg (sub_nonneg.mpr r) h2
      have q2 := mul_nonneg (neg_nonneg.mpr hw0) h4
      linarith
    · rw [abs_of_nonneg (sub_nonneg.mpr r)] at ks mf
      have p3 := mul_le_mul_of_nonneg_left c1 (sub_nonneg.mpr r)
      have q1 := mul_nonneg (sub_nonneg.mpr r) h5
      have q2 := mul_nonneg (neg_nonneg.mpr hz0) h4
      linarith
end Stanley
