/- The shapes P1 and P3: the loss of a tilted middle square, measured by the height of its left and right vertices. -/
import Stanley.Slope
namespace Stanley

/-- a neighbour that is a band `[0, r]` at the bottom or `[1 - r, 1]` at the top -/
theorem right_nbr {B R : Sq} {L : ℝ} (iR : R.In L) (h : XE B R) :
    R.s + B.g ≤ L - B.x ∧ ∃ q : ℝ, 0 ≤ q ∧
      (R.s + B.s * rho B.c B.m (-q) / 2 - q * (B.y - R.s) ≤ L - B.x ∨ R.s + B.s * rho B.c B.m q / 2 - q * (1 - R.s - B.y) ≤ L - B.x) := by
  obtain ⟨h1, z, hz⟩ := h
  have k := end_full R z
  have := iR.right; have := iR.bot; have := iR.top; have := R.gh
  refine ⟨by unfold Sq.h at *; linarith, |z|, abs_nonneg z, ?_⟩
  rcases le_total z 0 with g | g
  · left
    rw [abs_of_nonpos g] at k ⊢
    rw [neg_neg]
    have p := mul_le_mul_of_nonneg_left iR.bot (neg_nonneg.mpr g)
    unfold Sq.h at *; linarith
  · right
    rw [abs_of_nonneg g] at k ⊢
    have p := mul_le_mul_of_nonneg_left iR.top g
    unfold Sq.h at *; linarith

/-- the loss `b u/2 - V` in terms of the height of the vertex -/
theorem loss_core {b c m off V q : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (hm : 0 ≤ m) (h : c ^ 2 + m ^ 2 = 1) (hq : 0 ≤ q)
    (h1 : b * rho c m (-q) / 2 - q * off ≤ V) (h2 : b / (c + m) / 2 ≤ V) :
    m * (b * (c + m) / 2 - V) ≤ c * max 0 (off - b * (c - m) / 2) := by
  have hu := u_ge hc hm h
  have r2 := mul_le_mul_of_nonneg_left (rho2 c m (-q)) hb
  have r3 := mul_le_mul_of_nonneg_left (rho3 c m (-q)) hb
  rcases le_total (off - b * (c - m) / 2) 0 with g | g
  · rw [max_eq_left g, mul_zero]
    have := mul_nonneg hq (neg_nonneg.mpr g)
    have : b * (c + m) / 2 - V ≤ 0 := by nlinarith
    nlinarith
  · rw [max_eq_right g]
    rcases le_total (b * (c + m) / 2) off with o | o
    · have e : b / (c + m) = b * (c + m) - b * (2 * c * m) / (c + m) := by
        field_simp; nlinarith
      have e2 : b * (2 * c * m) / (c + m) ≤ b * (2 * c * m) := div_le_self (by positivity) hu
      have m1 := c_le hm (by linarith : m ^ 2 + c ^ 2 = 1)
      have : m * (b * (c + m) / 2 - V) ≤ m * (b * (c * m)) := mul_le_mul_of_nonneg_left (by linarith) hm
      have k1 : m * (b * (c * m)) ≤ 1 * (b * (c * m)) := mul_le_mul_of_nonneg_right m1 (by positivity)
      have k2 : c * (b * m) ≤ c * (off - b * (c - m) / 2) := mul_le_mul_of_nonneg_left (by linarith) hc
      linarith
    · rcases le_total (q * m) c with k | k
      · have := mul_le_mul_of_nonneg_right k g
        have : m * (b * (c + m) / 2 - V) ≤ m * (q * (off - b * (c - m) / 2)) := mul_le_mul_of_nonneg_left (by linarith) hm
        linarith
      · have := mul_le_mul_of_nonneg_right k (sub_nonneg.mpr o)
        have : m * (b * (c + m) / 2 - V) ≤ m * (b * (c + m) / 2 - (b * (q * (c + m) - (c - m)) / 2 - q * off)) :=
          mul_le_mul_of_nonneg_left (by linarith) hm
        linarith

/-- the cap of a loss -/
noncomputable def Sq.F (S : Sq) : ℝ := S.h - S.g

theorem F_eq (S : Sq) : S.F * (S.c + S.m) = S.s * (S.c * S.m) := by
  have hu := S.u1; have e := S.unit
  have u0 : S.c + S.m ≠ 0 := by linarith
  have k : S.s / (S.c + S.m) / 2 * (S.c + S.m) = S.s / 2 := by field_simp
  unfold Sq.F Sq.h Sq.g; rw [sub_mul, k]; linear_combination S.s / 2 * e
theorem F_nonneg (S : Sq) : 0 ≤ S.F := by
  have := F_eq S; have := S.u1; have := S.s_pos; have := S.c_nonneg; have := S.m_nonneg
  by_contra k; rw [not_le] at k
  have : 0 ≤ S.s * (S.c * S.m) := by positivity
  nlinarith
/-- `F = s (u - 1) - s (u - 1)^2 / (2 u)` -/
theorem F_le (S : Sq) : S.F ≤ S.s * (S.c + S.m - 1) := by
  have := F_eq S; have hu := S.u1; have e := S.unit; have := S.s_pos
  have : S.F * (S.c + S.m) ≤ S.s * (S.c + S.m - 1) * (S.c + S.m) := by
    rw [F_eq]
    have : S.c * S.m = ((S.c + S.m) ^ 2 - 1) / 2 := by nlinarith
    rw [this]; nlinarith [mul_nonneg S.s_pos.le (sq_nonneg (S.c + S.m - 1))]
  exact le_of_mul_le_mul_right this (by linarith)

/-- the loss on one side: `V` is the distance from the centre to the neighbour's band, `y` the height of the vertex on that side -/
structure Side (B : Sq) (r l : ℝ) (c m y : ℝ) : Prop where
  cap : l ≤ B.F
  kind : m * l ≤ c * max 0 (y - r) ∨ c * l ≤ m * max 0 (1 - r - y)

theorem side_right {B R : Sq} {L : ℝ} (iR : R.In L) (h : XE B R) :
    Side B R.s (R.s + B.h - (L - B.x)) B.c B.m (B.y - B.s * (B.c - B.m) / 2) := by
  obtain ⟨w, q, hq, hh⟩ := right_nbr iR h
  refine ⟨by unfold Sq.F; linarith, ?_⟩
  rcases hh with g | g
  · left
    have := loss_core (V := L - B.x - R.s) (off := B.y - R.s) B.s_pos.le B.c_nonneg B.m_nonneg B.unit hq (by linarith) (by unfold Sq.g at w; linarith)
    unfold Sq.h
    convert this using 2 <;> ring_nf
  · right
    have := loss_core (V := L - B.x - R.s) (off := 1 - R.s - B.y) (c := B.m) (m := B.c) B.s_pos.le B.m_nonneg B.c_nonneg (by linarith [B.unit]) hq
      (by rw [rho_swap]; linarith) (by rw [add_comm]; unfold Sq.g at w; linarith)
    unfold Sq.h
    convert this using 2 <;> ring_nf

theorem side_left {A B : Sq} {L : ℝ} (iA : A.In L) (h : XE A B) :
    Side B A.s (A.s + B.h - B.x) B.m B.c (B.y + B.s * (B.c - B.m) / 2) := by
  have k := side_right (In.fx iA) (h.fx L)
  have e1 : (B.fx L).F = B.F := by unfold Sq.F Sq.h; rw [g_fx]; unfold Sq.fx; simp only; ring
  have e2 : (B.fx L).h = B.h := by unfold Sq.h Sq.fx; simp only; ring
  obtain ⟨k1, k2⟩ := k
  rw [e1, e2] at k1; rw [e2] at k2
  have e3 : (A.fx L).s + B.h - (L - (B.fx L).x) = A.s + B.h - B.x := by unfold Sq.fx; simp only; ring
  rw [e3] at k1 k2
  have e4 : (B.fx L).y - (B.fx L).s * ((B.fx L).c - (B.fx L).m) / 2 = B.y + B.s * (B.c - B.m) / 2 := by unfold Sq.fx; simp only; ring
  rw [e4] at k2
  exact ⟨k1, k2⟩

/-- the left side in P1. `α = 1 - a`. -/
theorem left_bound {b c m l α ε : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (hm : 0 ≤ m) (h : c ^ 2 + m ^ 2 = 1) (hbu : b * (c + m) ≤ 1)
    (h0 : c = 0 → l ≤ 0) (hl : c * l ≤ m * max 0 (α - b * m)) (he : 0 ≤ ε)
    (H : (α ≤ b - 1 / 2 + ε ∧ ε * (c + m) ≤ b * (c + m - 1)) ∨ (α ≤ b ∧ 1 / 6 ≤ ε)) :
    l ≤ b * (c + m - 1) / 2 + ε := by
  have hu := u_ge hc hm h
  have c1 := c_le hc h
  have m1 := c_le hm (by linarith : m ^ 2 + c ^ 2 = 1)
  have nn : 0 ≤ b * (c + m - 1) := mul_nonneg hb (by linarith)
  rcases hc.lt_or_eq with c0 | c0
  swap
  · have := h0 c0.symm; linarith
  rcases le_total (α - b * m) 0 with g | g
  · rw [max_eq_left g, mul_zero] at hl
    have : l ≤ 0 := by by_contra k; rw [not_le] at k; have := mul_pos c0 k; linarith
    linarith
  rw [max_eq_right g] at hl
  refine le_of_mul_le_mul_left (hl.trans ?_) c0
  rcases H with ⟨H1, H2⟩ | ⟨H1, H2⟩
  · rcases le_total m c with k | k
    · have k1 := mul_le_mul_of_nonneg_left H1 hm
      have k2 := mul_nonneg he (sub_nonneg.mpr k)
      have k3 : 0 ≤ b * (1 + 2 * m ^ 2 + 2 * c * m - 2 * m - c) := mul_nonneg hb (by nlinarith [mul_nonneg hm (show 0 ≤ c + m - 1 by linarith)])
      have k4 := mul_le_mul_of_nonneg_left hbu hm
      nlinarith
    · -- here α - b m ≤ 0
      exfalso
      have u0 : 0 < c + m := by linarith
      have p1 := mul_nonneg u0.le g
      have p2 := mul_le_mul_of_nonneg_left H1 u0.le
      have ug : 1 < c + m := by nlinarith [mul_pos c0 (lt_of_lt_of_le c0 k)]
      have p3 : 4 * (c + m) - 2 - 2 * m * (c + m) - (c + m) ^ 2 = c ^ 2 - m ^ 2 - 2 * (c + m - 1) ^ 2 := by ring
      have p4 : 4 * (c + m) - 2 - 2 * m * (c + m) - (c + m) ^ 2 < 0 := by rw [p3]; nlinarith
      have p5 : 0 ≤ 2 * (c + m) - 1 - m * (c + m) := by nlinarith
      have p6 := mul_le_mul_of_nonneg_right hbu p5
      nlinarith
  · have k1 := mul_le_mul_of_nonneg_left H1 hm
    have b1 : b ≤ 1 := by nlinarith
    have k2 := mul_le_mul_of_nonneg_left H2 hc
    have k3 : 6 * (1 - m) * m ≤ 3 * (c + m - 1) * c + c := by
      have q : 0 ≤ c * (3 * c + m - 2 + 3 * m ^ 2 - 3 * c * m) := by
        have : 0 ≤ 3 * c + m - 2 + 3 * m ^ 2 - 3 * c * m := by nlinarith [sq_nonneg (c - m), sq_nonneg (2 * m - 1), mul_nonneg hc hm, mul_nonneg hc (sub_nonneg.mpr m1), mul_nonneg hm (sub_nonneg.mpr c1)]
        positivity
      have : (1 + m) * (6 * (1 - m) * m) ≤ (1 + m) * (3 * (c + m - 1) * c + c) := by nlinarith
      exact le_of_mul_le_mul_left this (by linarith)
    have k4 := mul_le_mul_of_nonneg_left k3 hb
    have k5 := mul_nonneg hc (sub_nonneg.mpr b1)
    nlinarith
end Stanley
