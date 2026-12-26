/- Four squares: edges of the scheduling graphs, reflections, simple consequences, and the easy shapes. -/
import Stanley.Kernel4
import Stanley.Upper
import Stanley.Square
namespace Stanley

noncomputable def Sq.g (S : Sq) : ℝ := S.s / (S.c + S.m) / 2
noncomputable def Sq.h (S : Sq) : ℝ := S.s * (S.c + S.m) / 2

theorem Sq.u1 (S : Sq) : 1 ≤ S.c + S.m := u_ge S.c_nonneg S.m_nonneg S.unit
theorem Sq.g_pos (S : Sq) : 0 < S.g := by have := S.u1; have := S.s_pos; unfold Sq.g; positivity
theorem Sq.gh (S : Sq) : S.s ≤ S.g + S.h := by
  have := S.u1; have := S.s_pos
  have k := inv_ge S.u1
  have e : S.s / (S.c + S.m) = S.s * (1 / (S.c + S.m)) := by ring
  unfold Sq.g Sq.h; rw [e]; nlinarith

/-- exchange of the axes -/
def Sq.sw (S : Sq) : Sq := ⟨S.y, S.x, S.s, S.m, S.c, S.s_pos, S.m_nonneg, S.c_nonneg, by linarith [S.unit]⟩
/-- reflections -/
def Sq.fx (L : ℝ) (S : Sq) : Sq := ⟨L - S.x, S.y, S.s, S.m, S.c, S.s_pos, S.m_nonneg, S.c_nonneg, by linarith [S.unit]⟩
def Sq.fy (S : Sq) : Sq := ⟨S.x, 1 - S.y, S.s, S.m, S.c, S.s_pos, S.m_nonneg, S.c_nonneg, by linarith [S.unit]⟩

/-- `S` is before `R` on the x-axis -/
def XE (S R : Sq) : Prop := S.g + R.g ≤ R.x - S.x ∧ Before S R
/-- `S` is below `R` on the y-axis -/
def YE (S R : Sq) : Prop := XE S.sw R.sw

theorem Before.fx {S R : Sq} (L : ℝ) (h : Before S R) : Before (R.fx L) (S.fx L) := by
  obtain ⟨z, hz⟩ := h
  refine ⟨-z, ?_⟩
  simp only [Sq.fx, rho_swap]; linarith
theorem Before.fy {S R : Sq} (h : Before S R) : Before S.fy R.fy := by
  obtain ⟨z, hz⟩ := h
  refine ⟨-z, ?_⟩
  simp only [Sq.fy, rho_swap]; linarith

theorem g_swap (x y s c m : ℝ) (a b d e) (a' b' d' e') : Sq.g ⟨x, y, s, m, c, a, b, d, e⟩ = Sq.g ⟨x, y, s, c, m, a', b', d', e'⟩ := by
  unfold Sq.g; simp only; rw [add_comm m c]
@[simp] theorem g_sw (S : Sq) : S.sw.g = S.g := by unfold Sq.g Sq.sw; simp only; rw [add_comm]
@[simp] theorem g_fx (S : Sq) (L : ℝ) : (S.fx L).g = S.g := by unfold Sq.g Sq.fx; simp only; rw [add_comm]
@[simp] theorem g_fy (S : Sq) : S.fy.g = S.g := by unfold Sq.g Sq.fy; simp only; rw [add_comm]

theorem XE.fx {S R : Sq} (L : ℝ) (h : XE S R) : XE (R.fx L) (S.fx L) := by
  refine ⟨?_, h.2.fx L⟩
  have := h.1
  rw [g_fx, g_fx]; simp only [Sq.fx]; linarith
theorem XE.fy {S R : Sq} (h : XE S R) : XE S.fy R.fy := by
  refine ⟨?_, h.2.fy⟩
  have := h.1
  rw [g_fy, g_fy]; simp only [Sq.fy]; linarith
theorem YE.fy {S R : Sq} (h : YE S R) : YE R.fy S.fy := by
  have := XE.fx 1 h; exact this
theorem YE.fx {S R : Sq} (L : ℝ) (h : YE S R) : YE (S.fx L) (R.fx L) := by
  unfold YE at h ⊢
  refine ⟨?_, ?_⟩
  · have := h.1
    simp only [g_sw, g_fx] at this ⊢; exact this
  · obtain ⟨z, hz⟩ := h.2
    refine ⟨-z, ?_⟩
    simp only [Sq.fx, Sq.sw] at hz ⊢
    rw [rho_swap, rho_swap]; linarith

theorem In.fx {S : Sq} {L : ℝ} (h : S.In L) : (S.fx L).In L := by
  obtain ⟨a, b, c, d⟩ := h
  constructor <;> simp only [Sq.fx] <;> linarith
theorem In.fy {S : Sq} {L : ℝ} (h : S.In L) : S.fy.In L := by
  obtain ⟨a, b, c, d⟩ := h
  constructor <;> simp only [Sq.fy] <;> linarith

/-- the width is at least `1/u` of the size of the normal -/
theorem wid_ge (S : Sq) (α β : ℝ) : (|α| + |β|) / (S.c + S.m) ≤ wid S α β := by
  have hu := S.u1
  rw [div_le_iff₀ (by linarith)]
  unfold wid
  have hc := S.c_nonneg; have hm := S.m_nonneg; have e := S.unit
  have e1 : α = (α * S.c + β * S.m) * S.c - (β * S.c - α * S.m) * S.m := by
    have : α = α * (S.c ^ 2 + S.m ^ 2) := by rw [e, mul_one]
    linarith
  have e2 : β = (α * S.c + β * S.m) * S.m + (β * S.c - α * S.m) * S.c := by
    have : β = β * (S.c ^ 2 + S.m ^ 2) := by rw [e, mul_one]
    linarith
  have a1 : |α| ≤ |α * S.c + β * S.m| * S.c + |β * S.c - α * S.m| * S.m := by
    calc |α| = |(α * S.c + β * S.m) * S.c - (β * S.c - α * S.m) * S.m| := by rw [← e1]
      _ ≤ |(α * S.c + β * S.m) * S.c| + |(β * S.c - α * S.m) * S.m| := abs_sub _ _
      _ = _ := by rw [abs_mul, abs_mul, abs_of_nonneg hc, abs_of_nonneg hm]
  have a2 : |β| ≤ |α * S.c + β * S.m| * S.m + |β * S.c - α * S.m| * S.c := by
    calc |β| = |(α * S.c + β * S.m) * S.m + (β * S.c - α * S.m) * S.c| := by rw [← e2]
      _ ≤ |(α * S.c + β * S.m) * S.m| + |(β * S.c - α * S.m) * S.c| := abs_add_le _ _
      _ = _ := by rw [abs_mul, abs_mul, abs_of_nonneg hc, abs_of_nonneg hm]
  linarith

theorem before_of_pos {S R : Sq} {α β : ℝ} (g : 0 < α)
    (hh : S.s * wid S α β / 2 + R.s * wid R α β / 2 ≤ α * (R.x - S.x) + β * (R.y - S.y)) : Before S R := by
  refine ⟨β / α, ?_⟩
  rw [wid_scale S β g.ne', wid_scale R β g.ne', abs_of_pos g] at hh
  have e : α * (R.x - S.x) + β * (R.y - S.y) = α * ((R.x - S.x) + β / α * (R.y - S.y)) := by field_simp
  rw [e] at hh
  refine le_of_mul_le_mul_left ?_ g
  linarith

theorem wid_neg (S : Sq) (α β : ℝ) : wid S (-α) (-β) = wid S α β := by
  unfold wid
  rw [show -α * S.c + -β * S.m = -(α * S.c + β * S.m) by ring, show -β * S.c - -α * S.m = -(β * S.c - α * S.m) by ring, abs_neg, abs_neg]
theorem wid_sw (S : Sq) (α β : ℝ) : wid S.sw β α = wid S α β := by
  unfold wid Sq.sw; simp only
  rw [show β * S.m + α * S.c = α * S.c + β * S.m by ring, show α * S.m - β * S.c = -(β * S.c - α * S.m) by ring, abs_neg]

/-- scheduling lemma: two disjoint squares are joined on one of the axes -/
theorem edge {S R : Sq} (h : Disjoint S.set R.set) : XE S R ∨ XE R S ∨ YE S R ∨ YE R S := by
  obtain ⟨α, β, ne, hh⟩ := separate h
  have hG : (|α| + |β|) * (S.g + R.g) ≤ α * (R.x - S.x) + β * (R.y - S.y) := by
    have k1 := mul_le_mul_of_nonneg_left (wid_ge S α β) S.s_pos.le
    have k2 := mul_le_mul_of_nonneg_left (wid_ge R α β) R.s_pos.le
    have e : (|α| + |β|) * (S.g + R.g) = S.s * ((|α| + |β|) / (S.c + S.m)) / 2 + R.s * ((|α| + |β|) / (R.c + R.m)) / 2 := by unfold Sq.g; ring
    rw [e]; linarith
  have hh' : R.s * wid R (-α) (-β) / 2 + S.s * wid S (-α) (-β) / 2 ≤ -α * (S.x - R.x) + -β * (S.y - R.y) := by
    rw [wid_neg, wid_neg]; linarith
  have G := add_pos S.g_pos R.g_pos
  by_contra q
  simp only [not_or] at q
  obtain ⟨q1, q2, q3, q4⟩ := q
  have X : α * (R.x - S.x) ≤ |α| * (S.g + R.g) ∧ (α ≠ 0 → α * (R.x - S.x) < |α| * (S.g + R.g)) := by
    rcases lt_trichotomy α 0 with g | g | g
    · have : ¬ (R.g + S.g ≤ S.x - R.x) := fun k => q2 ⟨k, before_of_pos (neg_pos.mpr g) hh'⟩
      rw [not_le] at this
      rw [abs_of_neg g]
      have := mul_lt_mul_of_pos_left this (neg_pos.mpr g)
      constructor <;> intros <;> linarith
    · subst g; simp
    · have : ¬ (S.g + R.g ≤ R.x - S.x) := fun k => q1 ⟨k, before_of_pos g hh⟩
      rw [not_le] at this
      rw [abs_of_pos g]
      have := mul_lt_mul_of_pos_left this g
      constructor <;> intros <;> linarith
  have Y : β * (R.y - S.y) ≤ |β| * (S.g + R.g) ∧ (β ≠ 0 → β * (R.y - S.y) < |β| * (S.g + R.g)) := by
    rcases lt_trichotomy β 0 with g | g | g
    · have : ¬ (R.g + S.g ≤ S.y - R.y) := fun k => q4 ⟨by rw [g_sw, g_sw]; exact k, before_of_pos (α := -β) (β := -α) (neg_pos.mpr g) (by
        rw [wid_sw, wid_sw]; simp only [Sq.sw]; linarith)⟩
      rw [not_le] at this
      rw [abs_of_neg g]
      have := mul_lt_mul_of_pos_left this (neg_pos.mpr g)
      constructor <;> intros <;> linarith
    · subst g; simp
    · have : ¬ (S.g + R.g ≤ R.y - S.y) := fun k => q3 ⟨by rw [g_sw, g_sw]; exact k, before_of_pos (α := β) (β := α) g (by
        rw [wid_sw, wid_sw]; simp only [Sq.sw]; linarith)⟩
      rw [not_le] at this
      rw [abs_of_pos g]
      have := mul_lt_mul_of_pos_left this g
      constructor <;> intros <;> linarith
  rcases ne with n | n
  · have := X.2 n; have := Y.1; linarith
  · have := Y.2 n; have := X.1; linarith

/-- `β(S) = s - s/u` -/
noncomputable def Sq.b (S : Sq) : ℝ := S.s - 2 * S.g
theorem b_eq (S : Sq) : S.b = S.s - S.s / (S.c + S.m) := by unfold Sq.b Sq.g; ring
theorem b1 (S : Sq) : S.b ≤ 293 / 1000 * S.s := by rw [b_eq]; exact beta1 S.c_nonneg S.m_nonneg S.unit S.s_pos.le
theorem b2 {S : Sq} {L : ℝ} (h : S.In L) : S.b ≤ S.s - S.s ^ 2 := by
  rw [b_eq]; exact beta2 S.u1 S.s_pos.le (by linarith [h.bot, h.top])
theorem b0 (S : Sq) : 0 ≤ S.b := by
  rw [b_eq]
  have : S.s / (S.c + S.m) ≤ S.s := div_le_self S.s_pos.le S.u1
  linarith

section facts
variable {A B C D : Sq} {L : ℝ}
theorem X2 (a : A.In L) (b : B.In L) (h : XE A B) : A.s + B.s ≤ L := by
  have := h.1; have := A.gh; have := B.gh; have := a.left; have := b.right
  unfold Sq.h at *; linarith
theorem Y2 (a : A.In L) (b : B.In L) (h : YE A B) : A.s + B.s ≤ 1 := by
  have := h.1; have := A.gh; have := B.gh; have := a.bot; have := b.top
  rw [g_sw, g_sw] at *; simp only [Sq.sw] at *; unfold Sq.h at *; linarith
theorem X3 (a : A.In L) (c : C.In L) (h : XE A B) (h' : XE B C) : A.s + B.s + C.s ≤ L + B.b := by
  have := h.1; have := h'.1; have := A.gh; have := C.gh; have := a.left; have := c.right
  unfold Sq.h Sq.b at *; linarith
theorem Y3 (a : A.In L) (c : C.In L) (h : YE A B) (h' : YE B C) : A.s + B.s + C.s ≤ 1 + B.b := by
  have := h.1; have := h'.1; have := A.gh; have := C.gh; have := a.bot; have := c.top
  rw [g_sw, g_sw] at *; simp only [Sq.sw] at *; unfold Sq.h Sq.b at *; linarith
theorem X4 (a : A.In L) (d : D.In L) (h : XE A B) (h' : XE B C) (h'' : XE C D) : A.s + B.s + C.s + D.s ≤ L + B.b + C.b := by
  have := h.1; have := h'.1; have := h''.1; have := A.gh; have := D.gh; have := a.left; have := d.right
  unfold Sq.h Sq.b at *; linarith
end facts

/-- the total is above the target -/
def Big (L t : ℝ) : Prop := (L ≤ 5 / 3 ∧ L + 2 / 3 < t) ∨ (5 / 3 ≤ L ∧ (L + 3) / 2 < t)

section easy
variable {S0 S1 S2 S3 : Sq} {L : ℝ} (hL : 4 / 3 ≤ L) (hL2 : L ≤ 2) (i0 : S0.In L) (i1 : S1.In L) (i2 : S2.In L) (i3 : S3.In L)
  (hT : Big L (S0.s + S1.s + S2.s + S3.s))
include hL i0 i1 i2 i3 hT

theorem shM (e1 : YE S0 S1) (e2 : YE S2 S3) : False := by
  have := Y2 i0 i1 e1; have := Y2 i2 i3 e2
  rcases hT with ⟨a, b⟩ | ⟨a, b⟩ <;> linarith

include hL2 in
theorem shC4 (e1 : XE S0 S1) (e2 : XE S1 S2) (e3 : XE S2 S3) : False := by
  have := X4 i0 i3 e1 e2 e3
  have := b2 i1; have := b2 i2
  have := sq_nonneg (S1.s - 1 / 2); have := sq_nonneg (S2.s - 1 / 2)
  rcases hT with ⟨a, b⟩ | ⟨a, b⟩ <;> nlinarith

theorem shS5 (e1 : YE S0 S1) (e2 : YE S0 S2) (e3 : YE S3 S0) : False := by
  have := Y3 i3 i1 e3 e1; have := Y3 i3 i2 e3 e2; have := Y2 i0 i1 e1; have := Y2 i0 i2 e2; have := Y2 i3 i0 e3
  have := b1 S0; have := b2 i0; have := s_le_one i1; have := s_le_one i2; have := s_le_one i3
  have := sq_nonneg (S0.s - 1 / 2)
  rcases hT with ⟨a, b⟩ | ⟨a, b⟩ <;> nlinarith

theorem shS6 (e1 : XE S0 S1) (e2 : XE S0 S2) (e3 : XE S3 S0) (e4 : YE S1 S2) (e5 : YE S2 S3) : False := by
  have := X3 i3 i1 e3 e1; have := X3 i3 i2 e3 e2; have := X2 i0 i1 e1; have := X2 i0 i2 e2; have := X2 i3 i0 e3
  have := Y3 i1 i3 e4 e5; have := Y2 i1 i2 e4; have := Y2 i2 i3 e5
  have := b1 S0; have := b1 S2; have := b2 i0; have := b2 i2; have := s_le_one i0
  have := sq_nonneg (S0.s - 1 / 2); have := sq_nonneg (S2.s - 1 / 2); have := sq_nonneg (S0.s - 7 / 10); have := sq_nonneg (S2.s - 7 / 10)
  rcases hT with ⟨a, b⟩ | ⟨a, b⟩ <;> nlinarith

theorem shS7 (e1 : XE S0 S1) (e2 : XE S0 S2) (e3 : XE S1 S3) (e4 : YE S1 S2) (e5 : YE S2 S3) : False := by
  have := X3 i0 i3 e1 e3; have := X2 i0 i1 e1; have := X2 i0 i2 e2; have := X2 i1 i3 e3
  have := Y3 i1 i3 e4 e5; have := Y2 i1 i2 e4; have := Y2 i2 i3 e5
  have := b1 S1; have := b1 S2; have := b2 i1; have := b2 i2; have := s_le_one i0
  have := sq_nonneg (S1.s - 1 / 2); have := sq_nonneg (S2.s - 1 / 2); have := sq_nonneg (S1.s - 7 / 10); have := sq_nonneg (S2.s - 7 / 10)
  rcases hT with ⟨a, b⟩ | ⟨a, b⟩ <;> nlinarith

theorem shS8 (e1 : XE S0 S1) (e2 : XE S1 S2) (e3 : YE S0 S3) (e4 : YE S1 S3) (e5 : YE S2 S3) : False := by
  have := X3 i0 i2 e1 e2; have := X2 i0 i1 e1; have := X2 i1 i2 e2
  have := Y2 i0 i3 e3; have := Y2 i1 i3 e4; have := Y2 i2 i3 e5
  have := b1 S1; have := b2 i1; have := s_le_one i0; have := s_le_one i2
  have := sq_nonneg (S1.s - 1 / 2); have := sq_nonneg (S1.s - 7 / 10)
  rcases hT with ⟨a, b⟩ | ⟨a, b⟩ <;> nlinarith

theorem shS9 (e1 : XE S0 S1) (e2 : XE S0 S2) (e3 : XE S3 S0) (e4 : YE S1 S3) (e5 : YE S3 S2) : False := by
  have := X3 i3 i1 e3 e1; have := X3 i3 i2 e3 e2; have := X2 i0 i1 e1; have := X2 i0 i2 e2; have := X2 i3 i0 e3
  have := Y3 i1 i2 e4 e5; have := Y2 i1 i3 e4; have := Y2 i3 i2 e5
  have := b1 S0; have := b1 S3; have := b2 i0; have := b2 i3; have := s_le_one i0
  have := sq_nonneg (S0.s - 1 / 2); have := sq_nonneg (S3.s - 1 / 2); have := sq_nonneg (S0.s - 7 / 10); have := sq_nonneg (S3.s - 7 / 10)
  rcases hT with ⟨a, b⟩ | ⟨a, b⟩ <;> nlinarith
end easy
end Stanley
