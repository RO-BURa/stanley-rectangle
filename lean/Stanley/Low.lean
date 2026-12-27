/- Two small squares next to each other below (or above) a third one: no loss at all. -/
import Stanley.Wide
namespace Stanley

theorem rho_neg (c m z : ℝ) : rho c m (-z) = rho m c z := by
  unfold rho
  rw [show c + -z * m = -(z * m - c) by ring, show -z * c - m = -(m + z * c) by ring, abs_neg, abs_neg]; ring

/-- potential with different weights for the two signs -/
noncomputable def pot (P N a : ℝ) : ℝ := if 0 ≤ a then P * a else -(N * a)
theorem pot_pos {P N a : ℝ} (h : 0 ≤ a) : pot P N a = P * a := by unfold pot; rw [if_pos h]
theorem pot_neg {P N a : ℝ} (h : a ≤ 0) : pot P N a = -(N * a) := by
  rcases h.lt_or_eq with g | g
  · unfold pot; rw [if_neg (by linarith)]
  · subst g; unfold pot; simp
theorem pot_abs (n a : ℝ) : pot n n a = n * |a| := by
  rcases le_total 0 a with h | h
  · rw [pot_pos h, abs_of_nonneg h]
  · rw [pot_neg h, abs_of_nonpos h]; ring

/-- the step for a square `Q` whose centre is at distance at least `e + g` below the middle -/
theorem cond_low {Q : Sq} {L P N P' N' e α β C : ℝ} (hQ : Q.In L) (hy : Q.y ≤ 1 / 2 - e - Q.g)
    (hα : α ≤ 1) (hβ : β ≤ 1) (hs : α + β = 3 / 2)
    (h1 : 1 / 2 - Q.s + P' ≤ 0) (h2 : P' ≤ P) (h3 : -(1 / 2 * Q.s + e) ≤ P) (h4 : N' ≤ 1 / 2 * Q.s + e)
    (h5 : 1 / 2 - α * Q.s ≤ N) (h6 : 1 / 2 - β * Q.s + P' ≤ 0) (h7 : N' ≤ N) (h8 : 1 / 2 - Q.s ≤ N) :
    Cond Q (pot P' N') C (pot P N) C := by
  intro a b
  have w := full_window hQ a b
  have s0 := Q.s_pos
  have hc := Q.c_nonneg; have hm := Q.m_nonneg; have hu := Q.unit
  have hu' : Q.m ^ 2 + Q.c ^ 2 = 1 := by linarith
  have eg : ∀ r : ℝ, Q.s * (r / (Q.c + Q.m)) / 2 = r * Q.g := by intro r; unfold Sq.g; ring
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
  · rw [pot_pos ha, pot_pos hb]
    rcases le_total a b with r | r
    · have k := mul_le_mul_of_nonneg_left (K_same Q (mul_nonneg ha hb)) s0.le
      rw [abs_of_nonpos (by linarith : a - b ≤ 0)] at k w
      have := mul_nonneg (sub_nonneg.mpr r) (neg_nonneg.mpr h1)
      have := mul_nonneg ha (sub_nonneg.mpr h2)
      linarith
    · have k := mul_le_mul_of_nonneg_left (K_core hc hm hu hb (sub_nonneg.mpr r)) s0.le
      rw [show b + (a - b) = a by ring] at k
      have := eg (a - b)
      have := mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr r)
      have := mul_nonneg hb (sub_nonneg.mpr h2)
      have := mul_nonneg (sub_nonneg.mpr r) (show 0 ≤ P + 1 / 2 * Q.s + e by linarith)
      have := mul_nonneg (sub_nonneg.mpr r) s0.le
      linarith
  · rw [pot_pos ha, pot_neg hb]
    have k := (K_opp hc hm hu ha (neg_nonneg.mpr hb)).2
    rw [neg_neg] at k
    have il := inner_loss hc hm hu
    have ab : 0 ≤ a - b := by linarith
    have k' := mul_le_mul_of_nonneg_left k s0.le
    unfold K at k'
    rw [abs_of_nonneg ab] at k'
    have t1 := mul_le_mul_of_nonneg_left il (mul_nonneg s0.le ab)
    have e1 : Q.s * (a - b) * (Q.c + Q.m - 1 / (Q.c + Q.m)) = Q.s * ((a - b) * (Q.c + Q.m)) - 2 * ((a - b) * Q.g) := by
      unfold Sq.g; ring
    have t2 := mul_le_mul_of_nonneg_left hy ab
    have t3 := mul_nonneg ha (show 0 ≤ P + 1 / 2 * Q.s + e by linarith)
    have t4 := mul_nonneg (neg_nonneg.mpr hb) (sub_nonneg.mpr h4)
    have t5 := mul_nonneg ab s0.le
    nlinarith
  · rw [pot_neg ha, pot_pos hb]
    obtain ⟨k1, -, k2, -⟩ := E1 hc hm hu (neg_nonneg.mpr ha) hb
    rw [neg_neg] at k1 k2
    have k : 1 + α * (-a) + β * b ≤ K Q.c Q.m a b := by
      have a1 := mul_le_mul_of_nonneg_left k1 (show 0 ≤ 2 * α - 1 by linarith)
      have a2 := mul_le_mul_of_nonneg_left k2 (show 0 ≤ 2 * β - 1 by linarith)
      have e1 : β = 3 / 2 - α := by linarith
      subst e1; linarith
    have k' := mul_le_mul_of_nonneg_left k s0.le
    rw [abs_of_nonpos (by linarith : a - b ≤ 0)] at w
    have := mul_nonneg (neg_nonneg.mpr ha) (sub_nonneg.mpr h5)
    have := mul_nonneg hb (neg_nonneg.mpr h6)
    linarith
  · rw [pot_neg ha, pot_neg hb]
    rcases le_total a b with r | r
    · have k := mul_le_mul_of_nonneg_left (K_same Q (mul_nonneg_of_nonpos_of_nonpos ha hb)) s0.le
      rw [abs_of_nonpos (by linarith : a - b ≤ 0)] at k w
      have := mul_nonneg (sub_nonneg.mpr r) (sub_nonneg.mpr h8)
      have := mul_nonneg (neg_nonneg.mpr hb) (sub_nonneg.mpr h7)
      linarith
    · have k := mul_le_mul_of_nonneg_left (K_core hm hc hu' (neg_nonneg.mpr ha) (sub_nonneg.mpr r)) s0.le
      rw [← rho_neg Q.c Q.m (-a + (a - b)), ← rho_neg Q.c Q.m (-a), show -(-a + (a - b)) = b by ring, neg_neg, add_comm Q.m Q.c] at k
      have := eg (a - b)
      have := mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr r)
      have := mul_nonneg (neg_nonneg.mpr ha) (sub_nonneg.mpr h7)
      have := mul_nonneg (sub_nonneg.mpr r) (sub_nonneg.mpr h4)
      have := mul_nonneg (sub_nonneg.mpr r) s0.le
      linarith

/-- choice of the weights -/
theorem weights {s t N : ℝ} (s0 : 0 < s) (ht : t ≤ s) (hN : 1 / 2 - s ≤ N) (hN' : 1 / 2 - 3 / 2 * s + t ≤ N) :
    ∃ α β : ℝ, α ≤ 1 ∧ β ≤ 1 ∧ α + β = 3 / 2 ∧ 1 / 2 - α * s ≤ N ∧ t ≤ β * s := by
  rcases le_total t (s / 2) with h | h
  · exact ⟨1, 1 / 2, le_rfl, by norm_num, by norm_num, by linarith, by linarith⟩
  · have e : t / s * s = t := by field_simp
    refine ⟨3 / 2 - t / s, t / s, ?_, by rw [div_le_one s0]; exact ht, by ring, by rw [sub_mul, e]; linarith, e.ge⟩
    have : 1 / 2 ≤ t / s := by rw [le_div_iff₀ s0]; linarith
    linarith

theorem chain_low {L D d : ℝ} {b c : Sq} {l1 l2 : List Sq} (hD0 : 0 ≤ D) (hD : D ≤ 1 / 3)
    (ib : b.In L) (ic : c.In L) (B1 : Bigs L D l1) (B2 : Bigs L D l2)
    (hb : 1 / 6 + D ≤ b.s) (hc : 1 / 6 + D ≤ c.s) (hd : 2 / 3 - D / 2 ≤ d) (bd : b.s + d ≤ 1) (cd : c.s + d ≤ 1) (hσ : 7 / 6 + D ≤ b.s + c.s + d)
    (yb : b.y ≤ 1 / 2 - (d - 1 / 2) - b.g) (yc : c.y ≤ 1 / 2 - (d - 1 / 2) - c.g)
    (ch : List.IsChain Before (l1 ++ b :: c :: l2)) : tot (l1 ++ b :: c :: l2) ≤ L := by
  have cb : List.IsChain Before (b :: c :: l2) := (List.isChain_append.mp ch).2.1
  obtain ⟨N, n1, n2, n3⟩ : ∃ N, 1 / 2 - c.s ≤ N ∧ 1 / 2 - 3 / 2 * c.s + D ≤ N ∧ (N = 1 / 2 - c.s ∨ N = 1 / 2 - 3 / 2 * c.s + D) :=
    ⟨max (1 / 2 - c.s) (1 / 2 - 3 / 2 * c.s + D), le_max_left _ _, le_max_right _ _, max_choice _ _⟩
  obtain ⟨P, p1, p2, p3⟩ : ∃ P, 1 / 2 - d - 1 / 2 * c.s ≤ P ∧ D - 1 / 2 ≤ P ∧ (P = 1 / 2 - d - 1 / 2 * c.s ∨ P = D - 1 / 2) :=
    ⟨max (1 / 2 - d - 1 / 2 * c.s) (D - 1 / 2), le_max_left _ _, le_max_right _ _, max_choice _ _⟩
  -- the step at `c`
  obtain ⟨α, β, a1, a2, a3, a4, a5⟩ := weights (t := D) (N := N) c.s_pos (by linarith) n1 n2
  have N1 : N ≤ 1 / 2 - D := by rcases n3 with h | h <;> linarith
  have N2 : N ≤ 1 / 2 * b.s + (d - 1 / 2) := by rcases n3 with h | h <;> linarith
  have P1 : P ≤ 1 / 2 - D := by rcases p3 with h | h <;> linarith
  have P2 : 1 / 2 + P ≤ b.s := by rcases p3 with h | h <;> linarith
  have P3 : 1 / 2 - 3 / 2 * b.s + (1 / 2 + P) ≤ 1 / 2 - D := by rcases p3 with h | h <;> linarith
  have c1 : Cond c (fun a => (D - 1 / 2) * |a|) 0 (pot P N) 0 := by
    have := cond_low (P := P) (N := N) (P' := D - 1 / 2) (N' := D - 1 / 2) (C := 0) ic yc a1 a2 a3 (by linarith) p2 (by linarith) (by linarith) a4 (by linarith) (by linarith) n1
    intro x y; have := this x y; rwa [pot_abs] at this
  have s1 : Suf L (pot P N) 0 (c :: l2) := front hD ic B2 cb.tail le_rfl c1
  -- the step at `b`
  obtain ⟨Z, z1, z2, z3, z4, z5, z6⟩ : ∃ Z, 1 / 2 - b.s ≤ Z ∧ 1 / 2 - 3 / 2 * b.s + (1 / 2 + P) ≤ Z ∧ N ≤ Z ∧ P ≤ Z ∧ -(1 / 2 * b.s + (d - 1 / 2)) ≤ Z ∧ Z ≤ 1 / 2 - D :=
    ⟨1 / 2 - D, by linarith, P3, N1, P1, by linarith, le_rfl⟩
  obtain ⟨α', β', b1, b2, b3, b4, b5⟩ := weights (t := 1 / 2 + P) (N := Z) b.s_pos P2 z1 z2
  have c2 : Cond b (pot P N) 0 (fun a => Z * |a|) 0 := by
    have := cond_low (P := Z) (N := Z) (P' := P) (N' := N) (C := 0) ib yb b1 b2 b3 (by linarith) z4 z5 N2 b4 (by linarith) z3 z1
    intro x y; have := this x y; rwa [pot_abs] at this
  have s2 : Suf L (fun a => Z * |a|) 0 (b :: c :: l2) := suf_step s1 (List.isChain_cons_cons.mp cb).1 c2
  have s3 := pass_bigs hD (n := Z) (by linarith) z6 l1 b (c :: l2) B1 ch s2
  cases h : l1 ++ b :: c :: l2 with
  | nil => simp at h
  | cons T r =>
    rw [h] at s3
    have := suf_end (S := T) (C := 0) ?_ s3 (by simp)
    · linarith
    cases l1 with
    | nil => simp only [List.nil_append, List.cons.injEq] at h; rw [← h.1]; exact ib
    | cons U l1 => simp only [List.cons_append, List.cons.injEq] at h; rw [← h.1]; exact B1.inn U (by simp)

/-- reflected version -/
theorem chain_high {L D d : ℝ} {b c : Sq} {l1 l2 : List Sq} (hD0 : 0 ≤ D) (hD : D ≤ 1 / 3)
    (ib : b.In L) (ic : c.In L) (B1 : Bigs L D l1) (B2 : Bigs L D l2)
    (hb : 1 / 6 + D ≤ b.s) (hc : 1 / 6 + D ≤ c.s) (hd : 2 / 3 - D / 2 ≤ d) (bd : b.s + d ≤ 1) (cd : c.s + d ≤ 1) (hσ : 7 / 6 + D ≤ b.s + c.s + d)
    (yb : 1 / 2 + (d - 1 / 2) + b.g ≤ b.y) (yc : 1 / 2 + (d - 1 / 2) + c.g ≤ c.y)
    (ch : List.IsChain Before (l1 ++ b :: c :: l2)) : tot (l1 ++ b :: c :: l2) ≤ L := by
  have B : ∀ l, Bigs L D l → Bigs L D (l.map Sq.fy) := by
    intro l h
    constructor <;> intro R hR <;> rw [List.mem_map] at hR <;> obtain ⟨Q, hQ, rfl⟩ := hR
    · exact In.fy (h.inn Q hQ)
    · exact h.size Q hQ
  have ch' := List.isChain_map_of_isChain (f := Sq.fy) (S := Before) (fun a b (h : Before a b) => h.fy) ch
  rw [List.map_append, List.map_cons, List.map_cons] at ch'
  have := chain_low (d := d) hD0 hD (In.fy ib) (In.fy ic) (B _ B1) (B _ B2) hb hc hd bd cd hσ
    (by rw [g_fy]; simp only [Sq.fy]; linarith) (by rw [g_fy]; simp only [Sq.fy]; linarith) ch'
  have e : tot (l1.map Sq.fy ++ b.fy :: c.fy :: l2.map Sq.fy) = tot (l1 ++ b :: c :: l2) := by
    have : l1.map Sq.fy ++ b.fy :: c.fy :: l2.map Sq.fy = (l1 ++ b :: c :: l2).map Sq.fy := by simp
    rw [this]; unfold tot; rw [List.map_map]; rfl
  rwa [e] at this
end Stanley
