/- Between `n - 5/2` and `n - 7/3`: chains through two small squares. -/
import Stanley.Steps
namespace Stanley

/-- the numbers: `D` bounds the total deficit of the big squares -/
structure Bigs (L D : ℝ) (l : List Sq) : Prop where
  inn : ∀ R ∈ l, R.In L
  size : ∀ R ∈ l, 1 - R.s ≤ D

theorem Bigs.tail {L D : ℝ} {S : Sq} {l : List Sq} (h : Bigs L D (S :: l)) : Bigs L D l :=
  ⟨fun R hR => h.inn R (List.mem_cons_of_mem _ hR), fun R hR => h.size R (List.mem_cons_of_mem _ hR)⟩

/-- passing big squares -/
theorem pass_bigs {L D n C : ℝ} (hD : D ≤ 1 / 3) (n1 : D - 1 / 2 ≤ n) (n2 : n ≤ 1 / 2 - D) :
    ∀ (l : List Sq) (S : Sq) (r : List Sq), Bigs L D l → List.IsChain Before (l ++ S :: r) → Suf L (fun a => n * |a|) C (S :: r) →
      Suf L (fun a => n * |a|) C (l ++ S :: r) := by
  intro l
  induction l with
  | nil => intro S r _ _ h; exact h
  | cons Q l ih =>
    intro S r hB hc h
    have hQ := hB.inn Q (by simp)
    have sQ := hB.size Q (by simp)
    have c := cond_pass (Q := Q) (n := n) (n' := n) (C := C) hQ (by linarith) (by linarith) le_rfl (by linarith)
    have k := ih S r hB.tail hc.tail h
    cases l with
    | nil => exact suf_step k (List.isChain_cons_cons.mp hc).1 c
    | cons T l => exact suf_step k (List.isChain_cons_cons.mp hc).1 c

/-- a list of big squares only, possibly empty -/
theorem only_bigs {L D : ℝ} (hD : D ≤ 1 / 3) : ∀ (l : List Sq), Bigs L D l → l ≠ [] → List.IsChain Before l → Suf L (fun a => (D - 1 / 2) * |a|) 0 l := by
  intro l
  induction l with
  | nil => intro _ h; exact absurd rfl h
  | cons Q l ih =>
    intro hB _ hc
    have hQ := hB.inn Q (by simp)
    have sQ := hB.size Q (by simp)
    have c := cond_pass (Q := Q) (n := D - 1 / 2) (n' := D - 1 / 2) (C := 0) hQ (by linarith) (by linarith) le_rfl (by linarith)
    cases l with
    | nil => exact suf_base hQ (by simp) le_rfl c
    | cons T l => exact suf_step (ih hB.tail (by simp) hc.tail) (List.isChain_cons_cons.mp hc).1 c

/-- one square in front of big ones -/
theorem front {L D C : ℝ} {V : ℝ → ℝ} (hD : D ≤ 1 / 3) {Q : Sq} {l : List Sq} (hQ : Q.In L) (hB : Bigs L D l) (hc : List.IsChain Before (Q :: l)) (h0 : 0 ≤ C)
    (c : Cond Q (fun a => (D - 1 / 2) * |a|) 0 V C) : Suf L V C (Q :: l) := by
  cases l with
  | nil => exact suf_base hQ (by simp) le_rfl c
  | cons T l => exact suf_step (only_bigs hD _ hB (by simp) hc.tail) (List.isChain_cons_cons.mp hc).1 c

/-- **Two small squares with a big one between them.** `κ` measures the uncovered height. -/
theorem chain_between {L D κ : ℝ} {b c o : Sq} {l1 m1 m2 l2 : List Sq} (hD0 : 0 ≤ D) (hD : D ≤ 1 / 3)
    (ib : b.In L) (ic : c.In L) (io : o.In L) (so : 1 - o.s ≤ D) (B1 : Bigs L D l1) (B2 : Bigs L D m1) (B3 : Bigs L D m2) (B4 : Bigs L D l2)
    (hb : 1 / 6 + D ≤ b.s) (hc : 1 / 6 + D ≤ c.s) (hb1 : b.s ≤ 1 - D) (hc1 : c.s ≤ 1 - D)
    (κ0 : 0 ≤ κ) (κ1 : 3 * κ ≤ 2 * (1 - D))
    (hκ : 1 - b.s - c.s + max 0 (D - c.s / 2) + max 0 (D - b.s / 2) ≤ κ)
    (ch : List.IsChain Before (l1 ++ b :: (m1 ++ o :: (m2 ++ c :: l2)))) :
    tot (l1 ++ b :: (m1 ++ o :: (m2 ++ c :: l2))) ≤ L + 382 / 1000 * κ / (1 - D) := by
  have d1 : 0 < 1 - D := by linarith
  have x0 := le_max_left (0:ℝ) (D - c.s / 2); have x1 := le_max_right (0:ℝ) (D - c.s / 2)
  have y0 := le_max_left (0:ℝ) (D - b.s / 2); have y1 := le_max_right (0:ℝ) (D - b.s / 2)
  have x2 : max 0 (D - c.s / 2) ≤ D / 2 - 1 / 12 ∨ max 0 (D - c.s / 2) = 0 := by
    rcases max_choice (0:ℝ) (D - c.s / 2) with h | h
    · exact Or.inr h
    · left; rw [h]; linarith
  have y2 : max 0 (D - b.s / 2) ≤ D / 2 - 1 / 12 ∨ max 0 (D - b.s / 2) = 0 := by
    rcases max_choice (0:ℝ) (D - b.s / 2) with h | h
    · exact Or.inr h
    · left; rw [h]; linarith
  obtain ⟨X, hX⟩ : ∃ X, X = max 0 (D - c.s / 2) := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = max 0 (D - b.s / 2) := ⟨_, rfl⟩
  rw [← hX] at x0 x1 x2 hκ; rw [← hY] at y0 y1 y2 hκ
  have X2 : X ≤ 1 / 12 := by rcases x2 with h | h <;> linarith
  have Y2 : Y ≤ 1 / 12 := by rcases y2 with h | h <;> linarith
  have Xc : 2 * X ≤ c.s / 2 + 1/12 := by linarith
  -- potentials: after `c`: `nc = 1/2 - c + X`; after `b`: `w = b - 1/2 - Y`; then `z`
  obtain ⟨y, hy⟩ : ∃ y, y = κ / (1 - D) := ⟨_, rfl⟩
  have yk : y * (1 - D) = κ := by rw [hy]; field_simp
  have y00 : 0 ≤ y := by rw [hy]; positivity
  have y23 : 3 * y ≤ 2 := by
    by_contra h; rw [not_le] at h
    have := mul_lt_mul_of_pos_right h d1; linarith
  obtain ⟨C, hC⟩ : ∃ C, C = 382 / 1000 * κ / (1 - D) := ⟨_, rfl⟩
  have Cy : C = 382 / 1000 * y := by rw [hC, hy]; ring
  have C0 : 0 ≤ C := by rw [Cy]; positivity
  have o1 := s_le_one io
  rw [← hC]
  have cl2 : List.IsChain Before (c :: l2) := by
    have h1 := (List.isChain_append.mp ch).2.1
    have h2 := (List.isChain_append.mp h1.tail).2.1
    exact (List.isChain_append.mp h2.tail).2.1
  have co : List.IsChain Before (o :: (m2 ++ c :: l2)) := (List.isChain_append.mp (List.isChain_append.mp ch).2.1.tail).2.1
  have cb : List.IsChain Before (b :: (m1 ++ o :: (m2 ++ c :: l2))) := (List.isChain_append.mp ch).2.1
  have s1 : Suf L (fun a => (1 / 2 - c.s + X) * |a|) 0 (c :: l2) :=
    front hD ic B4 cl2 le_rfl (cond_pass ic (by linarith) (by linarith) (by linarith) (by linarith))
  have s2 := pass_bigs hD (n := 1 / 2 - c.s + X) (by linarith) (by linarith) m2 c l2 B3 co.tail s1
  have wo : 1 / 2 - 7 / 8 * o.s ≤ b.s - 1 / 2 - Y := by rcases y2 with h | h <;> linarith
  have wc : 1 / 2 - 7 / 8 * o.s + (1 / 2 - c.s + X) ≤ 0 := by rcases x2 with h | h <;> linarith
  have condo : Cond o (fun a => (1 / 2 - c.s + X) * |a|) 0 (fun a => (b.s - 1 / 2 - Y) * |a|) C := by
    refine cond_mid (x := 1 - 382 / 1000 * y) (y := y) io ?_ (by linarith) (by linarith) (by linarith) ?_ wo wc ?_
    · nlinarith
    · have : y * (1 - D) ≤ y * o.s := mul_le_mul_of_nonneg_left (by linarith) y00
      linarith
    · rw [Cy]; nlinarith [mul_nonneg y00 (sub_nonneg.mpr o1)]
  have s3 : Suf L (fun a => (b.s - 1 / 2 - Y) * |a|) C (o :: (m2 ++ c :: l2)) := by
    cases h : m2 ++ c :: l2 with
    | nil => simp at h
    | cons T r => rw [h] at s2 co; exact suf_step s2 (List.isChain_cons_cons.mp co).1 condo
  have s4 := pass_bigs hD (n := b.s - 1 / 2 - Y) (by linarith) (by linarith) m1 o (m2 ++ c :: l2) B2 cb.tail s3
  obtain ⟨z, z1, z2, z3, z4⟩ : ∃ z, 1 / 2 - b.s / 2 - Y ≤ z ∧ b.s - 1 / 2 - Y ≤ z ∧ D - 1 / 2 ≤ z ∧ z ≤ 1 / 2 - D := by
    refine ⟨max (1 / 2 - b.s / 2 - Y) (b.s - 1 / 2 - Y), le_max_left _ _, le_max_right _ _, le_trans ?_ (le_max_left _ _), max_le (by linarith) (by linarith)⟩
    linarith
  have s5 : Suf L (fun a => z * |a|) C (b :: (m1 ++ o :: (m2 ++ c :: l2))) := by
    cases h : m1 ++ o :: (m2 ++ c :: l2) with
    | nil => simp at h
    | cons T r => rw [h] at s4 cb; exact suf_step s4 (List.isChain_cons_cons.mp cb).1 (cond_pass ib (by linarith) (by linarith) (by linarith) (by linarith))
  have s6 := pass_bigs hD z3 z4 l1 b _ B1 ch s5
  cases h : l1 ++ b :: (m1 ++ o :: (m2 ++ c :: l2)) with
  | nil => simp at h
  | cons T r =>
    rw [h] at s6
    refine suf_end ?_ s6 (by simp)
    cases l1 with
    | nil => simp only [List.nil_append, List.cons.injEq] at h; rw [← h.1]; exact ib
    | cons U l1 => simp only [List.cons_append, List.cons.injEq] at h; rw [← h.1]; exact B1.inn U (by simp)

/-- what lies to the right of the extent of `c` -/
theorem right_out {L D : ℝ} (hD0 : 0 ≤ D) (hD : D ≤ 1 / 3) {c : Sq} {l : List Sq} (ic : c.In L) (hB : Bigs L D l) (dl : defect l ≤ D) (hc : 1 / 6 + D ≤ c.s)
    (ch : List.IsChain Before (c :: l)) : tot l ≤ L - c.x - c.h + defect l / 2 := by
  have dn : 0 ≤ defect l := defect_nonneg hB.inn
  cases l with
  | nil => have := ic.right; simp only [tot, List.map_nil, List.sum_nil]; unfold Sq.h at *; linarith
  | cons T l =>
    obtain ⟨b, hb⟩ := (List.isChain_cons_cons.mp ch).1
    have E : Bigs L (defect (T :: l)) (T :: l) := ⟨hB.inn, fun R hR => mem_defect hB.inn R hR⟩
    have h1 := only_bigs (by linarith) (T :: l) E (by simp) ch.tail b
    simp only [add_zero] at h1
    obtain ⟨δ, hδ⟩ : ∃ δ, δ = defect (T :: l) := ⟨_, rfl⟩
    rw [← hδ] at h1 dl dn ⊢
    -- lean over
    have lo : c.s * psi |b| ≤ c.s * (rho c.c c.m b - (c.c + c.m)) / 2 + |b| * c.h := by
      rcases le_total 0 b with g | g
      · rw [abs_of_nonneg g]; exact (lean_over c g).1
      · rw [abs_of_nonpos g]; have := (lean_over c (neg_nonneg.mpr g)).2; rwa [neg_neg] at this
    have sh := shift ic (-b)
    rw [abs_neg] at sh
    have hh : c.h = c.s * (c.c + c.m) / 2 := rfl
    -- `δ q - c ψ(q) ≤ δ/2`
    have fin : δ * |b| - c.s * psi |b| ≤ δ / 2 := by
      have b0 := abs_nonneg b
      rcases le_total |b| (1 / 2) with x | x
      · have := mul_le_mul_of_nonneg_left x dn
        have := mul_nonneg c.s_pos.le (psi_nonneg b0)
        linarith
      · have p : (|b| - 1 / 2) * (8 / 9) ≤ psi |b| := by
          unfold psi; rw [le_div_iff₀ (by linarith)]; nlinarith [sq_nonneg (|b| - 2)]
        have := mul_le_mul_of_nonneg_left p c.s_pos.le
        have := mul_le_mul_of_nonneg_right (show δ ≤ c.s * (8 / 9) by linarith) (sub_nonneg.mpr x)
        nlinarith
    rw [hh] at lo ⊢
    linarith

/-- **Broken joint, right part.** Only the schedule distance is used in front of `c`. -/
theorem right_part {L D : ℝ} (hD0 : 0 ≤ D) (hD : D ≤ 1 / 3) {c : Sq} {l : List Sq} (ic : c.In L) (hB : Bigs L D l) (dl : defect l ≤ D) (hc : 1 / 6 + D ≤ c.s)
    (ch : List.IsChain Before (c :: l)) : tot (c :: l) ≤ L - c.x + c.g + defect l / 2 := by
  have := right_out hD0 hD ic hB dl hc ch
  have := c.gh
  have e : tot (c :: l) = c.s + tot l := by simp [tot]
  linarith

/-- **Two small squares next to each other**, joined on the x-axis by the schedule distance. -/
theorem chain_next {L D : ℝ} {b c : Sq} {l1 l2 : List Sq} (hD0 : 0 ≤ D) (hD : D ≤ 1 / 3)
    (ib : b.In L) (ic : c.In L) (B1 : Bigs L D l1) (B2 : Bigs L D l2) (dl : defect l1 + defect l2 ≤ D)
    (hb : 1 / 6 + D ≤ b.s) (hc : 1 / 6 + D ≤ c.s) (hbc : b.g + c.g ≤ c.x - b.x)
    (ch1 : List.IsChain Before (l1 ++ [b])) (ch2 : List.IsChain Before (c :: l2)) :
    tot l1 + b.s + c.s + tot l2 ≤ L + D / 2 := by
  have n1 : 0 ≤ defect l1 := defect_nonneg B1.inn
  have n2 : 0 ≤ defect l2 := defect_nonneg B2.inn
  have r := right_part hD0 hD ic B2 (by linarith) hc ch2
  -- mirror image for the left part
  have hr : List.IsChain Before (b.fx L :: (l1.map (Sq.fx L)).reverse) := by
    have h := List.isChain_reverse.mpr ch1
    rw [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append] at h
    have h2 := List.isChain_map_of_isChain (f := Sq.fx L) (S := Before) (fun a b (h : Before b a) => h.fx L) h
    rw [List.map_cons, List.map_reverse] at h2
    exact h2
  have ts : ∀ l : List Sq, tot ((l.map (Sq.fx L)).reverse) = tot l := by
    intro l; rw [perm_tot (List.reverse_perm _)]; unfold tot; rw [List.map_map]; rfl
  have ds : ∀ l : List Sq, defect ((l.map (Sq.fx L)).reverse) = defect l := by
    intro l; rw [perm_defect (List.reverse_perm _)]; unfold defect; rw [List.map_map]; rfl
  have B1' : Bigs L D ((l1.map (Sq.fx L)).reverse) := by
    constructor <;> intro R hR <;> rw [List.mem_reverse, List.mem_map] at hR <;> obtain ⟨Q, hQ, rfl⟩ := hR
    · exact In.fx (B1.inn Q hQ)
    · exact B1.size Q hQ
  have l := right_part hD0 hD (In.fx ib) B1' (by rw [ds]; linarith) hb hr
  have e1 : tot (c :: l2) = c.s + tot l2 := by simp [tot]
  have e2 : tot (b.fx L :: (l1.map (Sq.fx L)).reverse) = b.s + tot l1 := by
    have := ts l1; unfold tot at this ⊢; rw [List.map_cons, List.sum_cons, this]; rfl
  rw [e1] at r
  rw [e2, ds, g_fx] at l
  have : (b.fx L).x = L - b.x := rfl
  rw [this] at l
  linarith

/-- the big squares on both sides of `c` leave room for the extent of `c` -/
theorem both_out {L D : ℝ} {c : Sq} {l1 l2 : List Sq} (hD0 : 0 ≤ D) (hD : D ≤ 1 / 3)
    (ic : c.In L) (B1 : Bigs L D l1) (B2 : Bigs L D l2) (dl : defect l1 + defect l2 ≤ D) (hc : 1 / 6 + D ≤ c.s)
    (ch1 : List.IsChain Before (l1 ++ [c])) (ch2 : List.IsChain Before (c :: l2)) :
    tot l1 + 2 * c.h + tot l2 ≤ L + D / 2 := by
  have n1 : 0 ≤ defect l1 := defect_nonneg B1.inn
  have n2 : 0 ≤ defect l2 := defect_nonneg B2.inn
  have r := right_out hD0 hD ic B2 (by linarith) hc ch2
  have hr : List.IsChain Before (c.fx L :: (l1.map (Sq.fx L)).reverse) := by
    have h := List.isChain_reverse.mpr ch1
    rw [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append] at h
    have h2 := List.isChain_map_of_isChain (f := Sq.fx L) (S := Before) (fun a b (h : Before b a) => h.fx L) h
    rw [List.map_cons, List.map_reverse] at h2
    exact h2
  have ts : tot ((l1.map (Sq.fx L)).reverse) = tot l1 := by
    rw [perm_tot (List.reverse_perm _)]; unfold tot; rw [List.map_map]; rfl
  have ds : defect ((l1.map (Sq.fx L)).reverse) = defect l1 := by
    rw [perm_defect (List.reverse_perm _)]; unfold defect; rw [List.map_map]; rfl
  have B1' : Bigs L D ((l1.map (Sq.fx L)).reverse) := by
    constructor <;> intro R hR <;> rw [List.mem_reverse, List.mem_map] at hR <;> obtain ⟨Q, hQ, rfl⟩ := hR
    · exact In.fx (B1.inn Q hQ)
    · exact B1.size Q hQ
  have l := right_out hD0 hD (In.fx ic) B1' (by rw [ds]; linarith) hc hr
  rw [ts, ds] at l
  have e1 : (c.fx L).x = L - c.x := rfl
  have e2 : (c.fx L).h = c.h := by unfold Sq.h Sq.fx; simp only; ring
  rw [e1, e2] at l
  linarith
end Stanley
