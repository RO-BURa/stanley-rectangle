/- Theorem 12: five squares for 6/5 ≤ X ≤ 5/3, and all values for five squares. -/
import Stanley.Cover5
import Stanley.Pat5a
import Stanley.Pat5b
import Stanley.Pat5c
import Stanley.Pat5d
import Stanley.Last
namespace Stanley
open C5

theorem Lay.sz {L c4 c3 T : ℝ} {S : Fin 5 → Sq} (h : Lay L c4 c3 T S) : Sz S L c4 c3 := by
  have e := Fin.sum_univ_five fun k => (S k).s
  refine ⟨fun i => ?_, fun i j n => ?_, fun i j k n => ?_⟩
  · rw [← e]; exact h.q i
  · rw [← e]; exact h.r i j n
  · rw [← e]; exact h.p i j k n

theorem none0 {L : ℝ} (h1 : 3 / 2 ≤ L) (h2 : L ≤ 5 / 3) : ∀ es ∈ pats, Claim L (L + 2 / 3) (2) (L + 1) es := by
  intro es he S hl H
  have hz := Lay.sz hl
  have hT := hl.t
  rw [Fin.sum_univ_five] at hT
  simp only [pats, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pat0_0 hl.i h1 h2 hz hT (H 1 (by decide)) (H 7 (by decide)) (H 13 (by decide)) (H 19 (by decide)) 
  · exact pat1_0 hl.i h1 h2 hz hT (H 2 (by decide)) (H 7 (by decide)) (H 13 (by decide)) (H 19 (by decide)) (H 26 (by decide))
  · exact pat2_0 hl.i h1 h2 hz hT (H 7 (by decide)) (H 13 (by decide)) (H 19 (by decide)) (H 27 (by decide))
  · exact pat3_0 hl.i h1 h2 hz hT (H 8 (by decide)) (H 19 (by decide)) (H 26 (by decide)) (H 32 (by decide))
  · exact pat4_0 hl.i h1 h2 hz hT (H 13 (by decide)) (H 19 (by decide)) (H 28 (by decide)) (H 30 (by decide))
  · exact pat5_0 hl.i h1 h2 hz hT  (H 29 (by decide)) (H 32 (by decide)) (H 40 (by decide))
  · exact pat6_0 hl.i h1 h2 hz hT (H 13 (by decide)) (H 19 (by decide)) (H 33 (by decide)) (H 40 (by decide))
  · exact pat7_0 hl.i h1 h2 hz hT  (H 26 (by decide)) (H 32 (by decide)) (H 38 (by decide))
  · exact pat8_0 hl.i h1 h2 hz hT (H 4 (by decide)) (H 5 (by decide)) (H 8 (by decide)) (H 10 (by decide)) (H 13 (by decide)) (H 19 (by decide)) (H 28 (by decide)) (H 32 (by decide))
  · exact pat9_0 hl.i h1 h2 hz hT (H 4 (by decide)) (H 5 (by decide)) (H 8 (by decide)) (H 13 (by decide)) (H 19 (by decide)) (H 27 (by decide)) (H 28 (by decide)) (H 32 (by decide))
  · exact pat10_0 hl.i h1 h2 hz hT (H 8 (by decide)) (H 13 (by decide)) (H 15 (by decide)) (H 19 (by decide)) (H 29 (by decide)) (H 32 (by decide))
  · exact pat11_0 hl.i h1 h2 hz hT (H 8 (by decide)) (H 13 (by decide)) (H 19 (by decide)) (H 28 (by decide)) (H 29 (by decide)) (H 32 (by decide))
  · exact pat12_0 hl.i h1 h2 hz hT (H 1 (by decide)) (H 9 (by decide)) (H 13 (by decide)) (H 19 (by decide)) (H 27 (by decide)) (H 28 (by decide)) (H 32 (by decide)) (H 33 (by decide))
  · exact pat13_0 hl.i h1 h2 hz hT (H 13 (by decide)) (H 19 (by decide)) (H 28 (by decide)) (H 29 (by decide)) (H 32 (by decide)) (H 33 (by decide))
theorem none1 {L : ℝ} (h1 : 4 / 3 ≤ L) (h2 : L ≤ 3 / 2) : ∀ es ∈ pats, Claim L (L + 2 / 3) (L + 1 / 2) (2 + L / 3) es := by
  intro es he S hl H
  have hz := Lay.sz hl
  have hT := hl.t
  rw [Fin.sum_univ_five] at hT
  simp only [pats, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pat0_1 hl.i h1 h2 hz hT (H 1 (by decide)) (H 7 (by decide)) (H 13 (by decide)) (H 19 (by decide)) 
  · exact pat1_1 hl.i h1 h2 hz hT (H 2 (by decide)) (H 7 (by decide)) (H 13 (by decide)) (H 19 (by decide)) (H 26 (by decide))
  · exact pat2_1 hl.i h1 h2 hz hT (H 7 (by decide)) (H 13 (by decide)) (H 19 (by decide)) (H 27 (by decide))
  · exact pat3_1 hl.i h1 h2 hz hT (H 8 (by decide)) (H 19 (by decide)) (H 26 (by decide)) (H 32 (by decide))
  · exact pat4_1 hl.i h1 h2 hz hT (H 13 (by decide)) (H 19 (by decide)) (H 28 (by decide)) (H 30 (by decide))
  · exact pat5_1 hl.i h1 h2 hz hT  (H 29 (by decide)) (H 32 (by decide)) (H 40 (by decide))
  · exact pat6_1 hl.i h1 h2 hz hT (H 13 (by decide)) (H 19 (by decide)) (H 33 (by decide)) (H 40 (by decide))
  · exact pat7_1 hl.i h1 h2 hz hT  (H 26 (by decide)) (H 32 (by decide)) (H 38 (by decide))
  · exact pat8_1 hl.i h1 h2 hz hT (H 4 (by decide)) (H 5 (by decide)) (H 8 (by decide)) (H 10 (by decide)) (H 13 (by decide)) (H 19 (by decide)) (H 28 (by decide)) (H 32 (by decide))
  · exact pat9_1 hl.i h1 h2 hz hT (H 4 (by decide)) (H 5 (by decide)) (H 8 (by decide)) (H 13 (by decide)) (H 19 (by decide)) (H 27 (by decide)) (H 28 (by decide)) (H 32 (by decide))
  · exact pat10_1 hl.i h1 h2 hz hT (H 8 (by decide)) (H 13 (by decide)) (H 15 (by decide)) (H 19 (by decide)) (H 29 (by decide)) (H 32 (by decide))
  · exact pat11_1 hl.i h1 h2 hz hT (H 8 (by decide)) (H 13 (by decide)) (H 19 (by decide)) (H 28 (by decide)) (H 29 (by decide)) (H 32 (by decide))
  · exact pat12_1 hl.i h1 h2 hz hT (H 1 (by decide)) (H 9 (by decide)) (H 13 (by decide)) (H 19 (by decide)) (H 27 (by decide)) (H 28 (by decide)) (H 32 (by decide)) (H 33 (by decide))
  · exact pat13_1 hl.i h1 h2 hz hT (H 13 (by decide)) (H 19 (by decide)) (H 28 (by decide)) (H 29 (by decide)) (H 32 (by decide)) (H 33 (by decide))
theorem none2 {L : ℝ} (h1 : 6 / 5 ≤ L) (h2 : L ≤ 4 / 3) : ∀ es ∈ pats, Claim L (2) (L + 1 / 2) (2 + L / 3) es := by
  intro es he S hl H
  have hz := Lay.sz hl
  have hT := hl.t
  rw [Fin.sum_univ_five] at hT
  simp only [pats, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pat0_2 hl.i h1 h2 hz hT (H 1 (by decide)) (H 7 (by decide)) (H 13 (by decide)) (H 19 (by decide)) 
  · exact pat1_2 hl.i h1 h2 hz hT (H 2 (by decide)) (H 7 (by decide)) (H 13 (by decide)) (H 19 (by decide)) (H 26 (by decide))
  · exact pat2_2 hl.i h1 h2 hz hT (H 7 (by decide)) (H 13 (by decide)) (H 19 (by decide)) (H 27 (by decide))
  · exact pat3_2 hl.i h1 h2 hz hT (H 8 (by decide)) (H 19 (by decide)) (H 26 (by decide)) (H 32 (by decide))
  · exact pat4_2 hl.i h1 h2 hz hT (H 13 (by decide)) (H 19 (by decide)) (H 28 (by decide)) (H 30 (by decide))
  · exact pat5_2 hl.i h1 h2 hz hT  (H 29 (by decide)) (H 32 (by decide)) (H 40 (by decide))
  · exact pat6_2 hl.i h1 h2 hz hT (H 13 (by decide)) (H 19 (by decide)) (H 33 (by decide)) (H 40 (by decide))
  · exact pat7_2 hl.i h1 h2 hz hT  (H 26 (by decide)) (H 32 (by decide)) (H 38 (by decide))
  · exact pat8_2 hl.i h1 h2 hz hT (H 4 (by decide)) (H 5 (by decide)) (H 8 (by decide)) (H 10 (by decide)) (H 13 (by decide)) (H 19 (by decide)) (H 28 (by decide)) (H 32 (by decide))
  · exact pat9_2 hl.i h1 h2 hz hT (H 4 (by decide)) (H 5 (by decide)) (H 8 (by decide)) (H 13 (by decide)) (H 19 (by decide)) (H 27 (by decide)) (H 28 (by decide)) (H 32 (by decide))
  · exact pat10_2 hl.i h1 h2 hz hT (H 8 (by decide)) (H 13 (by decide)) (H 15 (by decide)) (H 19 (by decide)) (H 29 (by decide)) (H 32 (by decide))
  · exact pat11_2 hl.i h1 h2 hz hT (H 8 (by decide)) (H 13 (by decide)) (H 19 (by decide)) (H 28 (by decide)) (H 29 (by decide)) (H 32 (by decide))
  · exact pat12_2 hl.i h1 h2 hz hT (H 1 (by decide)) (H 9 (by decide)) (H 13 (by decide)) (H 19 (by decide)) (H 27 (by decide)) (H 28 (by decide)) (H 32 (by decide)) (H 33 (by decide))
  · exact pat13_2 hl.i h1 h2 hz hT (H 13 (by decide)) (H 19 (by decide)) (H 28 (by decide)) (H 29 (by decide)) (H 32 (by decide)) (H 33 (by decide))

/-- a layout of five squares gives `Lay` -/
theorem to_lay {X t c4 c3 T : ℝ} (ht : Packs 5 X t) (hT : T < t) (h4 : ∀ t, Packs 4 X t → t ≤ c4) (h3 : ∀ t, Packs 3 X t → t ≤ c3) (h2 : 1 ≤ X) :
    ∃ S : Fin 5 → Sq, Lay X c4 c3 T S := by
  obtain ⟨x, y, s, c, m, hs, hcm, inside, disj, rfl⟩ := ht
  choose c' m' hc' hm' hu hsq using fun i => fold (x i) (y i) (s i) (c i) (m i) (hcm i)
  simp only [hsq] at inside disj
  let S : Fin 5 → Sq := fun i => ⟨x i, y i, s i, c' i, m' i, hs i, hc' i, hm' i, hu i⟩
  have sub : ∀ (k : ℕ) (f : Fin k → Fin 5), Function.Injective f → Packs k X (∑ i, s (f i)) := fun k f hf =>
    ⟨fun i => x (f i), fun i => y (f i), fun i => s (f i), fun i => c' (f i), fun i => m' (f i), fun i => hs _, fun i => hu _, fun i => inside _,
      fun i j h => disj _ _ (fun e => h (hf e)), rfl⟩
  refine ⟨S, fun i => in_of_inside (S := S i) (inside i), fun i j h => ed_of_disjoint (disj i j h), hT, ?_, ?_, ?_⟩
  · intro i
    show ∑ k, s k - s i ≤ _
    have a := h4 _ (sub 4 i.succAbove Fin.succAbove_right_injective)
    rw [Fin.sum_univ_succAbove s i]; linarith
  · intro i j h
    show ∑ k, s k - s i - s j ≤ _
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq h.symm
    have a := h3 _ (sub 3 (fun l => i.succAbove (k.succAbove l)) (Fin.succAbove_right_injective.comp Fin.succAbove_right_injective))
    rw [Fin.sum_univ_succAbove s i, Fin.sum_univ_succAbove (fun l => s (i.succAbove l)) k]; linarith
  · rintro i j k ⟨a, b, c⟩
    show ∑ l, s l - s i - s j - s k ≤ _
    obtain ⟨l, m, q1, q2, q3, q4, q5, q6, q7⟩ := rest3 i j k a c b
    have e := sum_five s i j k l m a b q1 q2 c q3 q4 q5 q6 q7
    have p := strip (n := 2) (by omega) (H := X) (by push_cast; linarith) (sub 2 ![l, m] (by
      intro x y h; fin_cases x <;> fin_cases y <;> simp_all))
    rw [Fin.sum_univ_two] at p
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at p
    linarith

theorem three_a {X t : ℝ} (h1 : 1 ≤ X) (h : Packs 3 X t) : t ≤ X + 1 / 2 := half (n := 3) (by omega) (by push_cast; linarith) h
theorem three_b {X t : ℝ} (h1 : X ≤ 2) (h : Packs 3 X t) : t ≤ 2 := strip (n := 3) (by omega) (H := 2) (by norm_num) (h.mono h1)
theorem four_b {X t : ℝ} (h1 : X ≤ 4 / 3) (h : Packs 4 X t) : t ≤ 2 := by
  have := (four_le (by norm_num) (by norm_num) (h.mono h1)).1; linarith

theorem upper_a {X t : ℝ} (h1 : 3 / 2 ≤ X) (h2 : X ≤ 5 / 3) (ht : Packs 5 X t) : t ≤ X + 1 := by
  by_contra T
  obtain ⟨S, hS⟩ := to_lay ht (not_le.1 T) (fun _ h => (four_le (by linarith) (by linarith) h).1) (fun _ h => three_b (by linarith) h) (by linarith)
  exact cover (none0 h1 h2) hS
theorem upper_b {X t : ℝ} (h1 : 6 / 5 ≤ X) (h2 : X ≤ 3 / 2) (ht : Packs 5 X t) : t ≤ 2 + X / 3 := by
  by_contra T
  rcases le_total X (4 / 3) with h | h
  · obtain ⟨S, hS⟩ := to_lay ht (not_le.1 T) (fun _ => four_b h) (fun _ => three_a (by linarith)) (by linarith)
    exact cover (none2 h1 h) hS
  · obtain ⟨S, hS⟩ := to_lay ht (not_le.1 T) (fun _ q => (four_le h (by linarith) q).1) (fun _ => three_a (by linarith)) (by linarith)
    exact cover (none1 h h2) hS

/-- **Theorem 12.** -/
theorem five_a {X : ℝ} (h1 : 6 / 5 ≤ X) (h2 : X ≤ 3 / 2) : IsGreatest {t | Packs 5 X t} (2 + X / 3) :=
  ⟨five_low h1 h2, fun _ ht => upper_b h1 h2 ht⟩
theorem five_b {X : ℝ} (h1 : 3 / 2 ≤ X) (h2 : X ≤ 2) : IsGreatest {t | Packs 5 X t} (X + 1) :=
  ⟨five_mid h1 h2, fun _ ht => (le_total X (5 / 3)).elim (fun h => upper_a h1 h ht) (fun h => five_upper2 h h2 ht)⟩

/-- the values for five squares -/
noncomputable def G5 (X : ℝ) : ℝ :=
  if X ≤ 6 / 5 then 2 * X else if X ≤ 3 / 2 then 2 + X / 3 else if X ≤ 2 then X + 1 else 1 + G4 (X - 1)

/-- all values for five squares and X ≥ 6/5, without any hypothesis -/
theorem five_from {X : ℝ} (h : 6 / 5 ≤ X) : IsGreatest {t | Packs 5 X t} (G5 X) := by
  unfold G5
  split_ifs with a b c
  · have e : X = 6 / 5 := le_antisymm a h
    have := five_a h (by linarith)
    rw [e] at this ⊢; norm_num at this ⊢; exact this
  · exact five_a h b
  · exact five_b (by linarith) c
  · have := all_values 1 (X := X) (by push_cast; linarith)
    push_cast at this
    rw [add_comm (1 : ℝ)]; exact this

/-- **all values for five squares and X ≥ 1**, from f(5) ≤ 2 -/
theorem five_complete (h5 : ∀ t, Packs 5 1 t → t ≤ 2) {X : ℝ} (h : 1 ≤ X) : IsGreatest {t | Packs 5 X t} (G5 X) := by
  rcases le_total X (6 / 5) with a | a
  · unfold G5; rw [if_pos a]; exact five_start h5 h a
  · exact five_from a
end Stanley
#print axioms Stanley.five_from
#print axioms Stanley.five_complete
