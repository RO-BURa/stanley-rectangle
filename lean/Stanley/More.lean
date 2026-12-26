/- Results for every n below the range of Theorem 2, and the first values for n = 5. -/
import Stanley.Main
import Stanley.Four
namespace Stanley

/-- integer lengths: remove a square of side at most 1/2, or use the chain lemma -/
theorem int_list {m : ℕ} : ∀ (k : ℕ) (l : List Sq), l.length = m + 1 + k → (∀ R ∈ l, R.In m) → l.Pairwise Good →
    tot l ≤ ((m : ℝ) + l.length - 1) / 2 := by
  intro k
  induction k with
  | zero =>
    intro l len h g
    have := strip_list (L := m) (by intro e; rw [e] at len; simp at len) h g (by rw [len]; push_cast; linarith)
    rw [len]; push_cast; linarith
  | succ k ih =>
    intro l len h g
    have k0 : (0:ℝ) ≤ k := Nat.cast_nonneg _
    by_cases sm : ∃ S ∈ l, S.s ≤ 1 / 2
    · obtain ⟨S, hS, hs⟩ := sm
      obtain ⟨l1, l2, rfl⟩ := List.append_of_mem hS
      have p : (S :: (l1 ++ l2)).Perm (l1 ++ S :: l2) := List.perm_middle.symm
      have sub : (l1 ++ l2).Sublist (l1 ++ S :: l2) := (List.sublist_cons_self S l2).append_left l1
      have len' := p.length_eq
      rw [List.length_cons] at len'
      have := ih (l1 ++ l2) (by omega) (fun R hR => h R (sub.subset hR)) (g.sublist sub)
      have e := perm_tot p
      have e2 : tot (S :: (l1 ++ l2)) = S.s + tot (l1 ++ l2) := by simp [tot]
      rw [← len']; push_cast; linarith
    · push Not at sm
      have big : l.Pairwise fun S R => 1 < S.s + R.s := List.pairwise_of_forall_mem_list (fun S hS R hR => by linarith [sm S hS, sm R hR])
      have t := (g.and big).imp (S := fun S R => Before S R ∨ Before R S) (fun {S R} k => k.1 k.2)
      obtain ⟨l', p, c⟩ := path_exists l t
      have ne : l' ≠ [] := by intro e; have := p.length_eq; rw [e, List.length_nil] at this; omega
      have hin : ∀ R ∈ l', R.In m := fun R hR => h R (p.mem_iff.mp hR)
      have d := defect_eq l
      have len2 : (l.length : ℝ) = m + 1 + (k + 1) := by rw [len]; push_cast; ring
      rcases le_total (defect l') 1 with q | q
      · have := chain_a ne hin c q
        rw [perm_tot p] at this; linarith
      · have := chain_b ne hin (fun R hR => (sm R (p.mem_iff.mp hR)).le) c q
        rw [perm_tot p, perm_defect p] at this; linarith

/-- **Theorem 4, upper bound.** `G_n(m) ≤ (m + n - 1)/2` for integers `m < n`. -/
theorem int_bound {n m : ℕ} (h : m + 1 ≤ n) {t : ℝ} (ht : Packs n m t) : t ≤ ((m : ℝ) + n - 1) / 2 := by
  obtain ⟨l, len, hin, g, rfl⟩ := to_list ht
  have := int_list (n - (m + 1)) l (by omega) hin g
  rwa [len] at this

/-- a unit square can be added on the right -/
theorem add_unit {n : ℕ} {X t : ℝ} (hX : 0 ≤ X) (h : Packs n X t) : Packs (n + 1) (X + 1) (t + 1) := by
  obtain ⟨x, y, s, c, m, hs, hcm, inside, disj, e⟩ := h
  have U : ∀ p ∈ openSquare (X + 1 / 2) (1 / 2) 1 1 0, X < p.1 ∧ p.1 ≤ X + 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 := by
    intro p hp
    obtain ⟨h1, h2⟩ := hp
    rw [mul_one, mul_zero, add_zero, abs_lt] at h1
    rw [mul_one, mul_zero, sub_zero, abs_lt] at h2
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have D : ∀ i, Disjoint (openSquare (X + 1 / 2) (1 / 2) 1 1 0) (openSquare (x i) (y i) (s i) (c i) (m i)) := by
    intro i
    rw [Set.disjoint_left]
    intro p h1 h2
    have := (U p h1).1; have := (inside i p h2).2.1; linarith
  refine ⟨Fin.cons (X + 1 / 2) x, Fin.cons (1 / 2) y, Fin.cons 1 s, Fin.cons 1 c, Fin.cons 0 m, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; refine Fin.cases ?_ (fun i => ?_) i
    · simp
    · simpa using hs i
  · intro i; refine Fin.cases ?_ (fun i => ?_) i
    · simp
    · simpa using hcm i
  · intro i; refine Fin.cases ?_ (fun i => ?_) i
    · intro p hp
      simp only [Fin.cons_zero] at hp
      obtain ⟨a, b, c, d⟩ := U p hp
      exact ⟨by linarith, b, c, d⟩
    · intro p hp
      simp only [Fin.cons_succ] at hp
      obtain ⟨a, b, c, d⟩ := inside i p hp
      exact ⟨a, by linarith, c, d⟩
  · intro i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · intro h; exact absurd rfl h
    · intro _; simp only [Fin.cons_zero, Fin.cons_succ]; exact D j
    · intro _; simp only [Fin.cons_zero, Fin.cons_succ]; exact (D i).symm
    · intro h; simp only [Fin.cons_succ]; exact disj i j (fun e => h (by rw [e]))
  · rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]; rw [e]; ring

/-- **Theorem 4.** `G_n(n - 3) = n - 2` for every `n ≥ 4`; here `n = k + 4`. -/
theorem three_less (k : ℕ) : IsGreatest {t | Packs (k + 4) ((k : ℝ) + 1) t} ((k : ℝ) + 2) := by
  constructor
  · induction k with
    | zero => have := lay_c; simpa using this
    | succ k ih =>
      have := add_unit (by positivity) ih
      rw [Set.mem_ofPred_eq]
      convert this using 1 <;> push_cast <;> ring
  · intro t ht
    have := int_bound (n := k + 4) (m := k + 1) (by omega) (by push_cast; exact ht)
    push_cast at this; linarith

/-- shrinking: a `1 × X` rectangle fits into a square of side `X` -/
theorem scale {n : ℕ} {X t : ℝ} (hX : 1 ≤ X) (h : Packs n X t) : Packs n 1 (t / X) := by
  obtain ⟨x, y, s, c, m, hs, hcm, inside, disj, e⟩ := h
  have X0 : 0 < X := by linarith
  have key : ∀ i p, p ∈ openSquare (x i / X) (y i / X) (s i / X) (c i) (m i) → (X * p.1, X * p.2) ∈ openSquare (x i) (y i) (s i) (c i) (m i) := by
    intro i p hp
    obtain ⟨h1, h2⟩ := hp
    constructor
    · show |(X * p.1 - x i) * c i + (X * p.2 - y i) * m i| < s i / 2
      have e : (X * p.1 - x i) * c i + (X * p.2 - y i) * m i = X * ((p.1 - x i / X) * c i + (p.2 - y i / X) * m i) := by field_simp
      rw [e, abs_mul, abs_of_pos X0]
      calc X * _ < X * (s i / X / 2) := mul_lt_mul_of_pos_left h1 X0
        _ = s i / 2 := by field_simp
    · show |(X * p.2 - y i) * c i - (X * p.1 - x i) * m i| < s i / 2
      have e : (X * p.2 - y i) * c i - (X * p.1 - x i) * m i = X * ((p.2 - y i / X) * c i - (p.1 - x i / X) * m i) := by field_simp
      rw [e, abs_mul, abs_of_pos X0]
      calc X * _ < X * (s i / X / 2) := mul_lt_mul_of_pos_left h2 X0
        _ = s i / 2 := by field_simp
  refine ⟨fun i => x i / X, fun i => y i / X, fun i => s i / X, c, m, fun i => div_pos (hs i) X0, hcm, ?_, ?_, ?_⟩
  · intro i p hp
    obtain ⟨a, b, c, d⟩ := inside i _ (key i p hp)
    simp only at a b c d
    exact ⟨nonneg_of_mul_nonneg_right a X0, by nlinarith, nonneg_of_mul_nonneg_right c X0, by nlinarith⟩
  · intro i j hij
    rw [Set.disjoint_left]
    intro p h1 h2
    exact Set.disjoint_left.mp (disj i j hij) (key i p h1) (key j p h2)
  · rw [← Finset.sum_div, e]

/-- two rows: two squares of side `p` below three squares of side `q` -/
theorem rows {X p q : ℝ} (hp : 0 < p) (hq : 0 < q) (h1 : p + q ≤ 1) (h2 : 2 * p ≤ X) (h3 : 3 * q ≤ X) : Packs 5 X (2 * p + 3 * q) := by
  refine axis ![p / 2, 3 * p / 2, q / 2, 3 * q / 2, 5 * q / 2] ![p / 2, p / 2, p + q / 2, p + q / 2, p + q / 2] ![p, p, q, q, q] ?_ ?_ ?_ ?_
  · intro i; fin_cases i <;> simp <;> linarith
  · intro i; fin_cases i <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> linarith
  · intro i j hij
    fin_cases i <;> fin_cases j <;> try (exfalso; revert hij; decide)
    · left; simp; linarith
    all_goals first | (right; simp; done) | (right; simp; linarith) | (left; simp; linarith)
  · rw [Fin.sum_univ_five]; simp; ring

/-- **Theorem 5.** If five squares in the unit square have total at most 2 (Erdős problem 106, k = 2), then `G_5(X) = 2X` for `1 ≤ X ≤ 6/5`. -/
theorem five_start (h5 : ∀ t, Packs 5 1 t → t ≤ 2) {X : ℝ} (h1 : 1 ≤ X) (h2 : X ≤ 6 / 5) : IsGreatest {t | Packs 5 X t} (2 * X) := by
  constructor
  · have := rows (X := X) (p := X / 2) (q := X / 3) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    rw [Set.mem_ofPred_eq]; convert this using 1; ring
  · intro t ht
    have := h5 _ (scale h1 ht)
    rwa [div_le_iff₀ (by linarith)] at this

/-- lower bounds for `n = 5` between `6/5` and `2` -/
theorem five_low {X : ℝ} (h1 : 6 / 5 ≤ X) (h2 : X ≤ 3 / 2) : Packs 5 X (2 + X / 3) := by
  have := rows (X := X) (p := 1 - X / 3) (q := X / 3) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  convert this using 1; ring

theorem five_mid {X : ℝ} (h1 : 3 / 2 ≤ X) (h2 : X ≤ 2) : Packs 5 X (X + 1) := by
  refine axis ![1 / 4, 3 / 4, 1 / 4, 3 / 4, 1 + (X - 1) / 2] ![1 / 4, 1 / 4, 3 / 4, 3 / 4, (X - 1) / 2] ![1 / 2, 1 / 2, 1 / 2, 1 / 2, X - 1] ?_ ?_ ?_ ?_
  · intro i; fin_cases i <;> simp <;> linarith
  · intro i; fin_cases i <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> linarith
  · intro i j hij
    fin_cases i <;> fin_cases j <;> try (exfalso; revert hij; decide)
    all_goals first | (left; simp; norm_num; done) | (right; simp; norm_num; done) | (left; simp; linarith)
  · rw [Fin.sum_univ_five]; simp; ring

/-- lower bounds for `n = 5` between `2` and `3`: one unit square and the best layout of four -/
theorem five_high {X : ℝ} (h1 : 2 ≤ X) : Packs 5 X (1 + G4 (X - 1)) := by
  have := add_unit (by linarith) (four_complete (X - 1) (by linarith)).1
  convert this using 1 <;> ring
end Stanley

#print axioms Stanley.int_bound
#print axioms Stanley.three_less
#print axioms Stanley.five_start
#print axioms Stanley.five_high
