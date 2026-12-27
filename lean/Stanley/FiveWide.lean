/- **Theorem 11**: `G_5(X) = X + 1` for `5/3 ≤ X ≤ 2`. -/
import Stanley.Graph5
set_option linter.unusedVariables false
namespace Stanley

theorem rest3 : ∀ i j k : Fin 5, i ≠ j → j ≠ k → i ≠ k → ∃ l m, i ≠ l ∧ i ≠ m ∧ j ≠ l ∧ j ≠ m ∧ k ≠ l ∧ k ≠ m ∧ l ≠ m := by decide +kernel
theorem rest4 : ∀ i j k l : Fin 5, ∃ m, i ≠ m ∧ j ≠ m ∧ k ≠ m ∧ l ≠ m := by decide +kernel
theorem sum_five (f : Fin 5 → ℝ) (i j k l m : Fin 5) (h1 : i ≠ j) (h2 : i ≠ k) (h3 : i ≠ l) (h4 : i ≠ m) (h5 : j ≠ k) (h6 : j ≠ l) (h7 : j ≠ m) (h8 : k ≠ l) (h9 : k ≠ m) (h10 : l ≠ m) :
    f i + f j + f k + f l + f m = ∑ x, f x := by
  have e : ({i, j, k, l, m} : Finset (Fin 5)) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_insert_of_notMem (by simp [h1, h2, h3, h4]), Finset.card_insert_of_notMem (by simp [h5, h6, h7]), Finset.card_insert_of_notMem (by simp [h8, h9]),
      Finset.card_insert_of_notMem (by simp [h10]), Finset.card_singleton, Fintype.card_fin]
  rw [← e, Finset.sum_insert (by simp [h1, h2, h3, h4]), Finset.sum_insert (by simp [h5, h6, h7]), Finset.sum_insert (by simp [h8, h9]), Finset.sum_insert (by simp [h10]), Finset.sum_singleton]
  ring

/-- **Theorem 11, upper bound.** -/
theorem five_upper2 {X t : ℝ} (h1 : 5 / 3 ≤ X) (h2 : X ≤ 2) (ht : Packs 5 X t) : t ≤ X + 1 := by
  by_contra T
  rw [not_le] at T
  obtain ⟨x, y, s, c, m, hs, hcm, inside, disj, rfl⟩ := ht
  choose c' m' hc' hm' hu hsq using fun i => fold (x i) (y i) (s i) (c i) (m i) (hcm i)
  simp only [hsq] at inside disj
  let S : Fin 5 → Sq := fun i => ⟨x i, y i, s i, c' i, m' i, hs i, hc' i, hm' i, hu i⟩
  have hin : ∀ i, (S i).In X := fun i => in_of_inside (S := S i) (inside i)
  have ed : ∀ i j, i ≠ j → EX (S i) (S j) ∨ EY (S i) (S j) := fun i j h => ed_of_disjoint (disj i j h)
  -- sub-layouts
  have sub : ∀ (k : ℕ) (f : Fin k → Fin 5), Function.Injective f → Packs k X (∑ i, s (f i)) := fun k f hf =>
    ⟨fun i => x (f i), fun i => y (f i), fun i => s (f i), fun i => c' (f i), fun i => m' (f i), fun i => hs _, fun i => hu _, fun i => inside _,
      fun i j h => disj _ _ (fun e => h (hf e)), rfl⟩
  have low : ∀ i, (X - 1) / 2 < s i := by
    intro i
    have a := (four_le (by linarith) h2 (sub 4 i.succAbove Fin.succAbove_right_injective)).2
    rw [Fin.sum_univ_succAbove s i] at T
    linarith
  have pr : ∀ i j, i ≠ j → X - 1 < s i + s j := by
    intro i j h
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq h.symm
    have a := strip (n := 3) (by omega) (H := 2) (by norm_num) ((sub 3 (fun l => i.succAbove (k.succAbove l))
      (Fin.succAbove_right_injective.comp Fin.succAbove_right_injective)).mono h2)
    rw [Fin.sum_univ_succAbove s i, Fin.sum_univ_succAbove (fun l => s (i.succAbove l)) k] at T
    linarith
  have tp : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → 1 < s i + s j + s k := by
    intro i j k a b c
    obtain ⟨l, m, q1, q2, q3, q4, q5, q6, q7⟩ := rest3 i j k a c b
    have e := sum_five s i j k l m a b q1 q2 c q3 q4 q5 q6 q7
    have p := strip (n := 2) (by omega) (H := X) (by push_cast; linarith) (sub 2 ![l, m] (by
      intro x y h; fin_cases x <;> fin_cases y <;> simp_all))
    rw [Fin.sum_univ_two] at p
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at p
    linarith
  have tot : ∀ i j k l m, i ≠ j → i ≠ k → i ≠ l → i ≠ m → j ≠ k → j ≠ l → j ≠ m → k ≠ l → k ≠ m → l ≠ m → X + 1 < (S i).s + (S j).s + (S k).s + (S l).s + (S m).s := by
    intro i j k l m a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
    have := sum_five s i j k l m a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
    show X + 1 < s i + s j + s k + s l + s m
    linarith
  have ny : ∀ i j k : Fin 5, i ≠ j → j ≠ k → i ≠ k → YE (S i) (S j) → YE (S j) (S k) → False := by
    intro i j k a b c x y
    obtain ⟨l, m, q1, q2, q3, q4, q5, q6, q7⟩ := rest3 i j k a b c
    exact no_y3 h1 h2 hin tot low pr tp ed i j k l m a c q1 q2 b q3 q4 q5 q6 q7 x y
  have nx : ∀ i j k l : Fin 5, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l → XE (S i) (S j) → XE (S j) (S k) → XE (S k) (S l) → False := by
    intro i j k l a b c d e f x y z
    obtain ⟨m, q1, q2, q3, q4⟩ := rest4 i j k l
    exact no_x4' h1 h2 hin tot low pr tp ed i j k l m a b c q1 d e q2 f q3 q4 x y z
  have one : ∀ i j, EY (S i) (S j) → s i + s j ≤ 1 := by
    intro i j h
    rcases h with h | h
    · exact Y2 (hin i) (hin j) h
    · have : s j + s i ≤ 1 := Y2 (hin j) (hin i) h
      linarith
  -- a square that is joined to all others on the x-axis
  have hO : ∃ o, ∀ j, j ≠ o → EX (S j) (S o) := by
    by_contra n
    push Not at n
    choose f hf1 hf2 using n
    have hf : ∀ i, EY (S (f i)) (S i) := fun i => (ed _ _ (hf1 i)).resolve_left (hf2 i)
    have adj : ∀ p q, (f p = q ∨ f q = p) → EY (S p) (S q) := by
      intro p q h
      rcases h with h | h
      · have := hf p; rw [h] at this; exact this.symm
      · have := hf q; rw [h] at this; exact this
    rcases cover5 f hf1 with ⟨p, q, pq, a1, r, rp, rq, u, up, uq, ur, a2, t, tp', tq, tr, tu, a3⟩ | ⟨p, hp⟩
    · have b1 := one _ _ (adj p q a1)
      have b2 := one _ _ (adj r u a2)
      have b3 := one _ _ (adj r t a3)
      have := sum_five s p q r u t pq rp.symm up.symm tp'.symm rq.symm uq.symm tq.symm ur.symm tr.symm tu.symm
      linarith [low r]
    · have star : ∀ q, q ≠ p → EY (S p) (S q) := fun q h => adj p q (hp q h)
      have r : ∀ x y : Fin 5, x ≠ y → x ≠ p → y ≠ p → EX (S x) (S y) := by
        intro x y xy xp yp
        refine (ed x y xy).resolve_right (fun h => ?_)
        rcases star x xp with u | u <;> rcases star y yp with v | v <;> rcases h with h | h
        · exact ny p x y xp.symm xy yp.symm u h
        · exact ny p y x yp.symm xy.symm xp.symm v h
        · exact ny y p x yp xp.symm xy.symm v u
        · exact ny y p x yp xp.symm xy.symm v u
        · exact ny x p y xp yp.symm xy u v
        · exact ny x p y xp yp.symm xy u v
        · exact ny x y p xy yp xp h v
        · exact ny y x p xy.symm xp yp h u
      exact no_star h1 h2 hin tot low pr tp ed p (p.succAbove 0) (p.succAbove 1) (p.succAbove 2) (p.succAbove 3)
        (Fin.succAbove_ne p _).symm (Fin.succAbove_ne p _).symm (Fin.succAbove_ne p _).symm (Fin.succAbove_ne p _).symm
        (Fin.succAbove_right_injective.ne (by decide)) (Fin.succAbove_right_injective.ne (by decide)) (Fin.succAbove_right_injective.ne (by decide))
        (Fin.succAbove_right_injective.ne (by decide)) (Fin.succAbove_right_injective.ne (by decide)) (Fin.succAbove_right_injective.ne (by decide)) r
  obtain ⟨o, ho⟩ := hO
  have inj : ∀ {i j : Fin 4}, i ≠ j → o.succAbove i ≠ o.succAbove j := fun h => Fin.succAbove_right_injective.ne h
  have no : ∀ i : Fin 4, o.succAbove i ≠ o := Fin.succAbove_ne o
  refine five_core2 (O := S o) (F := fun i => S (o.succAbove i)) h1 h2 (hin o) (fun i => hin _) ?_ (low o) (fun i => low _)
    (fun i j h => pr _ _ (inj h)) (fun i => ho _ (no i)) (fun i j h => ed _ _ (inj h))
    (fun i j k a b h => ny _ _ _ (inj h.1) (inj h.2.1) (inj h.2.2) a b) ?_
  · rw [Fin.sum_univ_succAbove s o, Fin.sum_univ_four] at T
    exact T
  · intro i j k l h P Q R U hh a b c
    obtain ⟨n1, n2, n3, n4, n5, n6⟩ := h
    rcases hh with ⟨e1, e2, e3, e4⟩ | ⟨e1, e2, e3, e4⟩ | ⟨e1, e2, e3, e4⟩ | ⟨e1, e2, e3, e4⟩ <;> subst e1 e2 e3 e4
    · exact nx _ _ _ _ (inj n1) (no i) (inj n2) (no j) (inj n4) (no k).symm a b c
    · exact nx _ _ _ _ (no k) (inj n2.symm) (inj n4.symm) (no i).symm (no j).symm (inj n1) a b c
    · exact nx _ _ _ _ (inj n1) (inj n2) (no i) (inj n4) (no j) (no k) a b c
    · exact nx _ _ _ _ (no i).symm (no j).symm (no k).symm (inj n1) (inj n2) (inj n4) a b c

/-- **Theorem 11.** `G_5(X) = X + 1` for `5/3 ≤ X ≤ 2`. -/
theorem five_wide {X : ℝ} (h1 : 5 / 3 ≤ X) (h2 : X ≤ 2) : IsGreatest {t | Packs 5 X t} (X + 1) :=
  ⟨five_mid (by linarith) h2, fun _ ht => five_upper2 h1 h2 ht⟩
end Stanley
#print axioms Stanley.five_wide
