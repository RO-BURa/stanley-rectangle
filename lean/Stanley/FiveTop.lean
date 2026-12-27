/- The combinatorial part for five squares with `13/7 ≤ X ≤ 2`. -/
import Stanley.Five
set_option linter.unusedVariables false
namespace Stanley

set_option maxHeartbeats 4000000 in
/-- four points, every pair joined in X or in Y, no directed path of length 2 in either: a directed 4-cycle pattern -/
theorem four_cyc {X Y : Fin 4 → Fin 4 → Prop} (ed : ∀ i j, i ≠ j → X i j ∨ X j i ∨ Y i j ∨ Y j i)
    (nx : ∀ i j k, X i j → X j k → (i ≠ j ∧ j ≠ k ∧ i ≠ k) → False) (ny : ∀ i j k, Y i j → Y j k → (i ≠ j ∧ j ≠ k ∧ i ≠ k) → False)
    (core : ∀ i j k l, X i k → X j l → Y i j → Y k l → (i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l) → False) : False := by
  (rcases ed 0 1 (by decide) with e01 | e01 | e01 | e01) <;>
  ((rcases ed 0 2 (by decide) with e02 | e02 | e02 | e02) <;>
    first
      | exact nx _ _ _ e01 e02 (by decide)
      | exact ny _ _ _ e01 e02 (by decide)
      | exact nx _ _ _ e02 e01 (by decide)
      | exact ny _ _ _ e02 e01 (by decide)
      | skip
    ) <;>
  ((rcases ed 0 3 (by decide) with e03 | e03 | e03 | e03) <;>
    first
      | exact nx _ _ _ e01 e03 (by decide)
      | exact ny _ _ _ e01 e03 (by decide)
      | exact nx _ _ _ e02 e03 (by decide)
      | exact ny _ _ _ e02 e03 (by decide)
      | exact nx _ _ _ e03 e01 (by decide)
      | exact ny _ _ _ e03 e01 (by decide)
      | exact nx _ _ _ e03 e02 (by decide)
      | exact ny _ _ _ e03 e02 (by decide)
      | skip
    ) <;>
  ((rcases ed 1 2 (by decide) with e12 | e12 | e12 | e12) <;>
    first
      | exact nx _ _ _ e01 e12 (by decide)
      | exact ny _ _ _ e01 e12 (by decide)
      | exact nx _ _ _ e02 e12 (by decide)
      | exact ny _ _ _ e02 e12 (by decide)
      | exact nx _ _ _ e12 e01 (by decide)
      | exact ny _ _ _ e12 e01 (by decide)
      | exact nx _ _ _ e12 e02 (by decide)
      | exact ny _ _ _ e12 e02 (by decide)
      | skip
    ) <;>
  ((rcases ed 1 3 (by decide) with e13 | e13 | e13 | e13) <;>
    first
      | exact nx _ _ _ e01 e13 (by decide)
      | exact ny _ _ _ e01 e13 (by decide)
      | exact nx _ _ _ e03 e13 (by decide)
      | exact ny _ _ _ e03 e13 (by decide)
      | exact nx _ _ _ e12 e13 (by decide)
      | exact ny _ _ _ e12 e13 (by decide)
      | exact nx _ _ _ e13 e01 (by decide)
      | exact ny _ _ _ e13 e01 (by decide)
      | exact nx _ _ _ e13 e03 (by decide)
      | exact ny _ _ _ e13 e03 (by decide)
      | exact nx _ _ _ e13 e12 (by decide)
      | exact ny _ _ _ e13 e12 (by decide)
      | skip
    ) <;>
  ((rcases ed 2 3 (by decide) with e23 | e23 | e23 | e23) <;>
    first
      | exact nx _ _ _ e02 e23 (by decide)
      | exact ny _ _ _ e02 e23 (by decide)
      | exact nx _ _ _ e03 e23 (by decide)
      | exact ny _ _ _ e03 e23 (by decide)
      | exact nx _ _ _ e12 e23 (by decide)
      | exact ny _ _ _ e12 e23 (by decide)
      | exact nx _ _ _ e13 e23 (by decide)
      | exact ny _ _ _ e13 e23 (by decide)
      | exact nx _ _ _ e23 e02 (by decide)
      | exact ny _ _ _ e23 e02 (by decide)
      | exact nx _ _ _ e23 e03 (by decide)
      | exact ny _ _ _ e23 e03 (by decide)
      | exact nx _ _ _ e23 e12 (by decide)
      | exact ny _ _ _ e23 e12 (by decide)
      | exact nx _ _ _ e23 e13 (by decide)
      | exact ny _ _ _ e23 e13 (by decide)
      | exact core _ _ _ _ e01 e23 e02 e13 (by decide)
      | exact core _ _ _ _ e01 e23 e13 e02 (by decide)
      | exact core _ _ _ _ e23 e01 e02 e13 (by decide)
      | exact core _ _ _ _ e23 e01 e13 e02 (by decide)
      | exact core _ _ _ _ e01 e23 e03 e12 (by decide)
      | exact core _ _ _ _ e01 e23 e12 e03 (by decide)
      | exact core _ _ _ _ e23 e01 e03 e12 (by decide)
      | exact core _ _ _ _ e23 e01 e12 e03 (by decide)
      | exact core _ _ _ _ e02 e13 e01 e23 (by decide)
      | exact core _ _ _ _ e02 e13 e23 e01 (by decide)
      | exact core _ _ _ _ e13 e02 e01 e23 (by decide)
      | exact core _ _ _ _ e13 e02 e23 e01 (by decide)
      | exact core _ _ _ _ e02 e13 e03 e12 (by decide)
      | exact core _ _ _ _ e02 e13 e12 e03 (by decide)
      | exact core _ _ _ _ e13 e02 e03 e12 (by decide)
      | exact core _ _ _ _ e13 e02 e12 e03 (by decide)
      | exact core _ _ _ _ e03 e12 e01 e23 (by decide)
      | exact core _ _ _ _ e03 e12 e23 e01 (by decide)
      | exact core _ _ _ _ e12 e03 e01 e23 (by decide)
      | exact core _ _ _ _ e12 e03 e23 e01 (by decide)
      | exact core _ _ _ _ e03 e12 e02 e13 (by decide)
      | exact core _ _ _ _ e03 e12 e13 e02 (by decide)
      | exact core _ _ _ _ e12 e03 e02 e13 (by decide)
      | exact core _ _ _ _ e12 e03 e13 e02 (by decide)
    )

theorem sum_four (f : Fin 4 → ℝ) (i j k l : Fin 4) (h : i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l) : f i + f j + f k + f l = f 0 + f 1 + f 2 + f 3 := by
  have e : ({i, j, k, l} : Finset (Fin 4)) = Finset.univ := by revert i j k l; decide
  have := congrArg (fun s => ∑ x ∈ s, f x) e
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  simp only [Fin.sum_univ_four] at this
  rw [Finset.sum_insert (by simp [h1, h2, h3]), Finset.sum_insert (by simp [h4, h5]), Finset.sum_insert (by simp [h6]), Finset.sum_singleton] at this
  linarith

theorem fourth : ∀ i j k : Fin 4, ∃ l, l ≠ i ∧ l ≠ j ∧ l ≠ k := by decide

/-- no chain of four on the x-axis -/
theorem no_x4 {P Q R S Z : Sq} {L : ℝ} (h1 : 13 / 7 ≤ L) (h2 : L ≤ 2) (iP : P.In L) (iQ : Q.In L) (iR : R.In L) (iS : S.In L) (iZ : Z.In L)
    (a : XE P Q) (b : XE Q R) (c : XE R S) (T : L + 1 < P.s + Q.s + R.s + S.s + Z.s)
    (lP : (L - 1) / 2 < P.s) (lQ : (L - 1) / 2 < Q.s) (lR : (L - 1) / 2 < R.s) (lS : (L - 1) / 2 < S.s)
    (zP : EX Z P ∨ EY Z P) (zQ : EX Z Q ∨ EY Z Q) (zR : EX Z R ∨ EY Z R) (zS : EX Z S ∨ EY Z S) : False := by
  have k := X4 iP iS a b c
  have bP := b_max iP; have bQ := b_max iQ; have bR := b_max iR; have bS := b_max iS; have bZ := b_max iZ
  have y : ∀ W : Sq, W.In L → EY Z W → Z.s + W.s ≤ 1 := by
    intro W iW h; rcases h with h | h
    · exact Y2 iZ iW h
    · linarith [Y2 iW iZ h]
  rcases zP with zP | zP
  swap; · linarith [y P iP zP]
  rcases zQ with zQ | zQ
  swap; · linarith [y Q iQ zQ]
  rcases zR with zR | zR
  swap; · linarith [y R iR zR]
  rcases zS with zS | zS
  swap; · linarith [y S iS zS]
  rcases zP with zP | zP
  · linarith [X5 iZ iS zP a b c]
  rcases zQ with zQ | zQ
  · linarith [X5 iP iS zP zQ b c]
  rcases zR with zR | zR
  · linarith [X5 iP iS a zQ zR c]
  rcases zS with zS | zS
  · linarith [X5 iP iS a b zR zS]
  · linarith [X5 iP iZ a b c zS]

theorem YE.lt {S R : Sq} (h : YE S R) : S.y < R.y := by
  have := h.1; have := S.g_pos; have := R.g_pos; rw [g_sw, g_sw] at *; simp only [Sq.sw] at *; linarith

/-- one square `O` joined to four others on the x-axis only -/
theorem five_core {O : Sq} {F : Fin 4 → Sq} {L : ℝ} (h1 : 13 / 7 ≤ L) (h2 : L ≤ 2) (iO : O.In L) (iF : ∀ i, (F i).In L)
    (T : L + 1 < O.s + ((F 0).s + (F 1).s + (F 2).s + (F 3).s)) (lO : (L - 1) / 2 < O.s) (lF : ∀ i, (L - 1) / 2 < (F i).s)
    (pr : ∀ i j, i ≠ j → L - 1 < (F i).s + (F j).s) (rO : ∀ i, EX (F i) O) (ed : ∀ i j, i ≠ j → EX (F i) (F j) ∨ EY (F i) (F j)) : False := by
  have o1 := s_le_one iO
  have tot4 := fun i j k l h => sum_four (fun i => (F i).s) i j k l h
  have ny : ∀ i j k, YE (F i) (F j) → YE (F j) (F k) → (i ≠ j ∧ j ≠ k ∧ i ≠ k) → False := by
    intro i j k a b _
    linarith [Y3 (iF i) (iF k) a b, b_max (iF j), lF i, lF j, lF k]
  have x4 : ∀ i j k l, (i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l) → ∀ P Q R S : Sq,
      (P = F i ∧ Q = F j ∧ R = O ∧ S = F k) ∨ (P = F k ∧ Q = O ∧ R = F i ∧ S = F j) ∨ (P = F i ∧ Q = F j ∧ R = F k ∧ S = O) ∨ (P = O ∧ Q = F i ∧ R = F j ∧ S = F k) →
      XE P Q → XE Q R → XE R S → False := by
    intro i j k l h P Q R S hh a b c
    have t := tot4 i j k l h
    obtain ⟨h1', h2', h3', h4', h5', h6'⟩ := h
    have zi := ed l i h3'.symm; have zj := ed l j h5'.symm; have zk := ed l k h6'.symm
    have zo : EX (F l) O ∨ EY (F l) O := Or.inl (rO l)
    rcases hh with ⟨e1, e2, e3, e4⟩ | ⟨e1, e2, e3, e4⟩ | ⟨e1, e2, e3, e4⟩ | ⟨e1, e2, e3, e4⟩ <;> subst e1 e2 e3 e4
    · exact no_x4 h1 h2 (iF i) (iF j) iO (iF k) (iF l) a b c (by linarith) (lF i) (lF j) lO (lF k) zi zj zo zk
    · exact no_x4 h1 h2 (iF k) iO (iF i) (iF j) (iF l) a b c (by linarith) (lF k) lO (lF i) (lF j) zk zo zi zj
    · exact no_x4 h1 h2 (iF i) (iF j) (iF k) iO (iF l) a b c (by linarith) (lF i) (lF j) (lF k) lO zi zj zk zo
    · exact no_x4 h1 h2 iO (iF i) (iF j) (iF k) (iF l) a b c (by linarith) lO (lF i) (lF j) (lF k) zo zi zj zk
  -- two squares on the same side of `O`, another one on the other side: stacked
  have stL : ∀ i j k l, (i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l) → XE (F i) O → XE (F j) O → XE O (F k) → EY (F i) (F j) := by
    intro i j k l h a b c
    rcases ed i j h.1 with (e | e) | e
    · exact (x4 i j k l h _ _ _ _ (Or.inl ⟨rfl, rfl, rfl, rfl⟩) e b c).elim
    · exact (x4 j i k l ⟨h.1.symm, h.2.2.2.1, h.2.2.2.2.1, h.2.1, h.2.2.1, h.2.2.2.2.2⟩ _ _ _ _ (Or.inl ⟨rfl, rfl, rfl, rfl⟩) e a c).elim
    · exact e
  have stR : ∀ i j k l, (i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l) → XE O (F i) → XE O (F j) → XE (F k) O → EY (F i) (F j) := by
    intro i j k l h a b c
    rcases ed i j h.1 with (e | e) | e
    · exact (x4 i j k l h _ _ _ _ (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)) c a e).elim
    · exact (x4 j i k l ⟨h.1.symm, h.2.2.2.1, h.2.2.2.2.1, h.2.1, h.2.2.1, h.2.2.2.2.2⟩ _ _ _ _ (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)) c b e).elim
    · exact e
  have tri : ∀ i j k, (i ≠ j ∧ j ≠ k ∧ i ≠ k) → EY (F i) (F j) → EY (F i) (F k) → EY (F j) (F k) → False := by
    intro i j k ⟨a, b, c⟩ x y z
    rcases x with x | x <;> rcases y with y | y <;> rcases z with z | z
    · exact ny i j k x z ⟨a, b, c⟩
    · exact ny i k j y z ⟨c, b.symm, a⟩
    · exact ny k i j y x ⟨c.symm, a, b.symm⟩
    · exact ny k i j y x ⟨c.symm, a, b.symm⟩
    · exact ny j i k x y ⟨a.symm, c, b⟩
    · exact ny j i k x y ⟨a.symm, c, b⟩
    · exact ny j k i z y ⟨b, c.symm, a.symm⟩
    · exact ny k j i z x ⟨b.symm, a.symm, c.symm⟩
  have three : ∀ i j k l, (i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l) →
      (XE (F i) O ∧ XE (F j) O ∧ XE (F k) O ∧ XE O (F l)) ∨ (XE O (F i) ∧ XE O (F j) ∧ XE O (F k) ∧ XE (F l) O) → False := by
    intro i j k l h hh
    obtain ⟨a, b, c, d, e, f⟩ := h
    rcases hh with ⟨x, y, z, w⟩ | ⟨x, y, z, w⟩
    · exact tri i j k ⟨a, d, b⟩ (stL i j l k ⟨a, c, b, e, d, f.symm⟩ x y w) (stL i k l j ⟨b, c, a, f, d.symm, e.symm⟩ x z w) (stL j k l i ⟨d, e, a.symm, f, b.symm, c.symm⟩ y z w)
    · exact tri i j k ⟨a, d, b⟩ (stR i j l k ⟨a, c, b, e, d, f.symm⟩ x y w) (stR i k l j ⟨b, c, a, f, d.symm, e.symm⟩ x z w) (stR j k l i ⟨d, e, a.symm, f, b.symm, c.symm⟩ y z w)
  have both : ∀ i j k l, (i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l) → XE (F i) O → XE (F j) O → XE O (F k) → XE O (F l) → False := by
    intro i j k l h x y z w
    have t := tot4 i j k l h
    obtain ⟨a, b, c, d, e, f⟩ := h
    have s1 := stL i j k l ⟨a, b, c, d, e, f⟩ x y z
    have s2 := stR k l i j ⟨f, b.symm, d.symm, c.symm, e.symm, a⟩ z w x
    have p1 : (F i).s + (F j).s ≤ 1 := by
      rcases s1 with s | s
      · exact Y2 (iF i) (iF j) s
      · linarith [Y2 (iF j) (iF i) s]
    have p2 : (F k).s + (F l).s ≤ 1 := by
      rcases s2 with s | s
      · exact Y2 (iF k) (iF l) s
      · linarith [Y2 (iF l) (iF k) s]
    have hO : 78 / 100 ≤ O.s := by linarith
    rcases s1 with s1 | s1 <;> rcases s2 with s2 | s2
    · linarith [two_two iO (iF i) (iF j) (iF k) (iF l) hO x y z w s1 s2]
    · linarith [two_two iO (iF i) (iF j) (iF l) (iF k) hO x y w z s1 s2]
    · linarith [two_two iO (iF j) (iF i) (iF k) (iF l) hO y x z w s1 s2]
    · linarith [two_two iO (iF j) (iF i) (iF l) (iF k) hO y x w z s1 s2]
  -- the four squares on one side
  have rows : ∀ (A B C D : Sq) (O : Sq), A.In L → B.In L → C.In L → D.In L → O.In L → XE A C → XE B D → YE A B → YE C D → XE C O → XE D O →
      L + 1 < O.s + (A.s + B.s + C.s + D.s) → (L - 1) / 2 < A.s → (L - 1) / 2 < B.s → (L - 1) / 2 < C.s → (L - 1) / 2 < D.s → L - 1 < A.s + D.s → L - 1 < B.s + C.s → False := by
    intro A B C D O iA iB iC iD iO x1 x2 y1 y2 r1 r2 T lA lB lC lD p1 p2
    have q1 := Y2 iA iB y1
    have q2 := Y2 iC iD y2
    have o1 := s_le_one iO
    have w1 := row_low iA iC iO iB iD x1 r1 y1 y2 (by linarith) (by linarith) (by linarith) (by linarith)
    have w2 := row_low (L := L) (A := B.fy) (B := D.fy) (O := O.fy) (U := A.fy) (D := C.fy) (In.fy iB) (In.fy iD) (In.fy iO) (In.fy iA) (In.fy iC)
      x2.fy r2.fy y1.fy y2.fy (by show B.s ≤ 4 / 3 * D.s; linarith) (by show 1 - B.s - A.s ≤ D.s / 3; linarith) (by show 1 - B.s - C.s ≤ D.s / 3; linarith)
      (by show 1 - O.s ≤ D.s / 3; linarith)
    have w2' : B.s + D.s + O.s ≤ L := w2
    linarith
  have left : (∀ i, XE (F i) O) → False := by
    intro r
    refine four_cyc (X := fun i j => XE (F i) (F j)) (Y := fun i j => YE (F i) (F j)) ?_ ?_ ny ?_
    · intro i j h; rcases ed i j h with (e | e) | (e | e) <;> tauto
    · intro i j k a b h
      obtain ⟨l, hl⟩ : ∃ l, l ≠ i ∧ l ≠ j ∧ l ≠ k := fourth i j k
      exact x4 i j k l ⟨h.1, h.2.2, hl.1.symm, h.2.1, hl.2.1.symm, hl.2.2.symm⟩ _ _ _ _ (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))) a b (r k)
    · intro i j k l x1 x2 y1 y2 h
      have t := tot4 i j k l h
      exact rows _ _ _ _ O (iF i) (iF j) (iF k) (iF l) iO x1 x2 y1 y2 (r k) (r l) (by linarith) (lF i) (lF j) (lF k) (lF l) (pr i l h.2.2.1) (pr j k h.2.2.2.1)
  have right : (∀ i, XE O (F i)) → False := by
    intro r
    refine four_cyc (X := fun i j => XE (F i) (F j)) (Y := fun i j => YE (F i) (F j)) ?_ ?_ ny ?_
    · intro i j h; rcases ed i j h with (e | e) | (e | e) <;> tauto
    · intro i j k a b h
      obtain ⟨l, hl⟩ : ∃ l, l ≠ i ∧ l ≠ j ∧ l ≠ k := fourth i j k
      exact x4 i j k l ⟨h.1, h.2.2, hl.1.symm, h.2.1, hl.2.1.symm, hl.2.2.symm⟩ _ _ _ _ (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩))) (r i) a b
    · intro i j k l x1 x2 y1 y2 h
      have t := tot4 i j k l h
      exact rows ((F k).fx L) ((F l).fx L) ((F i).fx L) ((F j).fx L) (O.fx L) (In.fx (iF k)) (In.fx (iF l)) (In.fx (iF i)) (In.fx (iF j)) (In.fx iO)
        (x1.fx L) (x2.fx L) (y2.fx L) (y1.fx L) ((r i).fx L) ((r j).fx L) (by show L + 1 < O.s + ((F k).s + (F l).s + (F i).s + (F j).s); linarith)
        (lF k) (lF l) (lF i) (lF j) (pr k j h.2.2.2.1.symm) (pr l i h.2.2.1.symm)
  rcases rO 0 with r0 | r0 <;> rcases rO 1 with r1 | r1 <;> rcases rO 2 with r2 | r2 <;> rcases rO 3 with r3 | r3
  · exact left (fun i => by fin_cases i <;> assumption)
  · exact three 0 1 2 3 (by decide) (Or.inl ⟨r0, r1, r2, r3⟩)
  · exact three 0 1 3 2 (by decide) (Or.inl ⟨r0, r1, r3, r2⟩)
  · exact both 0 1 2 3 (by decide) r0 r1 r2 r3
  · exact three 0 2 3 1 (by decide) (Or.inl ⟨r0, r2, r3, r1⟩)
  · exact both 0 2 1 3 (by decide) r0 r2 r1 r3
  · exact both 0 3 1 2 (by decide) r0 r3 r1 r2
  · exact three 1 2 3 0 (by decide) (Or.inr ⟨r1, r2, r3, r0⟩)
  · exact three 1 2 3 0 (by decide) (Or.inl ⟨r1, r2, r3, r0⟩)
  · exact both 1 2 0 3 (by decide) r1 r2 r0 r3
  · exact both 1 3 0 2 (by decide) r1 r3 r0 r2
  · exact three 0 2 3 1 (by decide) (Or.inr ⟨r0, r2, r3, r1⟩)
  · exact both 2 3 0 1 (by decide) r2 r3 r0 r1
  · exact three 0 1 3 2 (by decide) (Or.inr ⟨r0, r1, r3, r2⟩)
  · exact three 0 1 2 3 (by decide) (Or.inr ⟨r0, r1, r2, r3⟩)
  · exact right (fun i => by fin_cases i <;> assumption)

/-- **Theorem 11, upper bound.** -/
theorem five_upper {X t : ℝ} (h1 : 13 / 7 ≤ X) (h2 : X ≤ 2) (ht : Packs 5 X t) : t ≤ X + 1 := by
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
  -- a square that is joined to all others on the x-axis
  have hO : ∃ o, ∀ j, j ≠ o → EX (S j) (S o) := by
    by_contra n
    push Not at n
    have small : ∀ i, s i < (3 - X) / 2 := by
      intro i
      obtain ⟨j, hj, h⟩ := n i
      have := (ed j i hj).resolve_left h
      have : s i + s j ≤ 1 := by
        rcases this with g | g
        · have := Y2 (hin j) (hin i) g; have e1 : (S j).s = s j := rfl; have e2 : (S i).s = s i := rfl; linarith
        · exact Y2 (hin i) (hin j) g
      linarith [low j]
    rw [Fin.sum_univ_five] at T
    linarith [small 0, small 1, small 2, small 3, small 4]
  obtain ⟨o, ho⟩ := hO
  refine five_core (O := S o) (F := fun i => S (o.succAbove i)) h1 h2 (hin o) (fun i => hin _) ?_ (low o) (fun i => low _)
    (fun i j h => pr _ _ (fun e => h (Fin.succAbove_right_injective e))) (fun i => ho _ (Fin.succAbove_ne o i))
    (fun i j h => ed _ _ (fun e => h (Fin.succAbove_right_injective e)))
  rw [Fin.sum_univ_succAbove s o, Fin.sum_univ_four] at T
  exact T
end Stanley
#print axioms Stanley.five_upper

namespace Stanley
/-- **Theorem 11.** `G_5(X) = X + 1` for `13/7 ≤ X ≤ 2`. -/
theorem five_top {X : ℝ} (h1 : 13 / 7 ≤ X) (h2 : X ≤ 2) : IsGreatest {t | Packs 5 X t} (X + 1) :=
  ⟨five_mid (by linarith) h2, fun _ ht => five_upper h1 h2 ht⟩
end Stanley
#print axioms Stanley.five_top
