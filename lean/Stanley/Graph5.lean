/- Five squares for `5/3 ≤ X ≤ 2`. -/
import Stanley.Free
set_option linter.unusedVariables false
namespace Stanley

theorem b_tan {Q : Sq} {L : ℝ} (i : Q.In L) : Q.b ≤ 293 / 1000 * Q.s ∧ Q.b ≤ 1 / 4 ∧ Q.b ≤ 36 / 100 - 1 / 5 * Q.s ∧ Q.b ≤ 1 / 2 - 414 / 1000 * Q.s := by
  have k := b1 Q; have := b2 i
  exact ⟨k, by nlinarith [sq_nonneg (Q.s - 1 / 2)], by nlinarith [sq_nonneg (Q.s - 6 / 10)], by nlinarith [sq_nonneg (Q.s - 707 / 1000)]⟩

/-- one square `O` joined to four others on the x-axis only -/
theorem five_core2 {O : Sq} {F : Fin 4 → Sq} {L : ℝ} (h1 : 5 / 3 ≤ L) (h2 : L ≤ 2) (iO : O.In L) (iF : ∀ i, (F i).In L)
    (T : L + 1 < O.s + ((F 0).s + (F 1).s + (F 2).s + (F 3).s)) (lO : (L - 1) / 2 < O.s) (lF : ∀ i, (L - 1) / 2 < (F i).s)
    (pr : ∀ i j, i ≠ j → L - 1 < (F i).s + (F j).s) (rO : ∀ i, EX (F i) O) (ed : ∀ i j, i ≠ j → EX (F i) (F j) ∨ EY (F i) (F j))
    (ny : ∀ i j k, YE (F i) (F j) → YE (F j) (F k) → (i ≠ j ∧ j ≠ k ∧ i ≠ k) → False)
    (x4 : ∀ i j k l, (i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l) → ∀ P Q R S : Sq,
      (P = F i ∧ Q = F j ∧ R = O ∧ S = F k) ∨ (P = F k ∧ Q = O ∧ R = F i ∧ S = F j) ∨ (P = F i ∧ Q = F j ∧ R = F k ∧ S = O) ∨ (P = O ∧ Q = F i ∧ R = F j ∧ S = F k) →
      XE P Q → XE Q R → XE R S → False) : False := by
  have o1 := s_le_one iO
  have tot4 := fun i j k l h => sum_four (fun i => (F i).s) i j k l h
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
    rcases s1 with s1 | s1 <;> rcases s2 with s2 | s2
    · linarith [two_two2 iO (iF i) (iF j) (iF k) (iF l) (by linarith [lF i, lF j, lF k, lF l]) (by linarith [lF i, lF j, lF k, lF l]) (by linarith [lF i, lF j, lF k, lF l]) (by linarith [lF i, lF j, lF k, lF l]) x y z w s1 s2]
    · linarith [two_two2 iO (iF i) (iF j) (iF l) (iF k) (by linarith [lF i, lF j, lF k, lF l]) (by linarith [lF i, lF j, lF k, lF l]) (by linarith [lF i, lF j, lF k, lF l]) (by linarith [lF i, lF j, lF k, lF l]) x y w z s1 s2]
    · linarith [two_two2 iO (iF j) (iF i) (iF k) (iF l) (by linarith [lF i, lF j, lF k, lF l]) (by linarith [lF i, lF j, lF k, lF l]) (by linarith [lF i, lF j, lF k, lF l]) (by linarith [lF i, lF j, lF k, lF l]) y x z w s1 s2]
    · linarith [two_two2 iO (iF j) (iF i) (iF l) (iF k) (by linarith [lF i, lF j, lF k, lF l]) (by linarith [lF i, lF j, lF k, lF l]) (by linarith [lF i, lF j, lF k, lF l]) (by linarith [lF i, lF j, lF k, lF l]) y x w z s1 s2]
  -- the four squares on one side
  have rows : ∀ (A B C D : Sq) (O : Sq), A.In L → B.In L → C.In L → D.In L → O.In L → XE A C → XE B D → YE A B → YE C D → XE C O → XE D O →
      L + 1 < O.s + (A.s + B.s + C.s + D.s) → (L - 1) / 2 < A.s → (L - 1) / 2 < B.s → (L - 1) / 2 < C.s → (L - 1) / 2 < D.s → L - 1 < A.s + D.s → L - 1 < B.s + C.s → False := by
    intro A B C D O iA iB iC iD iO x1 x2 y1 y2 r1 r2 T lA lB lC lD p1 p2
    have q1 := Y2 iA iB y1
    have q2 := Y2 iC iD y2
    have o1 := s_le_one iO
    have pick : ∀ a c d : ℝ, (L - 1) / 2 < a → 1 - a - d < 2 - L → 1 - a - d ≤ 3 / 4 * c ∨ 3 / 10 * c ≤ 1 - c - d := by
      intro a c d x y
      rcases le_total (1 - a - d) (3 / 4 * c) with g | g
      · exact Or.inl g
      · right; linarith
    have w1 := row_free iA iC iO iB iD x1 r1 y1 y2 (by linarith) (by linarith) (by linarith) (pick _ _ _ lA (by linarith))
    have w2 := row_free (L := L) (A := B.fy) (B := D.fy) (O := O.fy) (U := A.fy) (D := C.fy) (In.fy iB) (In.fy iD) (In.fy iO) (In.fy iA) (In.fy iC)
      x2.fy r2.fy y1.fy y2.fy (by show B.s ≤ 2 * D.s - (1 - B.s - A.s); linarith) (by show 1 - O.s ≤ D.s - (1 - B.s - A.s); linarith)
      (by show (1 - B.s - C.s) + (1 - O.s) ≤ D.s; linarith) (pick B.s D.s C.s lB (by linarith))
    have w2' : B.s + D.s + O.s ≤ L + ((1 - B.s - A.s) + (1 - D.s - C.s)) / 2 := w2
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


section graph
variable {S : Fin 5 → Sq} {L : ℝ} (h1 : 5 / 3 ≤ L) (h2 : L ≤ 2) (iS : ∀ i, (S i).In L)
  (tot : ∀ i j k l m, i ≠ j → i ≠ k → i ≠ l → i ≠ m → j ≠ k → j ≠ l → j ≠ m → k ≠ l → k ≠ m → l ≠ m → L + 1 < (S i).s + (S j).s + (S k).s + (S l).s + (S m).s)
  (low : ∀ i, (L - 1) / 2 < (S i).s) (pr : ∀ i j, i ≠ j → L - 1 < (S i).s + (S j).s) (tp : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → 1 < (S i).s + (S j).s + (S k).s)
  (ed : ∀ i j, i ≠ j → EX (S i) (S j) ∨ EY (S i) (S j))
include h1 h2 iS tot low pr tp ed

set_option maxHeartbeats 2000000 in
/-- no directed path of length 2 on the y-axis -/
theorem no_y3 (i j k l m : Fin 5) (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (him : i ≠ m) (hjk : j ≠ k) (hjl : j ≠ l) (hjm : j ≠ m) (hkl : k ≠ l) (hkm : k ≠ m) (hlm : l ≠ m) (a : YE (S i) (S j)) (b : YE (S j) (S k)) : False := by
  have T' := tot i j k l m hij hik hil him hjk hjl hjm hkl hkm hlm
  have li := low i; have oi := s_le_one (iS i); have ti := b_tan (iS i)
  have lj := low j; have oj := s_le_one (iS j); have tj := b_tan (iS j)
  have lk := low k; have ok := s_le_one (iS k); have tk := b_tan (iS k)
  have ll := low l; have ol := s_le_one (iS l); have tl := b_tan (iS l)
  have lm := low m; have om := s_le_one (iS m); have tm := b_tan (iS m)
  have pij := pr i j hij
  have pik := pr i k hik
  have pil := pr i l hil
  have pim := pr i m him
  have pjk := pr j k hjk
  have pjl := pr j l hjl
  have pjm := pr j m hjm
  have pkl := pr k l hkl
  have pkm := pr k m hkm
  have plm := pr l m hlm
  have qijk := tp i j k hij hik hjk
  have qijl := tp i j l hij hil hjl
  have qijm := tp i j m hij him hjm
  have qikl := tp i k l hik hil hkl
  have qikm := tp i k m hik him hkm
  have qilm := tp i l m hil him hlm
  have qjkl := tp j k l hjk hjl hkl
  have qjkm := tp j k m hjk hjm hkm
  have qjlm := tp j l m hjl hjm hlm
  have qklm := tp k l m hkl hkm hlm
  obtain ⟨ti1, ti2, ti3, ti4⟩ := ti; obtain ⟨tj1, tj2, tj3, tj4⟩ := tj; obtain ⟨tk1, tk2, tk3, tk4⟩ := tk; obtain ⟨tl1, tl2, tl3, tl4⟩ := tl; obtain ⟨tm1, tm2, tm3, tm4⟩ := tm
  have c1 := Y3 (iS i) (iS k) a b
  have c2 := Y2 (iS i) (iS j) a
  have c3 := Y2 (iS j) (iS k) b
  rcases ed j l hjl with (u | u) | (u | u)
  · rcases ed j m hjm with (v | v) | (v | v)
    · rcases ed l m hlm with (z | z) | (z | z)
      · linarith [X3 (iS j) (iS m) u z, X2 (iS j) (iS l) u, X2 (iS j) (iS m) v, X2 (iS l) (iS m) z]
      · linarith [X3 (iS j) (iS l) v z, X2 (iS j) (iS l) u, X2 (iS j) (iS m) v, X2 (iS m) (iS l) z]
      · linarith [X2 (iS j) (iS l) u, X2 (iS j) (iS m) v, Y2 (iS l) (iS m) z]
      · linarith [X2 (iS j) (iS l) u, X2 (iS j) (iS m) v, Y2 (iS m) (iS l) z]
    · linarith [X3 (iS m) (iS l) v u, X2 (iS j) (iS l) u, X2 (iS m) (iS j) v]
    · linarith [Y3 (iS i) (iS m) a v, Y2 (iS j) (iS m) v, X2 (iS j) (iS l) u]
    · linarith [Y3 (iS m) (iS k) v b, Y2 (iS m) (iS j) v, X2 (iS j) (iS l) u]
  · rcases ed j m hjm with (v | v) | (v | v)
    · linarith [X3 (iS l) (iS m) u v, X2 (iS l) (iS j) u, X2 (iS j) (iS m) v]
    · rcases ed l m hlm with (z | z) | (z | z)
      · linarith [X3 (iS l) (iS j) z v, X2 (iS l) (iS j) u, X2 (iS m) (iS j) v, X2 (iS l) (iS m) z]
      · linarith [X3 (iS m) (iS j) z u, X2 (iS l) (iS j) u, X2 (iS m) (iS j) v, X2 (iS m) (iS l) z]
      · linarith [X2 (iS l) (iS j) u, X2 (iS m) (iS j) v, Y2 (iS l) (iS m) z]
      · linarith [X2 (iS l) (iS j) u, X2 (iS m) (iS j) v, Y2 (iS m) (iS l) z]
    · linarith [Y3 (iS i) (iS m) a v, Y2 (iS j) (iS m) v, X2 (iS l) (iS j) u]
    · linarith [Y3 (iS m) (iS k) v b, Y2 (iS m) (iS j) v, X2 (iS l) (iS j) u]
  · linarith [Y3 (iS i) (iS l) a u, Y2 (iS j) (iS l) u]
  · linarith [Y3 (iS l) (iS k) u b, Y2 (iS l) (iS j) u]

set_option maxHeartbeats 2000000 in
/-- no directed path of length 3 on the x-axis -/
theorem no_x4' (i j k l m : Fin 5) (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (him : i ≠ m) (hjk : j ≠ k) (hjl : j ≠ l) (hjm : j ≠ m) (hkl : k ≠ l) (hkm : k ≠ m) (hlm : l ≠ m) (a : XE (S i) (S j)) (b : XE (S j) (S k)) (c : XE (S k) (S l)) : False := by
  have T' := tot i j k l m hij hik hil him hjk hjl hjm hkl hkm hlm
  have li := low i; have oi := s_le_one (iS i); have ti := b_tan (iS i)
  have lj := low j; have oj := s_le_one (iS j); have tj := b_tan (iS j)
  have lk := low k; have ok := s_le_one (iS k); have tk := b_tan (iS k)
  have ll := low l; have ol := s_le_one (iS l); have tl := b_tan (iS l)
  have lm := low m; have om := s_le_one (iS m); have tm := b_tan (iS m)
  have pij := pr i j hij
  have pik := pr i k hik
  have pil := pr i l hil
  have pim := pr i m him
  have pjk := pr j k hjk
  have pjl := pr j l hjl
  have pjm := pr j m hjm
  have pkl := pr k l hkl
  have pkm := pr k m hkm
  have plm := pr l m hlm
  have qijk := tp i j k hij hik hjk
  have qijl := tp i j l hij hil hjl
  have qijm := tp i j m hij him hjm
  have qikl := tp i k l hik hil hkl
  have qikm := tp i k m hik him hkm
  have qilm := tp i l m hil him hlm
  have qjkl := tp j k l hjk hjl hkl
  have qjkm := tp j k m hjk hjm hkm
  have qjlm := tp j l m hjl hjm hlm
  have qklm := tp k l m hkl hkm hlm
  obtain ⟨ti1, ti2, ti3, ti4⟩ := ti; obtain ⟨tj1, tj2, tj3, tj4⟩ := tj; obtain ⟨tk1, tk2, tk3, tk4⟩ := tk; obtain ⟨tl1, tl2, tl3, tl4⟩ := tl; obtain ⟨tm1, tm2, tm3, tm4⟩ := tm
  have c1 := X4 (iS i) (iS l) a b c
  have y : ∀ p q, EY (S p) (S q) → (S p).s + (S q).s ≤ 1 := by
    intro p q h; rcases h with h | h
    · exact Y2 (iS p) (iS q) h
    · linarith [Y2 (iS q) (iS p) h]
  rcases ed j m hjm with u | u
  swap; · linarith [y _ _ u]
  rcases ed k m hkm with v | v
  swap; · linarith [y _ _ v]
  rcases ed i m him with p | p
  · rcases ed l m hlm with q | q
    · rcases p with p | p
      swap; · linarith [X5 (iS m) (iS l) p a b c]
      rcases u with u | u
      swap; · linarith [X5 (iS i) (iS l) p u b c]
      rcases v with v | v
      swap; · linarith [X5 (iS i) (iS l) a u v c]
      rcases q with q | q
      · linarith [X5 (iS i) (iS m) a b c q]
      · linarith [X5 (iS i) (iS l) a b v q]
    · have := y _ _ q
      rcases v with v | v
      · linarith [X4 (iS i) (iS m) a b v]
      rcases u with u | u
      · linarith [X5 (iS i) (iS l) a u v c]
      · linarith [X4 (iS m) (iS l) u b c, X3 (iS m) (iS l) v c, X3 (iS i) (iS k) a b]
  · have := y _ _ p
    rcases u with u | u
    swap; · linarith [X4 (iS m) (iS l) u b c]
    rcases v with v | v
    · linarith [X4 (iS i) (iS m) a b v, X3 (iS i) (iS m) a u]
    · linarith [X5 (iS i) (iS l) a u v c]

/-- one square cannot be joined to all the others on the y-axis -/
theorem no_star (i j k l m : Fin 5) (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (him : i ≠ m) (hjk : j ≠ k) (hjl : j ≠ l) (hjm : j ≠ m) (hkl : k ≠ l) (hkm : k ≠ m) (hlm : l ≠ m) (r : ∀ p q : Fin 5, p ≠ q → p ≠ i → q ≠ i → EX (S p) (S q)) : False := by
  have ejk := r j k hjk hij.symm hik.symm
  have ejl := r j l hjl hij.symm hil.symm
  have ejm := r j m hjm hij.symm him.symm
  have ekl := r k l hkl hik.symm hil.symm
  have ekm := r k m hkm hik.symm him.symm
  have elm := r l m hlm hil.symm him.symm
  rcases ejk with ejk | ejk <;> rcases ejl with ejl | ejl <;> rcases ejm with ejm | ejm <;> rcases ekl with ekl | ekl <;> rcases ekm with ekm | ekm <;> rcases elm with elm | elm
  · exact no_x4' h1 h2 iS tot low pr tp ed j k l m i hjk hjl hjm hij.symm hkl hkm hik.symm hlm hil.symm him.symm ejk ekl elm
  · exact no_x4' h1 h2 iS tot low pr tp ed j k m l i hjk hjm hjl hij.symm hkm hkl hik.symm hlm.symm him.symm hil.symm ejk ekm elm
  · exact no_x4' h1 h2 iS tot low pr tp ed j k l m i hjk hjl hjm hij.symm hkl hkm hik.symm hlm hil.symm him.symm ejk ekl elm
  · exact no_x4' h1 h2 iS tot low pr tp ed j m k l i hjm hjk hjl hij.symm hkm.symm hlm.symm him.symm hkl hik.symm hil.symm ejm ekm ekl
  · exact no_x4' h1 h2 iS tot low pr tp ed j l k m i hjl hjk hjm hij.symm hkl.symm hlm hil.symm hkm hik.symm him.symm ejl ekl ekm
  · exact no_x4' h1 h2 iS tot low pr tp ed j k m l i hjk hjm hjl hij.symm hkm hkl hik.symm hlm.symm him.symm hil.symm ejk ekm elm
  · exact no_x4' h1 h2 iS tot low pr tp ed j l m k i hjl hjm hjk hij.symm hlm hkl.symm hil.symm hkm.symm him.symm hik.symm ejl elm ekm
  · exact no_x4' h1 h2 iS tot low pr tp ed j m l k i hjm hjl hjk hij.symm hlm.symm hkm.symm him.symm hkl.symm hil.symm hik.symm ejm elm ekl
  · exact no_x4' h1 h2 iS tot low pr tp ed j k l m i hjk hjl hjm hij.symm hkl hkm hik.symm hlm hil.symm him.symm ejk ekl elm
  · exact no_x4' h1 h2 iS tot low pr tp ed j k m l i hjk hjm hjl hij.symm hkm hkl hik.symm hlm.symm him.symm hil.symm ejk ekm elm
  · exact no_x4' h1 h2 iS tot low pr tp ed j k l m i hjk hjl hjm hij.symm hkl hkm hik.symm hlm hil.symm him.symm ejk ekl elm
  · exact no_x4' h1 h2 iS tot low pr tp ed m j k l i hjm.symm hkm.symm hlm.symm him.symm hjk hjl hij.symm hkl hik.symm hil.symm ejm ejk ekl
  · exact no_x4' h1 h2 iS tot low pr tp ed j l k m i hjl hjk hjm hij.symm hkl.symm hlm hil.symm hkm hik.symm him.symm ejl ekl ekm
  · exact no_x4' h1 h2 iS tot low pr tp ed j k m l i hjk hjm hjl hij.symm hkm hkl hik.symm hlm.symm him.symm hil.symm ejk ekm elm
  · exact no_x4' h1 h2 iS tot low pr tp ed j l m k i hjl hjm hjk hij.symm hlm hkl.symm hil.symm hkm.symm him.symm hik.symm ejl elm ekm
  · exact no_x4' h1 h2 iS tot low pr tp ed m j l k i hjm.symm hlm.symm hkm.symm him.symm hjl hjk hij.symm hkl.symm hil.symm hik.symm ejm ejl ekl
  · exact no_x4' h1 h2 iS tot low pr tp ed j k l m i hjk hjl hjm hij.symm hkl hkm hik.symm hlm hil.symm him.symm ejk ekl elm
  · exact no_x4' h1 h2 iS tot low pr tp ed j k m l i hjk hjm hjl hij.symm hkm hkl hik.symm hlm.symm him.symm hil.symm ejk ekm elm
  · exact no_x4' h1 h2 iS tot low pr tp ed j k l m i hjk hjl hjm hij.symm hkl hkm hik.symm hlm hil.symm him.symm ejk ekl elm
  · exact no_x4' h1 h2 iS tot low pr tp ed j m k l i hjm hjk hjl hij.symm hkm.symm hlm.symm him.symm hkl hik.symm hil.symm ejm ekm ekl
  · exact no_x4' h1 h2 iS tot low pr tp ed l j k m i hjl.symm hkl.symm hlm hil.symm hjk hjm hij.symm hkm hik.symm him.symm ejl ejk ekm
  · exact no_x4' h1 h2 iS tot low pr tp ed j k m l i hjk hjm hjl hij.symm hkm hkl hik.symm hlm.symm him.symm hil.symm ejk ekm elm
  · exact no_x4' h1 h2 iS tot low pr tp ed l j m k i hjl.symm hlm hkl.symm hil.symm hjm hjk hij.symm hkm.symm him.symm hik.symm ejl ejm ekm
  · exact no_x4' h1 h2 iS tot low pr tp ed j m l k i hjm hjl hjk hij.symm hlm.symm hkm.symm him.symm hkl.symm hil.symm hik.symm ejm elm ekl
  · exact no_x4' h1 h2 iS tot low pr tp ed j k l m i hjk hjl hjm hij.symm hkl hkm hik.symm hlm hil.symm him.symm ejk ekl elm
  · exact no_x4' h1 h2 iS tot low pr tp ed j k m l i hjk hjm hjl hij.symm hkm hkl hik.symm hlm.symm him.symm hil.symm ejk ekm elm
  · exact no_x4' h1 h2 iS tot low pr tp ed j k l m i hjk hjl hjm hij.symm hkl hkm hik.symm hlm hil.symm him.symm ejk ekl elm
  · exact no_x4' h1 h2 iS tot low pr tp ed m j k l i hjm.symm hkm.symm hlm.symm him.symm hjk hjl hij.symm hkl hik.symm hil.symm ejm ejk ekl
  · exact no_x4' h1 h2 iS tot low pr tp ed l j k m i hjl.symm hkl.symm hlm hil.symm hjk hjm hij.symm hkm hik.symm him.symm ejl ejk ekm
  · exact no_x4' h1 h2 iS tot low pr tp ed j k m l i hjk hjm hjl hij.symm hkm hkl hik.symm hlm.symm him.symm hil.symm ejk ekm elm
  · exact no_x4' h1 h2 iS tot low pr tp ed l m j k i hlm hjl.symm hkl.symm hil.symm hjm.symm hkm.symm him.symm hjk hij.symm hik.symm elm ejm ejk
  · exact no_x4' h1 h2 iS tot low pr tp ed m l j k i hlm.symm hjm.symm hkm.symm him.symm hjl.symm hkl.symm hil.symm hjk hij.symm hik.symm elm ejl ejk
  · exact no_x4' h1 h2 iS tot low pr tp ed k j l m i hjk.symm hkl hkm hik.symm hjl hjm hij.symm hlm hil.symm him.symm ejk ejl elm
  · exact no_x4' h1 h2 iS tot low pr tp ed k j m l i hjk.symm hkm hkl hik.symm hjm hjl hij.symm hlm.symm him.symm hil.symm ejk ejm elm
  · exact no_x4' h1 h2 iS tot low pr tp ed j l m k i hjl hjm hjk hij.symm hlm hkl.symm hil.symm hkm.symm him.symm hik.symm ejl elm ekm
  · exact no_x4' h1 h2 iS tot low pr tp ed j m k l i hjm hjk hjl hij.symm hkm.symm hlm.symm him.symm hkl hik.symm hil.symm ejm ekm ekl
  · exact no_x4' h1 h2 iS tot low pr tp ed j l k m i hjl hjk hjm hij.symm hkl.symm hlm hil.symm hkm hik.symm him.symm ejl ekl ekm
  · exact no_x4' h1 h2 iS tot low pr tp ed j l k m i hjl hjk hjm hij.symm hkl.symm hlm hil.symm hkm hik.symm him.symm ejl ekl ekm
  · exact no_x4' h1 h2 iS tot low pr tp ed j l m k i hjl hjm hjk hij.symm hlm hkl.symm hil.symm hkm.symm him.symm hik.symm ejl elm ekm
  · exact no_x4' h1 h2 iS tot low pr tp ed j m l k i hjm hjl hjk hij.symm hlm.symm hkm.symm him.symm hkl.symm hil.symm hik.symm ejm elm ekl
  · exact no_x4' h1 h2 iS tot low pr tp ed k j l m i hjk.symm hkl hkm hik.symm hjl hjm hij.symm hlm hil.symm him.symm ejk ejl elm
  · exact no_x4' h1 h2 iS tot low pr tp ed k m j l i hkm hjk.symm hkl hik.symm hjm.symm hlm.symm him.symm hjl hij.symm hil.symm ekm ejm ejl
  · exact no_x4' h1 h2 iS tot low pr tp ed j l m k i hjl hjm hjk hij.symm hlm hkl.symm hil.symm hkm.symm him.symm hik.symm ejl elm ekm
  · exact no_x4' h1 h2 iS tot low pr tp ed m k j l i hkm.symm hjm.symm hlm.symm him.symm hjk.symm hkl hik.symm hjl hij.symm hil.symm ekm ejk ejl
  · exact no_x4' h1 h2 iS tot low pr tp ed j l k m i hjl hjk hjm hij.symm hkl.symm hlm hil.symm hkm hik.symm him.symm ejl ekl ekm
  · exact no_x4' h1 h2 iS tot low pr tp ed j l k m i hjl hjk hjm hij.symm hkl.symm hlm hil.symm hkm hik.symm him.symm ejl ekl ekm
  · exact no_x4' h1 h2 iS tot low pr tp ed j l m k i hjl hjm hjk hij.symm hlm hkl.symm hil.symm hkm.symm him.symm hik.symm ejl elm ekm
  · exact no_x4' h1 h2 iS tot low pr tp ed m j l k i hjm.symm hlm.symm hkm.symm him.symm hjl hjk hij.symm hkl.symm hil.symm hik.symm ejm ejl ekl
  · exact no_x4' h1 h2 iS tot low pr tp ed k l j m i hkl hjk.symm hkm hik.symm hjl.symm hlm hil.symm hjm hij.symm him.symm ekl ejl ejm
  · exact no_x4' h1 h2 iS tot low pr tp ed k j m l i hjk.symm hkm hkl hik.symm hjm hjl hij.symm hlm.symm him.symm hil.symm ejk ejm elm
  · exact no_x4' h1 h2 iS tot low pr tp ed j m k l i hjm hjk hjl hij.symm hkm.symm hlm.symm him.symm hkl hik.symm hil.symm ejm ekm ekl
  · exact no_x4' h1 h2 iS tot low pr tp ed j m k l i hjm hjk hjl hij.symm hkm.symm hlm.symm him.symm hkl hik.symm hil.symm ejm ekm ekl
  · exact no_x4' h1 h2 iS tot low pr tp ed l k j m i hkl.symm hjl.symm hlm hil.symm hjk.symm hkm hik.symm hjm hij.symm him.symm ekl ejk ejm
  · exact no_x4' h1 h2 iS tot low pr tp ed j m l k i hjm hjl hjk hij.symm hlm.symm hkm.symm him.symm hkl.symm hil.symm hik.symm ejm elm ekl
  · exact no_x4' h1 h2 iS tot low pr tp ed l j m k i hjl.symm hlm hkl.symm hil.symm hjm hjk hij.symm hkm.symm him.symm hik.symm ejl ejm ekm
  · exact no_x4' h1 h2 iS tot low pr tp ed j m l k i hjm hjl hjk hij.symm hlm.symm hkm.symm him.symm hkl.symm hil.symm hik.symm ejm elm ekl
  · exact no_x4' h1 h2 iS tot low pr tp ed k l m j i hkl hkm hjk.symm hik.symm hlm hjl.symm hil.symm hjm.symm him.symm hij.symm ekl elm ejm
  · exact no_x4' h1 h2 iS tot low pr tp ed k m l j i hkm hkl hjk.symm hik.symm hlm.symm hjm.symm him.symm hjl.symm hil.symm hij.symm ekm elm ejl
  · exact no_x4' h1 h2 iS tot low pr tp ed k l m j i hkl hkm hjk.symm hik.symm hlm hjl.symm hil.symm hjm.symm him.symm hij.symm ekl elm ejm
  · exact no_x4' h1 h2 iS tot low pr tp ed m k l j i hkm.symm hlm.symm hjm.symm him.symm hkl hjk.symm hik.symm hjl.symm hil.symm hij.symm ekm ekl ejl
  · exact no_x4' h1 h2 iS tot low pr tp ed l k m j i hkl.symm hlm hjl.symm hil.symm hkm hjk.symm hik.symm hjm.symm him.symm hij.symm ekl ekm ejm
  · exact no_x4' h1 h2 iS tot low pr tp ed k m l j i hkm hkl hjk.symm hik.symm hlm.symm hjm.symm him.symm hjl.symm hil.symm hij.symm ekm elm ejl
  · exact no_x4' h1 h2 iS tot low pr tp ed l m k j i hlm hkl.symm hjl.symm hil.symm hkm.symm hjm.symm him.symm hjk.symm hik.symm hij.symm elm ekm ejk
  · exact no_x4' h1 h2 iS tot low pr tp ed m l k j i hlm.symm hkm.symm hjm.symm him.symm hkl.symm hjl.symm hil.symm hjk.symm hik.symm hij.symm elm ekl ejk
end graph

theorem cover5 : ∀ n : Fin 5 → Fin 5, (∀ i, n i ≠ i) →
    (∃ p q, p ≠ q ∧ (n p = q ∨ n q = p) ∧ ∃ r, r ≠ p ∧ r ≠ q ∧ ∃ s, s ≠ p ∧ s ≠ q ∧ s ≠ r ∧ (n r = s ∨ n s = r) ∧ ∃ t, t ≠ p ∧ t ≠ q ∧ t ≠ r ∧ t ≠ s ∧ (n r = t ∨ n t = r)) ∨
    (∃ p, ∀ q, q ≠ p → n p = q ∨ n q = p) := by decide +kernel
end Stanley
