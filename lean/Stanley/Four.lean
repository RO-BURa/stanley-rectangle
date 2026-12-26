/- n = 4: the complete answer for every X ≥ 1. -/
import Stanley.Cover
import Stanley.Main
namespace Stanley

def Holds (f : ℕ → Sq) (e : ℕ) : Prop := if e / 16 = 0 then XE (f (e / 4 % 4)) (f (e % 4)) else YE (f (e / 4 % 4)) (f (e % 4))

theorem holds_x (f : ℕ → Sq) {i j : ℕ} (hi : i < 4) (hj : j < 4) : Holds f (4 * i + j) ↔ XE (f i) (f j) := by
  unfold Holds
  rw [if_pos (by omega), show (4 * i + j) / 4 % 4 = i by omega, show (4 * i + j) % 4 = j by omega]
theorem holds_y (f : ℕ → Sq) {i j : ℕ} (hi : i < 4) (hj : j < 4) : Holds f (16 + (4 * i + j)) ↔ YE (f i) (f j) := by
  unfold Holds
  rw [if_neg (by omega), show (16 + (4 * i + j)) / 4 % 4 = i by omega, show (16 + (4 * i + j)) % 4 = j by omega]

/-- reflections as coded in `moved` -/
def tr (L : ℝ) (rx ry : ℕ) (S : Sq) : Sq := if ry = 1 then (if rx = 1 then S.fx L else S).fy else (if rx = 1 then S.fx L else S)

theorem tr_s (L : ℝ) (rx ry : ℕ) (S : Sq) : (tr L rx ry S).s = S.s := by unfold tr; split_ifs <;> rfl
theorem tr_in {L : ℝ} {S : Sq} (h : S.In L) (rx ry : ℕ) : (tr L rx ry S).In L := by
  unfold tr; split_ifs
  · exact In.fy (In.fx h)
  · exact In.fy h
  · exact In.fx h
  · exact h

theorem moved_holds {f : ℕ → Sq} {L : ℝ} {p : List ℕ} (hp : ∀ i, at' p i < 4) (rx ry e : ℕ) (h : Holds f (moved p rx ry e)) :
    Holds (fun i => tr L rx ry (f (at' p i))) e := by
  unfold moved at h
  unfold Holds
  split_ifs at h ⊢ with a b b
  · rw [holds_x f (hp _) (hp _)] at h
    simp only [tr, b, if_true]
    split_ifs
    · exact (h.fx L).fy
    · exact h.fx L
  · rw [holds_x f (hp _) (hp _)] at h
    simp only [tr, b, if_false]
    split_ifs
    · exact h.fy
    · exact h
  · rw [holds_y f (hp _) (hp _)] at h
    simp only [tr, b, if_true]
    split_ifs
    · exact (h.fx L).fy
    · exact h.fy
  · rw [holds_y f (hp _) (hp _)] at h
    simp only [tr, b, if_false]
    split_ifs
    · exact h.fx L
    · exact h

theorem shape_false {g : ℕ → Sq} {L : ℝ} (hL : 4 / 3 ≤ L) (hL2 : L ≤ 2) (hin : ∀ i, (g i).In L)
    (hT : Big L ((g 0).s + (g 1).s + (g 2).s + (g 3).s)) (k : ℕ) (hk : k < 11) (h : ∀ e ∈ shapes.getD k [], Holds g e) : False := by
  have X : ∀ {i j : ℕ}, i < 4 → j < 4 → Holds g (4 * i + j) → XE (g i) (g j) := fun hi hj k => (holds_x g hi hj).mp k
  have Y : ∀ {i j : ℕ}, i < 4 → j < 4 → Holds g (16 + (4 * i + j)) → YE (g i) (g j) := fun hi hj k => (holds_y g hi hj).mp k
  have x : ∀ i j : ℕ, i < 4 → j < 4 → (4 * i + j) ∈ shapes.getD k [] → XE (g i) (g j) := fun i j hi hj m => X hi hj (h _ m)
  have y : ∀ i j : ℕ, i < 4 → j < 4 → (16 + (4 * i + j)) ∈ shapes.getD k [] → YE (g i) (g j) := fun i j hi hj m => Y hi hj (h _ m)
  have i0 := hin 0; have i1 := hin 1; have i2 := hin 2; have i3 := hin 3
  interval_cases k
  · exact shM hL i0 i1 i2 i3 hT (y 0 1 (by decide) (by decide) (by decide)) (y 2 3 (by decide) (by decide) (by decide))
  · exact shC4 hL hL2 i0 i1 i2 i3 hT (x 0 1 (by decide) (by decide) (by decide)) (x 1 2 (by decide) (by decide) (by decide)) (x 2 3 (by decide) (by decide) (by decide))
  · exact shS5 hL i0 i1 i2 i3 hT (y 0 1 (by decide) (by decide) (by decide)) (y 0 2 (by decide) (by decide) (by decide)) (y 3 0 (by decide) (by decide) (by decide))
  · exact shS6 hL i0 i1 i2 i3 hT (x 0 1 (by decide) (by decide) (by decide)) (x 0 2 (by decide) (by decide) (by decide)) (x 3 0 (by decide) (by decide) (by decide))
      (y 1 2 (by decide) (by decide) (by decide)) (y 2 3 (by decide) (by decide) (by decide))
  · exact shS7 hL i0 i1 i2 i3 hT (x 0 1 (by decide) (by decide) (by decide)) (x 0 2 (by decide) (by decide) (by decide)) (x 1 3 (by decide) (by decide) (by decide))
      (y 1 2 (by decide) (by decide) (by decide)) (y 2 3 (by decide) (by decide) (by decide))
  · exact shS8 hL i0 i1 i2 i3 hT (x 0 1 (by decide) (by decide) (by decide)) (x 1 2 (by decide) (by decide) (by decide))
      (y 0 3 (by decide) (by decide) (by decide)) (y 1 3 (by decide) (by decide) (by decide)) (y 2 3 (by decide) (by decide) (by decide))
  · exact shS9 hL i0 i1 i2 i3 hT (x 0 1 (by decide) (by decide) (by decide)) (x 0 2 (by decide) (by decide) (by decide)) (x 3 0 (by decide) (by decide) (by decide))
      (y 1 3 (by decide) (by decide) (by decide)) (y 3 2 (by decide) (by decide) (by decide))
  · exact shP1 hL hL2 i0 i1 i2 i3 hT (x 0 1 (by decide) (by decide) (by decide)) (x 1 2 (by decide) (by decide) (by decide)) (x 1 3 (by decide) (by decide) (by decide))
      (y 2 3 (by decide) (by decide) (by decide))
  · exact shP3 hL hL2 i0 i1 i2 i3 hT (x 0 1 (by decide) (by decide) (by decide)) (x 0 3 (by decide) (by decide) (by decide)) (x 1 2 (by decide) (by decide) (by decide))
      (x 3 2 (by decide) (by decide) (by decide)) (y 1 3 (by decide) (by decide) (by decide))
  · exact shP4 hL hL2 i0 i1 i2 i3 hT (x 0 1 (by decide) (by decide) (by decide)) (x 0 3 (by decide) (by decide) (by decide)) (x 1 2 (by decide) (by decide) (by decide))
      (y 1 3 (by decide) (by decide) (by decide)) (y 2 3 (by decide) (by decide) (by decide))
  · exact shP6 hL i0 i1 i2 i3 hT (x 0 1 (by decide) (by decide) (by decide)) (x 0 2 (by decide) (by decide) (by decide)) (x 0 3 (by decide) (by decide) (by decide))
      (y 1 2 (by decide) (by decide) (by decide)) (y 2 3 (by decide) (by decide) (by decide))

theorem perms_ok : ∀ k < 24, (∀ i < 4, at' (perms.getD k []) i < 4) ∧ (perms.getD k []).length = 4 := by decide
theorem at_lt {k : ℕ} (hk : k < 24) (i : ℕ) : at' (perms.getD k []) i < 4 := by
  obtain ⟨h, l⟩ := perms_ok k hk
  by_cases hi : i < 4
  · exact h i hi
  · unfold at'
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; norm_num
theorem perm_sum (g : ℕ → ℝ) {k : ℕ} (hk : k < 24) :
    g (at' (perms.getD k []) 0) + g (at' (perms.getD k []) 1) + g (at' (perms.getD k []) 2) + g (at' (perms.getD k []) 3) = g 0 + g 1 + g 2 + g 3 := by
  interval_cases k <;> simp only [perms, at', List.getD_cons_zero, List.getD_cons_succ] <;> ring

theorem no_cyc {f : ℕ → Sq} {l : List ℕ} (h : ∀ e ∈ l, Holds f e) : cyc l = false := by
  by_contra q
  rw [Bool.not_eq_false, cyc, List.any_eq_true] at q
  obtain ⟨⟨i, j, k⟩, m, q⟩ := q
  have hijk : i < 4 ∧ j < 4 ∧ k < 4 := by
    simp only [triples, List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq] at m
    obtain ⟨a, ha, b, hb, c, hc, rfl, rfl, rfl⟩ := m
    exact ⟨ha, hb, hc⟩
  obtain ⟨hi, hj, hk⟩ := hijk
  simp only [Bool.or_eq_true, Bool.and_eq_true, List.contains_iff_mem] at q
  have pos := fun i => (f i).g_pos
  rcases q with ⟨⟨a, b⟩, c⟩ | ⟨⟨a, b⟩, c⟩
  · have a := ((holds_x f hi hj).mp (h _ a)).1
    have b := ((holds_x f hj hk).mp (h _ b)).1
    have c := ((holds_x f hk hi).mp (h _ c)).1
    linarith [pos i, pos j, pos k]
  · have a := ((holds_y f hi hj).mp (h _ a)).1
    have b := ((holds_y f hj hk).mp (h _ b)).1
    have c := ((holds_y f hk hi).mp (h _ c)).1
    rw [g_sw, g_sw] at a b c
    simp only [Sq.sw] at a b c
    linarith [pos i, pos j, pos k]

theorem pick {f : ℕ → Sq} {i j : ℕ} (hi : i < 4) (hj : j < 4) (h : Disjoint (f i).set (f j).set) : ∃ d < 4, Holds f (code d i j) := by
  rcases edge h with g | g | g | g
  · exact ⟨0, by norm_num, (holds_x f hi hj).mpr g⟩
  · exact ⟨1, by norm_num, (holds_x f hj hi).mpr g⟩
  · exact ⟨2, by norm_num, (holds_y f hi hj).mpr g⟩
  · exact ⟨3, by norm_num, (holds_y f hj hi).mpr g⟩

theorem four_upper {f : ℕ → Sq} {L : ℝ} (hL : 4 / 3 ≤ L) (hL2 : L ≤ 2) (hin : ∀ i, (f i).In L)
    (dis : ∀ i j, i < j → j < 4 → Disjoint (f i).set (f j).set) (hT : Big L ((f 0).s + (f 1).s + (f 2).s + (f 3).s)) : False := by
  obtain ⟨d0, h0, e0⟩ := pick (f := f) (i := 0) (j := 1) (by norm_num) (by norm_num) (dis 0 1 (by norm_num) (by norm_num))
  obtain ⟨d1, h1, e1⟩ := pick (f := f) (i := 0) (j := 2) (by norm_num) (by norm_num) (dis 0 2 (by norm_num) (by norm_num))
  obtain ⟨d2, h2, e2⟩ := pick (f := f) (i := 0) (j := 3) (by norm_num) (by norm_num) (dis 0 3 (by norm_num) (by norm_num))
  obtain ⟨d3, h3, e3⟩ := pick (f := f) (i := 1) (j := 2) (by norm_num) (by norm_num) (dis 1 2 (by norm_num) (by norm_num))
  obtain ⟨d4, h4, e4⟩ := pick (f := f) (i := 1) (j := 3) (by norm_num) (by norm_num) (dis 1 3 (by norm_num) (by norm_num))
  obtain ⟨d5, h5, e5⟩ := pick (f := f) (i := 2) (j := 3) (by norm_num) (by norm_num) (dis 2 3 (by norm_num) (by norm_num))
  obtain ⟨n, hn⟩ : ∃ n, n = d0 + 4 * d1 + 16 * d2 + 64 * d3 + 256 * d4 + 1024 * d5 := ⟨_, rfl⟩
  have all : ∀ e ∈ edges n, Holds f e := by
    unfold edges
    rw [show n % 4 = d0 by omega, show n / 4 % 4 = d1 by omega, show n / 16 % 4 = d2 by omega, show n / 64 % 4 = d3 by omega,
      show n / 256 % 4 = d4 by omega, show n / 1024 % 4 = d5 by omega]
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with r | r | r | r | r | r <;> rw [r] <;> assumption
  obtain ⟨w, hw⟩ := go_spec wit 0 wit_ok n (Nat.zero_le _) (by omega)
  unfold chk at hw
  split_ifs at hw with c
  · rw [no_cyc all] at hw; exact Bool.false_ne_true hw
  · rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hw
    obtain ⟨w1, w2⟩ := hw
    have k24 : w / 4 % 24 < 24 := Nat.mod_lt _ (by norm_num)
    refine shape_false (g := fun i => tr L (w / 2 % 2) (w % 2) (f (at' (perms.getD (w / 4 % 24) []) i))) hL hL2
      (fun i => tr_in (hin _) _ _) ?_ (w / 96) (by omega) ?_
    · simp only [tr_s]
      rw [perm_sum (fun i => (f i).s) k24]; exact hT
    · intro e he
      exact moved_holds (at_lt k24) _ _ _ (all _ (by have := w2 e he; rwa [List.contains_iff_mem] at this))

/-- the upper bound for `4/3 ≤ X ≤ 2` -/
theorem four_le {X t : ℝ} (h1 : 4 / 3 ≤ X) (h2 : X ≤ 2) (h : Packs 4 X t) : t ≤ X + 2 / 3 ∧ t ≤ (X + 3) / 2 := by
  obtain ⟨x, y, s, c, m, hs, hcm, inside, disj, rfl⟩ := h
  choose c' m' hc' hm' h1' hsq using fun i => fold (x i) (y i) (s i) (c i) (m i) (hcm i)
  simp only [hsq] at inside disj
  let S : Fin 4 → Sq := fun i => ⟨x i, y i, s i, c' i, m' i, hs i, hc' i, hm' i, h1' i⟩
  let f : ℕ → Sq := fun i => S (Fin.ofNat 4 i)
  have hin : ∀ i, (f i).In X := fun i => in_of_inside (S := f i) (inside _)
  have dis : ∀ i j, i < j → j < 4 → Disjoint (f i).set (f j).set := by
    intro i j hij hj
    refine disj _ _ ?_
    intro e
    have := congrArg Fin.val e
    simp only [Fin.ofNat, Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt (hij.trans hj)] at this
    omega
  have no : ¬ Big X ((f 0).s + (f 1).s + (f 2).s + (f 3).s) := four_upper h1 h2 hin dis
  have e : ∑ i, s i = (f 0).s + (f 1).s + (f 2).s + (f 3).s := by rw [Fin.sum_univ_four]; rfl
  rw [e]
  unfold Big at no
  rw [not_or, not_and, not_and, not_lt, not_lt] at no
  rcases le_total X (5 / 3) with g | g
  · have := no.1 g; constructor <;> linarith
  · have := no.2 g; constructor <;> linarith

/-- layouts for `4/3 ≤ X ≤ 5/3` -/
theorem lay_a {X : ℝ} (h1 : 4 / 3 ≤ X) (h2 : X ≤ 5 / 3) : Packs 4 X (X + 2 / 3) := by
  refine axis ![1 / 6, 1 / 2, 1 / 3, 2 / 3 + (X - 2 / 3) / 2] ![1 / 6, 1 / 6, 2 / 3, (X - 2 / 3) / 2] ![1 / 3, 1 / 3, 2 / 3, X - 2 / 3] ?_ ?_ ?_ ?_
  · intro i; fin_cases i <;> simp <;> linarith
  · intro i; fin_cases i <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> linarith
  · intro i j hij
    fin_cases i <;> fin_cases j <;> try (exfalso; revert hij; decide)
    · left; simp; norm_num
    · right; simp; norm_num
    · left; simp; linarith
    · right; simp; norm_num
    · left; simp; linarith
    · left; simp; linarith
  · rw [Fin.sum_univ_four]; simp; ring

/-- layouts for `5/3 ≤ X ≤ 2` -/
theorem lay_b {X : ℝ} (h1 : 5 / 3 ≤ X) (h2 : X ≤ 2) : Packs 4 X ((X + 3) / 2) := by
  refine axis ![1 / 2, 1 + (X - 1) / 4, 1 + 3 * (X - 1) / 4, 1 + (3 - X) / 4] ![1 / 2, (X - 1) / 4, (X - 1) / 4, (X - 1) / 2 + (3 - X) / 4]
    ![1, (X - 1) / 2, (X - 1) / 2, (3 - X) / 2] ?_ ?_ ?_ ?_
  · intro i; fin_cases i <;> simp <;> linarith
  · intro i; fin_cases i <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> linarith
  · intro i j hij
    fin_cases i <;> fin_cases j <;> try (exfalso; revert hij; decide)
    · left; simp; linarith
    · left; simp; linarith
    · left; simp; linarith
    · left; simp; linarith
    · right; simp; linarith
    · right; simp; linarith
  · rw [Fin.sum_univ_four]; simp; ring

/-- four halves -/
theorem lay_c : Packs 4 1 2 := by
  refine axis ![1 / 4, 3 / 4, 1 / 4, 3 / 4] ![1 / 4, 1 / 4, 3 / 4, 3 / 4] ![1 / 2, 1 / 2, 1 / 2, 1 / 2] ?_ ?_ ?_ ?_
  · intro i; fin_cases i <;> simp
  · intro i; fin_cases i <;> simp <;> norm_num
  · intro i j hij
    fin_cases i <;> fin_cases j <;> try (exfalso; revert hij; decide)
    · left; simp; norm_num
    · right; simp; norm_num
    · left; simp; norm_num
    · right; simp; norm_num
    · right; simp; norm_num
    · left; simp; norm_num
  · rw [Fin.sum_univ_four]; simp; norm_num

/-- the value for four squares -/
noncomputable def G4 (X : ℝ) : ℝ :=
  if X ≤ 4 / 3 then 2 else if X ≤ 5 / 3 then X + 2 / 3 else if X ≤ 2 then (X + 3) / 2 else
  if X ≤ 5 / 2 then X + 1 / 2 else if X ≤ 3 then 3 else if X ≤ 4 then X else 4

/-- **Theorem 3.** The largest total side length of four disjoint squares in a `1 × X` rectangle, for every `X ≥ 1`. -/
theorem four_complete (X : ℝ) (h : 1 ≤ X) : IsGreatest {t | Packs 4 X t} (G4 X) := by
  unfold G4
  split_ifs with a b c d e g
  · refine ⟨lay_c.mono h, fun t ht => ?_⟩
    have := (four_le (X := 4 / 3) le_rfl (by norm_num) (Packs.mono ht a)).1
    linarith
  · exact ⟨lay_a (by linarith) b, fun t ht => (four_le (by linarith) (by linarith) ht).1⟩
  · exact ⟨lay_b (by linarith) c, fun t ht => (four_le (by linarith) c ht).2⟩
  all_goals
    have k := four X (by linarith)
  · rwa [if_pos d] at k
  · rwa [if_neg d, if_pos e] at k
  · rwa [if_neg d, if_neg e, if_pos g] at k
  · rwa [if_neg d, if_neg e, if_neg g] at k
end Stanley

#print axioms Stanley.four_complete
