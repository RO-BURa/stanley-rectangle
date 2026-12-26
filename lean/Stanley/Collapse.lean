/- Removing big squares one after another; the values of `G_n` on `[n - 7/3, n - 2]` for every `n ≥ 4`. -/
import Stanley.Cut
namespace Stanley

/-- a separating line exists, in algebraic form -/
def Dj (S R : Sq) : Prop := Before S R ∨ Before R S ∨ Before S.sw R.sw ∨ Before R.sw S.sw

theorem Dj.symm {S R : Sq} (h : Dj S R) : Dj R S := by unfold Dj at *; tauto

theorem dj_of_disjoint {S R : Sq} (h : Disjoint S.set R.set) : Dj S R := by
  rcases edge h with g | g | g | g
  · exact Or.inl g.2
  · exact Or.inr (Or.inl g.2)
  · exact Or.inr (Or.inr (Or.inl g.2))
  · exact Or.inr (Or.inr (Or.inr g.2))

theorem sw_good {S R : Sq} {L : ℝ} (iS : S.In L) (iR : R.In L) (h : Before S.sw R.sw) : Good S R := by
  intro big
  obtain ⟨z, hz⟩ := h
  have e : ∀ Q : Sq, rho Q.sw.c Q.sw.m z = wid Q z 1 := by
    intro Q; unfold rho wid Sq.sw; simp only
    rw [show Q.m + z * Q.c = z * Q.c + 1 * Q.m by ring, show z * Q.m - Q.c = -(1 * Q.c - z * Q.m) by ring, abs_neg]
  rw [e, e] at hz
  have hz' : S.s * wid S z 1 / 2 + R.s * wid R z 1 / 2 ≤ z * (R.x - S.x) + 1 * (R.y - S.y) := by simp only [Sq.sw] at hz; linarith
  rcases lt_trichotomy z 0 with g | g | g
  · right
    exact before_of_pos (α := -z) (β := -1) (by linarith) (by rw [wid_neg, wid_neg]; linarith)
  · exfalso
    subst g
    have w : ∀ Q : Sq, wid Q 0 1 = Q.c + Q.m := by
      intro Q; unfold wid
      rw [zero_mul, zero_mul, zero_add, sub_zero, one_mul, one_mul, abs_of_nonneg Q.c_nonneg, abs_of_nonneg Q.m_nonneg]; ring
    rw [w, w] at hz'
    have k1 := mul_le_mul_of_nonneg_left S.u1 S.s_pos.le
    have k2 := mul_le_mul_of_nonneg_left R.u1 R.s_pos.le
    linarith [iS.bot, iR.top]
  · left; exact before_of_pos g hz'

theorem dj_good {S R : Sq} {L : ℝ} (iS : S.In L) (iR : R.In L) (h : Dj S R) : Good S R := by
  rcases h with h | h | h | h
  · exact fun _ => Or.inl h
  · exact fun _ => Or.inr h
  · exact sw_good iS iR h
  · intro big; exact (sw_good iR iS h (by linarith)).symm

/-- translation -/
def Sq.sh (l : ℝ) (S : Sq) : Sq := ⟨S.x - l, S.y, S.s, S.c, S.m, S.s_pos, S.c_nonneg, S.m_nonneg, S.unit⟩

theorem Dj.sh {S R : Sq} (l : ℝ) (h : Dj S R) : Dj (S.sh l) (R.sh l) := by
  rcases h with ⟨z, h⟩ | ⟨z, h⟩ | ⟨z, h⟩ | ⟨z, h⟩
  · exact Or.inl ⟨z, by simp only [Sq.sh]; linarith⟩
  · exact Or.inr (Or.inl ⟨z, by simp only [Sq.sh]; linarith⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨z, by simp only [Sq.sh, Sq.sw] at h ⊢; linarith⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨z, by simp only [Sq.sh, Sq.sw] at h ⊢; linarith⟩))

/-- the x-extent of `S` lies before that of `R` -/
def XS (S R : Sq) : Prop := S.x + S.h ≤ R.x - R.h
theorem XS.dj {S R : Sq} (h : XS S R) : Dj S R := Or.inl ⟨0, by rw [rho_zero, rho_zero]; unfold XS Sq.h at h; linarith⟩
theorem h_pos (S : Sq) : 0 < S.h := by have := S.s_pos; have := S.u1; unfold Sq.h; positivity
theorem s_le_2h (S : Sq) : S.s ≤ 2 * S.h := by have := S.s_pos; have := S.u1; unfold Sq.h; nlinarith

/-- after cutting `l` out of the big square `O` -/
noncomputable def mv (O : Sq) (l : ℝ) (S : Sq) : Sq := if S.x < O.x then S else S.sh l
theorem mv_s (O : Sq) (l : ℝ) (S : Sq) : (mv O l S).s = S.s := by unfold mv; split_ifs <;> rfl
theorem mv_h (O : Sq) (l : ℝ) (S : Sq) : (mv O l S).h = S.h := by unfold mv; split_ifs <;> rfl

/-- the data of a big square and one other square -/
structure Near (O S : Sq) (L : ℝ) : Prop where
  inn : S.In L
  size : 4 / 3 - O.s ≤ S.s
  dj : Dj O S

section
variable {O S R : Sq} {L l : ℝ} (iO : O.In L) (ho : 5 / 6 ≤ O.s)
include iO ho

theorem side_of (n : Near O S L) : (S.x < O.x ∧ Before S O) ∨ (O.x < S.x ∧ Before O S) := by
  have g := dj_good iO n.inn n.dj (by linarith [n.size])
  have hh : O.h ≤ 1 / 2 := by have := iO.bot; have := iO.top; unfold Sq.h; linarith
  have := h_pos S
  rcases g with g | g
  · right; exact ⟨by linarith [cut_right iO n.inn ho n.size g], g⟩
  · left; exact ⟨by linarith [cut_left iO n.inn ho n.size g], g⟩

theorem mv_in (n : Near O S L) (hl : l ≤ 2 * O.s - 1) (h0 : 0 ≤ l) : (mv O l S).In (L - l) := by
  have a := iO.left; have b := iO.right
  have eO : O.h = O.s * (O.c + O.m) / 2 := rfl
  have eS : S.h = S.s * (S.c + S.m) / 2 := rfl
  have i := n.inn
  rcases side_of iO ho n with ⟨x, g⟩ | ⟨x, g⟩
  · have := cut_left iO n.inn ho n.size g
    unfold mv; rw [if_pos x]
    exact ⟨i.left, by linarith, i.bot, i.top⟩
  · have := cut_right iO n.inn ho n.size g
    unfold mv; rw [if_neg (by linarith)]
    exact ⟨by simp only [Sq.sh]; linarith, by simp only [Sq.sh]; linarith [i.right], i.bot, i.top⟩

theorem mv_xs (nS : Near O S L) (nR : Near O R L) (hS : S.x < O.x) (hR : O.x < R.x)
    (hl : l ≤ 2 * O.s - 1 - max 0 (1 - S.s - R.s) * (1 - O.s)) : XS (mv O l S) (mv O l R) := by
  have gS : Before S O := by rcases side_of iO ho nS with ⟨-, g⟩ | ⟨x, -⟩; exact g; linarith
  have gR : Before O R := by rcases side_of iO ho nR with ⟨x, -⟩ | ⟨-, g⟩; linarith; exact g
  have := (cut iO nS.inn nR.inn ho nS.size nR.size gS gR).2.2
  unfold XS; rw [mv_h, mv_h]
  unfold mv; rw [if_pos hS, if_neg (by linarith)]
  simp only [Sq.sh]; linarith

theorem mv_dj (nS : Near O S L) (nR : Near O R L) (d : Dj S R)
    (hl : (S.x < O.x ∧ O.x < R.x) ∨ (R.x < O.x ∧ O.x < S.x) → l ≤ 2 * O.s - 1 - max 0 (1 - S.s - R.s) * (1 - O.s)) :
    Dj (mv O l S) (mv O l R) := by
  rcases side_of iO ho nS with ⟨x, -⟩ | ⟨x, -⟩ <;> rcases side_of iO ho nR with ⟨y, -⟩ | ⟨y, -⟩
  · unfold mv; rw [if_pos x, if_pos y]; exact d
  · exact (mv_xs iO ho nS nR x y (hl (Or.inl ⟨x, y⟩))).dj
  · refine (mv_xs iO ho nR nS y x ?_).dj.symm
    have := hl (Or.inr ⟨y, x⟩)
    rwa [show 1 - S.s - R.s = 1 - R.s - S.s by ring] at this
  · unfold mv; rw [if_neg (by linarith), if_neg (by linarith)]; exact d.sh l

theorem mv_keep (nS : Near O S L) (nR : Near O R L) (d : XS S R) (h0 : 0 ≤ l)
    (hl : l ≤ 2 * O.s - 1 - max 0 (1 - S.s - R.s) * (1 - O.s)) : XS (mv O l S) (mv O l R) := by
  have p1 := h_pos S; have p2 := h_pos R
  rcases side_of iO ho nS with ⟨x, -⟩ | ⟨x, -⟩ <;> rcases side_of iO ho nR with ⟨y, -⟩ | ⟨y, -⟩
  · unfold mv; rw [if_pos x, if_pos y]; exact d
  · exact mv_xs iO ho nS nR x y hl
  · exfalso; unfold XS at d; linarith
  · unfold mv; rw [if_neg (by linarith), if_neg (by linarith)]; unfold XS at d ⊢
    have e : ∀ Q : Sq, (Q.sh l).h = Q.h := fun Q => rfl
    rw [e, e]; simp only [Sq.sh]; linarith
end

/-- one of the three is separated from the other two in x -/
def Sep (A B C : Sq) : Prop :=
  (XS A B ∧ XS A C) ∨ (XS B A ∧ XS C A) ∨ (XS B A ∧ XS B C) ∨ (XS A B ∧ XS C B) ∨ (XS C A ∧ XS C B) ∨ (XS A C ∧ XS B C)

/-- exchange of the axes and scaling by `1/L` -/
noncomputable def tsc (L : ℝ) (hL : 0 < L) (S : Sq) : Sq :=
  ⟨S.y / L, S.x / L, S.s / L, S.m, S.c, div_pos S.s_pos hL, S.m_nonneg, S.c_nonneg, by linarith [S.unit]⟩

theorem before_scale {S R S' R' : Sq} {L : ℝ} (hL : 0 < L) (h : Before S R)
    (e1 : S'.x = S.x / L ∧ S'.y = S.y / L ∧ S'.s = S.s / L ∧ S'.c = S.c ∧ S'.m = S.m)
    (e2 : R'.x = R.x / L ∧ R'.y = R.y / L ∧ R'.s = R.s / L ∧ R'.c = R.c ∧ R'.m = R.m) : Before S' R' := by
  obtain ⟨z, h⟩ := h
  obtain ⟨a1, a2, a3, a4, a5⟩ := e1; obtain ⟨b1, b2, b3, b4, b5⟩ := e2
  refine ⟨z, ?_⟩
  rw [a1, a2, a3, a4, a5, b1, b2, b3, b4, b5]
  have := div_le_div_of_nonneg_right h hL.le
  calc _ = (S.s * rho S.c S.m z / 2 + R.s * rho R.c R.m z / 2) / L := by ring
    _ ≤ _ := this
    _ = _ := by ring

theorem dj_tsc {S R : Sq} {L : ℝ} (hL : 0 < L) (h : Dj S R) : Dj (tsc L hL S) (tsc L hL R) := by
  rcases h with h | h | h | h
  · exact Or.inr (Or.inr (Or.inl (before_scale hL h ⟨rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩)))
  · exact Or.inr (Or.inr (Or.inr (before_scale hL h ⟨rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩)))
  · exact Or.inl (before_scale hL h ⟨rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩)
  · exact Or.inr (Or.inl (before_scale hL h ⟨rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩))

/-- three squares in a narrow strip -/
theorem narrow {A B C : Sq} {L : ℝ} (hL : L ≤ 1) (iA : A.In L) (iB : B.In L) (iC : C.In L) (d1 : Dj A B) (d2 : Dj A C) (d3 : Dj B C) :
    A.s + B.s + C.s ≤ 1 + L / 2 := by
  have L0 : 0 < L := by have := h_pos A; have := iA.left; have := iA.right; unfold Sq.h at *; linarith
  have inn : ∀ S : Sq, S.In L → (tsc L L0 S).In (1 / L) := by
    intro S i
    have a := div_le_div_of_nonneg_right i.left L0.le
    have b := div_le_div_of_nonneg_right i.right L0.le
    have c := div_le_div_of_nonneg_right i.bot L0.le
    have d := div_le_div_of_nonneg_right i.top L0.le
    rw [div_self L0.ne'] at b
    rw [add_div] at b d
    have e : S.s / L * (S.m + S.c) / 2 = S.s * (S.c + S.m) / 2 / L := by ring
    exact ⟨by simp only [tsc]; rw [e]; exact c, by simp only [tsc]; rw [e]; exact d, by simp only [tsc]; rw [e]; exact a, by simp only [tsc]; rw [e]; exact b⟩
  have g : ∀ S R : Sq, S.In L → R.In L → Dj S R → Good (tsc L L0 S) (tsc L L0 R) := fun S R i j d => dj_good (inn S i) (inn R j) (dj_tsc L0 d)
  have h1 : 1 ≤ 1 / L := by rw [le_div_iff₀ L0]; linarith
  have := half_list (l := [tsc L L0 A, tsc L L0 B, tsc L L0 C]) (L := 1 / L) (by simp)
    (by intro R hR; simp only [List.mem_cons, List.not_mem_nil, or_false] at hR; rcases hR with r | r | r <;> rw [r] <;> apply inn <;> assumption)
    (by simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, false_imp_iff, implies_true, List.Pairwise.nil, and_true]
        exact ⟨⟨g A B iA iB d1, g A C iA iC d2⟩, g B C iB iC d3⟩)
    (by simp only [List.length_cons, List.length_nil]; push_cast; linarith)
  have e : tot [tsc L L0 A, tsc L L0 B, tsc L L0 C] = (A.s + B.s + C.s) / L := by simp [tot, tsc]; ring
  rw [e, div_le_iff₀ L0] at this
  have e2 : (1 / L + 1 / 2) * L = 1 + L / 2 := by field_simp
  linarith

/-- the induction over the big squares -/
theorem collapse {κ : ℝ} (κ0 : 0 ≤ κ) (hκ : κ ≤ 4) : ∀ (n : ℕ) (O : List Sq), O.length = n → ∀ (L : ℝ) (A B C : Sq),
    (∀ S ∈ A :: B :: C :: O, S.In L) → (A :: B :: C :: O).Pairwise Dj → (∀ o ∈ O, 5 / 6 ≤ o.s) →
    1 / 3 + defect O ≤ A.s → 1 / 3 + defect O ≤ B.s → 1 / 3 + defect O ≤ C.s →
    A.s + B.s ≤ 1 → A.s + C.s ≤ 1 → B.s + C.s ≤ 1 → 1 - κ ≤ A.s + B.s → 1 - κ ≤ A.s + C.s → 1 - κ ≤ B.s + C.s →
    L - O.length + 2 * defect O + κ * defect O ≤ 1 →
    (Sep A B C → A.s + B.s + C.s ≤ 1 / 2 + (L - O.length + 2 * defect O + κ * defect O)) ∧
    (A.s + B.s + C.s ≤ 1 + (L - O.length + 2 * defect O) / 2 ∨ A.s + B.s + C.s ≤ 1 / 2 + (L - O.length + 2 * defect O + κ * defect O)) := by
  intro n
  induction n with
  | zero =>
    intro O hO L A B C inn dj ho a0 b0 c0 ab ac bc ab' ac' bc' hL
    have : O = [] := List.length_eq_zero_iff.mp hO
    subst this
    have z : defect [] = 0 := by simp [defect]
    rw [z] at hL ⊢
    simp only [List.length_nil, Nat.cast_zero, sub_zero, mul_zero, add_zero] at hL ⊢
    have iA := inn A (by simp); have iB := inn B (by simp); have iC := inn C (by simp)
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at dj
    obtain ⟨⟨d1, d2⟩, d3, -⟩ := dj
    have two : ∀ S R : Sq, S.In L → R.In L → XS S R → S.s + R.s ≤ L := by
      intro S R i j x
      have := s_le_2h S; have := s_le_2h R; have := i.left; have := j.right
      unfold XS Sq.h at *; linarith
    refine ⟨fun s => ?_, Or.inl (narrow hL iA iB iC d1 d2 d3)⟩
    rcases s with ⟨x, y⟩ | ⟨x, y⟩ | ⟨x, y⟩ | ⟨x, y⟩ | ⟨x, y⟩ | ⟨x, y⟩
    · linarith [two _ _ iA iB x, two _ _ iA iC y]
    · linarith [two _ _ iB iA x, two _ _ iC iA y]
    · linarith [two _ _ iB iA x, two _ _ iB iC y]
    · linarith [two _ _ iA iB x, two _ _ iC iB y]
    · linarith [two _ _ iC iA x, two _ _ iC iB y]
    · linarith [two _ _ iA iC x, two _ _ iB iC y]
  | succ n ih =>
    intro O hO L A B C inn dj ho a0 b0 c0 ab ac bc ab' ac' bc' hL
    obtain ⟨o, O, rfl⟩ := List.exists_cons_of_ne_nil (by intro e; subst e; simp at hO : O ≠ [])
    have len : O.length = n := by simpa using hO
    have D : defect (o :: O) = (1 - o.s) + defect O := by simp [defect]
    have io := inn o (by simp)
    have o5 := ho o (by simp)
    have o1 := s_le_one io
    have dn : 0 ≤ defect O := defect_nonneg (L := L) (fun R hR => inn R (by simp [hR]))
    simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp] at dj
    obtain ⟨⟨AB, AC, Ao, AO⟩, ⟨BC, Bo, BO⟩, ⟨Co, CO⟩, oO, OO⟩ := dj
    have nA : Near o A L := ⟨inn A (by simp), by linarith, Ao.symm⟩
    have nB : Near o B L := ⟨inn B (by simp), by linarith, Bo.symm⟩
    have nC : Near o C L := ⟨inn C (by simp), by linarith, Co.symm⟩
    have nO : ∀ R ∈ O, Near o R L := fun R hR => ⟨inn R (by simp [hR]), by linarith [ho R (by simp [hR])], oO R hR⟩
    have κo : 0 ≤ κ * (1 - o.s) := mul_nonneg κ0 (by linarith)
    have κO : 0 ≤ κ * defect O := mul_nonneg κ0 dn
    rw [D, List.length_cons] at hL ⊢
    push_cast at hL ⊢
    -- the step for a given cut length
    have step : ∀ l : ℝ, 0 ≤ l → l ≤ 2 * o.s - 1 → 
        ((A.x < o.x ∧ o.x < B.x) ∨ (B.x < o.x ∧ o.x < A.x) → l ≤ 2 * o.s - 1 - max 0 (1 - A.s - B.s) * (1 - o.s)) →
        ((A.x < o.x ∧ o.x < C.x) ∨ (C.x < o.x ∧ o.x < A.x) → l ≤ 2 * o.s - 1 - max 0 (1 - A.s - C.s) * (1 - o.s)) →
        ((B.x < o.x ∧ o.x < C.x) ∨ (C.x < o.x ∧ o.x < B.x) → l ≤ 2 * o.s - 1 - max 0 (1 - B.s - C.s) * (1 - o.s)) →
        L - l - O.length + 2 * defect O + κ * defect O ≤ 1 →
        (Sep (mv o l A) (mv o l B) (mv o l C) → A.s + B.s + C.s ≤ 1 / 2 + (L - l - O.length + 2 * defect O + κ * defect O)) ∧
        (A.s + B.s + C.s ≤ 1 + (L - l - O.length + 2 * defect O) / 2 ∨ A.s + B.s + C.s ≤ 1 / 2 + (L - l - O.length + 2 * defect O + κ * defect O)) := by
      intro l l0 l1 hAB hAC hBC hl
      have zero : ∀ s t : ℝ, 1 ≤ s + t → l ≤ 2 * o.s - 1 - max 0 (1 - s - t) * (1 - o.s) := by
        intro s t h; rw [max_eq_left (by linarith)]; linarith
      have dO : defect (O.map (mv o l)) = defect O := by unfold defect; rw [List.map_map]; congr 1; apply List.map_congr_left; intro R _; simp only [Function.comp]; rw [mv_s]
      have := ih (O.map (mv o l)) (by rw [List.length_map]; exact len) (L - l) (mv o l A) (mv o l B) (mv o l C)
        (by
          intro S hS
          simp only [List.mem_cons, List.mem_map] at hS
          rcases hS with r | r | r | ⟨R, hR, r⟩
          · rw [r]; exact mv_in io o5 nA l1 l0
          · rw [r]; exact mv_in io o5 nB l1 l0
          · rw [r]; exact mv_in io o5 nC l1 l0
          · rw [← r]; exact mv_in io o5 (nO R hR) l1 l0)
        (by
          simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp, List.forall_mem_map, List.pairwise_map]
          refine ⟨⟨mv_dj io o5 nA nB AB hAB, mv_dj io o5 nA nC AC hAC, fun R hR => mv_dj io o5 nA (nO R hR) (AO R hR) (fun _ => zero _ _ ?_)⟩,
            ⟨mv_dj io o5 nB nC BC hBC, fun R hR => mv_dj io o5 nB (nO R hR) (BO R hR) (fun _ => zero _ _ ?_)⟩,
            fun R hR => mv_dj io o5 nC (nO R hR) (CO R hR) (fun _ => zero _ _ ?_), ?_⟩
          · linarith [ho R (by simp [hR])]
          · linarith [ho R (by simp [hR])]
          · linarith [ho R (by simp [hR])]
          · refine List.Pairwise.imp_of_mem ?_ OO
            intro R Q hR hQ d
            exact mv_dj io o5 (nO R hR) (nO Q hQ) d (fun _ => zero _ _ (by linarith [ho R (by simp [hR]), ho Q (by simp [hQ])])))
        (by intro R hR; obtain ⟨Q, hQ, r⟩ := List.mem_map.mp hR; rw [← r, mv_s]; exact ho Q (by simp [hQ]))
        (by rw [dO, mv_s]; linarith) (by rw [dO, mv_s]; linarith) (by rw [dO, mv_s]; linarith)
        (by rw [mv_s, mv_s]; exact ab) (by rw [mv_s, mv_s]; exact ac) (by rw [mv_s, mv_s]; exact bc)
        (by rw [mv_s, mv_s]; exact ab') (by rw [mv_s, mv_s]; exact ac') (by rw [mv_s, mv_s]; exact bc')
        (by rw [dO, List.length_map]; exact hl)
      rw [dO, List.length_map, mv_s, mv_s, mv_s] at this
      exact this
    -- the cut that is always allowed
    have small : ∀ s t : ℝ, 1 - κ ≤ s + t → 2 * o.s - 1 - κ * (1 - o.s) ≤ 2 * o.s - 1 - max 0 (1 - s - t) * (1 - o.s) := by
      intro s t h
      have := mul_le_mul_of_nonneg_right (max_le κ0 (by linarith : 1 - s - t ≤ κ)) (show 0 ≤ 1 - o.s by linarith)
      linarith
    have aug : ∀ hκ : κ ≤ 4, 0 ≤ 2 * o.s - 1 - κ * (1 - o.s) := by
      intro hκ; have := mul_le_mul_of_nonneg_right hκ (show 0 ≤ 1 - o.s by linarith); linarith
    have main := fun hκ : κ ≤ 4 => step (2 * o.s - 1 - κ * (1 - o.s)) (aug hκ) (by linarith) (fun _ => small _ _ ab') (fun _ => small _ _ ac') (fun _ => small _ _ bc') (by linarith)
    have main := main hκ
    have sepd : Sep (mv o (2 * o.s - 1 - κ * (1 - o.s)) A) (mv o (2 * o.s - 1 - κ * (1 - o.s)) B) (mv o (2 * o.s - 1 - κ * (1 - o.s)) C) →
        A.s + B.s + C.s ≤ 1 / 2 + (L - (O.length + 1) + 2 * (1 - o.s + defect O) + κ * (1 - o.s + defect O)) := by
      intro s; have := main.1 s; linarith
    have sAB := small _ _ ab'; have sAC := small _ _ ac'; have sBC := small _ _ bc'
    have sBA := small _ _ (show 1 - κ ≤ B.s + A.s by linarith); have sCA := small _ _ (show 1 - κ ≤ C.s + A.s by linarith); have sCB := small _ _ (show 1 - κ ≤ C.s + B.s by linarith)
    constructor
    · intro s
      apply sepd
      have l0 := aug hκ
      rcases s with ⟨x, y⟩ | ⟨x, y⟩ | ⟨x, y⟩ | ⟨x, y⟩ | ⟨x, y⟩ | ⟨x, y⟩
      · exact Or.inl ⟨mv_keep io o5 nA nB x l0 sAB, mv_keep io o5 nA nC y l0 sAC⟩
      · exact Or.inr (Or.inl ⟨mv_keep io o5 nB nA x l0 sBA, mv_keep io o5 nC nA y l0 sCA⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨mv_keep io o5 nB nA x l0 sBA, mv_keep io o5 nB nC y l0 sBC⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨mv_keep io o5 nA nB x l0 sAB, mv_keep io o5 nC nB y l0 sCB⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨mv_keep io o5 nC nA x l0 sCA, mv_keep io o5 nC nB y l0 sCB⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨mv_keep io o5 nA nC x l0 sAC, mv_keep io o5 nB nC y l0 sBC⟩))))
    · have full : (¬ ((A.x < o.x ∧ o.x < B.x) ∨ (B.x < o.x ∧ o.x < A.x))) → (¬ ((A.x < o.x ∧ o.x < C.x) ∨ (C.x < o.x ∧ o.x < A.x))) →
          (¬ ((B.x < o.x ∧ o.x < C.x) ∨ (C.x < o.x ∧ o.x < B.x))) →
          A.s + B.s + C.s ≤ 1 + (L - (O.length + 1) + 2 * (1 - o.s + defect O)) / 2 ∨
            A.s + B.s + C.s ≤ 1 / 2 + (L - (O.length + 1) + 2 * (1 - o.s + defect O) + κ * (1 - o.s + defect O)) := by
        intro h1 h2 h3
        rcases (step (2 * o.s - 1) (by linarith) le_rfl (fun h => absurd h h1) (fun h => absurd h h2) (fun h => absurd h h3) (by linarith)).2 with r | r
        · left; linarith
        · right; linarith
      rcases side_of io o5 nA with ⟨a, -⟩ | ⟨a, -⟩ <;> rcases side_of io o5 nB with ⟨b, -⟩ | ⟨b, -⟩ <;> rcases side_of io o5 nC with ⟨c, -⟩ | ⟨c, -⟩
      · exact full (by rintro (⟨_, _⟩ | ⟨_, _⟩) <;> linarith) (by rintro (⟨_, _⟩ | ⟨_, _⟩) <;> linarith) (by rintro (⟨_, _⟩ | ⟨_, _⟩) <;> linarith)
      · right; exact sepd (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨mv_xs io o5 nA nC a c sAC, mv_xs io o5 nB nC b c sBC⟩)))))
      · right; exact sepd (Or.inr (Or.inr (Or.inr (Or.inl ⟨mv_xs io o5 nA nB a b sAB, mv_xs io o5 nC nB c b sCB⟩))))
      · right; exact sepd (Or.inl ⟨mv_xs io o5 nA nB a b sAB, mv_xs io o5 nA nC a c sAC⟩)
      · right; exact sepd (Or.inr (Or.inl ⟨mv_xs io o5 nB nA b a sBA, mv_xs io o5 nC nA c a sCA⟩))
      · right; exact sepd (Or.inr (Or.inr (Or.inl ⟨mv_xs io o5 nB nA b a sBA, mv_xs io o5 nB nC b c sBC⟩)))
      · right; exact sepd (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨mv_xs io o5 nC nA c a sCA, mv_xs io o5 nC nB c b sCB⟩)))))
      · exact full (by rintro (⟨_, _⟩ | ⟨_, _⟩) <;> linarith) (by rintro (⟨_, _⟩ | ⟨_, _⟩) <;> linarith) (by rintro (⟨_, _⟩ | ⟨_, _⟩) <;> linarith)

/-- pass to a list, keeping the separating lines -/
theorem to_list_dj {n : ℕ} {X t : ℝ} (h : Packs n X t) :
    ∃ l : List Sq, l.length = n ∧ (∀ R ∈ l, R.In X) ∧ l.Pairwise Dj ∧ tot l = t := by
  obtain ⟨x, y, s, c, m, hs, hcm, inside, disj, rfl⟩ := h
  choose c' m' hc' hm' h1 hsq using fun i => fold (x i) (y i) (s i) (c i) (m i) (hcm i)
  simp only [hsq] at inside disj
  let S : Fin n → Sq := fun i => ⟨x i, y i, s i, c' i, m' i, hs i, hc' i, hm' i, h1 i⟩
  have hin : ∀ i, (S i).In X := fun i => in_of_inside (S := S i) (inside i)
  refine ⟨List.ofFn S, List.length_ofFn, ?_, ?_, ?_⟩
  · intro R hR
    obtain ⟨i, rfl⟩ := (List.mem_ofFn' S R).mp hR
    exact hin i
  · rw [List.pairwise_ofFn]
    intro i j hij
    exact dj_of_disjoint (disj i j hij.ne)
  · unfold tot; rw [List.map_ofFn, List.sum_ofFn]; rfl

/-- **Theorem 7, upper bound.** -/
theorem top_upper {n : ℕ} (hn : 3 ≤ n) {X t : ℝ} (h1 : (n : ℝ) - 7 / 3 ≤ X) (h2 : X ≤ n - 2) (ht : Packs n X t) : t ≤ (X + n - 1) / 2 := by
  obtain ⟨l, len, hin, dj, rfl⟩ := to_list_dj ht
  have g : l.Pairwise Good := List.Pairwise.imp_of_mem (fun {S R} hS hR d => dj_good (hin S hS) (hin R hR) d) dj
  rcases triangle_list (L := X) (by omega) hin g (by rw [len]; exact h2) with q | ⟨S, P, Q, l', p, sPQ, -, -, a, b, c⟩
  · rwa [len] at q
  by_contra T
  rw [not_le] at T
  obtain ⟨O, pO⟩ := sPQ.exists_perm_append
  have p2 : (S :: P :: Q :: O).Perm l := (List.Perm.cons S pO.symm).trans p
  have dj' : (S :: P :: Q :: O).Pairwise Dj := (p2.pairwise_iff (fun {A B} (h : Dj A B) => h.symm)).mpr dj
  have hin' : ∀ R ∈ S :: P :: Q :: O, R.In X := fun R hR => hin R (p2.mem_iff.mp hR)
  have e := perm_tot p2
  have e2 : tot (S :: P :: Q :: O) = S.s + P.s + Q.s + tot O := by simp [tot]; ring
  have dO := defect_eq O
  have lO : (O.length : ℝ) = n - 3 := by
    have := p2.length_eq
    simp only [List.length_cons] at this
    have : O.length + 3 = n := by omega
    have := congrArg (Nat.cast (R := ℝ)) this
    push_cast at this; linarith
  have hO : ∀ R ∈ O, R.In X := fun R hR => hin' R (by simp [hR])
  have d0 : 0 ≤ defect O := defect_nonneg hO
  -- the deficit of the big squares
  have D1 : defect O < S.s + P.s + Q.s - 1 - (X - n + 3) / 2 := by rw [dO, lO]; linarith
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = 3 - 2 * (S.s + P.s + Q.s) := ⟨_, rfl⟩
  have κ0 : 0 ≤ κ := by linarith
  have κ1 : κ ≤ 1 / 3 := by linarith
  have κD : κ * defect O ≤ 1 / 3 * defect O := mul_le_mul_of_nonneg_right κ1 d0
  have D6 : defect O ≤ 1 / 6 := by linarith
  have κD2 : κ * defect O ≤ κ * (1 / 6) := mul_le_mul_of_nonneg_left D6 κ0
  have := (collapse κ0 (by linarith) O.length O rfl X S P Q hin' dj' (fun o ho => by linarith [mem_defect hO o ho])
    (by linarith) (by linarith) (by linarith) a b c (by linarith) (by linarith) (by linarith) (by rw [lO]; linarith)).2
  rw [lO] at this
  rcases this with r | r <;> linarith

/-- **Theorem 7.** `G_n(X) = (X + n - 1)/2` for every `n ≥ 4` and `n - 7/3 ≤ X ≤ n - 2`; here `n = k + 4`. -/
theorem top_value (k : ℕ) {X : ℝ} (h1 : (k : ℝ) + 5 / 3 ≤ X) (h2 : X ≤ k + 2) : IsGreatest {t | Packs (k + 4) X t} ((X + k + 3) / 2) := by
  constructor
  · have low : ∀ k : ℕ, ∀ Y : ℝ, 5 / 3 ≤ Y → Y ≤ 2 → Packs (k + 4) (Y + k) ((Y + 3) / 2 + k) := by
      intro k Y a b
      induction k with
      | zero => have := lay_b a b; simpa using this
      | succ k ih =>
        have := add_unit (by positivity) ih
        convert this using 1 <;> push_cast <;> ring
    have := low k (X - k) (by linarith) (by linarith)
    rw [Set.mem_ofPred_eq]; convert this using 1 <;> ring
  · intro t ht
    have := top_upper (n := k + 4) (by omega) (by push_cast; linarith) (by push_cast; linarith) ht
    push_cast at this; linarith
end Stanley

#print axioms Stanley.top_value
