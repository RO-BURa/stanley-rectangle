/- The upper bound `X + 2/3` for `n - 5/2 ≤ X ≤ n - 7/3`. -/
import Stanley.Low
import Stanley.Half
set_option linter.unusedVariables false
namespace Stanley

/-- inserting into a path keeps the order of what is there -/
theorem insert_sub {α : Type*} {r : α → α → Prop} (a : α) (l : List α) (h : ∀ b ∈ l, r a b ∨ r b a) (hc : l.IsChain r) :
    ∃ l' : List α, l'.Perm (a :: l) ∧ l'.IsChain r ∧ l.Sublist l' ∧ ∀ b ∈ l'.head?, b = a ∨ b ∈ l.head? := by
  induction l with
  | nil => exact ⟨[a], List.Perm.refl _, List.isChain_singleton a, by simp, by simp⟩
  | cons b l ih =>
    rcases h b (by simp) with g | g
    · exact ⟨a :: b :: l, List.Perm.refl _, List.isChain_cons_cons.mpr ⟨g, hc⟩, List.sublist_cons_self _ _, by simp⟩
    · obtain ⟨l', p, c, sb, hd⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx)) hc.tail
      refine ⟨b :: l', (p.cons b).trans (List.Perm.swap a b l), ?_, sb.cons_cons b, by simp⟩
      rw [List.isChain_cons] at hc ⊢
      refine ⟨fun y hy => ?_, c⟩
      rcases hd y hy with e | e
      · rw [e]; exact g
      · exact hc.1 y e

theorem extend_path {α : Type*} {r : α → α → Prop} (m : List α) (hm : m.IsChain r) :
    ∀ O : List α, (∀ o ∈ O, ∀ s ∈ m, r o s ∨ r s o) → O.Pairwise (fun a b => r a b ∨ r b a) →
    ∃ l : List α, l.Perm (m ++ O) ∧ l.IsChain r ∧ m.Sublist l := by
  intro O
  induction O with
  | nil => intro _ _; exact ⟨m, by simp, hm, List.Sublist.refl _⟩
  | cons o O ih =>
    intro h g
    rw [List.pairwise_cons] at g
    obtain ⟨l, p, c, sb⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx)) g.2
    obtain ⟨l', p', c', sb', -⟩ := insert_sub o l (by
      intro s hs
      rcases List.mem_append.mp (p.mem_iff.mp hs) with q | q
      · exact h o (by simp) s q
      · exact g.1 s q) c
    exact ⟨l', p'.trans ((p.cons o).trans List.perm_middle.symm), c', sb.trans sb'⟩

theorem split_list {α : Type*} {A B : α → Prop} : ∀ O : List α, (∀ o ∈ O, A o ∨ B o) →
    ∃ O1 O2 : List α, (O1 ++ O2).Perm O ∧ (∀ o ∈ O1, A o) ∧ (∀ o ∈ O2, B o) := by
  intro O
  induction O with
  | nil => intro _; exact ⟨[], [], by simp, by simp, by simp⟩
  | cons o O ih =>
    intro h
    obtain ⟨O1, O2, p, a, b⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    rcases h o (by simp) with g | g
    · refine ⟨o :: O1, O2, p.cons o, ?_, b⟩
      intro x hx; rcases List.mem_cons.mp hx with e | e
      · rw [e]; exact g
      · exact a x e
    · refine ⟨O1, o :: O2, List.perm_middle.trans (p.cons o), a, ?_⟩
      intro x hx; rcases List.mem_cons.mp hx with e | e
      · rw [e]; exact g
      · exact b x e

theorem tot_app (l l' : List Sq) : tot (l ++ l') = tot l + tot l' := by simp [tot]
theorem defect_app (l l' : List Sq) : defect (l ++ l') = defect l + defect l' := by simp [defect]
theorem tot_cons (S : Sq) (l : List Sq) : tot (S :: l) = S.s + tot l := by simp [tot]

/-- joined on the x-axis, or on the y-axis -/
def EX (S R : Sq) : Prop := XE S R ∨ XE R S
def EY (S R : Sq) : Prop := YE S R ∨ YE R S
theorem EX.symm {S R : Sq} (h : EX S R) : EX R S := Or.symm h
theorem EY.symm {S R : Sq} (h : EY S R) : EY R S := Or.symm h

/-- the big squares -/
structure Rest (L : ℝ) (O : List Sq) : Prop where
  inn : ∀ R ∈ O, R.In L
  ord : O.Pairwise fun S R => Before S R ∨ Before R S

/-- a small square with the properties used below -/
structure Small (L : ℝ) (O : List Sq) (S : Sq) : Prop where
  inn : S.In L
  size : 1 / 6 + defect O ≤ S.s
  ord : ∀ o ∈ O, Before o S ∨ Before S o

noncomputable def lk (D s : ℝ) : ℝ := max 0 (D - s / 2)
theorem lk_nonneg (D s : ℝ) : 0 ≤ lk D s := le_max_left _ _
theorem lk_le {D s : ℝ} (h : 1 / 6 + D ≤ s) : lk D s ≤ max 0 (D / 2 - 1 / 12) := max_le_max le_rfl (by linarith)

/-- a chain through `p`, `o`, `s` -/
theorem pair_between {L κ : ℝ} {O : List Sq} {p s o : Sq} (hR : Rest L O) (hD : defect O ≤ 1 / 3) (hp : Small L O p) (hs : Small L O s) (ho : o ∈ O)
    (h1 : Before p o) (h2 : Before o s) (p1 : p.s ≤ 1 - defect O) (s1 : s.s ≤ 1 - defect O)
    (eκ : κ = 1 - p.s - s.s + lk (defect O) p.s + lk (defect O) s.s) (κ0 : 0 ≤ κ) (κ1 : 3 * κ ≤ 2 * (1 - defect O)) :
    p.s + s.s + tot O ≤ L + 382 / 1000 * κ / (1 - defect O) := by
  obtain ⟨O1, O2, rfl⟩ := List.append_of_mem ho
  have pO : (o :: (O1 ++ O2)).Perm (O1 ++ o :: O2) := List.perm_middle.symm
  have od := (pO.pairwise_iff (fun {A B} (h : Before A B ∨ Before B A) => h.symm)).mpr hR.ord
  rw [List.pairwise_cons] at od
  have m0 : ∀ R ∈ O1 ++ O2, R ∈ O1 ++ o :: O2 := fun R hR => pO.subset (List.mem_cons_of_mem _ hR)
  obtain ⟨l, pl, cl, sb⟩ := extend_path (r := Before) [p, o, s] (by simp [h1, h2]) (O1 ++ O2)
    (by
      intro x hx y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with e | e | e <;> rw [e]
      · exact hp.ord x (m0 x hx)
      · exact (od.1 x hx).symm
      · exact hs.ord x (m0 x hx)) od.2
  -- decompose
  rw [List.cons_sublist_iff] at sb
  obtain ⟨r1, r2, rfl, m1, sb⟩ := sb
  rw [List.cons_sublist_iff] at sb
  obtain ⟨r3, r4, rfl, m2, sb⟩ := sb
  rw [List.singleton_sublist] at sb
  obtain ⟨a1, a2, rfl⟩ := List.append_of_mem m1
  obtain ⟨a3, a4, rfl⟩ := List.append_of_mem m2
  obtain ⟨a5, a6, rfl⟩ := List.append_of_mem sb
  have e : (a1 ++ p :: a2) ++ ((a3 ++ o :: a4) ++ (a5 ++ s :: a6)) = a1 ++ p :: ((a2 ++ a3) ++ o :: ((a4 ++ a5) ++ s :: a6)) := by simp
  rw [e] at pl cl
  have q : (a1 ++ ((a2 ++ a3) ++ ((a4 ++ a5) ++ a6))).Perm (O1 ++ O2) := by
    have q1 : (a1 ++ p :: ((a2 ++ a3) ++ o :: ((a4 ++ a5) ++ s :: a6))).Perm (p :: o :: s :: (a1 ++ ((a2 ++ a3) ++ ((a4 ++ a5) ++ a6)))) := by
      classical
      rw [List.perm_iff_count]; intro z
      simp only [List.count_append, List.count_cons]; omega
    have q2 := q1.symm.trans pl
    simp only [List.cons_append, List.nil_append] at q2
    exact (List.perm_cons _).mp ((List.perm_cons _).mp ((List.perm_cons _).mp q2))
  have B : ∀ l', (∀ R ∈ l', R ∈ a1 ++ ((a2 ++ a3) ++ ((a4 ++ a5) ++ a6))) → Bigs L (defect (O1 ++ o :: O2)) l' := by
    intro l' h
    have h' : ∀ R ∈ l', R ∈ O1 ++ o :: O2 := fun R hR => m0 R (q.subset (h R hR))
    exact ⟨fun R x => hR.inn R (h' R x), fun R x => mem_defect hR.inn R (h' R x)⟩
  have := chain_between (κ := κ) (defect_nonneg hR.inn) hD hp.inn hs.inn (hR.inn o ho) (mem_defect hR.inn o ho)
    (B a1 (by intro R h; simp [h])) (B (a2 ++ a3) (by intro R h; simp only [List.mem_append] at h ⊢; tauto)) (B (a4 ++ a5) (by intro R h; simp only [List.mem_append] at h ⊢; tauto))
    (B a6 (by intro R h; simp [h])) hp.size hs.size p1 s1 κ0 κ1 (by rw [eκ]; unfold lk; linarith) cl
  rw [perm_tot pl] at this
  have t := perm_tot pO
  simp only [List.cons_append, List.nil_append, tot_cons] at this t
  linarith

/-- the three small squares and the size of the total we want to exclude -/
structure Three (L : ℝ) (O : List Sq) (a b c : Sq) : Prop where
  ab : a.s + b.s ≤ 1
  ac : a.s + c.s ≤ 1
  bc : b.s + c.s ≤ 1
  sum : 7 / 6 + defect O ≤ a.s + b.s + c.s

theorem Three.swap {L : ℝ} {O : List Sq} {a b c : Sq} (h : Three L O a b c) : Three L O b a c := ⟨by linarith [h.ab], h.bc, h.ac, by linarith [h.sum]⟩
theorem Three.rot {L : ℝ} {O : List Sq} {a b c : Sq} (h : Three L O a b c) : Three L O b c a := ⟨h.bc, by linarith [h.ab], by linarith [h.ac], by linarith [h.sum]⟩

/-- numbers for a pair, in the presence of the third small square -/
theorem pair_nums {D p s q : ℝ} (hD0 : 0 ≤ D) (hD : D ≤ 1 / 3) (hp : 1 / 6 + D ≤ p) (hs : 1 / 6 + D ≤ s) (hq : 1 / 6 + D ≤ q)
    (ps : p + s ≤ 1) (pq : p + q ≤ 1) (sq : s + q ≤ 1) (sum : 7 / 6 + D ≤ p + s + q) :
    p ≤ 1 - D ∧ s ≤ 1 - D ∧ 0 ≤ 1 - p - s + lk D p + lk D s ∧ 3 * (1 - p - s + lk D p + lk D s) ≤ 2 * (1 - D) := by
  have := lk_nonneg D p; have := lk_nonneg D s; have l1 := lk_le hp; have l2 := lk_le hs
  refine ⟨by linarith, by linarith, by linarith, ?_⟩
  rcases max_choice 0 (D / 2 - 1 / 12) with h | h <;> rw [h] at l1 l2 <;> linarith

/-- **one big square separates `s` from both `p` and `q`** -/
theorem star {L : ℝ} {O : List Sq} {s p q o : Sq} (hR : Rest L O) (hD : defect O ≤ 1 / 3) (hs : Small L O s) (hp : Small L O p) (hq : Small L O q)
    (T : Three L O s p q) (ho : o ∈ O) (h : (Before p o ∧ Before q o ∧ Before o s) ∨ (Before s o ∧ Before o p ∧ Before o q)) :
    s.s + p.s + q.s + tot O ≤ L + 2 / 3 := by
  have D0 := defect_nonneg hR.inn
  obtain ⟨T1, T2, T3, T4⟩ := T
  obtain ⟨a1, a2, a3, a4⟩ := pair_nums D0 hD hp.size hs.size hq.size (by linarith) T3 T2 (by linarith)
  obtain ⟨b1, b2, b3, b4⟩ := pair_nums D0 hD hq.size hs.size hp.size (by linarith) (by linarith) T1 (by linarith)
  obtain ⟨κ, eκ⟩ : ∃ κ, κ = 1 - p.s - s.s + lk (defect O) p.s + lk (defect O) s.s := ⟨_, rfl⟩
  obtain ⟨μ, eμ⟩ : ∃ μ, μ = 1 - q.s - s.s + lk (defect O) q.s + lk (defect O) s.s := ⟨_, rfl⟩
  have key : p.s + s.s + tot O ≤ L + 382 / 1000 * κ / (1 - defect O) ∧ q.s + s.s + tot O ≤ L + 382 / 1000 * μ / (1 - defect O) := by
    rcases h with ⟨x, y, z⟩ | ⟨x, y, z⟩
    · exact ⟨pair_between hR hD hp hs ho x z a1 a2 eκ (by rw [eκ]; exact a3) (by rw [eκ]; exact a4),
        pair_between hR hD hq hs ho y z b1 b2 eμ (by rw [eμ]; exact b3) (by rw [eμ]; exact b4)⟩
    · have k1 := pair_between (κ := κ) hR hD hs hp ho x y a2 a1 (by rw [eκ]; ring) (by rw [eκ]; exact a3) (by rw [eκ]; exact a4)
      have k2 := pair_between (κ := μ) hR hD hs hq ho x z b2 b1 (by rw [eμ]; ring) (by rw [eμ]; exact b3) (by rw [eμ]; exact b4)
      exact ⟨by linarith, by linarith⟩
  have d1 : 0 < 1 - defect O := by linarith
  have fin : 382 / 1000 * κ / (1 - defect O) + 382 / 1000 * μ / (1 - defect O) ≤ 4 / 3 - (p.s + q.s) := by
    rw [← add_div, div_le_iff₀ d1]
    have l1 := lk_le hp.size; have l2 := lk_le hs.size; have l3 := lk_le hq.size
    have pr := mul_nonneg (sub_nonneg.mpr T3) d1.le
    rcases max_choice 0 (defect O / 2 - 1 / 12) with h | h <;> rw [h] at l1 l2 l3 <;> nlinarith
  linarith [key.1, key.2]

/-- **some big square lies between `a` and `c`** -/
theorem btw {L : ℝ} {O : List Sq} {a c d o : Sq} (hR : Rest L O) (hD : defect O ≤ 1 / 3) (ha : Small L O a) (hc : Small L O c) (hd : Small L O d)
    (T : Three L O a c d) (ho : o ∈ O) (h1 : Before a o) (h2 : Before o c) : a.s + c.s + d.s + tot O ≤ L + 2 / 3 := by
  rcases hd.ord o ho with g | g
  · have := star hR hD ha hc hd T ho (Or.inr ⟨h1, h2, g⟩); linarith
  · have := star hR hD hc ha hd T.swap ho (Or.inl ⟨h1, g, h2⟩); linarith

theorem snoc_chain {l : List Sq} {S : Sq} (h : List.IsChain Before l) (g : ∀ o ∈ l, Before o S) : List.IsChain Before (l ++ [S]) := by
  rw [List.isChain_append]
  refine ⟨h, List.isChain_singleton _, ?_⟩
  intro x hx y hy
  simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
  rw [← hy]; exact g x (List.mem_of_mem_getLast? hx)
theorem cons_chain {l : List Sq} {S : Sq} (h : List.IsChain Before l) (g : ∀ o ∈ l, Before S o) : List.IsChain Before (S :: l) := by
  rw [List.isChain_cons]
  exact ⟨fun y hy => g y (List.mem_of_mem_head? hy), h⟩

/-- the big squares split into a left and a right part -/
structure Split (L : ℝ) (O l1 l2 : List Sq) (P : Sq → Prop) : Prop where
  perm : (l1 ++ l2).Perm O
  c1 : List.IsChain Before l1
  c2 : List.IsChain Before l2
  left : ∀ S, P S → ∀ o ∈ l1, Before o S
  right : ∀ S, P S → ∀ o ∈ l2, Before S o

section apart
variable {L : ℝ} {O l1 l2 : List Sq} {P : Sq → Prop} (hR : Rest L O) (hD : defect O ≤ 1 / 3) (hS : Split L O l1 l2 P)
include hR hS

theorem sp_bigs : Bigs L (defect O) l1 ∧ Bigs L (defect O) l2 ∧ defect l1 + defect l2 = defect O ∧ tot l1 + tot l2 = tot O := by
  have m : ∀ R ∈ l1 ++ l2, R ∈ O := fun R h => hS.perm.subset h
  refine ⟨⟨fun R h => hR.inn R (m R (by simp [h])), fun R h => mem_defect hR.inn R (m R (by simp [h]))⟩,
    ⟨fun R h => hR.inn R (m R (by simp [h])), fun R h => mem_defect hR.inn R (m R (by simp [h]))⟩, ?_, ?_⟩
  · rw [← defect_app, perm_defect hS.perm]
  · rw [← tot_app, perm_tot hS.perm]

include hD
theorem sp_next {a b : Sq} (pa : P a) (pb : P b) (ha : Small L O a) (hb : Small L O b) (h : EX a b) : a.s + b.s + tot O ≤ L + defect O / 2 := by
  obtain ⟨B1, B2, e1, e2⟩ := sp_bigs hR hS
  have key : ∀ a b : Sq, P a → P b → Small L O a → Small L O b → XE a b → a.s + b.s + tot O ≤ L + defect O / 2 := by
    intro a b pa pb ha hb h
    have := chain_next (defect_nonneg hR.inn) hD ha.inn hb.inn B1 B2 e1.le ha.size hb.size h.1
      (snoc_chain hS.c1 (hS.left a pa)) (cons_chain hS.c2 (hS.right b pb))
    linarith
  rcases h with h | h
  · exact key a b pa pb ha hb h
  · have := key b a pb pa hb ha h; linarith

theorem sp_out {a : Sq} (pa : P a) (ha : Small L O a) : 2 * a.h + tot O ≤ L + defect O / 2 := by
  obtain ⟨B1, B2, e1, e2⟩ := sp_bigs hR hS
  have := both_out (defect_nonneg hR.inn) hD ha.inn B1 B2 e1.le ha.size (snoc_chain hS.c1 (hS.left a pa)) (cons_chain hS.c2 (hS.right a pa))
  linarith

omit hD in
theorem sp_full {a : Sq} (pa : P a) (ha : Small L O a) : a.s + tot O ≤ L := by
  obtain ⟨B1, B2, e1, e2⟩ := sp_bigs hR hS
  have c : List.IsChain Before (l1 ++ a :: l2) := by
    rw [List.isChain_append]
    refine ⟨hS.c1, cons_chain hS.c2 (hS.right a pa), ?_⟩
    intro x hx y hy
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
    rw [← hy]; exact hS.left a pa x (List.mem_of_mem_getLast? hx)
  have i : ∀ R ∈ l1 ++ a :: l2, R.In L := by
    intro R h; simp only [List.mem_append, List.mem_cons] at h
    rcases h with h | h | h
    · exact B1.inn R h
    · rw [h]; exact ha.inn
    · exact B2.inn R h
  have dc : defect (a :: l2) = (1 - a.s) + defect l2 := by simp [defect]
  have := chain_a (by simp) i c (by rw [defect_app, dc]; linarith [ha.size])
  rw [tot_app, tot_cons] at this
  linarith

/-- `d` on one side of the joined pair -/
theorem sp_flat {a b d : Sq} (pa : P a) (pb : P b) (ha : Small L O a) (hb : Small L O b) (hd : Small L O d) (T : Three L O a b d) (h : EX a b)
    (big : 2 / 3 - defect O / 2 ≤ d.s) (y : (YE a d ∧ YE b d) ∨ (YE d a ∧ YE d b)) : a.s + b.s + tot O ≤ L := by
  obtain ⟨B1, B2, e1, e2⟩ := sp_bigs hR hS
  have key : ∀ a b : Sq, P a → P b → Small L O a → Small L O b → Three L O a b d → XE a b → (YE a d ∧ YE b d) ∨ (YE d a ∧ YE d b) → a.s + b.s + tot O ≤ L := by
    intro a b pa pb ha hb T h y
    have c : List.IsChain Before (l1 ++ a :: b :: l2) := by
      rw [List.isChain_append]
      refine ⟨hS.c1, List.isChain_cons_cons.mpr ⟨h.2, cons_chain hS.c2 (hS.right b pb)⟩, ?_⟩
      intro x hx y hy
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
      rw [← hy]; exact hS.left a pa x (List.mem_of_mem_getLast? hx)
    have : tot (l1 ++ a :: b :: l2) ≤ L := by
      rcases y with ⟨y1, y2⟩ | ⟨y1, y2⟩
      · have k1 := below hd.inn y1; have k2 := below hd.inn y2
        exact chain_low (d := d.s) (defect_nonneg hR.inn) hD ha.inn hb.inn B1 B2 ha.size hb.size big T.ac T.bc T.sum (by linarith) (by linarith) c
      · have k1 := below (In.fy hd.inn) y1.fy; have k2 := below (In.fy hd.inn) y2.fy
        rw [g_fy] at k1 k2; simp only [Sq.fy] at k1 k2
        exact chain_high (d := d.s) (defect_nonneg hR.inn) hD ha.inn hb.inn B1 B2 ha.size hb.size big T.ac T.bc T.sum (by linarith) (by linarith) c
    rw [tot_app, tot_cons, tot_cons] at this
    linarith
  rcases h with h | h
  · exact key a b pa pb ha hb T h y
  · have := key b a pb pa hb ha T.swap h (by tauto); linarith

/-- `d` cannot lie between two others in the y-direction -/
theorem sp_mid {a b d : Sq} (pd : P d) (ha : Small L O a) (hb : Small L O b) (hd : Small L O d) (y1 : YE a d) (y2 : YE d b)
    (hL : 1 / 2 ≤ L - O.length) : a.s + b.s + d.s + tot O ≤ L + 2 / 3 := by
  have k1 := Y3 ha.inn hb.inn y1 y2
  have k2 := sp_out hR hD hS pd hd
  have k3 := defect_eq O
  have D0 := defect_nonneg hR.inn
  have h0 := h_pos d
  have e : d.b * (2 * d.h) = d.s * (2 * d.h) - d.s ^ 2 := by
    have := d.u1
    have u0 : d.c + d.m ≠ 0 := by linarith
    rw [b_eq]; unfold Sq.h; field_simp
  have : 4 * d.b ≤ 2 * d.h := by
    by_contra q; rw [not_le] at q
    have := mul_lt_mul_of_pos_right q (show 0 < 2 * d.h by linarith)
    nlinarith [sq_nonneg (d.s - d.h)]
  linarith

theorem sp_all {a b d : Sq} (pa : P a) (pb : P b) (pd : P d) (ha : Small L O a) (hb : Small L O b) (hd : Small L O d) (T : Three L O a b d)
    (hL : 1 / 2 ≤ L - O.length) (e1 : EX a b ∨ EY a b) (e2 : EX a d ∨ EY a d) (e3 : EX b d ∨ EY b d) : a.s + b.s + d.s + tot O ≤ L + 2 / 3 := by
  have two : ∀ a b d : Sq, P a → P b → P d → Small L O a → Small L O b → Small L O d → Three L O a b d → EX a b → EX a d →
      a.s + b.s + d.s + tot O ≤ L + 2 / 3 := by
    intro a b d pa pb pd ha hb hd T h1 h2
    have := sp_next hR hD hS pa pb ha hb h1
    have := sp_next hR hD hS pa pd ha hd h2
    linarith [T.bc]
  have one : ∀ a b d : Sq, P a → P b → P d → Small L O a → Small L O b → Small L O d → Three L O a b d → EX a b → EY a d → EY b d →
      a.s + b.s + d.s + tot O ≤ L + 2 / 3 := by
    intro a b d pa pb pd ha hb hd T h y1 y2
    have side : (YE a d ∧ YE b d) ∨ (YE d a ∧ YE d b) → a.s + b.s + d.s + tot O ≤ L + 2 / 3 := by
      intro y
      by_contra q; rw [not_le] at q
      have := sp_next hR hD hS pa pb ha hb h
      have := sp_flat hR hD hS pa pb ha hb hd T h (by linarith) y
      have := sp_full hR hS pd hd
      linarith [T.ac, T.bc]
    rcases y1 with y1 | y1 <;> rcases y2 with y2 | y2
    · exact side (Or.inl ⟨y1, y2⟩)
    · exact sp_mid hR hD hS pd ha hb hd y1 y2 hL
    · have := sp_mid hR hD hS pd hb ha hd y2 y1 hL; linarith
    · exact side (Or.inr ⟨y1, y2⟩)
  have T' := T.rot
  have T'' := T'.rot
  rcases e1 with e1 | e1 <;> rcases e2 with e2 | e2 <;> rcases e3 with e3 | e3
  · exact two a b d pa pb pd ha hb hd T e1 e2
  · exact two a b d pa pb pd ha hb hd T e1 e2
  · have := two b a d pb pa pd hb ha hd T.swap e1.symm e3; linarith
  · exact one a b d pa pb pd ha hb hd T e1 e2 e3
  · have := two d a b pd pa pb hd ha hb T'' e2.symm e3.symm; linarith
  · have := one d a b pd pa pb hd ha hb T'' e2.symm e3.symm e1; linarith
  · have := one b d a pb pd pa hb hd ha T' e3 e1.symm e2.symm; linarith
  · rcases e1 with x | x <;> rcases e2 with y | y <;> rcases e3 with z | z
    · have := sp_mid hR hD hS pb ha hd hb x z hL; linarith
    · have := sp_mid hR hD hS pd ha hb hd y z hL; linarith
    · have := sp_mid hR hD hS pb ha hd hb x z hL; linarith
    · have := sp_mid hR hD hS pa hd hb ha y x hL; linarith
    · have := sp_mid hR hD hS pa hb hd ha x y hL; linarith
    · have := sp_mid hR hD hS pd ha hb hd y z hL; linarith
    · have := sp_mid hR hD hS pd hb ha hd z y hL; linarith
    · have := sp_mid hR hD hS pb hd ha hb z x hL; linarith
end apart

theorem ed_of_disjoint {S R : Sq} (h : Disjoint S.set R.set) : EX S R ∨ EY S R := by
  rcases edge h with g | g | g | g
  · exact Or.inl (Or.inl g)
  · exact Or.inl (Or.inr g)
  · exact Or.inr (Or.inl g)
  · exact Or.inr (Or.inr g)

/-- pass to a list, keeping the edges -/
theorem to_list_ed {n : ℕ} {X t : ℝ} (h : Packs n X t) :
    ∃ l : List Sq, l.length = n ∧ (∀ R ∈ l, R.In X) ∧ l.Pairwise (fun S R => EX S R ∨ EY S R) ∧ tot l = t := by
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
    exact ed_of_disjoint (disj i j hij.ne)
  · unfold tot; rw [List.map_ofFn, List.sum_ofFn]; rfl

theorem ed_dj {S R : Sq} (h : EX S R ∨ EY S R) : Dj S R := by
  rcases h with (g | g) | (g | g)
  · exact Or.inl g.2
  · exact Or.inr (Or.inl g.2)
  · exact Or.inr (Or.inr (Or.inl g.2))
  · exact Or.inr (Or.inr (Or.inr g.2))

/-- **Theorem 9, upper bound.** -/
theorem mid_upper {n : ℕ} (hn : 3 ≤ n) {X t : ℝ} (h1 : (n : ℝ) - 5 / 2 ≤ X) (h2 : X ≤ n - 2) (ht : Packs n X t) : t ≤ X + 2 / 3 := by
  obtain ⟨l, len, hin, ed, rfl⟩ := to_list_ed ht
  have g : l.Pairwise Good := List.Pairwise.imp_of_mem (fun {S R} hS hR d => dj_good (hin S hS) (hin R hR) (ed_dj d)) ed
  rcases triangle_half (L := X) (by omega) hin g (by rw [len]; exact h2) with q | ⟨A, B, C, l', p, sPQ, -, -, ab, ac, bc⟩
  · rw [len] at q; linarith
  by_contra T
  rw [not_le] at T
  obtain ⟨O, pO⟩ := sPQ.exists_perm_append
  have p2 : (A :: B :: C :: O).Perm l := (List.Perm.cons A pO.symm).trans p
  have sy : ∀ {A B : Sq}, (EX A B ∨ EY A B) → (EX B A ∨ EY B A) := fun h => h.imp EX.symm EY.symm
  have ed' : (A :: B :: C :: O).Pairwise fun S R => EX S R ∨ EY S R := (p2.pairwise_iff sy).mpr ed
  have hin' : ∀ R ∈ A :: B :: C :: O, R.In X := fun R hR => hin R (p2.mem_iff.mp hR)
  have e := perm_tot p2
  rw [tot_cons, tot_cons, tot_cons] at e
  have dO := defect_eq O
  have lO : (O.length : ℝ) = n - 3 := by
    have := p2.length_eq
    simp only [List.length_cons] at this
    have : O.length + 3 = n := by omega
    have := congrArg (Nat.cast (R := ℝ)) this
    push_cast at this; linarith
  have hO : ∀ R ∈ O, R.In X := fun R hR => hin' R (by simp [hR])
  have d0 : 0 ≤ defect O := defect_nonneg hO
  have hD : defect O ≤ 1 / 3 := by linarith
  simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp] at ed'
  obtain ⟨⟨AB, AC, AO⟩, ⟨BC, BO⟩, CO, OO⟩ := ed'
  have R0 : Rest X O := ⟨hO, by
    refine List.Pairwise.imp_of_mem ?_ OO
    intro S R hS hR d
    exact dj_good (hO S hS) (hO R hR) (ed_dj d) (by linarith [mem_defect hO S hS, mem_defect hO R hR])⟩
  have sm : ∀ S : Sq, S.In X → 1 / 6 + defect O ≤ S.s → (∀ o ∈ O, EX S o ∨ EY S o) → Small X O S := fun S i s k =>
    ⟨i, s, fun o ho => (dj_good i (hO o ho) (ed_dj (k o ho)) (by linarith [mem_defect hO o ho])).symm⟩
  have sA := sm A (hin' A (by simp)) (by linarith) AO
  have sB := sm B (hin' B (by simp)) (by linarith) BO
  have sC := sm C (hin' C (by simp)) (by linarith) CO
  have Th : Three X O A B C := ⟨ab, ac, bc, by linarith⟩
  -- either a big square lies between two small ones, or all big squares are outside
  have side : ∀ o ∈ O, (Before o A ∧ Before o B ∧ Before o C) ∨ (Before A o ∧ Before B o ∧ Before C o) := by
    intro o ho
    have no : ∀ S R Q : Sq, Small X O S → Small X O R → Small X O Q → Three X O S R Q → S.s + R.s + Q.s = A.s + B.s + C.s → Before S o → Before o R → False := by
      intro S R Q s1 s2 s3 t3 es x y
      have := btw R0 hD s1 s2 s3 t3 ho x y
      linarith
    rcases sA.ord o ho with a | a <;> rcases sB.ord o ho with b | b <;> rcases sC.ord o ho with c | c
    · exact Or.inl ⟨a, b, c⟩
    · exact (no C A B sC sA sB Th.rot.rot (by ring) c a).elim
    · exact (no B A C sB sA sC Th.swap (by ring) b a).elim
    · exact (no B A C sB sA sC Th.swap (by ring) b a).elim
    · exact (no A B C sA sB sC Th rfl a b).elim
    · exact (no A B C sA sB sC Th rfl a b).elim
    · exact (no B C A sB sC sA Th.rot (by ring) b c).elim
    · exact Or.inr ⟨a, b, c⟩
  obtain ⟨O1, O2, pe, f1, f2⟩ := split_list O side
  have od := (pe.pairwise_iff (fun {A B} (h : Before A B ∨ Before B A) => h.symm)).mpr R0.ord
  rw [List.pairwise_append] at od
  obtain ⟨l1, q1, c1⟩ := path_exists O1 od.1
  obtain ⟨l2, q2, c2⟩ := path_exists O2 od.2.1
  have hS : Split X O l1 l2 (fun S => S = A ∨ S = B ∨ S = C) := by
    refine ⟨(q1.append q2).trans pe, c1, c2, ?_, ?_⟩
    · intro S hS o ho
      have := f1 o (q1.subset ho)
      rcases hS with r | r | r <;> rw [r] <;> tauto
    · intro S hS o ho
      have := f2 o (q2.subset ho)
      rcases hS with r | r | r <;> rw [r] <;> tauto
  have := sp_all R0 hD hS (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) sA sB sC Th (by rw [lO]; linarith) AB AC BC
  linarith
end Stanley
#print axioms Stanley.mid_upper

namespace Stanley
/-- **Theorem 9.** `G_n(X) = X + 2/3` for every `n ≥ 4` and `n - 5/2 ≤ X ≤ n - 7/3`; here `n = k + 4`. -/
theorem mid_value (k : ℕ) {X : ℝ} (h1 : (k : ℝ) + 3 / 2 ≤ X) (h2 : X ≤ k + 5 / 3) : IsGreatest {t | Packs (k + 4) X t} (X + 2 / 3) := by
  constructor
  · have low : ∀ k : ℕ, ∀ Y : ℝ, 4 / 3 ≤ Y → Y ≤ 5 / 3 → Packs (k + 4) (Y + k) (Y + 2 / 3 + k) := by
      intro k Y a b
      induction k with
      | zero => have := lay_a a b; simpa using this
      | succ k ih =>
        have := add_unit (by positivity) ih
        convert this using 1 <;> push_cast <;> ring
    have := low k (X - k) (by linarith) (by linarith)
    rw [Set.mem_ofPred_eq]; convert this using 1 <;> ring
  · intro t ht
    exact mid_upper (n := k + 4) (by omega) (by push_cast; linarith) (by push_cast; linarith) ht
end Stanley
#print axioms Stanley.mid_value
