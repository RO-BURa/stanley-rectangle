/- The upper bounds of Theorems 1 and 2 for lists of squares. -/
import Stanley.Chain
namespace Stanley

/-- insert an element into a chain of a total relation -/
theorem insert_chain {α : Type*} {r : α → α → Prop} (a : α) : ∀ l : List α, (∀ b ∈ l, r a b ∨ r b a) → l.IsChain r →
    ∃ l' : List α, l'.Perm (a :: l) ∧ l'.IsChain r ∧ ∀ b ∈ l'.head?, b = a ∨ b ∈ l.head? := by
  intro l
  induction l with
  | nil => intro _ _; exact ⟨[a], List.Perm.refl _, List.isChain_singleton a, by simp⟩
  | cons b l ih =>
    intro h hc
    rcases h b (by simp) with g | g
    · exact ⟨a :: b :: l, List.Perm.refl _, List.isChain_cons_cons.mpr ⟨g, hc⟩, by simp⟩
    · have hc' : l.IsChain r := hc.tail
      obtain ⟨l', p, c, hd⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx)) hc'
      refine ⟨b :: l', (p.cons b).trans (List.Perm.swap a b l), ?_, by simp⟩
      rw [List.isChain_cons] at hc ⊢
      refine ⟨fun y hy => ?_, c⟩
      rcases hd y hy with e | e
      · rw [e]; exact g
      · exact hc.1 y e

/-- a total relation has a Hamiltonian path -/
theorem path_exists {α : Type*} {r : α → α → Prop} : ∀ l : List α, l.Pairwise (fun a b => r a b ∨ r b a) →
    ∃ l' : List α, l'.Perm l ∧ l'.IsChain r := by
  intro l
  induction l with
  | nil => intro _; exact ⟨[], List.Perm.refl _, List.isChain_nil⟩
  | cons a l ih =>
    intro h
    rw [List.pairwise_cons] at h
    obtain ⟨l', p, c⟩ := ih h.2
    obtain ⟨l'', p', c', -⟩ := insert_chain a l' (fun b hb => h.1 b (p.mem_iff.mp hb)) c
    exact ⟨l'', p'.trans (p.cons a), c'⟩

/-- what we know about two squares of the layout -/
def Good (S R : Sq) : Prop := 1 < S.s + R.s → Before S R ∨ Before R S

theorem defect_eq (l : List Sq) : defect l = l.length - tot l := by
  induction l with
  | nil => simp [defect, tot]
  | cons S l ih =>
    have e1 : defect (S :: l) = (1 - S.s) + defect l := by simp [defect]
    have e2 : tot (S :: l) = S.s + tot l := by simp [tot]
    rw [e1, e2, ih]; push_cast [List.length_cons]; ring

theorem defect_nonneg {l : List Sq} {L : ℝ} (h : ∀ R ∈ l, R.In L) : 0 ≤ defect l := by
  apply List.sum_nonneg
  intro z hz
  obtain ⟨Q, hQ, rfl⟩ := List.mem_map.mp hz
  have := s_le_one (h Q hQ); linarith

theorem mem_defect {L : ℝ} : ∀ {l : List Sq}, (∀ R ∈ l, R.In L) → ∀ S ∈ l, 1 - S.s ≤ defect l := by
  intro l
  induction l with
  | nil => intro _ S hS; simp at hS
  | cons Q l ih =>
    intro h S hS
    have e1 : defect (Q :: l) = (1 - Q.s) + defect l := by simp [defect]
    have h' : ∀ R ∈ l, R.In L := fun R hR => h R (List.mem_cons_of_mem _ hR)
    have := s_le_one (h Q (by simp))
    have := defect_nonneg h'
    rcases List.mem_cons.mp hS with g | g
    · subst g; linarith
    · have := ih h' S g; linarith

theorem pair_defect {L : ℝ} : ∀ {l : List Sq}, (∀ R ∈ l, R.In L) → l.Pairwise fun S R => 2 - defect l ≤ S.s + R.s := by
  intro l
  induction l with
  | nil => intro _; exact List.Pairwise.nil
  | cons Q l ih =>
    intro h
    have e1 : defect (Q :: l) = (1 - Q.s) + defect l := by simp [defect]
    have h' : ∀ R ∈ l, R.In L := fun R hR => h R (List.mem_cons_of_mem _ hR)
    have := s_le_one (h Q (by simp))
    rw [List.pairwise_cons]
    refine ⟨fun R hR => ?_, (ih h').imp ?_⟩
    · have := mem_defect h' R hR; linarith
    · intro S R g; linarith

theorem perm_tot {l l' : List Sq} (p : l'.Perm l) : tot l' = tot l := (p.map Sq.s).sum_eq
theorem perm_defect {l l' : List Sq} (p : l'.Perm l) : defect l' = defect l := by
  rw [defect_eq, defect_eq, perm_tot p, p.length_eq]

/-- Theorem 1 for lists -/
theorem strip_list {l : List Sq} {L : ℝ} (hl : l ≠ []) (h : ∀ R ∈ l, R.In L) (g : l.Pairwise Good) (hL : (l.length : ℝ) - 1 ≤ L) :
    tot l ≤ L := by
  by_contra q
  rw [not_le] at q
  have d := defect_eq l
  have t := (g.and (pair_defect h)).imp (S := fun S R => Before S R ∨ Before R S) (fun {S R} k => k.1 (by linarith [k.2]))
  obtain ⟨l', p, c⟩ := path_exists l t
  have := chain_a (L := L) (l := l') (fun e => hl (by subst e; exact (List.nil_perm.mp p))) (fun R hR => h R (p.mem_iff.mp hR)) c
    (by rw [perm_defect p]; linarith)
  rw [perm_tot p] at this
  linarith

/-- the case `n - 2 ≤ L` of Theorem 2 for lists -/
theorem half_list {l : List Sq} {L : ℝ} (hl : 2 ≤ l.length) (h : ∀ R ∈ l, R.In L) (g : l.Pairwise Good) (hL : (l.length : ℝ) - 2 ≤ L) :
    tot l ≤ L + 1 / 2 := by
  by_cases sm : ∃ S ∈ l, S.s ≤ 1 / 2
  · obtain ⟨S, hS, hs⟩ := sm
    obtain ⟨l1, l2, rfl⟩ := List.append_of_mem hS
    have p : (S :: (l1 ++ l2)).Perm (l1 ++ S :: l2) := List.perm_middle.symm
    have sub : (l1 ++ l2).Sublist (l1 ++ S :: l2) := (List.sublist_cons_self S l2).append_left l1
    have len := p.length_eq
    rw [List.length_cons] at len
    have := strip_list (l := l1 ++ l2) (L := L) (by intro e; rw [e] at len; simp only [List.length_nil] at len; omega)
      (fun R hR => h R (sub.subset hR)) (g.sublist sub) (by rw [← len] at hL; push_cast at hL; linarith)
    have e := perm_tot p
    have e2 : tot (S :: (l1 ++ l2)) = S.s + tot (l1 ++ l2) := by simp [tot]
    linarith
  · push Not at sm
    have big : l.Pairwise fun S R => 1 < S.s + R.s := List.pairwise_of_forall_mem_list (fun S hS R hR => by linarith [sm S hS, sm R hR])
    have t := (g.and big).imp (S := fun S R => Before S R ∨ Before R S) (fun {S R} k => k.1 k.2)
    obtain ⟨l', p, c⟩ := path_exists l t
    have ne : l' ≠ [] := by intro e; have := p.length_eq; rw [e, List.length_nil] at this; omega
    have hin : ∀ R ∈ l', R.In L := fun R hR => h R (p.mem_iff.mp hR)
    have d := defect_eq l
    rcases le_total (defect l') 1 with q | q
    · have := chain_a ne hin c q
      rw [perm_tot p] at this; linarith
    · have := chain_b ne hin (fun R hR => (sm R (p.mem_iff.mp hR)).le) c q
      rw [perm_tot p, perm_defect p] at this; linarith
end Stanley
