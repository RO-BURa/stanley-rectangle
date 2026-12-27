/- The upper bound `X + 2/3` for `n - 8/3 ≤ X`, and with it all values for `X ≥ n - 3`. -/
import Stanley.Between
set_option linter.unusedVariables false
namespace Stanley

/-- in the inner window a slope never loses -/
theorem flat_core (S : Sq) (z : ℝ) : S.s * (S.c + S.m) / 2 ≤ S.s * rho S.c S.m z / 2 + |z| * S.g := by
  have hc := S.c_nonneg; have hm := S.m_nonneg; have e := S.unit
  have u0 : 0 < S.c + S.m := by linarith [S.u1]
  have key : S.c + S.m ≤ rho S.c S.m z + |z| / (S.c + S.m) := by
    have d : |S.c - S.m| ≤ 1 / (S.c + S.m) := by
      rw [le_div_iff₀ u0, ← abs_of_pos u0, ← abs_mul, abs_le]
      constructor <;> nlinarith [sq_nonneg S.c, sq_nonneg S.m]
    have r2 := rho2 S.c S.m z
    have a1 : z * (S.c - S.m) ≤ |z| * |S.c - S.m| := by rw [← abs_mul]; exact le_abs_self _
    have a2 := mul_le_mul_of_nonneg_left d (abs_nonneg z)
    have a3 : |z| * (1 / (S.c + S.m)) = |z| / (S.c + S.m) := by ring
    linarith
  have := mul_le_mul_of_nonneg_left key S.s_pos.le
  have e2 : S.s * (|z| / (S.c + S.m)) / 2 = |z| * S.g := by unfold Sq.g; ring
  linarith

/-- the step below a third square, with the inner window used on one side -/
theorem cond_low3 {Q : Sq} {L P N P' N' e α β lam C : ℝ} (e0 : 0 ≤ e) (l0 : 0 ≤ lam) (l1 : lam ≤ 1) (hQ : Q.In L) (hy : Q.y ≤ 1 / 2 - e - Q.g)
    (hα : α ≤ 1) (hβ : β ≤ 1) (hs : α + β = 3 / 2)
    (h1 : 1 / 2 - Q.s + P' ≤ 0) (h2 : P' ≤ P) (h3 : -(3 / 4 * lam * Q.s + e) ≤ P) (h4 : N' ≤ 3 / 4 * (1 - lam) * Q.s + e)
    (h5 : 1 / 2 - α * Q.s ≤ N) (h6 : 1 / 2 - β * Q.s + P' ≤ 0) (h7 : N' ≤ N) (h8 : 1 / 2 - Q.s ≤ N) :
    Cond Q (pot P' N') C (pot P N) C := by
  intro a b
  have w := full_window hQ a b
  have s0 := Q.s_pos
  have hc := Q.c_nonneg; have hm := Q.m_nonneg; have hu := Q.unit
  have hu' : Q.m ^ 2 + Q.c ^ 2 = 1 := by linarith
  have ls : 0 ≤ lam * Q.s := mul_nonneg l0 s0.le
  have ls' : 0 ≤ (1 - lam) * Q.s := mul_nonneg (sub_nonneg.mpr l1) s0.le
  have eg : ∀ r : ℝ, Q.s * (r / (Q.c + Q.m)) / 2 = r * Q.g := by intro r; unfold Sq.g; ring
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
  · rw [pot_pos ha, pot_pos hb]
    rcases le_total a b with r | r
    · have k := mul_le_mul_of_nonneg_left (K_same Q (mul_nonneg ha hb)) s0.le
      rw [abs_of_nonpos (by linarith : a - b ≤ 0)] at k w
      have := mul_nonneg (sub_nonneg.mpr r) (neg_nonneg.mpr h1)
      have := mul_nonneg ha (sub_nonneg.mpr h2)
      linarith
    · have k := mul_le_mul_of_nonneg_left (K_core hc hm hu hb (sub_nonneg.mpr r)) s0.le
      rw [show b + (a - b) = a by ring] at k
      have := eg (a - b)
      have := mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr r)
      have := mul_nonneg hb (sub_nonneg.mpr h2)
      have := mul_nonneg (sub_nonneg.mpr r) (show 0 ≤ P + 3 / 4 * Q.s + e by linarith)
      have := mul_nonneg (sub_nonneg.mpr r) s0.le
      linarith
  · rw [pot_pos ha, pot_neg hb]
    have ab : 0 ≤ a - b := by linarith
    have k1 := end_core Q a
    have k2 := end_core Q b
    have f1 := flat_core Q a
    have f2 := flat_core Q b
    rw [abs_of_nonneg ha] at k1 f1
    rw [abs_of_nonpos hb] at k2 f2
    have t2 := mul_le_mul_of_nonneg_left hy ab
    have t3 := mul_nonneg ha (show 0 ≤ P + 3 / 4 * lam * Q.s + e by linarith)
    have t4 := mul_nonneg (neg_nonneg.mpr hb) (sub_nonneg.mpr h4)
    have g1 : Q.s * (1 + 3 / 4 * a) ≤ Q.s * (rho Q.c Q.m a + rho Q.c Q.m b) / 2 + (a - b) * Q.g := by linarith
    have g2 : Q.s * (1 + 3 / 4 * -b) ≤ Q.s * (rho Q.c Q.m a + rho Q.c Q.m b) / 2 + (a - b) * Q.g := by linarith
    have g1' := mul_le_mul_of_nonneg_left g1 l0
    have g2' := mul_le_mul_of_nonneg_left g2 (sub_nonneg.mpr l1)
    linarith
  · rw [pot_neg ha, pot_pos hb]
    obtain ⟨k1, -, k2, -⟩ := E1 hc hm hu (neg_nonneg.mpr ha) hb
    rw [neg_neg] at k1 k2
    have k : 1 + α * (-a) + β * b ≤ K Q.c Q.m a b := by
      have a1 := mul_le_mul_of_nonneg_left k1 (show 0 ≤ 2 * α - 1 by linarith)
      have a2 := mul_le_mul_of_nonneg_left k2 (show 0 ≤ 2 * β - 1 by linarith)
      have e1 : β = 3 / 2 - α := by linarith
      subst e1; linarith
    have k' := mul_le_mul_of_nonneg_left k s0.le
    rw [abs_of_nonpos (by linarith : a - b ≤ 0)] at w
    have := mul_nonneg (neg_nonneg.mpr ha) (sub_nonneg.mpr h5)
    have := mul_nonneg hb (neg_nonneg.mpr h6)
    linarith
  · rw [pot_neg ha, pot_neg hb]
    rcases le_total a b with r | r
    · have k := mul_le_mul_of_nonneg_left (K_same Q (mul_nonneg_of_nonpos_of_nonpos ha hb)) s0.le
      rw [abs_of_nonpos (by linarith : a - b ≤ 0)] at k w
      have := mul_nonneg (sub_nonneg.mpr r) (sub_nonneg.mpr h8)
      have := mul_nonneg (neg_nonneg.mpr hb) (sub_nonneg.mpr h7)
      linarith
    · have k := mul_le_mul_of_nonneg_left (K_core hm hc hu' (neg_nonneg.mpr ha) (sub_nonneg.mpr r)) s0.le
      rw [← rho_neg Q.c Q.m (-a + (a - b)), ← rho_neg Q.c Q.m (-a), show -(-a + (a - b)) = b by ring, neg_neg, add_comm Q.m Q.c] at k
      have := eg (a - b)
      have := mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr r)
      have := mul_nonneg (neg_nonneg.mpr ha) (sub_nonneg.mpr h7)
      have := mul_nonneg (sub_nonneg.mpr r) (sub_nonneg.mpr h4)
      have := mul_nonneg (sub_nonneg.mpr r) ls
      have := mul_nonneg (sub_nonneg.mpr r) s0.le
      linarith


/-- two joined squares below a third one, every deficit -/
theorem low_q {L D d : ℝ} {b c : Sq} {l1 l2 : List Sq} (hD : D ≤ 1 / 2)
    (ib : b.In L) (ic : c.In L) (B1 : ∀ R ∈ l1, R.In L) (B2 : ∀ R ∈ l2, R.In L) (dl : defect l1 + defect l2 ≤ D)
    (hb : D ≤ b.s) (hc : D ≤ c.s) (hd : 2 / 3 - D / 3 ≤ d) (bd : b.s + d ≤ 1) (cd : c.s + d ≤ 1) (bc : 2 / 3 ≤ b.s + c.s) (hσ : 1 + D ≤ b.s + c.s + d)
    (yb : b.y ≤ 1 / 2 - (d - 1 / 2) - b.g) (yc : c.y ≤ 1 / 2 - (d - 1 / 2) - c.g)
    (ch : List.IsChain Before (l1 ++ b :: c :: l2)) : tot (l1 ++ b :: c :: l2) ≤ L := by
  have e1 := defect_nonneg B1; have e2 := defect_nonneg B2
  have cb : List.IsChain Before (b :: c :: l2) := (List.isChain_append.mp ch).2.1
  obtain ⟨N, n1, n2, n3⟩ : ∃ N, 1 / 2 - c.s ≤ N ∧ 1 / 2 - 3 / 2 * c.s + defect l2 ≤ N ∧ (N = 1 / 2 - c.s ∨ N = 1 / 2 - 3 / 2 * c.s + defect l2) :=
    ⟨max (1 / 2 - c.s) (1 / 2 - 3 / 2 * c.s + defect l2), le_max_left _ _, le_max_right _ _, max_choice _ _⟩
  obtain ⟨P, p1, p2, p3⟩ : ∃ P, -(3 / 4 * c.s + (d - 1 / 2)) ≤ P ∧ defect l2 - 1 / 2 ≤ P ∧ (P = -(3 / 4 * c.s + (d - 1 / 2)) ∨ P = defect l2 - 1 / 2) :=
    ⟨max (-(3 / 4 * c.s + (d - 1 / 2))) (defect l2 - 1 / 2), le_max_left _ _, le_max_right _ _, max_choice _ _⟩
  obtain ⟨α, β, a1, a2, a3, a4, a5⟩ := weights (t := defect l2) (N := N) c.s_pos (by linarith) n1 n2
  have N1 : N ≤ 1 / 2 - defect l1 := by rcases n3 with h | h <;> linarith
  have N2 : N ≤ 3 / 4 * b.s + (d - 1 / 2) := by
    rcases n3 with h | h
    · linarith
    · rcases le_total D (1 / 4) with g | g <;> linarith
  have P1 : P ≤ 1 / 2 - defect l1 := by rcases p3 with h | h <;> linarith
  have P2 : 1 / 2 + P ≤ b.s := by rcases p3 with h | h <;> linarith
  have P3 : 1 / 2 - 3 / 2 * b.s + (1 / 2 + P) ≤ 1 / 2 - defect l1 := by
    rcases p3 with h | h
    · rcases le_total D (1 / 4) with g | g <;> linarith
    · linarith
  have c1 : Cond c (fun a => (defect l2 - 1 / 2) * |a|) 0 (pot P N) 0 := by
    have := cond_low3 (e := d - 1 / 2) (lam := 1) (P := P) (N := N) (P' := defect l2 - 1 / 2) (N' := defect l2 - 1 / 2) (C := 0) (by linarith) zero_le_one le_rfl ic yc a1 a2 a3 (by linarith) p2 (by linarith) (by linarith) a4 (by linarith) (by linarith) n1
    intro x y; have := this x y; rwa [pot_abs] at this
  have s1 : Suf L (pot P N) 0 (c :: l2) := by
    by_cases e : l2 = []
    · subst e; exact suf_base ic (by simp) le_rfl c1
    · exact step_any e (right_zero l2 B2 (by linarith) cb.tail.tail e) cb.tail c1
  obtain ⟨α', β', b1, b2, b3, b4, b5⟩ := weights (t := 1 / 2 + P) (N := 1 / 2 - defect l1) b.s_pos P2 (by linarith) P3
  have c2 : Cond b (pot P N) 0 (fun a => (1 / 2 - defect l1) * |a|) 0 := by
    have := cond_low3 (e := d - 1 / 2) (lam := 0) (P := 1 / 2 - defect l1) (N := 1 / 2 - defect l1) (P' := P) (N' := N) (C := 0) (by linarith) le_rfl zero_le_one ib yb b1 b2 b3 (by linarith) P1 (by linarith) (by linarith) b4 (by linarith) N1 (by linarith)
    intro x y; have := this x y; rwa [pot_abs] at this
  have s2 := step_any (Q := b) (by simp) s1 cb c2
  have s3 := left_zero l1 (1 / 2) _ (by simp) B1 le_rfl (by linarith) ch s2
  cases h : l1 ++ b :: c :: l2 with
  | nil => simp at h
  | cons T r =>
    rw [h] at s3
    have := suf_end (S := T) (C := 0) ?_ s3 (by simp)
    · linarith
    cases l1 with
    | nil => simp only [List.nil_append, List.cons.injEq] at h; rw [← h.1]; exact ib
    | cons U l1 => simp only [List.cons_append, List.cons.injEq] at h; rw [← h.1]; exact B1 U (by simp)

/-- three squares in a strip of width at most 1/2 and length 1 -/
theorem thin {A B C : Sq} {L : ℝ} (hL : L ≤ 1 / 2) (iA : A.In L) (iB : B.In L) (iC : C.In L) (d1 : Dj A B) (d2 : Dj A C) (d3 : Dj B C) :
    A.s + B.s + C.s ≤ 1 := by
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
  have h1 : 2 ≤ 1 / L := by rw [le_div_iff₀ L0]; linarith
  have := strip_list (l := [tsc L L0 A, tsc L L0 B, tsc L L0 C]) (L := 1 / L) (by simp)
    (by intro R hR; simp only [List.mem_cons, List.not_mem_nil, or_false] at hR; rcases hR with r | r | r <;> rw [r] <;> apply inn <;> assumption)
    (by simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, false_imp_iff, implies_true, List.Pairwise.nil, and_true]
        exact ⟨⟨g A B iA iB d1, g A C iA iC d2⟩, g B C iB iC d3⟩)
    (by simp only [List.length_cons, List.length_nil]; push_cast; linarith)
  have e : tot [tsc L L0 A, tsc L L0 B, tsc L L0 C] = (A.s + B.s + C.s) / L := by simp [tot, tsc]; ring
  rw [e] at this
  exact (div_le_div_iff_of_pos_right L0).mp this

/-- a small square -/
structure Sm (L : ℝ) (O : List Sq) (S : Sq) : Prop where
  inn : S.In L
  size : defect O ≤ S.s
  ord : ∀ o ∈ O, Before o S ∨ Before S o

theorem sm_full {L : ℝ} {O : List Sq} {S : Sq} (hR : Rest L O) (hS : Sm L O S) : S.s + tot O ≤ L := by
  obtain ⟨l, p, c⟩ := path_exists (r := Before) (S :: O) (List.pairwise_cons.mpr ⟨fun o ho => (hS.ord o ho).symm, hR.ord⟩)
  have := chain_a (L := L) (l := l) (by intro e; subst e; exact absurd (List.nil_perm.mp p) (by simp))
    (by intro R h; rcases List.mem_cons.mp (p.mem_iff.mp h) with e | e; rw [e]; exact hS.inn; exact hR.inn R e) c
    (by rw [perm_defect p, defect_cons]; linarith [hS.size])
  rwa [perm_tot p, tot_cons] at this

theorem between_q {L : ℝ} {O : List Sq} {p s o : Sq} (hR : Rest L O) (hD : defect O ≤ 1 / 2) (hp : Sm L O p) (hs : Sm L O s) (ho : o ∈ O)
    (h1 : Before p o) (h2 : Before o s) (κ0 : p.s + s.s ≤ 1) (κ1 : 2 * (1 - p.s - s.s) ≤ 1 - defect O) :
    p.s + s.s + tot O ≤ L + defect O / 4 + 3 / 10 * (1 - p.s - s.s) := by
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
  have dq := perm_defect q
  have dO := perm_defect pO
  rw [defect_cons] at dO
  rw [defect_app a1, defect_app (a2 ++ a3), defect_app (a4 ++ a5)] at dq
  have := chain_q (κ := 1 - p.s - s.s) hD hp.inn hs.inn (hR.inn o ho) (mem_defect hR.inn o ho)
    (B a1 (by intro R h; simp [h])) (B (a2 ++ a3) (by intro R h; simp only [List.mem_append] at h ⊢; tauto)) (B (a4 ++ a5) (by intro R h; simp only [List.mem_append] at h ⊢; tauto))
    (B a6 (by intro R h; simp [h])) (by linarith) hp.size hs.size (by linarith) κ1 le_rfl cl
  rw [perm_tot pl] at this
  have t := perm_tot pO
  simp only [List.cons_append, List.nil_append, tot_cons] at this t
  linarith

/-- the three small squares -/
structure Tri (O : List Sq) (a b c : Sq) : Prop where
  ab : a.s + b.s ≤ 1
  ac : a.s + c.s ≤ 1
  bc : b.s + c.s ≤ 1
  ab' : 2 / 3 ≤ a.s + b.s
  ac' : 2 / 3 ≤ a.s + c.s
  bc' : 2 / 3 ≤ b.s + c.s
  sum : 1 + defect O ≤ a.s + b.s + c.s

theorem Tri.swap {O : List Sq} {a b c : Sq} (h : Tri O a b c) : Tri O b a c :=
  ⟨by linarith [h.ab], h.bc, h.ac, by linarith [h.ab'], h.bc', h.ac', by linarith [h.sum]⟩
theorem Tri.rot {O : List Sq} {a b c : Sq} (h : Tri O a b c) : Tri O b c a :=
  ⟨h.bc, by linarith [h.ab], by linarith [h.ac], h.bc', by linarith [h.ab'], by linarith [h.ac'], by linarith [h.sum]⟩

theorem star_q {L : ℝ} {O : List Sq} {s p q o : Sq} (hR : Rest L O) (hD : defect O ≤ 1 / 2) (hs : Sm L O s) (hp : Sm L O p) (hq : Sm L O q)
    (T : Tri O s p q) (ho : o ∈ O) (h : (Before p o ∧ Before q o ∧ Before o s) ∨ (Before s o ∧ Before o p ∧ Before o q)) :
    s.s + p.s + q.s + tot O ≤ L + 2 / 3 := by
  have D0 := defect_nonneg hR.inn
  obtain ⟨T1, T2, T3, T4, T5, T6, T7⟩ := T
  rcases h with ⟨x, y, z⟩ | ⟨x, y, z⟩
  · have := between_q hR hD hp hs ho x z (by linarith) (by linarith)
    have := between_q hR hD hq hs ho y z (by linarith) (by linarith)
    linarith
  · have := between_q hR hD hs hp ho x y (by linarith) (by linarith)
    have := between_q hR hD hs hq ho x z (by linarith) (by linarith)
    linarith

theorem btw_q {L : ℝ} {O : List Sq} {a c d o : Sq} (hR : Rest L O) (hD : defect O ≤ 1 / 2) (ha : Sm L O a) (hc : Sm L O c) (hd : Sm L O d)
    (T : Tri O a c d) (ho : o ∈ O) (h1 : Before a o) (h2 : Before o c) : a.s + c.s + d.s + tot O ≤ L + 2 / 3 := by
  rcases hd.ord o ho with g | g
  · have := star_q hR hD ha hc hd T ho (Or.inr ⟨h1, h2, g⟩); linarith
  · have := star_q hR hD hc ha hd T.swap ho (Or.inl ⟨h1, g, h2⟩); linarith

section apart
variable {L : ℝ} {O l1 l2 : List Sq} {P : Sq → Prop} (hR : Rest L O) (hD : defect O ≤ 1 / 2) (hS : Split L O l1 l2 P)
include hR hD hS

theorem sq_out {a : Sq} (pa : P a) (ha : Sm L O a) : tot l1 - defect l1 / 3 ≤ a.x - a.h ∧ a.x + a.h ≤ L - tot l2 + defect l2 / 3 := by
  obtain ⟨B1, B2, e1, e2⟩ := sp_bigs hR hS
  have n1 := defect_nonneg B1.inn; have n2 := defect_nonneg B2.inn
  have := out_left ha.inn B1.inn (by linarith) (by linarith [ha.size]) (snoc_chain hS.c1 (hS.left a pa))
  have := out_right ha.inn B2.inn (by linarith) (by linarith [ha.size]) (cons_chain hS.c2 (hS.right a pa))
  constructor <;> linarith

theorem sq_next {a b : Sq} (pa : P a) (pb : P b) (ha : Sm L O a) (hb : Sm L O b) (h : EX a b) : a.s + b.s + tot O ≤ L + defect O / 3 := by
  obtain ⟨B1, B2, e1, e2⟩ := sp_bigs hR hS
  have key : ∀ a b : Sq, P a → P b → Sm L O a → Sm L O b → XE a b → a.s + b.s + tot O ≤ L + defect O / 3 := by
    intro a b pa pb ha hb h
    have := (sq_out hR hD hS pa ha).1
    have := (sq_out hR hD hS pb hb).2
    have := h.1; have := a.gh; have := b.gh
    linarith
  rcases h with h | h
  · exact key a b pa pb ha hb h
  · have := key b a pb pa hb ha h; linarith

theorem sq_flat {a b d : Sq} (pa : P a) (pb : P b) (ha : Sm L O a) (hb : Sm L O b) (hd : Sm L O d) (T : Tri O a b d) (h : EX a b)
    (big : 2 / 3 - defect O / 3 ≤ d.s) (y : (YE a d ∧ YE b d) ∨ (YE d a ∧ YE d b)) : a.s + b.s + tot O ≤ L := by
  obtain ⟨B1, B2, e1, e2⟩ := sp_bigs hR hS
  have key : ∀ a b : Sq, P a → P b → Sm L O a → Sm L O b → Tri O a b d → XE a b → (YE a d ∧ YE b d) ∨ (YE d a ∧ YE d b) → a.s + b.s + tot O ≤ L := by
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
        exact low_q (d := d.s) hD ha.inn hb.inn B1.inn B2.inn e1.le ha.size hb.size big T.ac T.bc T.ab' T.sum (by linarith) (by linarith) c
      · have k1 := below (In.fy hd.inn) y1.fy; have k2 := below (In.fy hd.inn) y2.fy
        rw [g_fy] at k1 k2; simp only [Sq.fy] at k1 k2
        have Bf : ∀ l, Bigs L (defect O) l → ∀ R ∈ l.map Sq.fy, R.In L := by
          intro l h R hR; rw [List.mem_map] at hR; obtain ⟨Q, hQ, rfl⟩ := hR
          exact In.fy (h.inn Q hQ)
        have df : ∀ l : List Sq, defect (l.map Sq.fy) = defect l := by intro l; unfold defect; rw [List.map_map]; rfl
        have ch' := List.isChain_map_of_isChain (f := Sq.fy) (S := Before) (fun a b (h : Before a b) => h.fy) c
        rw [List.map_append, List.map_cons, List.map_cons] at ch'
        have := low_q (d := d.s) hD (In.fy ha.inn) (In.fy hb.inn) (Bf _ B1) (Bf _ B2) (by rw [df, df]; exact e1.le) ha.size hb.size big T.ac T.bc T.ab' T.sum
          (by rw [g_fy]; simp only [Sq.fy]; linarith) (by rw [g_fy]; simp only [Sq.fy]; linarith) ch'
        have e : tot (l1.map Sq.fy ++ a.fy :: b.fy :: l2.map Sq.fy) = tot (l1 ++ a :: b :: l2) := by
          have : l1.map Sq.fy ++ a.fy :: b.fy :: l2.map Sq.fy = (l1 ++ a :: b :: l2).map Sq.fy := by simp
          rw [this]; unfold tot; rw [List.map_map]; rfl
        rwa [e] at this
    rw [tot_app, tot_cons, tot_cons] at this
    linarith
  rcases h with h | h
  · exact key a b pa pb ha hb T h y
  · have := key b a pb pa hb ha T.swap h (by tauto); linarith

/-- `d` cannot lie between two others in the y-direction -/
theorem sq_mid {a b d : Sq} (pa : P a) (pb : P b) (pd : P d) (ha : Sm L O a) (hb : Sm L O b) (hd : Sm L O d) (y1 : YE a d) (y2 : YE d b) (dab : Dj a b)
    (hL : 1 / 3 ≤ L - O.length) : a.s + b.s + d.s + tot O ≤ L + 2 / 3 := by
  obtain ⟨B1, B2, e1, e2⟩ := sp_bigs hR hS
  have k1 := Y3 ha.inn hb.inn y1 y2
  have oa := sq_out hR hD hS pa ha
  have ob := sq_out hR hD hS pb hb
  have od := sq_out hR hD hS pd hd
  have k3 := defect_eq O
  have D0 := defect_nonneg hR.inn
  have h0 := h_pos d
  have e : d.b * (2 * d.h) = d.s * (2 * d.h) - d.s ^ 2 := by
    have := d.u1
    have u0 : d.c + d.m ≠ 0 := by linarith
    rw [b_eq]; unfold Sq.h; field_simp
  have b4 : 4 * d.b ≤ 2 * d.h := by
    by_contra q; rw [not_le] at q
    have := mul_lt_mul_of_pos_right q (show 0 < 2 * d.h by linarith)
    nlinarith [sq_nonneg (d.s - d.h)]
  by_contra T
  rw [not_le] at T
  obtain ⟨A, hA⟩ : ∃ A, A = tot l1 - defect l1 / 3 := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = L - tot l2 + defect l2 / 3 - A := ⟨_, rfl⟩
  have W2 : W ≤ 1 / 2 := by linarith
  have box : ∀ S : Sq, S.In L → A ≤ S.x - S.h → S.x + S.h ≤ A + W → (S.sh A).In W := by
    intro S i x y
    unfold Sq.h at x y
    exact ⟨by simp only [Sq.sh]; linarith, by simp only [Sq.sh]; linarith, i.bot, i.top⟩
  have := thin W2 (box a ha.inn (by linarith) (by linarith)) (box d hd.inn (by linarith) (by linarith)) (box b hb.inn (by linarith) (by linarith))
    (Dj.sh A (Or.inr (Or.inr (Or.inl y1.2)))) (Dj.sh A dab) (Dj.sh A (Or.inr (Or.inr (Or.inl y2.2))))
  simp only [Sq.sh] at this
  linarith

theorem sq_all {a b d : Sq} (pa : P a) (pb : P b) (pd : P d) (ha : Sm L O a) (hb : Sm L O b) (hd : Sm L O d) (T : Tri O a b d)
    (hL : 1 / 3 ≤ L - O.length) (e1 : EX a b ∨ EY a b) (e2 : EX a d ∨ EY a d) (e3 : EX b d ∨ EY b d) : a.s + b.s + d.s + tot O ≤ L + 2 / 3 := by
  have two : ∀ a b d : Sq, P a → P b → P d → Sm L O a → Sm L O b → Sm L O d → Tri O a b d → EX a b → EX a d →
      a.s + b.s + d.s + tot O ≤ L + 2 / 3 := by
    intro a b d pa pb pd ha hb hd T h1 h2
    have := sq_next hR hD hS pa pb ha hb h1
    have := sq_next hR hD hS pa pd ha hd h2
    linarith [T.bc]
  have one : ∀ a b d : Sq, P a → P b → P d → Sm L O a → Sm L O b → Sm L O d → Tri O a b d → EX a b → EY a d → EY b d →
      a.s + b.s + d.s + tot O ≤ L + 2 / 3 := by
    intro a b d pa pb pd ha hb hd T h y1 y2
    have djab := ed_dj (Or.inl h : EX a b ∨ EY a b)
    have djba := djab.symm
    have side : (YE a d ∧ YE b d) ∨ (YE d a ∧ YE d b) → a.s + b.s + d.s + tot O ≤ L + 2 / 3 := by
      intro y
      by_contra q; rw [not_le] at q
      have := sq_next hR hD hS pa pb ha hb h
      have := sq_flat hR hD hS pa pb ha hb hd T h (by linarith) y
      have := sm_full hR hd
      linarith [T.ac, T.bc]
    rcases y1 with y1 | y1 <;> rcases y2 with y2 | y2
    · exact side (Or.inl ⟨y1, y2⟩)
    · exact sq_mid hR hD hS pa pb pd ha hb hd y1 y2 (djab) hL
    · have := sq_mid hR hD hS pb pa pd hb ha hd y2 y1 (djba) hL; linarith
    · exact side (Or.inr ⟨y1, y2⟩)
  have djab := ed_dj e1; have djad := ed_dj e2; have djbd := ed_dj e3
  have djba := djab.symm; have djda := djad.symm; have djdb := djbd.symm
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
    · have := sq_mid hR hD hS pa pd pb ha hd hb x z (djad) hL; linarith
    · have := sq_mid hR hD hS pa pb pd ha hb hd y z (djab) hL; linarith
    · have := sq_mid hR hD hS pa pd pb ha hd hb x z (djad) hL; linarith
    · have := sq_mid hR hD hS pd pb pa hd hb ha y x (djdb) hL; linarith
    · have := sq_mid hR hD hS pb pd pa hb hd ha x y (djbd) hL; linarith
    · have := sq_mid hR hD hS pa pb pd ha hb hd y z (djab) hL; linarith
    · have := sq_mid hR hD hS pb pa pd hb ha hd z y (djba) hL; linarith
    · have := sq_mid hR hD hS pd pa pb hd ha hb z x (djda) hL; linarith
end apart

/-- **Theorem 10, upper bound.** -/
theorem last_upper {n : ℕ} (hn : 3 ≤ n) {X t : ℝ} (h1 : (n : ℝ) - 8 / 3 ≤ X) (ht : Packs n X t) : t ≤ X + 2 / 3 := by
  obtain ⟨l, len, hin, ed, rfl⟩ := to_list_ed ht
  have g : l.Pairwise Good := List.Pairwise.imp_of_mem (fun {S R} hS hR d => dj_good (hin S hS) (hin R hR) (ed_dj d)) ed
  rcases triangle_quarter (L := X) (by omega) hin g (by rw [len]; linarith) with q | ⟨A, B, C, l', p, sPQ, ab, ac, bc⟩
  · exact q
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
  have hD : defect O ≤ 1 / 2 := by linarith
  simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp] at ed'
  obtain ⟨⟨AB, AC, AO⟩, ⟨BC, BO⟩, CO, OO⟩ := ed'
  have R0 : Rest X O := ⟨hO, by
    refine List.Pairwise.imp_of_mem ?_ OO
    intro S R hS hR d
    exact dj_good (hO S hS) (hO R hR) (ed_dj d) (by linarith [mem_defect hO S hS, mem_defect hO R hR])⟩
  have sm : ∀ S : Sq, S.In X → defect O < S.s → (∀ o ∈ O, EX S o ∨ EY S o) → Sm X O S := fun S i s k =>
    ⟨i, s.le, fun o ho => (dj_good i (hO o ho) (ed_dj (k o ho)) (by linarith [mem_defect hO o ho])).symm⟩
  have sA := sm A (hin' A (by simp)) (by linarith) AO
  have sB := sm B (hin' B (by simp)) (by linarith) BO
  have sC := sm C (hin' C (by simp)) (by linarith) CO
  have fA := sm_full R0 sA; have fB := sm_full R0 sB; have fC := sm_full R0 sC
  have Th : Tri O A B C := ⟨ab, ac, bc, by linarith, by linarith, by linarith, by linarith⟩
  -- either a big square lies between two small ones, or all big squares are outside
  have side : ∀ o ∈ O, (Before o A ∧ Before o B ∧ Before o C) ∨ (Before A o ∧ Before B o ∧ Before C o) := by
    intro o ho
    have no : ∀ S R Q : Sq, Sm X O S → Sm X O R → Sm X O Q → Tri O S R Q → S.s + R.s + Q.s = A.s + B.s + C.s → Before S o → Before o R → False := by
      intro S R Q s1 s2 s3 t3 es x y
      have := btw_q R0 hD s1 s2 s3 t3 ho x y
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
  have := sq_all R0 hD hS (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) sA sB sC Th (by rw [lO]; linarith) AB AC BC
  linarith

/-- **Theorem 10.** `G_n(X) = X + 2/3` for every `n ≥ 4` and `n - 8/3 ≤ X ≤ n - 7/3`; here `n = k + 4`. -/
theorem last_value (k : ℕ) {X : ℝ} (h1 : (k : ℝ) + 4 / 3 ≤ X) (h2 : X ≤ k + 5 / 3) : IsGreatest {t | Packs (k + 4) X t} (X + 2 / 3) := by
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
    exact last_upper (n := k + 4) (by omega) (by push_cast; linarith) ht

/-- **Theorem 10.** `G_n(X) = n - 2` for every `n ≥ 4` and `n - 3 ≤ X ≤ n - 8/3`. -/
theorem flat_value (k : ℕ) {X : ℝ} (h1 : (k : ℝ) + 1 ≤ X) (h2 : X ≤ k + 4 / 3) : IsGreatest {t | Packs (k + 4) X t} ((k : ℝ) + 2) := by
  refine ⟨(three_less k).1.mono h1, fun t ht => ?_⟩
  have := (last_value k (X := k + 4 / 3) le_rfl (by linarith)).2 (ht.mono h2)
  linarith

/-- **All values for `X ≥ n - 3`:** they are those of four squares with `n - 4` unit squares added. -/
theorem all_values (k : ℕ) {X : ℝ} (h : (k : ℝ) + 1 ≤ X) : IsGreatest {t | Packs (k + 4) X t} (G4 (X - k) + k) := by
  constructor
  · have low : ∀ k : ℕ, ∀ Y : ℝ, 1 ≤ Y → Packs (k + 4) (Y + k) (G4 Y + k) := by
      intro k Y a
      induction k with
      | zero => have := (four_complete Y a).1; simpa using this
      | succ k ih =>
        have := add_unit (by positivity) ih
        convert this using 1 <;> push_cast <;> ring
    have := low k (X - k) (by linarith)
    rw [Set.mem_ofPred_eq]; convert this using 1; ring
  · intro t ht
    unfold G4
    split_ifs with a b c d e g
    · have := (flat_value k h (by linarith)).2 ht; linarith
    · have := (last_value k (by linarith) (by linarith)).2 ht; linarith
    · have := (top_value k (by linarith) (by linarith)).2 ht; linarith
    all_goals
      obtain ⟨s1, s2, s3, s4⟩ := stanley (n := k + 4) (by omega) X
      push_cast at s1 s2 s3 s4
    · have := (s1 (by linarith) (by linarith)).2 ht; linarith
    · have := (s2 (by linarith) (by linarith)).2 ht; linarith
    · have := (s3 (by linarith) (by linarith)).2 ht; linarith
    · have := (s4 (by linarith)).2 ht; linarith
end Stanley
#print axioms Stanley.last_value
#print axioms Stanley.all_values
