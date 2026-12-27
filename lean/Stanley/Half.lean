/- The chain lemma with the factor 1/2, and what it gives between `n - 3` and `n - 7/3`. -/
import Stanley.Collapse
import Stanley.Kernel4
namespace Stanley

/-- steep opposite slopes gain at least `1/2` (`p, q ≥ 1`) -/
theorem E3 {c m : ℝ} (hc : 0 ≤ c) (hm : 0 ≤ m) (h : c ^ 2 + m ^ 2 = 1) {p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    p + q + 1 / 2 ≤ K c m p (-q) ∧ p + q + 1 / 2 ≤ K c m (-p) q := by
  have aux : ∀ c m p q : ℝ, 0 ≤ c → 0 ≤ m → c ^ 2 + m ^ 2 = 1 → m ≤ c → 1 ≤ p → 1 ≤ q →
      p + q + 1 / 2 ≤ K c m p (-q) ∧ p + q + 1 / 2 ≤ K c m (-p) q := by
    intro c m p q hc hm h k hp hq
    have hu := u_ge hc hm h
    have c1 := c_le hc h
    have k1 : 0 ≤ c + m / 2 - 1 := by nlinarith
    have k2 : 0 ≤ 5 * c + 3 * m - 5 := by nlinarith
    have g1 := mul_nonneg (sub_nonneg.mpr hp) (show 0 ≤ c + m - 1 by linarith)
    have g2 := mul_nonneg (sub_nonneg.mpr hq) k1
    have g3 := mul_nonneg (sub_nonneg.mpr hq) (show 0 ≤ c + m - 1 by linarith)
    have g4 := mul_nonneg (sub_nonneg.mpr hp) k1
    constructor
    · unfold K
      rw [show p - -q = p + q by ring, abs_of_nonneg (by linarith : 0 ≤ p + q)]
      have a1 := rho1 c m p; have b3 := rho3 c m (-q); have b2 := rho2 c m (-q)
      nlinarith
    · unfold K
      rw [show -p - q = -(p + q) by ring, abs_neg, abs_of_nonneg (by linarith : 0 ≤ p + q)]
      have a1 := rho1 c m q; have b3 := rho3 c m (-p); have b2 := rho2 c m (-p)
      nlinarith
  rcases le_total m c with k | k
  · exact aux c m p q hc hm h k hp hq
  · obtain ⟨a, b⟩ := aux m c p q hm hc (by linarith) k hp hq
    rw [← K_swap, neg_neg] at a
    rw [← K_swap, neg_neg] at b
    exact ⟨b, a⟩

/-- the clipped part of a slope -/
noncomputable def cl (a : ℝ) : ℝ := a - ex a
/-- the weight of a slope -/
noncomputable def wt (a b : ℝ) : ℝ := |cl a - cl b| / 2 + |ex a - ex b|

theorem cl_pos {a : ℝ} (h : 0 ≤ a) : cl a = min a 1 := by unfold cl; rw [ex_pos h]; ring
theorem cl_neg {a : ℝ} (h : a ≤ 0) : cl a = -min (-a) 1 := by unfold cl; rw [ex_neg h]; ring
theorem cl_zero : cl 0 = 0 := by unfold cl; rw [ex_zero, sub_zero]

theorem nh_same {s κ p q : ℝ} (hs : 0 < s) (s1 : s ≤ 1) (hp : 0 ≤ p) (hq : 0 ≤ q) (h : 1 + |p - q| ≤ κ) :
    s + (|min p 1 - min q 1| / 2 - max (min p 1) (min q 1) * (1 - s)) / 2
      + (s - 1 / 2) * (|min p 1 - min q 1| / 2 + |(p - min p 1) - (q - min q 1)|) ≤ s * κ - |p - q| / 2 := by
  have m := mul_le_mul_of_nonneg_left h hs.le
  have p0 : 0 ≤ min p 1 := le_min hp zero_le_one
  have q0 : 0 ≤ min q 1 := le_min hq zero_le_one
  rcases le_total p q with r | r
  · obtain ⟨a, b⟩ := min_mono r
    rw [abs_of_nonpos (by linarith : p - q ≤ 0)] at m ⊢
    rw [abs_of_nonpos (by linarith : min p 1 - min q 1 ≤ 0), abs_of_nonpos (by linarith : p - min p 1 - (q - min q 1) ≤ 0), max_eq_right a]
    nlinarith [mul_nonneg p0 (sub_nonneg.mpr s1)]
  · obtain ⟨a, b⟩ := min_mono r
    rw [abs_of_nonneg (by linarith : 0 ≤ p - q)] at m ⊢
    rw [abs_of_nonneg (by linarith : 0 ≤ min p 1 - min q 1), abs_of_nonneg (by linarith : 0 ≤ p - min p 1 - (q - min q 1)), max_eq_left a]
    nlinarith [mul_nonneg q0 (sub_nonneg.mpr s1)]

theorem nh_opp {s κ p q : ℝ} (hs : 0 < s) (hp : 0 ≤ p) (hq : 0 ≤ q) (h1 : 1 + p + q / 2 ≤ κ) (h2 : 1 + q + p / 2 ≤ κ)
    (h3 : 1 ≤ p → 1 ≤ q → p + q + 1 / 2 ≤ κ) :
    s + (|min p 1 - min q 1| / 2 - max (min p 1) (min q 1) * (1 - s)) / 2
      + (s - 1 / 2) * ((min p 1 + min q 1) / 2 + ((p - min p 1) + (q - min q 1))) ≤ s * κ - (p + q) / 2 := by
  have key : 1 + max (min p 1) (min q 1) + min (min p 1) (min q 1) / 2 + ((p - min p 1) + (q - min q 1)) ≤ κ := by
    rcases le_total p 1 with x | x <;> rcases le_total q 1 with y | y
    · rw [min_eq_left x, min_eq_left y]
      rcases le_total p q with r | r
      · rw [max_eq_right r, min_eq_left r]; linarith
      · rw [max_eq_left r, min_eq_right r]; linarith
    · rw [min_eq_left x, min_eq_right y, max_eq_right x, min_eq_left x]; linarith
    · rw [min_eq_right x, min_eq_left y, max_eq_left y, min_eq_right y]; linarith
    · rw [min_eq_right x, min_eq_right y, max_self, min_self]; linarith [h3 x y]
  have m := mul_le_mul_of_nonneg_left key hs.le
  rcases le_total (min p 1) (min q 1) with r | r
  · rw [max_eq_right r, min_eq_left r] at m
    rw [max_eq_right r, abs_of_nonpos (by linarith : min p 1 - min q 1 ≤ 0)]; nlinarith
  · rw [max_eq_left r, min_eq_right r] at m
    rw [max_eq_left r, abs_of_nonneg (by linarith : 0 ≤ min p 1 - min q 1)]; nlinarith

theorem node_half {S : Sq} (s1 : S.s ≤ 1) (a b : ℝ) :
    S.s + (|min |a| 1 - min |b| 1| / 2 - max (min |a| 1) (min |b| 1) * (1 - S.s)) / 2 + (S.s - 1 / 2) * wt a b ≤ S.s * K S.c S.m a b - |a - b| / 2 := by
  have s0 := S.s_pos
  have hc := S.c_nonneg; have hm := S.m_nonneg; have hu := S.unit
  unfold wt
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
  · have k := K_same S (mul_nonneg ha hb)
    have := nh_same s0 s1 ha hb k
    rw [abs_of_nonneg ha, abs_of_nonneg hb, cl_pos ha, cl_pos hb, ex_pos ha, ex_pos hb]; exact this
  · obtain ⟨-, k1, -, k2⟩ := E1 hc hm hu ha (neg_nonneg.mpr hb)
    rw [neg_neg] at k1 k2
    have k3 : 1 ≤ a → 1 ≤ -b → a + -b + 1 / 2 ≤ K S.c S.m a b := by
      intro x y; have := (E3 hc hm hu x y).1; rwa [neg_neg] at this
    have := nh_opp s0 ha (neg_nonneg.mpr hb) k1 k2 k3
    have p1 : 0 ≤ min a 1 := le_min ha zero_le_one
    have p2 : 0 ≤ min (-b) 1 := le_min (by linarith) zero_le_one
    have p3 : min a 1 ≤ a := min_le_left _ _
    have p4 : min (-b) 1 ≤ -b := min_le_left _ _
    rw [abs_of_nonneg ha, abs_of_nonpos hb, cl_pos ha, cl_neg hb, ex_pos ha, ex_neg hb, abs_of_nonneg (by linarith : 0 ≤ a - b),
      abs_of_nonneg (by linarith : 0 ≤ min a 1 - -min (-b) 1), abs_of_nonneg (by linarith : 0 ≤ a - min a 1 - (b + min (-b) 1))]
    convert this using 1 <;> ring
  · obtain ⟨k1, -, k2, -⟩ := E1 hc hm hu (neg_nonneg.mpr ha) hb
    rw [neg_neg] at k1 k2
    have k3 : 1 ≤ -a → 1 ≤ b → -a + b + 1 / 2 ≤ K S.c S.m a b := by
      intro x y; have := (E3 hc hm hu x y).2; rwa [neg_neg] at this
    have := nh_opp s0 (neg_nonneg.mpr ha) hb k1 k2 k3
    have p1 : 0 ≤ min (-a) 1 := le_min (by linarith) zero_le_one
    have p2 : 0 ≤ min b 1 := le_min hb zero_le_one
    have p3 : min (-a) 1 ≤ -a := min_le_left _ _
    have p4 : min b 1 ≤ b := min_le_left _ _
    rw [abs_of_nonpos ha, abs_of_nonneg hb, cl_neg ha, cl_pos hb, ex_neg ha, ex_pos hb, abs_of_nonpos (by linarith : a - b ≤ 0),
      abs_of_nonpos (by linarith : -min (-a) 1 - min b 1 ≤ 0), abs_of_nonpos (by linarith : a + min (-a) 1 - (b - min b 1) ≤ 0)]
    convert this using 1 <;> ring
  · have k := K_same S (mul_nonneg_of_nonpos_of_nonpos ha hb)
    have e : |a - b| = |-a - -b| := by rw [show -a - -b = -(a - b) by ring, abs_neg]
    rw [e] at k ⊢
    have := nh_same s0 s1 (neg_nonneg.mpr ha) (neg_nonneg.mpr hb) k
    have e1 : |-min (-a) 1 - -min (-b) 1| = |min (-a) 1 - min (-b) 1| := by rw [show -min (-a) 1 - -min (-b) 1 = -(min (-a) 1 - min (-b) 1) by ring, abs_neg]
    have e2 : |a + min (-a) 1 - (b + min (-b) 1)| = |-a - min (-a) 1 - (-b - min (-b) 1)| := by
      rw [show a + min (-a) 1 - (b + min (-b) 1) = -(-a - min (-a) 1 - (-b - min (-b) 1)) by ring, abs_neg]
    rw [abs_of_nonpos ha, abs_of_nonpos hb, cl_neg ha, cl_neg hb, ex_neg ha, ex_neg hb, e1, e2]; exact this

theorem wt_tri (a b c : ℝ) : wt a c ≤ wt a b + wt b c := by
  unfold wt
  have h1 := abs_add_le (cl a - cl b) (cl b - cl c)
  have h2 := abs_add_le (ex a - ex b) (ex b - ex c)
  rw [show cl a - cl b + (cl b - cl c) = cl a - cl c by ring] at h1
  rw [show ex a - ex b + (ex b - ex c) = ex a - ex c by ring] at h2
  linarith
theorem wt_comm (a b : ℝ) : wt a b = wt b a := by unfold wt; rw [abs_sub_comm (cl a), abs_sub_comm (ex a)]
theorem wt_nonneg (a b : ℝ) : 0 ≤ wt a b := by unfold wt; positivity
theorem wt_self (a : ℝ) : wt a a = 0 := by unfold wt; simp

theorem suffix_half {L ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∀ (l : List Sq) (S : Sq), (∀ R ∈ S :: l, R.In L) → List.IsChain Before (S :: l) → ∀ a : ℝ,
    ∃ F M W : ℝ, 0 ≤ M ∧ M ≤ F + min |a| 1 / 2 ∧ min |a| 1 / 2 ≤ F ∧ M ≤ 1 ∧
      (Ok ρ (S :: l) → ρ * wt a 0 ≤ W) ∧ (One ρ (S :: l) → -(ρ * wt a 0) ≤ W) ∧
      tot (S :: l) + (F - M * defect (S :: l)) / 2 + W ≤ L - S.x - a * (S.y - 1 / 2) + S.s * rho S.c S.m a / 2 := by
  intro l
  induction l with
  | nil =>
    intro S hS _ a
    have hin := hS S (by simp)
    have ht := node_half (s_le_one hin) a 0
    have pa : 0 ≤ min |a| 1 := le_min (abs_nonneg a) zero_le_one
    have z : min |(0:ℝ)| 1 = 0 := by rw [abs_zero]; exact min_eq_left zero_le_one
    rw [z, max_eq_left pa, sub_zero, sub_zero, abs_of_nonneg pa] at ht
    refine ⟨min |a| 1 / 2, min |a| 1, (S.s - 1 / 2) * wt a 0, pa, by linarith, le_rfl, min_le_right _ _, ?_, ?_, ?_⟩
    · intro h; exact mul_le_mul_of_nonneg_right (by linarith [h S (by simp)]) (wt_nonneg _ _)
    · intro h
      rcases h with h | h
      · have := mul_le_mul_of_nonneg_right (show -ρ ≤ S.s - 1 / 2 by linarith [h.1]) (wt_nonneg a 0); linarith
      · exact absurd h.2 id
    · have sh := shift hin a
      have := hin.right
      unfold K at ht
      rw [rho_zero, sub_zero] at ht
      simp only [tot, defect, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      nlinarith
  | cons R l ih =>
    intro S hS hc a
    rw [List.isChain_cons_cons] at hc
    obtain ⟨⟨b, hb⟩, hc⟩ := hc
    have hin := hS S (by simp)
    obtain ⟨F, M, W, M0, M1, F1, M2, W1, W2, hF⟩ := ih R (fun Q hQ => hS Q (List.mem_cons_of_mem _ hQ)) hc b
    have sle := s_le_one hin
    have ht := node_half sle a b
    have g1 := le_abs_self (min |a| 1 - min |b| 1)
    have g2 := neg_abs_le (min |a| 1 - min |b| 1)
    have dnn : 0 ≤ defect (R :: l) := defect_nonneg (L := L) (fun Q hQ => hS Q (List.mem_cons_of_mem _ hQ))
    have v1 := wt_tri a b 0
    have v2 : wt a b ≤ wt a 0 + wt b 0 := by have := wt_tri a 0 b; rwa [wt_comm 0 b] at this
    have v0 := wt_nonneg a b
    refine ⟨|min |a| 1 - min |b| 1| / 2 + F, max (max (min |a| 1) (min |b| 1)) M, (S.s - 1 / 2) * wt a b + W,
      le_max_of_le_right M0, ?_, by linarith, max_le (max_le (min_le_right _ _) (min_le_right _ _)) M2, ?_, ?_, ?_⟩
    · exact max_le (max_le (by linarith) (by linarith)) (by linarith)
    · intro h
      have h1 := W1 (fun Q hQ => h Q (List.mem_cons_of_mem _ hQ))
      have h2 := mul_le_mul_of_nonneg_right (show ρ ≤ S.s - 1 / 2 by linarith [h S (by simp)]) v0
      have h3 := mul_le_mul_of_nonneg_left v1 hρ
      linarith
    · intro h
      rcases h with ⟨h, h'⟩ | ⟨h, h'⟩
      · have h1 := W1 h'
        have h2 := mul_le_mul_of_nonneg_right (show -ρ ≤ S.s - 1 / 2 by linarith) v0
        have h3 := mul_le_mul_of_nonneg_left v2 hρ
        linarith
      · have h1 := W2 h'
        have h2 := mul_le_mul_of_nonneg_right (show ρ ≤ S.s - 1 / 2 by linarith) v0
        have v3 : wt b 0 ≤ wt a b + wt a 0 := by have := wt_tri b a 0; rwa [wt_comm b a] at this
        have h3 := mul_le_mul_of_nonneg_left v3 hρ
        linarith
    · have sh := shift hin (a - b)
      have e1 : tot (S :: R :: l) = S.s + tot (R :: l) := by simp [tot]
      have e2 : defect (S :: R :: l) = (1 - S.s) + defect (R :: l) := by simp [defect]
      rw [e1, e2]
      have k1 := mul_le_mul_of_nonneg_right (le_max_left (max (min |a| 1) (min |b| 1)) M) (show 0 ≤ 1 - S.s by linarith)
      have k2 := mul_le_mul_of_nonneg_right (le_max_right (max (min |a| 1) (min |b| 1)) M) dnn
      unfold K at ht
      nlinarith

/-- **Lemma C, final form.** Any two sides add up to more than 1: the total is at most `L + max(0, D - 1)/2`. -/
theorem chain_half {L : ℝ} {l : List Sq} (hl : l ≠ []) (h : ∀ R ∈ l, R.In L) (g : l.Pairwise fun S R => 1 < S.s + R.s)
    (hc : List.IsChain Before l) : tot l ≤ L + max 0 (defect l - 1) / 2 := by
  obtain ⟨Q, hQ, hm⟩ := exists_min l hl
  obtain ⟨ρ, hρ, hcase⟩ : ∃ ρ : ℝ, 0 ≤ ρ ∧ (Ok ρ l ∨ One ρ l) := by
    rcases le_total (1 / 2) Q.s with r | r
    · exact ⟨0, le_rfl, Or.inl fun R hR => by linarith [hm R hR]⟩
    · exact ⟨1 / 2 - Q.s, by linarith, Or.inr (one_of_big (by linarith) l g (fun R hR => by linarith [hm R hR]) ⟨Q, hQ, by ring⟩)⟩
  obtain ⟨S, l, rfl⟩ := List.exists_cons_of_ne_nil hl
  obtain ⟨F, M, W, M0, M1, -, M2, W1, W2, hF⟩ := suffix_half hρ l S h hc 0
  rw [wt_self, mul_zero] at W1 W2
  rw [neg_zero] at W2
  have z : min |(0:ℝ)| 1 = 0 := by rw [abs_zero]; exact min_eq_left zero_le_one
  rw [z] at M1
  have W0 : 0 ≤ W := hcase.elim W1 W2
  have := (h S (by simp)).left
  rw [rho_zero] at hF
  have d := defect_nonneg h
  rcases le_total (defect (S :: l)) 1 with r | r
  · rw [max_eq_left (by linarith)]; nlinarith
  · rw [max_eq_right (by linarith)]; nlinarith

theorem good_half {L : ℝ} {l : List Sq} (hl : l ≠ []) (h : ∀ R ∈ l, R.In L) (g : l.Pairwise Good) (big : l.Pairwise fun S R => 1 < S.s + R.s) :
    tot l ≤ L + max 0 (defect l - 1) / 2 := by
  have t := (g.and big).imp (S := fun S R => Before S R ∨ Before R S) (fun {S R} k => k.1 k.2)
  obtain ⟨l', p, c⟩ := path_exists l t
  have sy : ∀ {S R : Sq}, 1 < S.s + R.s → 1 < R.s + S.s := fun h => by linarith
  have := chain_half (L := L) (l := l') (fun e => hl (by subst e; exact List.nil_perm.mp p)) (fun R hR => h R (p.mem_iff.mp hR))
    ((p.pairwise_iff sy).mpr big) c
  rwa [perm_tot p, perm_defect p] at this

/-- **Theorem 8.** For `X ≤ n - 2` the total is at most `(4 X + 2 n - 1)/6`, unless three of the squares have pairwise sums at most 1. -/
theorem triangle_half {L : ℝ} {l : List Sq} (hl : 2 ≤ l.length) (h : ∀ R ∈ l, R.In L) (g : l.Pairwise Good) (hL : L ≤ (l.length : ℝ) - 2) :
    tot l ≤ (4 * L + 2 * l.length - 1) / 6 ∨
      ∃ S P Q : Sq, ∃ l' : List Sq, (S :: l').Perm l ∧ [P, Q].Sublist l' ∧ S.s ≤ P.s ∧ S.s ≤ Q.s ∧ S.s + P.s ≤ 1 ∧ S.s + Q.s ≤ 1 ∧ P.s + Q.s ≤ 1 := by
  have ne : l ≠ [] := by intro e; subst e; simp at hl
  have dl := defect_eq l
  by_cases big : l.Pairwise fun S R => 1 < S.s + R.s
  · left
    have := good_half ne h g big
    rcases le_total (defect l - 1) 0 with r | r
    · rw [max_eq_left r] at this; linarith
    · rw [max_eq_right r] at this; linarith
  obtain ⟨S, hS, hm⟩ := exists_min l ne
  obtain ⟨l1, l2, rfl⟩ := List.append_of_mem hS
  have p : (S :: (l1 ++ l2)).Perm (l1 ++ S :: l2) := List.perm_middle.symm
  have sub : (l1 ++ l2).Sublist (l1 ++ S :: l2) := (List.sublist_cons_self S l2).append_left l1
  have len := p.length_eq
  rw [List.length_cons] at len
  have ne' : l1 ++ l2 ≠ [] := by intro e; rw [e] at len; simp only [List.length_nil] at len; omega
  by_cases big' : (l1 ++ l2).Pairwise fun S R => 1 < S.s + R.s
  · left
    have half : S.s ≤ 1 / 2 := by
      by_contra q; rw [not_le] at q
      exact big (List.pairwise_of_forall_mem_list (fun A hA B hB => by linarith [hm A hA, hm B hB]))
    have b := good_half (L := L) ne' (fun R hR => h R (sub.subset hR)) (g.sublist sub) big'
    have d := defect_eq (l1 ++ l2)
    have e := perm_tot p
    have e2 : tot (S :: (l1 ++ l2)) = S.s + tot (l1 ++ l2) := by simp [tot]
    have lr : ((l1 ++ S :: l2).length : ℝ) = (l1 ++ l2).length + 1 := by rw [← len]; push_cast; ring
    rw [lr] at hL ⊢
    rcases le_total (defect (l1 ++ l2) - 1) 0 with r | r
    · rw [max_eq_left r] at b; linarith
    · rw [max_eq_right r] at b; linarith
  · right
    rw [List.pairwise_iff_forall_sublist] at big'
    push Not at big'
    obtain ⟨P, Q, sPQ, hPQ⟩ := big'
    have mP : P ∈ l1 ++ S :: l2 := sub.subset (sPQ.subset (by simp))
    have mQ : Q ∈ l1 ++ S :: l2 := sub.subset (sPQ.subset (by simp))
    exact ⟨S, P, Q, l1 ++ l2, p, sPQ, hm P mP, hm Q mQ, by linarith [hm Q mQ], by linarith [hm P mP], hPQ⟩
end Stanley

#print axioms Stanley.chain_half
#print axioms Stanley.triangle_half

namespace Stanley
/-- `G_n(X) ≤ n - 5/3` for `X ≤ n - 7/3` -/
theorem below_cap {n : ℕ} (hn : 3 ≤ n) {X t : ℝ} (h : X ≤ n - 7 / 3) (ht : Packs n X t) : t ≤ n - 5 / 3 := by
  have := top_upper hn (X := n - 7 / 3) le_rfl (by linarith) (ht.mono h)
  linarith
end Stanley
#print axioms Stanley.below_cap
