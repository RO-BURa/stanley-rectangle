/- Lemma C (b) without a lower bound on the sides: it is enough that any two sides add up to more than 1. -/
import Stanley.More
namespace Stanley

/-- the signed part of a slope beyond `[-1, 1]` -/
noncomputable def ex (a : ℝ) : ℝ := if 0 ≤ a then |a| - min |a| 1 else -(|a| - min |a| 1)

theorem ex_zero : ex 0 = 0 := by unfold ex; norm_num
theorem ex_pos {a : ℝ} (h : 0 ≤ a) : ex a = a - min a 1 := by unfold ex; rw [if_pos h, abs_of_nonneg h]
theorem ex_neg {a : ℝ} (h : a ≤ 0) : ex a = a + min (-a) 1 := by
  rcases h.lt_or_eq with g | g
  · unfold ex; rw [if_neg (by linarith), abs_of_neg g]; ring
  · subst g; rw [ex_zero]; norm_num

theorem min_mono {p q : ℝ} (h : p ≤ q) : min p 1 ≤ min q 1 ∧ p - min p 1 ≤ q - min q 1 := by
  refine ⟨min_le_min_right 1 h, ?_⟩
  rcases le_total p 1 with a | a <;> rcases le_total q 1 with b | b
  · rw [min_eq_left a, min_eq_left b]; linarith
  · rw [min_eq_left a, min_eq_right b]; linarith
  · rw [min_eq_right a, min_eq_left b]; linarith
  · rw [min_eq_right a, min_eq_right b]; linarith

/-- same sign: `p, q ≥ 0` -/
theorem ns_same {s κ p q V : ℝ} (hs : 0 < s) (hp : 0 ≤ p) (hq : 0 ≤ q) (h : 1 + |p - q| ≤ κ)
    (hV : V = |(p - min p 1) - (q - min q 1)|) : ∃ t : ℝ, 0 ≤ t ∧ t ≤ max (min p 1) (min q 1) ∧
      s + |min p 1 - min q 1| / 2 - t * (1 - s) + (s - 1 / 2) * V ≤ s * κ - |p - q| / 2 := by
  have m := mul_le_mul_of_nonneg_left h hs.le
  have p0 : 0 ≤ min p 1 := le_min hp zero_le_one
  have q0 : 0 ≤ min q 1 := le_min hq zero_le_one
  refine ⟨|min p 1 - min q 1|, abs_nonneg _, ?_, ?_⟩
  · rw [abs_le]
    constructor <;> [have := le_max_right (min p 1) (min q 1); have := le_max_left (min p 1) (min q 1)] <;> linarith
  · rw [hV]
    rcases le_total p q with r | r
    · obtain ⟨a, b⟩ := min_mono r
      rw [abs_of_nonpos (by linarith : p - q ≤ 0)] at m ⊢
      rw [abs_of_nonpos (by linarith : min p 1 - min q 1 ≤ 0), abs_of_nonpos (by linarith : p - min p 1 - (q - min q 1) ≤ 0)]
      linarith
    · obtain ⟨a, b⟩ := min_mono r
      rw [abs_of_nonneg (by linarith : 0 ≤ p - q)] at m ⊢
      rw [abs_of_nonneg (by linarith : 0 ≤ min p 1 - min q 1), abs_of_nonneg (by linarith : 0 ≤ p - min p 1 - (q - min q 1))]
      linarith

/-- opposite signs: `p = |a|`, `q = |b|` -/
theorem ns_opp {s κ p q : ℝ} (hs : 0 < s) (hp : 0 ≤ p) (hq : 0 ≤ q) (h1 : 1 + p ≤ κ) (h2 : 1 + q ≤ κ) (h3 : p + q ≤ κ) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ max (min p 1) (min q 1) ∧
      s + |min p 1 - min q 1| / 2 - t * (1 - s) + (s - 1 / 2) * ((p - min p 1) + (q - min q 1)) ≤ s * κ - (p + q) / 2 := by
  have m1 := mul_le_mul_of_nonneg_left h1 hs.le
  have m2 := mul_le_mul_of_nonneg_left h2 hs.le
  have m3 := mul_le_mul_of_nonneg_left h3 hs.le
  refine ⟨max (min p 1) (min q 1), le_max_of_le_left (le_min hp zero_le_one), le_rfl, ?_⟩
  rcases le_total p q with r | r
  · obtain ⟨a, b⟩ := min_mono r
    rw [max_eq_right a, abs_of_nonpos (by linarith : min p 1 - min q 1 ≤ 0)]
    rcases le_total p 1 with x | x <;> rcases le_total q 1 with y | y
    · rw [min_eq_left x, min_eq_left y]; linarith
    · rw [min_eq_left x, min_eq_right y]; linarith
    · rw [min_eq_right x, min_eq_left y]; nlinarith
    · rw [min_eq_right x, min_eq_right y]; linarith
  · obtain ⟨a, b⟩ := min_mono r
    rw [max_eq_left a, abs_of_nonneg (by linarith : 0 ≤ min p 1 - min q 1)]
    rcases le_total p 1 with x | x <;> rcases le_total q 1 with y | y
    · rw [min_eq_left x, min_eq_left y]; linarith
    · rw [min_eq_left x, min_eq_right y]; nlinarith
    · rw [min_eq_right x, min_eq_left y]; linarith
    · rw [min_eq_right x, min_eq_right y]; linarith

/-- node inequality with the steep part kept -/
theorem node_strong (S : Sq) (a b : ℝ) : ∃ t : ℝ, 0 ≤ t ∧ t ≤ max (min |a| 1) (min |b| 1) ∧
    S.s + |min |a| 1 - min |b| 1| / 2 - t * (1 - S.s) + (S.s - 1 / 2) * |ex a - ex b| ≤ S.s * K S.c S.m a b - |a - b| / 2 := by
  have s0 := S.s_pos
  have k1 := K1 S.c_nonneg S.m_nonneg S.unit a b
  unfold ell at k1
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
  · rw [abs_of_nonneg ha, abs_of_nonneg hb] at k1 ⊢
    exact ns_same s0 ha hb (by linarith) (by rw [ex_pos ha, ex_pos hb])
  · have k2 := K2 S.c_nonneg S.m_nonneg S.unit (mul_nonpos_of_nonneg_of_nonpos ha hb)
    rw [abs_of_nonneg ha, abs_of_nonpos hb] at k1 k2 ⊢
    rw [abs_of_nonneg (by linarith : 0 ≤ a - b)] at k1 ⊢
    have g1 := le_abs_self (a - -b); have g2 := neg_abs_le (a - -b)
    have := ns_opp (κ := K S.c S.m a b) s0 ha (neg_nonneg.mpr hb) (by linarith) (by linarith) k2
    rw [ex_pos ha, ex_neg hb]
    have p1 : min a 1 ≤ a := min_le_left _ _
    have p2 : min (-b) 1 ≤ -b := min_le_left _ _
    rw [abs_of_nonneg (by linarith : 0 ≤ a - min a 1 - (b + min (-b) 1))]
    obtain ⟨t, t0, t1, ht⟩ := this
    exact ⟨t, t0, t1, by linarith⟩
  · have k2 := K2 S.c_nonneg S.m_nonneg S.unit (mul_nonpos_of_nonpos_of_nonneg ha hb)
    rw [abs_of_nonpos ha, abs_of_nonneg hb] at k1 k2 ⊢
    rw [abs_of_nonpos (by linarith : a - b ≤ 0)] at k1 ⊢
    have g1 := le_abs_self (-a - b); have g2 := neg_abs_le (-a - b)
    have := ns_opp (κ := K S.c S.m a b) s0 (neg_nonneg.mpr ha) hb (by linarith) (by linarith) k2
    rw [ex_neg ha, ex_pos hb]
    have p1 : min (-a) 1 ≤ -a := min_le_left _ _
    have p2 : min b 1 ≤ b := min_le_left _ _
    rw [abs_of_nonpos (by linarith : a + min (-a) 1 - (b - min b 1) ≤ 0)]
    obtain ⟨t, t0, t1, ht⟩ := this
    exact ⟨t, t0, t1, by linarith⟩
  · rw [abs_of_nonpos ha, abs_of_nonpos hb] at k1 ⊢
    have e : |a - b| = |-a - -b| := by rw [show -a - -b = -(a - b) by ring, abs_neg]
    rw [e] at k1 ⊢
    exact ns_same s0 (neg_nonneg.mpr ha) (neg_nonneg.mpr hb) (by linarith) (by
      rw [ex_neg ha, ex_neg hb, show -a - min (-a) 1 - (-b - min (-b) 1) = -(a + min (-a) 1 - (b + min (-b) 1)) by ring, abs_neg])

/-- all sides at least `1/2 + ρ` -/
def Ok (ρ : ℝ) (l : List Sq) : Prop := ∀ R ∈ l, 1 / 2 + ρ ≤ R.s
/-- one exception, at least `1/2 - ρ` -/
def One (ρ : ℝ) : List Sq → Prop
  | [] => False
  | S :: l => (1 / 2 - ρ ≤ S.s ∧ Ok ρ l) ∨ (1 / 2 + ρ ≤ S.s ∧ One ρ l)

theorem suffix_strong {L ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∀ (l : List Sq) (S : Sq), (∀ R ∈ S :: l, R.In L) → List.IsChain Before (S :: l) → ∀ a : ℝ,
    ∃ F M W : ℝ, 0 ≤ M ∧ M ≤ F + min |a| 1 / 2 ∧ min |a| 1 / 2 ≤ F ∧ M ≤ 1 ∧
      (Ok ρ (S :: l) → ρ * |ex a| ≤ W) ∧ (One ρ (S :: l) → -(ρ * |ex a|) ≤ W) ∧
      tot (S :: l) + F - M * defect (S :: l) + W ≤ L - S.x - a * (S.y - 1 / 2) + S.s * rho S.c S.m a / 2 := by
  intro l
  induction l with
  | nil =>
    intro S hS _ a
    have hin := hS S (by simp)
    obtain ⟨t, t0, t1, ht⟩ := node_strong S a 0
    have pa : 0 ≤ min |a| 1 := le_min (abs_nonneg a) zero_le_one
    have z : min |(0:ℝ)| 1 = 0 := by rw [abs_zero]; exact min_eq_left zero_le_one
    rw [z, max_eq_left pa] at t1
    rw [z, sub_zero, sub_zero, abs_of_nonneg pa, ex_zero, sub_zero] at ht
    refine ⟨min |a| 1 / 2, t, (S.s - 1 / 2) * |ex a|, t0, by linarith, le_rfl, t1.trans (min_le_right _ _), ?_, ?_, ?_⟩
    · intro h; exact mul_le_mul_of_nonneg_right (by linarith [h S (by simp)]) (abs_nonneg _)
    · intro h
      rcases h with h | h
      · have := mul_le_mul_of_nonneg_right (show -ρ ≤ S.s - 1 / 2 by linarith [h.1]) (abs_nonneg (ex a)); linarith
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
    obtain ⟨t, t0, t1, ht⟩ := node_strong S a b
    have g1 := le_abs_self (min |a| 1 - min |b| 1)
    have g2 := neg_abs_le (min |a| 1 - min |b| 1)
    have dnn : 0 ≤ defect (R :: l) := defect_nonneg (L := L) (fun Q hQ => hS Q (List.mem_cons_of_mem _ hQ))
    have sle := s_le_one hin
    -- triangle inequality for the steep parts
    have v1 : |ex a| ≤ |ex a - ex b| + |ex b| := by have := abs_add_le (ex a - ex b) (ex b); rwa [sub_add_cancel] at this
    have v2 : |ex a - ex b| ≤ |ex a| + |ex b| := abs_sub _ _
    have v0 := abs_nonneg (ex a - ex b)
    refine ⟨|min |a| 1 - min |b| 1| / 2 + F, max (max (min |a| 1) (min |b| 1)) M, (S.s - 1 / 2) * |ex a - ex b| + W,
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
        have v3 : |ex b| ≤ |ex a - ex b| + |ex a| := by
          have := abs_add_le (ex b - ex a) (ex a); rw [sub_add_cancel, abs_sub_comm] at this; exact this
        have h3 := mul_le_mul_of_nonneg_left v3 hρ
        linarith
    · have sh := shift hin (a - b)
      have e1 : tot (S :: R :: l) = S.s + tot (R :: l) := by simp [tot]
      have e2 : defect (S :: R :: l) = (1 - S.s) + defect (R :: l) := by simp [defect]
      rw [e1, e2]
      have k1 := mul_le_mul_of_nonneg_right (t1.trans (le_max_left _ M)) (show 0 ≤ 1 - S.s by linarith)
      have k2 := mul_le_mul_of_nonneg_right (le_max_right (max (min |a| 1) (min |b| 1)) M) dnn
      unfold K at ht
      nlinarith

theorem one_of_big {ρ : ℝ} (hρ : 0 ≤ ρ) : ∀ l : List Sq, l.Pairwise (fun S R => 1 < S.s + R.s) → (∀ R ∈ l, 1 / 2 - ρ ≤ R.s) →
    (∃ S ∈ l, S.s = 1 / 2 - ρ) → One ρ l := by
  intro l
  induction l with
  | nil => rintro - - ⟨S, hS, -⟩; simp at hS
  | cons S l ih =>
    intro g h e
    rw [List.pairwise_cons] at g
    by_cases q : S.s = 1 / 2 - ρ
    · left; exact ⟨q.ge, fun R hR => by linarith [g.1 R hR]⟩
    · right
      obtain ⟨Q, hQ, eQ⟩ := e
      rcases List.mem_cons.mp hQ with r | r
      · subst r; exact absurd eQ q
      · exact ⟨by linarith [g.1 Q r], ih g.2 (fun R hR => h R (List.mem_cons_of_mem _ hR)) ⟨Q, r, eQ⟩⟩

theorem exists_min : ∀ l : List Sq, l ≠ [] → ∃ S ∈ l, ∀ R ∈ l, S.s ≤ R.s := by
  intro l
  induction l with
  | nil => intro h; exact absurd rfl h
  | cons S l ih =>
    intro _
    by_cases e : l = []
    · subst e; exact ⟨S, by simp, by simp⟩
    · obtain ⟨Q, hQ, h⟩ := ih e
      rcases le_total S.s Q.s with r | r
      · exact ⟨S, by simp, fun R hR => by rcases List.mem_cons.mp hR with g | g; rw [g]; exact r.trans (h R g)⟩
      · exact ⟨Q, List.mem_cons_of_mem _ hQ, fun R hR => by rcases List.mem_cons.mp hR with g | g; rw [g]; exact r; exact h R g⟩

/-- **Lemma C (b), strong form.** -/
theorem chain_strong {L : ℝ} {l : List Sq} (hl : l ≠ []) (h : ∀ R ∈ l, R.In L) (g : l.Pairwise fun S R => 1 < S.s + R.s)
    (hc : List.IsChain Before l) : tot l ≤ L + max 0 (defect l - 1) := by
  obtain ⟨Q, hQ, hm⟩ := exists_min l hl
  obtain ⟨ρ, hρ, hcase⟩ : ∃ ρ : ℝ, 0 ≤ ρ ∧ (Ok ρ l ∨ One ρ l) := by
    rcases le_total (1 / 2) Q.s with r | r
    · exact ⟨0, le_rfl, Or.inl fun R hR => by linarith [hm R hR]⟩
    · exact ⟨1 / 2 - Q.s, by linarith, Or.inr (one_of_big (by linarith) l g (fun R hR => by linarith [hm R hR]) ⟨Q, hQ, by ring⟩)⟩
  obtain ⟨S, l, rfl⟩ := List.exists_cons_of_ne_nil hl
  obtain ⟨F, M, W, M0, M1, -, M2, W1, W2, hF⟩ := suffix_strong hρ l S h hc 0
  rw [ex_zero, abs_zero, mul_zero] at W1 W2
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

theorem good_list {L : ℝ} {l : List Sq} (hl : l ≠ []) (h : ∀ R ∈ l, R.In L) (g : l.Pairwise Good) (big : l.Pairwise fun S R => 1 < S.s + R.s) :
    tot l ≤ L + max 0 (defect l - 1) := by
  have t := (g.and big).imp (S := fun S R => Before S R ∨ Before R S) (fun {S R} k => k.1 k.2)
  obtain ⟨l', p, c⟩ := path_exists l t
  have sy : ∀ {S R : Sq}, 1 < S.s + R.s → 1 < R.s + S.s := fun h => by linarith
  have := chain_strong (L := L) (l := l') (fun e => hl (by subst e; exact List.nil_perm.mp p)) (fun R hR => h R (p.mem_iff.mp hR))
    ((p.pairwise_iff sy).mpr big) c
  rwa [perm_tot p, perm_defect p] at this

/-- **Theorem 6.** For `X ≤ n - 2` the total is at most `(X + n - 1)/2`, unless three of the squares have pairwise sums at most 1. -/
theorem triangle_list {L : ℝ} {l : List Sq} (hl : 2 ≤ l.length) (h : ∀ R ∈ l, R.In L) (g : l.Pairwise Good) (hL : L ≤ (l.length : ℝ) - 2) :
    tot l ≤ (L + l.length - 1) / 2 ∨
      ∃ S P Q : Sq, ∃ l' : List Sq, (S :: l').Perm l ∧ [P, Q].Sublist l' ∧ S.s ≤ P.s ∧ S.s ≤ Q.s ∧ S.s + P.s ≤ 1 ∧ S.s + Q.s ≤ 1 ∧ P.s + Q.s ≤ 1 := by
  have ne : l ≠ [] := by intro e; subst e; simp at hl
  have dl := defect_eq l
  by_cases big : l.Pairwise fun S R => 1 < S.s + R.s
  · left
    have := good_list ne h g big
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
    have b := good_list (L := L) ne' (fun R hR => h R (sub.subset hR)) (g.sublist sub) big'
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

/-- **Corollary, for every n.** `G_n(X) ≤ X + 1` for `n - 3 ≤ X ≤ n - 2`. -/
theorem plus_one {n : ℕ} (hn : 3 ≤ n) {X t : ℝ} (h1 : (n : ℝ) - 3 ≤ X) (h2 : X ≤ n - 2) (ht : Packs n X t) : t ≤ X + 1 := by
  obtain ⟨l, len, hin, g, rfl⟩ := to_list ht
  rcases triangle_list (L := X) (by omega) hin g (by rw [len]; exact h2) with q | ⟨S, P, Q, l', p, sPQ, -, -, a, b, c⟩
  · rw [len] at q; linarith
  · -- remove the two smaller ones of the triangle: the rest is covered by the strip theorem
    have g' : (S :: l').Pairwise Good := (p.pairwise_iff (fun {A B} (h : Good A B) => (fun k => (h (by linarith)).symm : Good B A))).mpr g
    have hin' : ∀ R ∈ S :: l', R.In X := fun R hR => hin R (p.mem_iff.mp hR)
    obtain ⟨l1, l2, rfl⟩ := List.append_of_mem (sPQ.subset (show P ∈ [P, Q] by simp))
    have sub : (l1 ++ l2).Sublist (l1 ++ P :: l2) := (List.sublist_cons_self P l2).append_left l1
    have len2 := p.length_eq
    rw [List.length_cons, List.length_append, List.length_cons, len] at len2
    have cast : ((l1 ++ l2).length : ℝ) = n - 2 := by
      have : (l1 ++ l2).length + 2 = n := by rw [List.length_append]; omega
      have := congrArg (Nat.cast (R := ℝ)) this
      push_cast at this ⊢; linarith
    have ne : l1 ++ l2 ≠ [] := by
      intro e
      have : (l1 ++ l2).length + 2 = n := by rw [List.length_append]; omega
      rw [e, List.length_nil] at this; omega
    have st := strip_list (l := l1 ++ l2) (L := X) ne (fun R hR => hin' R (List.mem_cons_of_mem _ (sub.subset hR)))
      ((g'.sublist (List.sublist_cons_self S _)).sublist sub) (by rw [cast]; linarith)
    have e := perm_tot p
    have e2 : tot (S :: (l1 ++ P :: l2)) = S.s + P.s + tot (l1 ++ l2) := by simp [tot]; ring
    linarith
end Stanley

#print axioms Stanley.chain_strong
#print axioms Stanley.triangle_list
#print axioms Stanley.plus_one
