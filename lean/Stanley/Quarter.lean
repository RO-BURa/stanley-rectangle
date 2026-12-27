/- The chain lemma with the factor 1/4. -/
import Stanley.Mid
namespace Stanley

/-- opposite slopes: only 1/4 is lost against `1 + p + q` -/
theorem K4 {c m : ℝ} (hc : 0 ≤ c) (hm : 0 ≤ m) (h : c ^ 2 + m ^ 2 = 1) {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    p + q + 3 / 4 ≤ K c m p (-q) ∧ p + q + 3 / 4 ≤ K c m (-p) q := by
  have aux : ∀ c m p q : ℝ, 0 ≤ c → 0 ≤ m → c ^ 2 + m ^ 2 = 1 → m ≤ c → 0 ≤ p → 0 ≤ q →
      p + q + 3 / 4 ≤ K c m p (-q) ∧ p + q + 3 / 4 ≤ K c m (-p) q := by
    intro c m p q hc hm h k hp hq
    have hu := u_ge hc hm h
    have c1 := c_le hc h
    have m1 : m ≤ 1 := k.trans c1
    have u2 : c + m ≤ 3 / 2 := by nlinarith [sq_nonneg (c - m)]
    have c0 : 0 < c := by linarith
    -- weights for the three linear bounds `A`, `B`, `C`
    have fin : ∀ κ p q : ℝ, 0 ≤ p → 0 ≤ q → c + p * (c + m) + q * c ≤ κ → (p + q) * (c + m) ≤ κ → c + m + p * m + q * c ≤ κ → p + q + 3 / 4 ≤ κ := by
      intro κ p q hp hq A B C
      rcases hm.lt_or_eq with m0 | m0
      · have w1 := mul_le_mul_of_nonneg_left A (mul_nonneg (sub_nonneg.mpr k) (show 0 ≤ c + m - 1 by linarith))
        have w2 := mul_le_mul_of_nonneg_left B (mul_nonneg c0.le (sub_nonneg.mpr c1))
        have w3 := mul_le_mul_of_nonneg_left C (mul_nonneg hm (show 0 ≤ c + m - 1 by linarith))
        have cm : 0 < c * m := mul_pos c0 m0
        have e0 : (c - m) * (c + m - 1) + c * (1 - c) + m * (c + m - 1) = c * m := by ring
        have e1 : (c - m) * (c + m - 1) * (c + p * (c + m) + q * c) + c * (1 - c) * ((p + q) * (c + m)) + m * (c + m - 1) * (c + m + p * m + q * c)
            = c * m * (p + q) + (c + m - 1) := by linear_combination (c + m - 1) * h
        have e2 : 3 / 4 * (c * m) ≤ c + m - 1 := by nlinarith
        have : c * m * (p + q + 3 / 4) ≤ c * m * κ := by nlinarith
        exact le_of_mul_le_mul_left this cm
      · subst m0
        have : c = 1 := by nlinarith
        subst this; linarith
    have r1 := rho1 c m p; have r2 := rho2 c m p
    have s2 := rho2 c m (-q); have s3 := rho3 c m (-q)
    have r1' := rho1 c m q; have r2' := rho2 c m q
    have s2' := rho2 c m (-p); have s3' := rho3 c m (-p)
    constructor
    · unfold K
      rw [show p - -q = p + q by ring, abs_of_nonneg (by linarith : 0 ≤ p + q)]
      exact fin _ p q hp hq (by linarith) (by linarith) (by linarith)
    · unfold K
      rw [show -p - q = -(p + q) by ring, abs_neg, abs_of_nonneg (by linarith : 0 ≤ p + q)]
      have := fin ((rho c m (-p) + rho c m q + (p + q) * (c + m)) / 2) q p hq hp (by linarith) (by linarith) (by linarith)
      linarith
  rcases le_total m c with k | k
  · exact aux c m p q hc hm h k hp hq
  · obtain ⟨a, b⟩ := aux m c p q hm hc (by linarith) k hp hq
    rw [← K_swap, neg_neg] at a
    rw [← K_swap, neg_neg] at b
    exact ⟨b, a⟩

namespace Q
theorem q0 : (0:ℝ) ≤ 1 / 4 := by norm_num
/-- the signed part of a slope beyond `[-1, 1]` -/
noncomputable def ex (a : ℝ) : ℝ := if 0 ≤ a then |a| - min |a| (1/4) else -(|a| - min |a| (1/4))

theorem ex_zero : ex 0 = 0 := by unfold ex; norm_num
theorem ex_pos {a : ℝ} (h : 0 ≤ a) : ex a = a - min a (1/4) := by unfold ex; rw [if_pos h, abs_of_nonneg h]
theorem ex_neg {a : ℝ} (h : a ≤ 0) : ex a = a + min (-a) (1/4) := by
  rcases h.lt_or_eq with g | g
  · unfold ex; rw [if_neg (by linarith), abs_of_neg g]; ring
  · subst g; rw [ex_zero]; norm_num

theorem min_mono {p q : ℝ} (h : p ≤ q) : min p (1/4) ≤ min q (1/4) ∧ p - min p (1/4) ≤ q - min q (1/4) := by
  refine ⟨min_le_min_right _ h, ?_⟩
  rcases le_total p (1/4) with a | a <;> rcases le_total q (1/4) with b | b
  · rw [min_eq_left a, min_eq_left b]; linarith
  · rw [min_eq_left a, min_eq_right b]; linarith
  · rw [min_eq_right a, min_eq_left b]; linarith
  · rw [min_eq_right a, min_eq_right b]; linarith

/-- same sign: `p, q ≥ 0` -/
theorem ns_same {s κ p q V : ℝ} (hs : 0 < s) (hp : 0 ≤ p) (hq : 0 ≤ q) (h : 1 + |p - q| ≤ κ)
    (hV : V = |(p - min p (1/4)) - (q - min q (1/4))|) : ∃ t : ℝ, 0 ≤ t ∧ t ≤ max (min p (1/4)) (min q (1/4)) ∧
      s + |min p (1/4) - min q (1/4)| / 2 - t * (1 - s) + (s - 1 / 2) * V ≤ s * κ - |p - q| / 2 := by
  have m := mul_le_mul_of_nonneg_left h hs.le
  have p0 : 0 ≤ min p (1/4) := le_min hp q0
  have q0 : 0 ≤ min q (1/4) := le_min hq q0
  refine ⟨|min p (1/4) - min q (1/4)|, abs_nonneg _, ?_, ?_⟩
  · rw [abs_le]
    constructor <;> [have := le_max_right (min p (1/4)) (min q (1/4)); have := le_max_left (min p (1/4)) (min q (1/4))] <;> linarith
  · rw [hV]
    rcases le_total p q with r | r
    · obtain ⟨a, b⟩ := min_mono r
      rw [abs_of_nonpos (by linarith : p - q ≤ 0)] at m ⊢
      rw [abs_of_nonpos (by linarith : min p (1/4) - min q (1/4) ≤ 0), abs_of_nonpos (by linarith : p - min p (1/4) - (q - min q (1/4)) ≤ 0)]
      linarith
    · obtain ⟨a, b⟩ := min_mono r
      rw [abs_of_nonneg (by linarith : 0 ≤ p - q)] at m ⊢
      rw [abs_of_nonneg (by linarith : 0 ≤ min p (1/4) - min q (1/4)), abs_of_nonneg (by linarith : 0 ≤ p - min p (1/4) - (q - min q (1/4)))]
      linarith

/-- opposite signs: `p = |a|`, `q = |b|` -/
theorem ns_opp {s κ p q : ℝ} (hs : 0 < s) (hp : 0 ≤ p) (hq : 0 ≤ q) (h1 : 1 + p ≤ κ) (h2 : 1 + q ≤ κ) (h3 : p + q + 3 / 4 ≤ κ) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ max (min p (1/4)) (min q (1/4)) ∧
      s + |min p (1/4) - min q (1/4)| / 2 - t * (1 - s) + (s - 1 / 2) * ((p - min p (1/4)) + (q - min q (1/4))) ≤ s * κ - (p + q) / 2 := by
  have m1 := mul_le_mul_of_nonneg_left h1 hs.le
  have m2 := mul_le_mul_of_nonneg_left h2 hs.le
  have m3 := mul_le_mul_of_nonneg_left h3 hs.le
  refine ⟨max (min p (1/4)) (min q (1/4)), le_max_of_le_left (le_min hp q0), le_rfl, ?_⟩
  rcases le_total p q with r | r
  · obtain ⟨a, b⟩ := min_mono r
    rw [max_eq_right a, abs_of_nonpos (by linarith : min p (1/4) - min q (1/4) ≤ 0)]
    rcases le_total p (1/4) with x | x <;> rcases le_total q (1/4) with y | y
    · rw [min_eq_left x, min_eq_left y]; linarith
    · rw [min_eq_left x, min_eq_right y]; linarith
    · rw [min_eq_right x, min_eq_left y]; nlinarith
    · rw [min_eq_right x, min_eq_right y]; linarith
  · obtain ⟨a, b⟩ := min_mono r
    rw [max_eq_left a, abs_of_nonneg (by linarith : 0 ≤ min p (1/4) - min q (1/4))]
    rcases le_total p (1/4) with x | x <;> rcases le_total q (1/4) with y | y
    · rw [min_eq_left x, min_eq_left y]; linarith
    · rw [min_eq_left x, min_eq_right y]; nlinarith
    · rw [min_eq_right x, min_eq_left y]; linarith
    · rw [min_eq_right x, min_eq_right y]; linarith

/-- node inequality with the steep part kept -/
theorem node_strong (S : Sq) (a b : ℝ) : ∃ t : ℝ, 0 ≤ t ∧ t ≤ max (min |a| (1/4)) (min |b| (1/4)) ∧
    S.s + |min |a| (1/4) - min |b| (1/4)| / 2 - t * (1 - S.s) + (S.s - 1 / 2) * |ex a - ex b| ≤ S.s * K S.c S.m a b - |a - b| / 2 := by
  have s0 := S.s_pos
  have k1 := K1 S.c_nonneg S.m_nonneg S.unit a b
  unfold ell at k1
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
  · rw [abs_of_nonneg ha, abs_of_nonneg hb] at k1 ⊢
    exact ns_same s0 ha hb (by linarith) (by rw [ex_pos ha, ex_pos hb])
  · have k2 := (K4 S.c_nonneg S.m_nonneg S.unit ha (neg_nonneg.mpr hb)).1
    rw [neg_neg] at k2
    rw [abs_of_nonneg ha, abs_of_nonpos hb] at k1 ⊢
    rw [abs_of_nonneg (by linarith : 0 ≤ a - b)] at k1 ⊢
    have g1 := le_abs_self (a - -b); have g2 := neg_abs_le (a - -b)
    have := ns_opp (κ := K S.c S.m a b) s0 ha (neg_nonneg.mpr hb) (by linarith) (by linarith) k2
    rw [ex_pos ha, ex_neg hb]
    have p1 : min a (1/4) ≤ a := min_le_left _ _
    have p2 : min (-b) (1/4) ≤ -b := min_le_left _ _
    rw [abs_of_nonneg (by linarith : 0 ≤ a - min a (1/4) - (b + min (-b) (1/4)))]
    obtain ⟨t, t0, t1, ht⟩ := this
    exact ⟨t, t0, t1, by linarith⟩
  · have k2 := (K4 S.c_nonneg S.m_nonneg S.unit (neg_nonneg.mpr ha) hb).2
    rw [neg_neg] at k2
    rw [abs_of_nonpos ha, abs_of_nonneg hb] at k1 ⊢
    rw [abs_of_nonpos (by linarith : a - b ≤ 0)] at k1 ⊢
    have g1 := le_abs_self (-a - b); have g2 := neg_abs_le (-a - b)
    have := ns_opp (κ := K S.c S.m a b) s0 (neg_nonneg.mpr ha) hb (by linarith) (by linarith) k2
    rw [ex_neg ha, ex_pos hb]
    have p1 : min (-a) (1/4) ≤ -a := min_le_left _ _
    have p2 : min b (1/4) ≤ b := min_le_left _ _
    rw [abs_of_nonpos (by linarith : a + min (-a) (1/4) - (b - min b (1/4)) ≤ 0)]
    obtain ⟨t, t0, t1, ht⟩ := this
    exact ⟨t, t0, t1, by linarith⟩
  · rw [abs_of_nonpos ha, abs_of_nonpos hb] at k1 ⊢
    have e : |a - b| = |-a - -b| := by rw [show -a - -b = -(a - b) by ring, abs_neg]
    rw [e] at k1 ⊢
    exact ns_same s0 (neg_nonneg.mpr ha) (neg_nonneg.mpr hb) (by linarith) (by
      rw [ex_neg ha, ex_neg hb, show -a - min (-a) (1/4) - (-b - min (-b) (1/4)) = -(a + min (-a) (1/4) - (b + min (-b) (1/4))) by ring, abs_neg])

theorem suffix_strong {L ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∀ (l : List Sq) (S : Sq), (∀ R ∈ S :: l, R.In L) → List.IsChain Before (S :: l) → ∀ a : ℝ,
    ∃ F M W : ℝ, 0 ≤ M ∧ M ≤ F + min |a| (1/4) / 2 ∧ min |a| (1/4) / 2 ≤ F ∧ M ≤ 1 / 4 ∧
      (Ok ρ (S :: l) → ρ * |ex a| ≤ W) ∧ (One ρ (S :: l) → -(ρ * |ex a|) ≤ W) ∧
      tot (S :: l) + F - M * defect (S :: l) + W ≤ L - S.x - a * (S.y - 1 / 2) + S.s * rho S.c S.m a / 2 := by
  intro l
  induction l with
  | nil =>
    intro S hS _ a
    have hin := hS S (by simp)
    obtain ⟨t, t0, t1, ht⟩ := node_strong S a 0
    have pa : 0 ≤ min |a| (1/4) := le_min (abs_nonneg a) q0
    have z : min |(0:ℝ)| (1/4) = 0 := by rw [abs_zero]; exact min_eq_left q0
    rw [z, max_eq_left pa] at t1
    rw [z, sub_zero, sub_zero, abs_of_nonneg pa, ex_zero, sub_zero] at ht
    refine ⟨min |a| (1/4) / 2, t, (S.s - 1 / 2) * |ex a|, t0, by linarith, le_rfl, t1.trans (min_le_right _ _), ?_, ?_, ?_⟩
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
    have g1 := le_abs_self (min |a| (1/4) - min |b| (1/4))
    have g2 := neg_abs_le (min |a| (1/4) - min |b| (1/4))
    have dnn : 0 ≤ defect (R :: l) := defect_nonneg (L := L) (fun Q hQ => hS Q (List.mem_cons_of_mem _ hQ))
    have sle := s_le_one hin
    -- triangle inequality for the steep parts
    have v1 : |ex a| ≤ |ex a - ex b| + |ex b| := by have := abs_add_le (ex a - ex b) (ex b); rwa [sub_add_cancel] at this
    have v2 : |ex a - ex b| ≤ |ex a| + |ex b| := abs_sub _ _
    have v0 := abs_nonneg (ex a - ex b)
    refine ⟨|min |a| (1/4) - min |b| (1/4)| / 2 + F, max (max (min |a| (1/4)) (min |b| (1/4))) M, (S.s - 1 / 2) * |ex a - ex b| + W,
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
      have k2 := mul_le_mul_of_nonneg_right (le_max_right (max (min |a| (1/4)) (min |b| (1/4))) M) dnn
      unfold K at ht
      nlinarith

/-- **The chain lemma with the factor 1/4.** -/
theorem chain_strong {L : ℝ} {l : List Sq} (hl : l ≠ []) (h : ∀ R ∈ l, R.In L) (g : l.Pairwise fun S R => 1 < S.s + R.s)
    (hc : List.IsChain Before l) : tot l ≤ L + max 0 (defect l - 1) / 4 := by
  obtain ⟨Q, hQ, hm⟩ := exists_min l hl
  obtain ⟨ρ, hρ, hcase⟩ : ∃ ρ : ℝ, 0 ≤ ρ ∧ (Ok ρ l ∨ One ρ l) := by
    rcases le_total (1 / 2) Q.s with r | r
    · exact ⟨0, le_rfl, Or.inl fun R hR => by linarith [hm R hR]⟩
    · exact ⟨1 / 2 - Q.s, by linarith, Or.inr (one_of_big (by linarith) l g (fun R hR => by linarith [hm R hR]) ⟨Q, hQ, by ring⟩)⟩
  obtain ⟨S, l, rfl⟩ := List.exists_cons_of_ne_nil hl
  obtain ⟨F, M, W, M0, M1, -, M2, W1, W2, hF⟩ := suffix_strong hρ l S h hc 0
  rw [ex_zero, abs_zero, mul_zero] at W1 W2
  rw [neg_zero] at W2
  have z : min |(0:ℝ)| (1/4) = 0 := by rw [abs_zero]; exact min_eq_left q0
  rw [z] at M1
  have W0 : 0 ≤ W := hcase.elim W1 W2
  have := (h S (by simp)).left
  rw [rho_zero] at hF
  have d := defect_nonneg h
  rcases le_total (defect (S :: l)) 1 with r | r
  · rw [max_eq_left (by linarith)]; nlinarith
  · rw [max_eq_right (by linarith)]; nlinarith

theorem good_list {L : ℝ} {l : List Sq} (hl : l ≠ []) (h : ∀ R ∈ l, R.In L) (g : l.Pairwise Good) (big : l.Pairwise fun S R => 1 < S.s + R.s) :
    tot l ≤ L + max 0 (defect l - 1) / 4 := by
  have t := (g.and big).imp (S := fun S R => Before S R ∨ Before R S) (fun {S R} k => k.1 k.2)
  obtain ⟨l', p, c⟩ := path_exists l t
  have sy : ∀ {S R : Sq}, 1 < S.s + R.s → 1 < R.s + S.s := fun h => by linarith
  have := chain_strong (L := L) (l := l') (fun e => hl (by subst e; exact List.nil_perm.mp p)) (fun R hR => h R (p.mem_iff.mp hR))
    ((p.pairwise_iff sy).mpr big) c
  rwa [perm_tot p, perm_defect p] at this

end Q

/-- `X + 2/3` holds for `X ≥ n - 17/6`, unless three of the squares have pairwise sums at most 1 -/
theorem triangle_quarter {L : ℝ} {l : List Sq} (hl : 2 ≤ l.length) (h : ∀ R ∈ l, R.In L) (g : l.Pairwise Good) (hL : (l.length : ℝ) - 17 / 6 ≤ L) :
    tot l ≤ L + 2 / 3 ∨
      ∃ S P Q : Sq, ∃ l' : List Sq, (S :: l').Perm l ∧ [P, Q].Sublist l' ∧ S.s + P.s ≤ 1 ∧ S.s + Q.s ≤ 1 ∧ P.s + Q.s ≤ 1 := by
  have ne : l ≠ [] := by intro e; subst e; simp at hl
  have dl := defect_eq l
  by_cases big : l.Pairwise fun S R => 1 < S.s + R.s
  · left
    have := Q.good_list ne h g big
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
    have b := Q.good_list (L := L) ne' (fun R hR => h R (sub.subset hR)) (g.sublist sub) big'
    have d := defect_eq (l1 ++ l2)
    have e := perm_tot p
    have e2 : tot (S :: (l1 ++ l2)) = S.s + tot (l1 ++ l2) := by simp [tot]
    have lr : ((l1 ++ S :: l2).length : ℝ) = (l1 ++ l2).length + 1 := by rw [← len]; push_cast; ring
    rw [lr] at hL
    rcases le_total (defect (l1 ++ l2) - 1) 0 with r | r
    · rw [max_eq_left r] at b; linarith
    · rw [max_eq_right r] at b; linarith
  · right
    rw [List.pairwise_iff_forall_sublist] at big'
    push Not at big'
    obtain ⟨P, Q, sPQ, hPQ⟩ := big'
    have mP : P ∈ l1 ++ S :: l2 := sub.subset (sPQ.subset (by simp))
    have mQ : Q ∈ l1 ++ S :: l2 := sub.subset (sPQ.subset (by simp))
    exact ⟨S, P, Q, l1 ++ l2, p, sPQ, by linarith [hm Q mQ], by linarith [hm P mP], hPQ⟩
end Stanley
