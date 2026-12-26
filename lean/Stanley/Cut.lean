/- A square of side at least 5/6 acts as a wall: the other squares stay away from an interval of length `2 o - 1` on the x-axis. -/
import Stanley.Strong
namespace Stanley

noncomputable def psi (q : ℝ) : ℝ := q ^ 2 / (1 + q)

theorem psi_nonneg {q : ℝ} (h : 0 ≤ q) : 0 ≤ psi q := by unfold psi; positivity

/-- how far a square can lean over an edge -/
theorem lean_over (S : Sq) {q : ℝ} (hq : 0 ≤ q) :
    S.s * psi q ≤ S.s * (rho S.c S.m q - (S.c + S.m)) / 2 + q * S.h ∧ S.s * psi q ≤ S.s * (rho S.c S.m (-q) - (S.c + S.m)) / 2 + q * S.h := by
  have key : ∀ c m : ℝ, 0 ≤ c → 0 ≤ m → c ^ 2 + m ^ 2 = 1 → psi q ≤ (rho c m q - (c + m)) / 2 + q * (c + m) / 2 := by
    intro c m hc hm h
    have hu := u_ge hc hm h
    have r1 := rho1 c m q; have r2 := rho2 c m q
    unfold psi
    rw [div_le_iff₀ (by linarith)]
    rcases le_total (q / (1 + q)) m with g | g
    · rw [div_le_iff₀ (by linarith)] at g
      have := mul_le_mul_of_nonneg_left g hq
      have : (q * m) * (1 + q) ≤ ((rho c m q - (c + m)) / 2 + q * (c + m) / 2) * (1 + q) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      nlinarith
    · rw [le_div_iff₀ (by linarith)] at g
      have a1 := mul_le_mul_of_nonneg_left hu hq
      have : (q - m) * (1 + q) ≤ ((rho c m q - (c + m)) / 2 + q * (c + m) / 2) * (1 + q) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      nlinarith
  constructor
  · have := mul_le_mul_of_nonneg_left (key S.c S.m S.c_nonneg S.m_nonneg S.unit) S.s_pos.le
    unfold Sq.h; linarith
  · have := mul_le_mul_of_nonneg_left (key S.m S.c S.m_nonneg S.c_nonneg (by linarith [S.unit])) S.s_pos.le
    have e : rho S.m S.c q = rho S.c S.m (-q) := by have := rho_swap S.c S.m (-q); rwa [neg_neg] at this
    rw [e] at this
    unfold Sq.h; linarith

/-- the form of a loss: `g` the free height on that side, `p` and `p'` the two legs -/
def Leg (g p p' s r : ℝ) : Prop := ∃ q : ℝ, 0 ≤ q ∧ r ≤ q * (g + p) - s * psi q ∧ r ≤ p' + q * g - s * psi q

/-- the loss of `O` against a square on its right -/
theorem leg_right {O S : Sq} {L : ℝ} (iS : S.In L) (h : Before O S) :
    Leg (O.y - O.h) (O.s * O.m) (O.s * O.c) S.s (O.h - (S.x - S.h - O.x)) ∨
    Leg (1 - O.y - O.h) (O.s * O.c) (O.s * O.m) S.s (O.h - (S.x - S.h - O.x)) := by
  obtain ⟨z, hz⟩ := h
  have o0 := O.s_pos.le
  have hb := iS.bot; have ht := iS.top
  rcases le_total z 0 with g | g
  · left
    have q0 := neg_nonneg.mpr g
    have k := (lean_over S q0).2
    rw [neg_neg] at k
    have p := mul_le_mul_of_nonneg_left hb q0
    have r2 := mul_le_mul_of_nonneg_left (rho2 O.c O.m z) o0
    have r3 := mul_le_mul_of_nonneg_left (rho3 O.c O.m z) o0
    refine ⟨-z, q0, ?_, ?_⟩ <;> unfold Sq.h at * <;> linarith
  · right
    have k := (lean_over S g).1
    have p := mul_le_mul_of_nonneg_left ht g
    have r2 := mul_le_mul_of_nonneg_left (rho2 O.c O.m z) o0
    have r1 := mul_le_mul_of_nonneg_left (rho1 O.c O.m z) o0
    refine ⟨z, g, ?_, ?_⟩ <;> unfold Sq.h at * <;> linarith

theorem leg_left {O S : Sq} {L : ℝ} (iS : S.In L) (h : Before S O) :
    Leg (O.y - O.h) (O.s * O.c) (O.s * O.m) S.s (O.h - (O.x - (S.x + S.h))) ∨
    Leg (1 - O.y - O.h) (O.s * O.m) (O.s * O.c) S.s (O.h - (O.x - (S.x + S.h))) := by
  have k := leg_right (In.fx iS) (h.fx L)
  have e1 : ∀ Q : Sq, (Q.fx L).h = Q.h := by intro Q; unfold Sq.h Sq.fx; simp only; ring
  rw [e1, e1] at k
  simp only [Sq.fx] at k
  rw [show O.h - (L - S.x - S.h - (L - O.x)) = O.h - (O.x - (S.x + S.h)) by ring] at k
  exact k

theorem psi_diff {k q : ℝ} (hk : 0 ≤ k) (hq : q ≤ k) (h0 : 0 ≤ q) (h4 : k ≤ 1 / 4) : psi k - psi q ≤ (k - q) * (5 / 8) := by
  unfold psi
  rw [div_sub_div _ _ (by linarith) (by linarith), div_le_iff₀ (by positivity)]
  have : k + q + k * q ≤ 5 / 8 := by nlinarith
  have a := mul_le_mul_of_nonneg_left this (sub_nonneg.mpr hq)
  have b : 0 ≤ (k - q) * (5 / 8) * (k + q + k * q) := by
    have := sub_nonneg.mpr hq; positivity
  nlinarith

theorem psi_far {q : ℝ} (h : 1 / 2 ≤ q) : (q - 1 / 2) / 2 + 1 / 20 ≤ psi q := by
  unfold psi; rw [le_div_iff₀ (by linarith)]; nlinarith [sq_nonneg (10 * q - 3)]

theorem psi_small {k : ℝ} (hk : 0 ≤ k) (h4 : k ≤ 1 / 4) : psi k ≤ 1 / 20 := by
  unfold psi; rw [div_le_iff₀ (by linarith)]; nlinarith

theorem psi_mono {p q : ℝ} (h0 : 0 ≤ p) (h : p ≤ q) : psi p ≤ psi q := by
  unfold psi; rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ p + q + p * q by have := h0.trans h; positivity)]

/-- the flat side -/
theorem leg_flat {g P Q k s r : ℝ} (hs : 1 / 3 ≤ s) (hs1 : s ≤ 1) (g0 : 0 ≤ g) (g1 : g ≤ 1 / 6) (k0 : 0 ≤ k) (k1 : k ≤ 1 / 4)
    (hP : 5 / 8 ≤ P) (e : Q = k * P) (h : Leg g P Q s r) : r ≤ Q - s * psi k + g / 2 := by
  obtain ⟨q, q0, h1, h2⟩ := h
  rcases le_total q k with a | a
  · have d := mul_le_mul_of_nonneg_left (psi_diff k0 a q0 k1) (show 0 ≤ s by linarith)
    have d2 : s * ((k - q) * (5 / 8)) ≤ 1 * ((k - q) * (5 / 8)) := mul_le_mul_of_nonneg_right hs1 (by have := sub_nonneg.mpr a; positivity)
    have d3 := mul_le_mul_of_nonneg_left hP (sub_nonneg.mpr a)
    have d4 := mul_le_mul_of_nonneg_right (show q ≤ 1 / 2 by linarith) g0
    rw [e]; linarith
  · rcases le_total q (1 / 2) with b | b
    · have d := mul_le_mul_of_nonneg_left (psi_mono k0 a) (show 0 ≤ s by linarith)
      have d4 := mul_le_mul_of_nonneg_right b g0
      linarith
    · have f := psi_far b
      have f2 := psi_small k0 k1
      have d := mul_le_mul_of_nonneg_left (show (q - 1 / 2) / 2 ≤ psi q - psi k by linarith) (show 0 ≤ s by linarith)
      have d2 := mul_le_mul_of_nonneg_left (show g ≤ s / 2 by linarith) (sub_nonneg.mpr b)
      linarith

/-- the steep side -/
theorem leg_steep {g P Q s r : ℝ} (hs : 0 ≤ s) (h0 : 0 ≤ g + Q) (hg : g + Q ≤ s / 2) (h : Leg g Q P s r) : r ≤ (g + Q) / 2 := by
  obtain ⟨q, q0, h1, -⟩ := h
  rcases le_total q (1 / 2) with b | b
  · have := mul_le_mul_of_nonneg_right b h0
    have := mul_nonneg hs (psi_nonneg q0)
    linarith
  · have f := psi_far b
    have d := mul_le_mul_of_nonneg_left (show (q - 1 / 2) / 2 ≤ psi q by linarith) hs
    have d2 := mul_le_mul_of_nonneg_left hg (sub_nonneg.mpr b)
    linarith

/-- numbers for a big square, `m ≤ c` -/
theorem big_nums {o c m : ℝ} (ho : 5 / 6 ≤ o) (ho1 : o ≤ 1) (hc : 0 ≤ c) (hm : 0 ≤ m) (h : c ^ 2 + m ^ 2 = 1) (k : m ≤ c) (hu : o * (c + m) ≤ 1) :
    0 < c ∧ m / c ≤ 1 / 4 ∧ 97 / 100 ≤ c ∧ m ≤ 23 / 100 ∧ psi (m / c) ≤ 1 - o ∧ 2 * o * (1 - c) ≤ psi (m / c) := by
  have u1 := u_ge hc hm h
  have u2 : c + m ≤ 6 / 5 := by nlinarith
  have m1 : m ≤ 23 / 100 := by
    by_contra q; rw [not_le] at q
    have : c ≤ 6 / 5 - m := by linarith
    have : c ^ 2 ≤ (6 / 5 - m) ^ 2 := by nlinarith
    nlinarith
  have c1 : 97 / 100 ≤ c := by nlinarith
  have c2 := c_le hc h
  have c0 : 0 < c := by linarith
  have e : psi (m / c) = m ^ 2 / (c * (c + m)) := by unfold psi; field_simp
  refine ⟨c0, by rw [div_le_iff₀ c0]; linarith, c1, m1, ?_, ?_⟩
  · rw [e, div_le_iff₀ (by positivity)]
    have : (1 - o) * (c * (c + m)) ≥ c * (c + m - 1) := by nlinarith
    nlinarith
  · rw [e, le_div_iff₀ (by positivity)]
    have a : o * (c + m) * (2 * (1 - c) * c) ≤ 1 * (2 * (1 - c) * c) := mul_le_mul_of_nonneg_right hu (by have := sub_nonneg.mpr c2; positivity)
    nlinarith [mul_nonneg (sub_nonneg.mpr c2) (sub_nonneg.mpr c2)]

/-- the two losses of a big square, `m ≤ c`; `f` flat, `t` steep -/
theorem cut_nums {o c m g g' s s' r r' : ℝ} (ho : 5 / 6 ≤ o) (ho1 : o ≤ 1) (hc : 0 ≤ c) (hm : 0 ≤ m) (h : c ^ 2 + m ^ 2 = 1) (k : m ≤ c)
    (g0 : 0 ≤ g) (g0' : 0 ≤ g') (hg : g + g' = 1 - o * (c + m)) (hs : 4 / 3 - o ≤ s) (hs1 : s ≤ 1) (hs' : 4 / 3 - o ≤ s') (hs1' : s' ≤ 1)
    (hl : Leg g (o * c) (o * m) s r ∨ Leg g' (o * m) (o * c) s r)
    (hr : Leg g (o * m) (o * c) s' r' ∨ Leg g' (o * c) (o * m) s' r') :
    r ≤ o * (c + m) - (2 * o - 1) ∧ r' ≤ o * (c + m) - (2 * o - 1) ∧
      r + r' ≤ o * (c + m) - (2 * o - 1) + max 0 (1 - s - s') * (1 - o) := by
  have hu : o * (c + m) ≤ 1 := by linarith
  obtain ⟨c0, k1, c1, m1, ps1, ps2⟩ := big_nums ho ho1 hc hm h k hu
  have c2 := c_le hc h
  have k0 : 0 ≤ m / c := by positivity
  have om : o * m = m / c * (o * c) := by field_simp
  have P1 : 5 / 8 ≤ o * c := by nlinarith
  have om0 : 0 ≤ o * m := by positivity
  have mc : 4 * (1 - c) ≤ m := by nlinarith
  have omc := mul_le_mul_of_nonneg_left mc (show 0 ≤ o by linarith)
  have oc : 1 - o * c ≤ (4 / 3 - o) / 2 := by nlinarith
  have p0 := psi_nonneg k0
  have flat : ∀ {g s r : ℝ}, 0 ≤ g → g ≤ 1 / 6 → 4 / 3 - o ≤ s → s ≤ 1 → Leg g (o * c) (o * m) s r → r ≤ o * m - s * psi (m / c) + g / 2 :=
    fun a b d e f => leg_flat (by linarith) e a b k0 k1 P1 om f
  have steep : ∀ {g s r : ℝ}, 0 ≤ g → g ≤ 1 - o * (c + m) → 4 / 3 - o ≤ s → Leg g (o * m) (o * c) s r → r ≤ (g + o * m) / 2 :=
    fun a b d f => leg_steep (by linarith) (by linarith) (by nlinarith) f
  have G6 : 1 - o * (c + m) ≤ 1 / 6 := by nlinarith [u_ge hc hm h]
  have ex0 : 0 ≤ max 0 (1 - s - s') * (1 - o) := mul_nonneg (le_max_left _ _) (by linarith)
  have s0 : 0 ≤ s * psi (m / c) := mul_nonneg (by linarith) p0
  have s0' : 0 ≤ s' * psi (m / c) := mul_nonneg (by linarith) p0
  rcases hl with hl | hl <;> rcases hr with hr | hr
  · have a := flat g0 (by linarith) hs hs1 hl
    have b := steep g0 (by linarith) hs' hr
    refine ⟨by linarith, by linarith, by linarith⟩
  · have a := flat g0 (by linarith) hs hs1 hl
    have b := flat g0' (by linarith) hs' hs1' hr
    refine ⟨by linarith, by linarith, ?_⟩
    have main : psi (m / c) ≤ (s + s') * psi (m / c) + max 0 (1 - s - s') * (1 - o) := by
      rcases le_total 0 (1 - s - s') with x | x
      · rw [max_eq_right x]; have := mul_le_mul_of_nonneg_left ps1 x; linarith
      · have := mul_nonneg (show 0 ≤ s + s' - 1 by linarith) p0; linarith
    linarith
  · have a := steep g0' (by linarith) hs hl
    have b := steep g0 (by linarith) hs' hr
    refine ⟨by linarith, by linarith, by linarith⟩
  · have a := steep g0' (by linarith) hs hl
    have b := flat g0' (by linarith) hs' hs1' hr
    refine ⟨by linarith, by linarith, by linarith⟩

/-- **Cut lemma.** `S` on the left and `R` on the right of a big square `O`. -/
theorem cut {O S R : Sq} {L : ℝ} (iO : O.In L) (iS : S.In L) (iR : R.In L) (ho : 5 / 6 ≤ O.s) (hS : 4 / 3 - O.s ≤ S.s) (hR : 4 / 3 - O.s ≤ R.s)
    (h1 : Before S O) (h2 : Before O R) :
    S.x + S.h + (2 * O.s - 1) ≤ O.x + O.h ∧ O.x - O.h + (2 * O.s - 1) ≤ R.x - R.h ∧
      S.x + S.h + (2 * O.s - 1 - max 0 (1 - S.s - R.s) * (1 - O.s)) ≤ R.x - R.h := by
  have o1 := s_le_one iO; have s1 := s_le_one iS; have r1 := s_le_one iR
  have b := iO.bot; have t := iO.top
  have hh : 2 * O.h = O.s * (O.c + O.m) := by unfold Sq.h; ring
  have g0 : 0 ≤ O.y - O.h := by unfold Sq.h; linarith
  have g1 : 0 ≤ 1 - O.y - O.h := by unfold Sq.h; linarith
  have l := leg_left iS h1
  have r := leg_right iR h2
  rcases le_total O.m O.c with k | k
  · obtain ⟨a1, a2, a3⟩ := cut_nums ho o1 O.c_nonneg O.m_nonneg O.unit k g0 g1 (by linarith) hS s1 hR r1 l r
    exact ⟨by linarith, by linarith, by linarith⟩
  · obtain ⟨a1, a2, a3⟩ := cut_nums (c := O.m) (m := O.c) ho o1 O.m_nonneg O.c_nonneg (by linarith [O.unit]) k g1 g0 (by linarith) hS s1 hR r1 l.symm r.symm
    exact ⟨by linarith, by linarith, by linarith⟩

theorem cut_left {O S : Sq} {L : ℝ} (iO : O.In L) (iS : S.In L) (ho : 5 / 6 ≤ O.s) (hS : 4 / 3 - O.s ≤ S.s) (h1 : Before S O) :
    S.x + S.h + (2 * O.s - 1) ≤ O.x + O.h := by
  -- use a mirror image of `S` as the partner
  have o1 := s_le_one iO; have s1 := s_le_one iS
  have b := iO.bot; have t := iO.top
  have hh : 2 * O.h = O.s * (O.c + O.m) := by unfold Sq.h; ring
  have g0 : 0 ≤ O.y - O.h := by unfold Sq.h; linarith
  have g1 : 0 ≤ 1 - O.y - O.h := by unfold Sq.h; linarith
  have l := leg_left iS h1
  have triv : ∀ g p p' : ℝ, 0 ≤ p' → Leg g p p' S.s 0 := fun g p p' h => ⟨0, le_rfl, by unfold psi; simp, by unfold psi; simpa using h⟩
  have c0 := mul_nonneg O.s_pos.le O.c_nonneg
  have m0 := mul_nonneg O.s_pos.le O.m_nonneg
  rcases le_total O.m O.c with k | k
  · have := (cut_nums (r' := 0) ho o1 O.c_nonneg O.m_nonneg O.unit k g0 g1 (by linarith) hS s1 hS s1 l (Or.inl (triv _ _ _ c0))).1
    linarith
  · have := (cut_nums (r' := 0) (c := O.m) (m := O.c) ho o1 O.m_nonneg O.c_nonneg (by linarith [O.unit]) k g1 g0 (by linarith) hS s1 hS s1 l.symm (Or.inl (triv _ _ _ m0))).1
    linarith

theorem cut_right {O R : Sq} {L : ℝ} (iO : O.In L) (iR : R.In L) (ho : 5 / 6 ≤ O.s) (hR : 4 / 3 - O.s ≤ R.s) (h2 : Before O R) :
    O.x - O.h + (2 * O.s - 1) ≤ R.x - R.h := by
  have := cut_left (In.fx iO) (In.fx iR) ho hR (h2.fx L)
  have e1 : ∀ Q : Sq, (Q.fx L).h = Q.h := by intro Q; unfold Sq.h Sq.fx; simp only; ring
  rw [e1, e1] at this
  simp only [Sq.fx] at this
  linarith
end Stanley
