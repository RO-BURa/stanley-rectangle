/- Lemma C of PROOF.md. The integral over levels is replaced by an induction along the chain. -/
import Stanley.Kernel
namespace Stanley

/-- a square: centre, side, side direction (both coordinates nonnegative) -/
structure Sq where
  (x y s c m : ℝ)
  s_pos : 0 < s
  c_nonneg : 0 ≤ c
  m_nonneg : 0 ≤ m
  unit : c ^ 2 + m ^ 2 = 1

/-- `S` lies in the rectangle `[0, L] × [0, 1]` -/
structure Sq.In (S : Sq) (L : ℝ) : Prop where
  left : S.s * (S.c + S.m) / 2 ≤ S.x
  right : S.x + S.s * (S.c + S.m) / 2 ≤ L
  bot : S.s * (S.c + S.m) / 2 ≤ S.y
  top : S.y + S.s * (S.c + S.m) / 2 ≤ 1

/-- `S` is before `R`: a line with normal `(1, z)` separates them -/
def Before (S R : Sq) : Prop :=
  ∃ z : ℝ, S.s * rho S.c S.m z / 2 + R.s * rho R.c R.m z / 2 ≤ (R.x - S.x) + z * (R.y - S.y)

def tot (l : List Sq) : ℝ := (l.map Sq.s).sum
def defect (l : List Sq) : ℝ := (l.map fun S => 1 - S.s).sum

theorem s_le_one {S : Sq} {L : ℝ} (h : S.In L) : S.s ≤ 1 := by
  have := u_ge S.c_nonneg S.m_nonneg S.unit
  have := S.s_pos
  have := h.bot; have := h.top
  nlinarith

/-- What a node must satisfy. `φ` is the identity for part (a) and `min · 1` for part (b). -/
def Node (φ : ℝ → ℝ) (S : Sq) : Prop :=
  ∀ a b : ℝ, ∃ t : ℝ, 0 ≤ t ∧ t ≤ max (φ |a|) (φ |b|) ∧
    S.s + |(φ |a| - φ |b|)| / 2 - t * (1 - S.s) ≤ S.s * K S.c S.m a b - |a - b| / 2

theorem rho_zero {S : Sq} : rho S.c S.m 0 = S.c + S.m := by
  unfold rho
  rw [show S.c + 0 * S.m = S.c by ring, show 0 * S.c - S.m = -S.m by ring, abs_neg, abs_of_nonneg S.c_nonneg, abs_of_nonneg S.m_nonneg]

/-- moving the centre inside the strip costs at most the half height -/
theorem shift {S : Sq} {L : ℝ} (h : S.In L) (d : ℝ) : d * (S.y - 1 / 2) ≤ |d| * (1 / 2 - S.s * (S.c + S.m) / 2) := by
  have h1 := h.bot; have h2 := h.top
  have : |S.y - 1 / 2| ≤ 1 / 2 - S.s * (S.c + S.m) / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  calc d * (S.y - 1 / 2) ≤ |d * (S.y - 1 / 2)| := le_abs_self _
    _ = |d| * |S.y - 1 / 2| := abs_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left this (abs_nonneg d)

theorem suffix {φ : ℝ → ℝ} (φ0 : φ 0 = 0) (φn : ∀ z, 0 ≤ z → 0 ≤ φ z) {L : ℝ} :
    ∀ (l : List Sq) (S : Sq), (∀ R ∈ S :: l, R.In L ∧ Node φ R) → List.IsChain Before (S :: l) → ∀ a : ℝ,
    ∃ F M : ℝ, 0 ≤ M ∧ M ≤ F + φ |a| / 2 ∧ φ |a| / 2 ≤ F ∧ ((∀ z, φ z ≤ 1) → M ≤ 1) ∧
      tot (S :: l) + F - M * defect (S :: l) ≤ L - S.x - a * (S.y - 1 / 2) + S.s * rho S.c S.m a / 2 := by
  intro l
  induction l with
  | nil =>
    intro S hS _ a
    obtain ⟨hin, hn⟩ := hS S (by simp)
    obtain ⟨t, t0, t1, ht⟩ := hn a 0
    have pa := φn |a| (abs_nonneg a)
    rw [abs_zero, φ0, max_eq_left pa] at t1
    rw [abs_zero, φ0, sub_zero, sub_zero, abs_of_nonneg pa] at ht
    refine ⟨φ |a| / 2, t, t0, by linarith, le_refl _, fun h => t1.trans (h _), ?_⟩
    have sh := shift hin a
    have := hin.right
    unfold K at ht
    rw [rho_zero, sub_zero] at ht
    simp only [tot, defect, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    nlinarith
  | cons R l ih =>
    intro S hS hc a
    rw [List.isChain_cons_cons] at hc
    obtain ⟨⟨b, hb⟩, hc⟩ := hc
    obtain ⟨hin, hn⟩ := hS S (by simp)
    obtain ⟨F, M, M0, M1, F1, M2, hF⟩ := ih R (fun Q hQ => hS Q (List.mem_cons_of_mem _ hQ)) hc b
    obtain ⟨t, t0, t1, ht⟩ := hn a b
    have pa := φn |a| (abs_nonneg a)
    have pb := φn |b| (abs_nonneg b)
    have g1 := le_abs_self (φ |a| - φ |b|)
    have g2 := neg_abs_le (φ |a| - φ |b|)
    have dnn : 0 ≤ defect (R :: l) := by
      unfold defect
      apply List.sum_nonneg
      intro z hz
      obtain ⟨Q, hQ, rfl⟩ := List.mem_map.mp hz
      have := s_le_one (hS Q (List.mem_cons_of_mem _ hQ)).1
      linarith
    have sle := s_le_one hin
    refine ⟨|(φ |a| - φ |b|)| / 2 + F, max (max (φ |a|) (φ |b|)) M, le_max_of_le_right M0, ?_, by linarith, ?_, ?_⟩
    · exact max_le (max_le (by linarith) (by linarith)) (by linarith)
    · intro h; exact max_le (max_le (h _) (h _)) (M2 h)
    · have sh := shift hin (a - b)
      have e1 : tot (S :: R :: l) = S.s + tot (R :: l) := by simp [tot]
      have e2 : defect (S :: R :: l) = (1 - S.s) + defect (R :: l) := by simp [defect]
      rw [e1, e2]
      have k1 := mul_le_mul_of_nonneg_right (t1.trans (le_max_left _ M)) (show 0 ≤ 1 - S.s by linarith)
      have k2 := mul_le_mul_of_nonneg_right (le_max_right (max (φ |a|) (φ |b|)) M) dnn
      unfold K at ht
      nlinarith

/-- node condition for part (a) -/
theorem node_id (S : Sq) : Node (fun z => z) S := by
  intro a b
  have k := K1 S.c_nonneg S.m_nonneg S.unit a b
  have k' := mul_le_mul_of_nonneg_left k S.s_pos.le
  refine ⟨ell a b, by unfold ell; positivity, ?_, ?_⟩
  · unfold ell
    rcases le_total |a| |b| with g | g
    · rw [max_eq_right g, abs_of_nonpos (by linarith : |a| - |b| ≤ 0)]
      have := abs_sub a b; linarith
    · rw [max_eq_left g, abs_of_nonneg (by linarith : 0 ≤ |a| - |b|)]
      have := abs_sub a b; linarith
  · simp only
    have : ell a b = |a - b| / 2 + |(|a| - |b|)| / 2 := rfl
    nlinarith

/-- node condition for part (b) -/
theorem node_min {S : Sq} {L : ℝ} (h : S.In L) (hs : 1 / 2 ≤ S.s) : Node (fun z => min z 1) S := by
  intro a b
  have sle := s_le_one h
  have k := K1 S.c_nonneg S.m_nonneg S.unit a b
  have k' := mul_le_mul_of_nonneg_left k S.s_pos.le
  have A := abs_nonneg a
  have B := abs_nonneg b
  unfold ell at k'
  simp only
  rcases le_total 0 (a * b) with g | g
  · have e : |a - b| = |(|a| - |b|)| := by
      rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
      · rw [abs_of_nonneg ha, abs_of_nonneg hb]
      · rcases hb.lt_or_eq with q | q
        · have : a = 0 := by nlinarith
          subst this; simp
        · subst q; simp
      · rcases ha.lt_or_eq with q | q
        · have : b = 0 := by nlinarith
          subst this; simp
        · subst q; simp
      · rw [abs_of_nonpos ha, abs_of_nonpos hb, show -a - -b = -(a - b) by ring, abs_neg]
    have c1 : |min |a| 1 - min |b| 1| ≤ |(|a| - |b|)| := by
      have := abs_min_sub_min_le_max |a| 1 |b| 1
      simpa using this
    refine ⟨|min |a| 1 - min |b| 1|, abs_nonneg _, ?_, ?_⟩
    · have : 0 ≤ min |a| 1 := le_min A zero_le_one
      have : 0 ≤ min |b| 1 := le_min B zero_le_one
      rw [abs_le]
      constructor <;> [have := le_max_right (min |a| 1) (min |b| 1); have := le_max_left (min |a| 1) (min |b| 1)] <;> linarith
    · rw [e] at k' ⊢
      nlinarith
  · have k2 := mul_le_mul_of_nonneg_left (K2 S.c_nonneg S.m_nonneg S.unit g) S.s_pos.le
    have e : |a - b| = |a| + |b| := by
      rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
      · rcases ha.lt_or_eq with q | q
        · have : b = 0 := by nlinarith
          subst this; simp
        · subst q; simp
      · rw [abs_of_nonneg ha, abs_of_nonpos hb, abs_of_nonneg (by linarith)]; ring
      · rw [abs_of_nonpos ha, abs_of_nonneg hb, abs_of_nonpos (by linarith)]; ring
      · rcases ha.lt_or_eq with q | q
        · have : b = 0 := by nlinarith
          subst this; simp
        · subst q; simp
    refine ⟨max (min |a| 1) (min |b| 1), le_max_of_le_left (le_min A zero_le_one), le_refl _, ?_⟩
    rw [e] at k' ⊢
    rcases le_total |a| 1 with a1 | a1 <;> rcases le_total |b| 1 with b1 | b1
    · rw [min_eq_left a1, min_eq_left b1]
      rcases le_total |a| |b| with q | q
      · rw [max_eq_right q]
        rw [abs_of_nonpos (by linarith : |a| - |b| ≤ 0)] at k' ⊢; nlinarith
      · rw [max_eq_left q]
        rw [abs_of_nonneg (by linarith : 0 ≤ |a| - |b|)] at k' ⊢; nlinarith
    · rw [min_eq_left a1, min_eq_right b1, max_eq_right a1]
      rw [abs_of_nonpos (by linarith : |a| - |b| ≤ 0)] at k'
      rw [abs_of_nonpos (by linarith : |a| - 1 ≤ 0)]; nlinarith
    · rw [min_eq_right a1, min_eq_left b1, max_eq_left b1]
      rw [abs_of_nonneg (by linarith : 0 ≤ |a| - |b|)] at k'
      rw [abs_of_nonneg (by linarith : 0 ≤ 1 - |b|)]; nlinarith
    · rw [min_eq_right a1, min_eq_right b1, max_self, sub_self, abs_zero]; nlinarith

theorem whole {φ : ℝ → ℝ} (φ0 : φ 0 = 0) (φn : ∀ z, 0 ≤ z → 0 ≤ φ z) {L : ℝ} {l : List Sq} (hl : l ≠ [])
    (h : ∀ R ∈ l, R.In L ∧ Node φ R) (hc : List.IsChain Before l) :
    ∃ F M : ℝ, 0 ≤ M ∧ M ≤ F ∧ ((∀ z, φ z ≤ 1) → M ≤ 1) ∧ tot l + F - M * defect l ≤ L := by
  obtain ⟨S, l, rfl⟩ := List.exists_cons_of_ne_nil hl
  obtain ⟨F, M, M0, M1, -, M2, hF⟩ := suffix φ0 φn l S h hc 0
  rw [abs_zero, φ0] at M1
  refine ⟨F, M, M0, by linarith, M2, ?_⟩
  have := (h S (by simp)).1.left
  rw [rho_zero] at hF
  linarith

/-- Lemma C (a) -/
theorem chain_a {L : ℝ} {l : List Sq} (hl : l ≠ []) (h : ∀ R ∈ l, R.In L) (hc : List.IsChain Before l) (hd : defect l ≤ 1) :
    tot l ≤ L := by
  obtain ⟨F, M, M0, M1, -, hF⟩ := whole (φ := fun z => z) rfl (fun _ h => h) hl (fun R hR => ⟨h R hR, node_id R⟩) hc
  nlinarith

/-- Lemma C (b) -/
theorem chain_b {L : ℝ} {l : List Sq} (hl : l ≠ []) (h : ∀ R ∈ l, R.In L) (hs : ∀ R ∈ l, 1 / 2 ≤ R.s) (hc : List.IsChain Before l)
    (hd : 1 ≤ defect l) : tot l ≤ L + (defect l - 1) := by
  obtain ⟨F, M, M0, M1, M2, hF⟩ := whole (φ := fun z => min z 1) (by simp) (fun _ h => le_min h zero_le_one) hl
    (fun R hR => ⟨h R hR, node_min (h R hR) (hs R hR)⟩) hc
  have := M2 (fun z => min_le_right _ _)
  nlinarith
end Stanley
