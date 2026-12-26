/- The final statements in plain terms: n open squares in the rectangle [0, X] × [0, 1], pairwise without a common point. -/
import Stanley.Square
import Stanley.Upper
namespace Stanley
open Finset

/-- `t` is the total side length of `n` pairwise disjoint open squares, in any position, inside `[0, X] × [0, 1]`.
Square `i` has centre `(x i, y i)`, side `s i`, and sides parallel to the unit vectors `(c i, m i)` and `(-m i, c i)`. -/
def Packs (n : ℕ) (X t : ℝ) : Prop :=
  ∃ x y s c m : Fin n → ℝ, (∀ i, 0 < s i) ∧ (∀ i, c i ^ 2 + m i ^ 2 = 1) ∧
    (∀ i, ∀ p ∈ openSquare (x i) (y i) (s i) (c i) (m i), 0 ≤ p.1 ∧ p.1 ≤ X ∧ 0 ≤ p.2 ∧ p.2 ≤ 1) ∧
    (∀ i j, i ≠ j → Disjoint (openSquare (x i) (y i) (s i) (c i) (m i)) (openSquare (x j) (y j) (s j) (c j) (m j))) ∧
    ∑ i, s i = t

/-- pass to a list of squares with nonnegative directions -/
theorem to_list {n : ℕ} {X t : ℝ} (h : Packs n X t) :
    ∃ l : List Sq, l.length = n ∧ (∀ R ∈ l, R.In X) ∧ l.Pairwise Good ∧ tot l = t := by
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
    intro i j hij big
    exact ordered (hin i) (hin j) (disj i j hij.ne) big
  · unfold tot; rw [List.map_ofFn, List.sum_ofFn]; rfl

/-- **Theorem 1 (strip theorem for every n).** -/
theorem strip {n : ℕ} (hn : 1 ≤ n) {H t : ℝ} (hH : (n : ℝ) - 1 ≤ H) (h : Packs n H t) : t ≤ H := by
  obtain ⟨l, len, hin, g, rfl⟩ := to_list h
  exact strip_list (by intro e; subst e; simp at len; omega) hin g (by rw [len]; exact hH)

theorem half {n : ℕ} (hn : 2 ≤ n) {X t : ℝ} (hX : (n : ℝ) - 2 ≤ X) (h : Packs n X t) : t ≤ X + 1 / 2 := by
  obtain ⟨l, len, hin, g, rfl⟩ := to_list h
  exact half_list (by omega) hin g (by rw [len]; exact hX)

theorem le_n {n : ℕ} {X t : ℝ} (h : Packs n X t) : t ≤ n := by
  obtain ⟨l, len, hin, g, rfl⟩ := to_list h
  have := defect_nonneg hin
  rw [defect_eq, len] at this; linarith

theorem Packs.mono {n : ℕ} {X X' t : ℝ} (h : Packs n X t) (hX : X ≤ X') : Packs n X' t := by
  obtain ⟨x, y, s, c, m, hs, hcm, inside, disj, e⟩ := h
  exact ⟨x, y, s, c, m, hs, hcm, fun i p hp => by obtain ⟨a, b, c, d⟩ := inside i p hp; exact ⟨a, b.trans hX, c, d⟩, disj, e⟩

/-- axis-parallel layouts -/
theorem axis {n : ℕ} {X t : ℝ} (x y s : Fin n → ℝ) (hs : ∀ i, 0 < s i)
    (hin : ∀ i, s i / 2 ≤ x i ∧ x i + s i / 2 ≤ X ∧ s i / 2 ≤ y i ∧ y i + s i / 2 ≤ 1)
    (sep : ∀ i j, i < j → x i + s i / 2 ≤ x j - s j / 2 ∨ y i + s i / 2 ≤ y j - s j / 2) (e : ∑ i, s i = t) : Packs n X t := by
  have mem : ∀ i, ∀ p ∈ openSquare (x i) (y i) (s i) 1 0, (x i - s i / 2 < p.1 ∧ p.1 < x i + s i / 2) ∧ y i - s i / 2 < p.2 ∧ p.2 < y i + s i / 2 := by
    intro i p hp
    obtain ⟨h1, h2⟩ := hp
    rw [mul_one, mul_zero, add_zero, abs_lt] at h1
    rw [mul_one, mul_zero, sub_zero, abs_lt] at h2
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have dis : ∀ i j, i < j → Disjoint (openSquare (x i) (y i) (s i) 1 0) (openSquare (x j) (y j) (s j) 1 0) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro p h1 h2
    obtain ⟨⟨a1, a2⟩, a3, a4⟩ := mem i p h1
    obtain ⟨⟨b1, b2⟩, b3, b4⟩ := mem j p h2
    rcases sep i j hij with g | g <;> linarith
  refine ⟨x, y, s, fun _ => 1, fun _ => 0, hs, fun _ => by norm_num, ?_, ?_, e⟩
  · intro i p hp
    obtain ⟨⟨a1, a2⟩, a3, a4⟩ := mem i p hp
    obtain ⟨h1, h2, h3, h4⟩ := hin i
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · intro i j hij
    rcases lt_or_gt_of_ne hij with g | g
    · exact dis i j g
    · exact (dis j i g).symm

/-- `n` equal squares in a row -/
theorem row {n : ℕ} (hn : 1 ≤ n) {X : ℝ} (h0 : 0 < X) (h1 : X ≤ n) : Packs n X X := by
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  have w0 : 0 < X / n := div_pos h0 n0
  have w1 : X / n ≤ 1 := (div_le_one n0).mpr h1
  have wn : X / n * n = X := by field_simp
  refine axis (fun i => X / n * (i.val + 1 / 2)) (fun _ => X / n / 2) (fun _ => X / n) (fun _ => w0) ?_ ?_ ?_
  · intro i
    have i0 : (0:ℝ) ≤ i.val := Nat.cast_nonneg _
    have i1 : (i.val : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
    have := mul_nonneg w0.le i0
    have := mul_le_mul_of_nonneg_left i1 w0.le
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · intro i j hij
    left
    have : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast hij
    have := mul_le_mul_of_nonneg_left this w0.le
    linarith
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; linarith

/-- `k` unit squares, two halves in a column, and one more square -/
theorem mixed (k : ℕ) {X : ℝ} (h1 : (k:ℝ) + 1 ≤ X) (h2 : X ≤ k + 3 / 2) : Packs (k + 3) X (X + 1 / 2) := by
  have k0 : (0:ℝ) ≤ k := Nat.cast_nonneg _
  let w : ℝ := X - k - 1 / 2
  have hw : w = X - k - 1 / 2 := rfl
  let x : ℕ → ℝ := fun i => if i < k then i + 1 / 2 else if i < k + 2 then k + 1 / 4 else k + 1 / 2 + w / 2
  let y : ℕ → ℝ := fun i => if i < k then 1 / 2 else if i = k then 1 / 4 else if i = k + 1 then 3 / 4 else w / 2
  let s : ℕ → ℝ := fun i => if i < k then 1 else if i < k + 2 then 1 / 2 else w
  have c1 : ∀ i, i < k → x i = i + 1 / 2 ∧ y i = 1 / 2 ∧ s i = 1 := by intro i h; simp [x, y, s, h]
  have c2 : x k = k + 1 / 4 ∧ y k = 1 / 4 ∧ s k = 1 / 2 := by simp [x, y, s]
  have c3 : x (k + 1) = k + 1 / 4 ∧ y (k + 1) = 3 / 4 ∧ s (k + 1) = 1 / 2 := by simp [x, y, s]
  have c4 : x (k + 2) = k + 1 / 2 + w / 2 ∧ y (k + 2) = w / 2 ∧ s (k + 2) = w := by simp [x, y, s]
  have cs : ∀ i, i < k + 3 → i < k ∨ i = k ∨ i = k + 1 ∨ i = k + 2 := by intro i h; omega
  refine axis (fun i => x i.val) (fun i => y i.val) (fun i => s i.val) ?_ ?_ ?_ ?_
  · intro i
    rcases cs i.val i.isLt with h | h | h | h
    · rw [(c1 _ h).2.2]; norm_num
    · rw [h, c2.2.2]; norm_num
    · rw [h, c3.2.2]; norm_num
    · rw [h, c4.2.2]; linarith
  · intro i
    rcases cs i.val i.isLt with h | h | h | h
    · obtain ⟨e1, e2, e3⟩ := c1 _ h
      have i0 : (0:ℝ) ≤ i.val := Nat.cast_nonneg _
      have i1 : (i.val : ℝ) + 1 ≤ k := by exact_mod_cast h
      rw [e1, e2, e3]; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · rw [h, c2.1, c2.2.1, c2.2.2]; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · rw [h, c3.1, c3.2.1, c3.2.2]; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · rw [h, c4.1, c4.2.1, c4.2.2]; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · intro i j hij
    have hij : i.val < j.val := hij
    rcases cs i.val i.isLt with h | h | h | h <;> rcases cs j.val j.isLt with h' | h' | h' | h' <;> try omega
    · left
      have : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast hij
      rw [(c1 _ h).1, (c1 _ h).2.2, (c1 _ h').1, (c1 _ h').2.2]; linarith
    · left
      have i1 : (i.val : ℝ) + 1 ≤ k := by exact_mod_cast h
      rw [(c1 _ h).1, (c1 _ h).2.2, h', c2.1, c2.2.2]; linarith
    · left
      have i1 : (i.val : ℝ) + 1 ≤ k := by exact_mod_cast h
      rw [(c1 _ h).1, (c1 _ h).2.2, h', c3.1, c3.2.2]; linarith
    · left
      have i1 : (i.val : ℝ) + 1 ≤ k := by exact_mod_cast h
      rw [(c1 _ h).1, (c1 _ h).2.2, h', c4.1, c4.2.2]; linarith
    · right; rw [h, h', c2.2.1, c2.2.2, c3.2.1, c3.2.2]; norm_num
    · left; rw [h, h', c2.1, c2.2.2, c4.1, c4.2.2]; linarith
    · left; rw [h, h', c3.1, c3.2.2, c4.1, c4.2.2]; linarith
  · rw [Fin.sum_univ_eq_sum_range s (k + 3), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, c2.2.2, c3.2.2, c4.2.2,
      Finset.sum_congr rfl (fun i hi => (c1 i (Finset.mem_range.mp hi)).2.2)]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    linarith

/-- **Theorem 2.** For `n ≥ 3` the largest total side length of `n` disjoint squares in a `1 × X` rectangle is
`X + 1/2` on `[n - 2, n - 3/2]`, `n - 1` on `[n - 3/2, n - 1]`, `X` on `[n - 1, n]`, and `n` from `n` on. -/
theorem stanley {n : ℕ} (hn : 3 ≤ n) (X : ℝ) :
    ((n:ℝ) - 2 ≤ X → X ≤ n - 3 / 2 → IsGreatest {t | Packs n X t} (X + 1 / 2)) ∧
    ((n:ℝ) - 3 / 2 ≤ X → X ≤ n - 1 → IsGreatest {t | Packs n X t} (n - 1)) ∧
    ((n:ℝ) - 1 ≤ X → X ≤ n → IsGreatest {t | Packs n X t} X) ∧
    ((n:ℝ) ≤ X → IsGreatest {t | Packs n X t} n) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  have e : ((k + 3 : ℕ) : ℝ) = k + 3 := by push_cast; ring
  have k0 : (0:ℝ) ≤ k := Nat.cast_nonneg _
  refine ⟨fun h1 h2 => ⟨?_, ?_⟩, fun h1 h2 => ⟨?_, ?_⟩, fun h1 h2 => ⟨?_, ?_⟩, fun h1 => ⟨?_, ?_⟩⟩
  · exact mixed k (by rw [e] at h1; linarith) (by rw [e] at h2; linarith)
  · intro t ht; exact half (by omega) h1 ht
  · have := mixed k (X := k + 3 / 2) (by linarith) le_rfl
    have := this.mono (X' := X) (by rw [e] at h1; linarith)
    rw [Set.mem_ofPred_eq, e]
    convert this using 1; ring
  · intro t ht
    exact strip (by omega) le_rfl (Packs.mono ht h2)
  · exact row (by omega) (by rw [e] at h1; linarith) h2
  · intro t ht; exact strip (by omega) h1 ht
  · exact (row (by omega) (by rw [e]; linarith) le_rfl).mono h1
  · intro t ht; exact le_n ht

/-- Theorem 2 for `n = 4`. -/
theorem four (X : ℝ) (h : 2 ≤ X) :
    IsGreatest {t | Packs 4 X t} (if X ≤ 5 / 2 then X + 1 / 2 else if X ≤ 3 then 3 else if X ≤ 4 then X else 4) := by
  obtain ⟨a, b, c, d⟩ := stanley (n := 4) (by norm_num) X
  norm_num at a b c d
  split_ifs with h1 h2 h3
  · exact a h h1
  · exact b (by linarith) h2
  · exact c (by linarith) h3
  · exact d (by linarith)
end Stanley

#print axioms Stanley.strip
#print axioms Stanley.stanley
#print axioms Stanley.four
