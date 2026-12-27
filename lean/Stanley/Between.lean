/- Chains through two small squares with the exact deficits, for every total deficit up to 1/2. -/
import Stanley.Quarter
namespace Stanley

/-- one step with symmetric potentials, a cost `E`, and the bound `K4` for opposite slopes -/
theorem cond_q {Q : Sq} {L n n' x y E C C' : ℝ} (hQ : Q.In L) (hxy : x ^ 2 + y ^ 2 ≤ 1)
    (h1 : 1 / 2 - Q.s ≤ n) (h2 : 1 / 2 - Q.s + n' ≤ 0) (h3 : n' - n ≤ y * Q.s) (h4 : (1 - x) * Q.s ≤ E) (h5 : 1 - Q.s + n' - n ≤ 4 * E) (E0 : 0 ≤ E)
    (hC : C' + E ≤ C) : Cond Q (fun a => n' * |a|) C' (fun a => n * |a|) C := by
  intro a b
  have w := full_window hQ a b
  have s0 := Q.s_pos
  have hc := Q.c_nonneg; have hm := Q.m_nonneg; have hu := Q.unit
  simp only
  have same : ∀ p q : ℝ, 0 ≤ p → 0 ≤ q → |a| = p → |b| = q → |a - b| = |p - q| →
      (∀ r : ℝ, 0 ≤ r → p = q + r → x + y * q + r ≤ K Q.c Q.m a b) → (∀ r : ℝ, 0 ≤ r → q = p + r → x + y * p + r ≤ K Q.c Q.m a b) →
      Q.s + n' * |b| + C' ≤ n * |a| + C + Q.s * (rho Q.c Q.m a + rho Q.c Q.m b) / 2 + (b - a) * (Q.y - 1 / 2) := by
    intro p q hp hq ha hb hab k1 k2
    rw [ha, hb]; rw [hab] at w
    rcases le_total p q with r | r
    · have k' := mul_le_mul_of_nonneg_left (k2 (q - p) (by linarith) (by ring)) s0.le
      rw [abs_of_nonpos (by linarith : p - q ≤ 0)] at w
      have := mul_nonneg (sub_nonneg.mpr r) (neg_nonneg.mpr h2)
      have := mul_nonneg hp (sub_nonneg.mpr h3)
      nlinarith
    · have k' := mul_le_mul_of_nonneg_left (k1 (p - q) (by linarith) (by ring)) s0.le
      rw [abs_of_nonneg (by linarith : 0 ≤ p - q)] at w
      have := mul_nonneg (sub_nonneg.mpr r) (sub_nonneg.mpr h1)
      have := mul_nonneg hq (sub_nonneg.mpr h3)
      nlinarith
  have opp : ∀ p q : ℝ, 0 ≤ p → 0 ≤ q → |a| = p → |b| = q → |a - b| = p + q → 1 + p ≤ K Q.c Q.m a b → 1 + q ≤ K Q.c Q.m a b → p + q + 3 / 4 ≤ K Q.c Q.m a b →
      Q.s + n' * |b| + C' ≤ n * |a| + C + Q.s * (rho Q.c Q.m a + rho Q.c Q.m b) / 2 + (b - a) * (Q.y - 1 / 2) := by
    intro p q hp hq ha hb hab k1 k2 k3
    have k1' := mul_le_mul_of_nonneg_left k1 s0.le
    have k2' := mul_le_mul_of_nonneg_left k2 s0.le
    have k3' := mul_le_mul_of_nonneg_left k3 s0.le
    rw [ha, hb]; rw [hab] at w
    have key : ∀ q : ℝ, 0 ≤ q → q ≤ 1 / 4 → q * (1 - Q.s + n' - n) ≤ E := by
      intro q q0 q1
      rcases le_total 0 (1 - Q.s + n' - n) with g | g
      · have := mul_le_mul_of_nonneg_right q1 g; linarith
      · have := mul_nonneg q0 (neg_nonneg.mpr g); linarith
    rcases le_total p q with r | r
    · rcases le_total p (1 / 4) with t | t
      · have := key p hp t
        have := mul_nonneg (sub_nonneg.mpr r) (neg_nonneg.mpr h2)
        linarith
      · have := mul_nonneg (sub_nonneg.mpr t) (sub_nonneg.mpr h1)
        have := mul_nonneg (sub_nonneg.mpr (t.trans r)) (neg_nonneg.mpr h2)
        linarith
    · rcases le_total q (1 / 4) with t | t
      · have := key q hq t
        have := mul_nonneg (sub_nonneg.mpr r) (sub_nonneg.mpr h1)
        linarith
      · have := mul_nonneg (sub_nonneg.mpr (t.trans r)) (sub_nonneg.mpr h1)
        have := mul_nonneg (sub_nonneg.mpr t) (neg_nonneg.mpr h2)
        linarith
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
  · refine same a b ha hb (abs_of_nonneg ha) (abs_of_nonneg hb) rfl ?_ ?_
    · intro r hr e; rw [e]; exact K_tan hc hm hu hb hr hxy
    · intro r hr e; rw [e, K_comm]; exact K_tan hc hm hu ha hr hxy
  · obtain ⟨-, k1, -, k2⟩ := E1 hc hm hu ha (neg_nonneg.mpr hb)
    have k3 := (K4 hc hm hu ha (neg_nonneg.mpr hb)).1
    rw [neg_neg] at k1 k2 k3
    exact opp a (-b) ha (by linarith) (abs_of_nonneg ha) (abs_of_nonpos hb) (by rw [abs_of_nonneg (by linarith)]; ring) (by linarith) (by linarith) k3
  · obtain ⟨k1, -, k2, -⟩ := E1 hc hm hu (neg_nonneg.mpr ha) hb
    have k3 := (K4 hc hm hu (neg_nonneg.mpr ha) hb).2
    rw [neg_neg] at k1 k2 k3
    exact opp (-a) b (by linarith) hb (abs_of_nonpos ha) (abs_of_nonneg hb) (by rw [abs_of_nonpos (by linarith)]; ring) (by linarith) (by linarith) k3
  · have hu' : Q.m ^ 2 + Q.c ^ 2 = 1 := by linarith
    refine same (-a) (-b) (by linarith) (by linarith) (abs_of_nonpos ha) (abs_of_nonpos hb) (by rw [show -a - -b = -(a - b) by ring, abs_neg]) ?_ ?_
    · intro r hr e; rw [← K_swap, e]; exact K_tan hm hc hu' (by linarith) hr hxy
    · intro r hr e; rw [← K_swap, e, K_comm]; exact K_tan hm hc hu' (by linarith) hr hxy

theorem defect_cons (S : Sq) (l : List Sq) : defect (S :: l) = 1 - S.s + defect l := by simp [defect]
theorem defect_nil : defect [] = 0 := by simp [defect]

theorem step_any {L C C' : ℝ} {V V' : ℝ → ℝ} {Q : Sq} {l : List Sq} (hl : l ≠ []) (h : Suf L V' C' l) (hc : List.IsChain Before (Q :: l)) (c : Cond Q V' C' V C) :
    Suf L V C (Q :: l) := by
  cases l with
  | nil => exact absurd rfl hl
  | cons T l => exact suf_step h (List.isChain_cons_cons.mp hc).1 c

/-- squares with total deficit at most 1: no cost -/
theorem right_zero {L : ℝ} : ∀ l : List Sq, (∀ R ∈ l, R.In L) → defect l ≤ 1 → List.IsChain Before l → l ≠ [] → Suf L (fun a => (defect l - 1 / 2) * |a|) 0 l := by
  intro l
  induction l with
  | nil => intro _ _ _ h; exact absurd rfl h
  | cons Q l ih =>
    intro hi hd hc _
    have hQ := hi Q (by simp)
    have hi' : ∀ R ∈ l, R.In L := fun R hR => hi R (List.mem_cons_of_mem _ hR)
    have q0 := Q.s_pos
    have q1 := s_le_one hQ
    have dn := defect_nonneg hi'
    rw [defect_cons] at hd ⊢
    by_cases e : l = []
    · subst e
      exact suf_base (V' := fun a => (-(1 / 2)) * |a|) hQ (by simp) le_rfl (cond_pass hQ (by rw [defect_nil]; linarith) (by linarith) (by linarith) (by linarith))
    · exact step_any e (ih hi' (by linarith) hc.tail e) hc (cond_pass hQ (by linarith) (by linarith) (by linarith) (by linarith))

/-- the same for squares in front, with the potential that decreases -/
theorem left_zero {L C : ℝ} : ∀ (l : List Sq) (e : ℝ) (r : List Sq), r ≠ [] → (∀ R ∈ l, R.In L) → e ≤ 1 / 2 → defect l ≤ e + 1 / 2 → List.IsChain Before (l ++ r) →
    Suf L (fun a => (e - defect l) * |a|) C r → Suf L (fun a => e * |a|) C (l ++ r) := by
  intro l
  induction l with
  | nil => intro e r _ _ _ _ _ h; rw [defect_nil, sub_zero] at h; exact h
  | cons Q l ih =>
    intro e r hr hi he hd hc h
    have hQ := hi Q (by simp)
    have hi' : ∀ R ∈ l, R.In L := fun R hR => hi R (List.mem_cons_of_mem _ hR)
    have q0 := Q.s_pos
    have q1 := s_le_one hQ
    have dn := defect_nonneg hi'
    rw [defect_cons] at hd h
    have k := ih (e - (1 - Q.s)) r hr hi' (by linarith) (by linarith) hc.tail (by rwa [show e - (1 - Q.s) - defect l = e - (1 - Q.s + defect l) by ring])
    exact step_any (by simp [hr]) k hc (cond_pass hQ (by linarith) (by linarith) (by linarith) (by linarith))

/-- a quarter of the deficit is paid, the potential stays -/
theorem mid_quarter {L D n : ℝ} (n1 : D - 1 / 2 ≤ n) (n2 : n ≤ 1 / 2 - D) : ∀ (l r : List Sq) (C : ℝ), r ≠ [] → Bigs L D l → List.IsChain Before (l ++ r) →
    Suf L (fun a => n * |a|) C r → Suf L (fun a => n * |a|) (C + defect l / 4) (l ++ r) := by
  intro l
  induction l with
  | nil => intro r C _ _ _ h; rw [defect_nil, zero_div, add_zero]; exact h
  | cons Q l ih =>
    intro r C hr hB hc h
    have hQ := hB.inn Q (by simp)
    have sQ := hB.size Q (by simp)
    have q1 := s_le_one hQ
    rw [defect_cons]
    exact step_any (by simp [hr]) (ih r C hr hB.tail hc.tail h) hc
      (cond_q (x := 1) (y := 0) (E := (1 - Q.s) / 4) hQ (by norm_num) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith))

/-- **Two small squares with a big one between them**, every deficit `D ≤ 1/2`. -/
theorem chain_q {L D κ : ℝ} {b c o : Sq} {l1 m1 m2 l2 : List Sq} (hD : D ≤ 1 / 2)
    (ib : b.In L) (ic : c.In L) (io : o.In L) (so : 1 - o.s ≤ D) (B1 : Bigs L D l1) (B2 : Bigs L D m1) (B3 : Bigs L D m2) (B4 : Bigs L D l2)
    (dl : defect l1 + defect m1 + (1 - o.s) + defect m2 + defect l2 ≤ D)
    (hb : D ≤ b.s) (hc : D ≤ c.s) (κ0 : 0 ≤ κ) (κ1 : 2 * κ ≤ 1 - D) (hκ : 1 - b.s - c.s ≤ κ)
    (ch : List.IsChain Before (l1 ++ b :: (m1 ++ o :: (m2 ++ c :: l2)))) :
    tot (l1 ++ b :: (m1 ++ o :: (m2 ++ c :: l2))) ≤ L + D / 4 + 3 / 10 * κ := by
  have o1 := s_le_one io
  have o0 := o.s_pos
  have e1 := defect_nonneg B1.inn; have e2 := defect_nonneg B2.inn; have e3 := defect_nonneg B3.inn; have e4 := defect_nonneg B4.inn
  obtain ⟨w, w1, w2, w3⟩ : ∃ w, w ≤ b.s - 1 / 2 ∧ w ≤ 1 / 2 - D ∧ (w = b.s - 1 / 2 ∨ w = 1 / 2 - D) :=
    ⟨min (b.s - 1 / 2) (1 / 2 - D), min_le_left _ _, min_le_right _ _, min_choice _ _⟩
  have w4 : D - 1 / 2 ≤ w := by rcases w3 with h | h <;> linarith
  obtain ⟨ν, v1, v2, v3⟩ : ∃ ν, 1 / 2 - c.s ≤ ν ∧ w ≤ ν ∧ (ν = 1 / 2 - c.s ∨ ν = w) := ⟨max (1 / 2 - c.s) w, le_max_left _ _, le_max_right _ _, max_choice _ _⟩
  have v4 : ν ≤ 1 / 2 - D := by rcases v3 with h | h <;> linarith
  have v5 : ν - w ≤ κ := by rcases v3 with h | h <;> rcases w3 with g | g <;> linarith
  have cb : List.IsChain Before (b :: (m1 ++ o :: (m2 ++ c :: l2))) := (List.isChain_append.mp ch).2.1
  have co : List.IsChain Before (o :: (m2 ++ c :: l2)) := (List.isChain_append.mp cb.tail).2.1
  have cl2 : List.IsChain Before (c :: l2) := (List.isChain_append.mp co.tail).2.1
  have s1 : Suf L (fun a => ν * |a|) (defect l2 / 4) (c :: l2) := by
    have cc : Cond c (fun a => (defect l2 - 1 / 2) * |a|) 0 (fun a => ν * |a|) (defect l2 / 4) :=
      cond_q (x := 1) (y := 0) (E := defect l2 / 4) ic (by norm_num) v1 (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    by_cases e : l2 = []
    · subst e; exact suf_base ic (by simp) le_rfl cc
    · exact step_any e (right_zero l2 B4.inn (by linarith) cl2.tail e) cl2 cc
  have s2 := mid_quarter (n := ν) (by linarith) v4 m2 (c :: l2) _ (by simp) B3 co.tail s1
  obtain ⟨y, hy⟩ : ∃ y, y = κ / o.s := ⟨_, rfl⟩
  have yo : y * o.s = κ := by rw [hy]; field_simp
  have y0 : 0 ≤ y := by rw [hy]; positivity
  have y1 : y ≤ 1 / 2 := by rw [hy, div_le_iff₀ o0]; linarith
  have s3 := step_any (Q := o) (by simp) s2 co (cond_q (n := w) (x := 1 - 3 / 10 * y) (y := y) (E := (1 - o.s) / 4 + 3 / 10 * κ) (C := defect l2 / 4 + defect m2 / 4 + ((1 - o.s) / 4 + 3 / 10 * κ)) io
    (by nlinarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) le_rfl)
  have s4 := mid_quarter (n := w) w4 w2 m1 _ _ (by simp) B2 cb.tail s3
  have s5 := step_any (Q := b) (by simp) s4 cb (cond_q (n := 1 / 2 - defect l1) (x := 1) (y := 0) (E := defect l1 / 4) ib (by norm_num) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) le_rfl)
  have s6 := left_zero l1 (1 / 2) _ (by simp) B1.inn le_rfl (by linarith) ch s5
  cases h : l1 ++ b :: (m1 ++ o :: (m2 ++ c :: l2)) with
  | nil => simp at h
  | cons T r =>
    rw [h] at s6
    have := suf_end ?_ s6 (by simp)
    · linarith
    cases l1 with
    | nil => simp only [List.nil_append, List.cons.injEq] at h; rw [← h.1]; exact ib
    | cons U l1 => simp only [List.cons_append, List.cons.injEq] at h; rw [← h.1]; exact B1.inn U (by simp)

/-- how far one can lean over the extent of a square: at most 1/3 -/
theorem lean_third (S : Sq) (z : ℝ) : S.s * (|z| - 1 / 3) ≤ S.s * (rho S.c S.m z - (S.c + S.m)) / 2 + |z| * S.h := by
  have key : ∀ c m : ℝ, 0 ≤ c → 0 ≤ m → c ^ 2 + m ^ 2 = 1 → ∀ z : ℝ, 0 ≤ z → z - 1 / 3 ≤ (rho c m z - (c + m)) / 2 + z * (c + m) / 2 := by
    intro c m hc hm h z hz
    have hu := u_ge hc hm h
    have c1 := c_le hc h
    have m1 := c_le hm (by linarith : m ^ 2 + c ^ 2 = 1)
    have r1 := rho1 c m z; have r2 := rho2 c m z
    have a := mul_le_mul_of_nonneg_left r1 (sub_nonneg.mpr m1)
    have b := mul_le_mul_of_nonneg_left r2 (show 0 ≤ c + m - 1 by linarith)
    rcases hc.lt_or_eq with c0 | c0
    · have num : 3 * (m * (1 - m)) ≤ c := by
        have : (3 * (m * (1 - m))) ^ 2 ≤ c ^ 2 := by
          have : c ^ 2 = (1 - m) * (1 + m) := by linarith
          rw [this]
          have : 9 * (m ^ 2 * (1 - m)) ≤ 1 + m := by nlinarith [mul_nonneg hm (sq_nonneg (m - 2 / 3)), sq_nonneg (m - 2 / 3), mul_nonneg (sub_nonneg.mpr m1) (sq_nonneg (m - 2 / 3)), sq_nonneg (3 * m - 2)]
          have := mul_le_mul_of_nonneg_left this (sub_nonneg.mpr m1)
          linarith
        exact abs_le_of_sq_le_sq' this hc |>.2
      have : c * (z - 1 / 3) ≤ c * ((rho c m z - (c + m)) / 2 + z * (c + m) / 2) := by nlinarith
      exact le_of_mul_le_mul_left this c0
    · subst c0
      have : m = 1 := by nlinarith
      subst this; linarith
  have s0 := S.s_pos.le
  have e : S.h = S.s * (S.c + S.m) / 2 := rfl
  rw [e]
  rcases le_total 0 z with g | g
  · rw [abs_of_nonneg g]
    have := mul_le_mul_of_nonneg_left (key S.c S.m S.c_nonneg S.m_nonneg S.unit z g) s0
    linarith
  · rw [abs_of_nonpos g]
    have := mul_le_mul_of_nonneg_left (key S.m S.c S.m_nonneg S.c_nonneg (by linarith [S.unit]) (-z) (by linarith)) s0
    rw [rho_swap] at this
    linarith

theorem out_right {L : ℝ} {c : Sq} {l : List Sq} (ic : c.In L) (hB : ∀ R ∈ l, R.In L) (d1 : defect l ≤ 1) (hc : defect l ≤ c.s)
    (ch : List.IsChain Before (c :: l)) : tot l ≤ L - c.x - c.h + defect l / 3 := by
  have dn : 0 ≤ defect l := defect_nonneg hB
  cases l with
  | nil => have := ic.right; simp only [tot, List.map_nil, List.sum_nil]; unfold Sq.h at *; linarith
  | cons T l =>
    obtain ⟨b, hb⟩ := (List.isChain_cons_cons.mp ch).1
    have h1 := right_zero (T :: l) hB d1 ch.tail (by simp) b
    simp only [add_zero] at h1
    obtain ⟨δ, hδ⟩ : ∃ δ, δ = defect (T :: l) := ⟨_, rfl⟩
    rw [← hδ] at h1 d1 hc dn ⊢
    have b0 := abs_nonneg b
    have hh : c.h = c.s * (c.c + c.m) / 2 := rfl
    have lo := lean_third c b
    have l0 : 0 ≤ c.s * (rho c.c c.m b - (c.c + c.m)) / 2 + |b| * c.h := by
      have := mul_nonneg c.s_pos.le (psi_nonneg b0)
      rcases le_total 0 b with g | g
      · rw [abs_of_nonneg g] at *; linarith [(lean_over c g).1]
      · rw [abs_of_nonpos g] at *; have := (lean_over c (neg_nonneg.mpr g)).2; rw [neg_neg] at this; linarith
    have sh := shift ic (-b)
    rw [abs_neg] at sh
    have fin : δ * |b| - (c.s * (rho c.c c.m b - (c.c + c.m)) / 2 + |b| * c.h) ≤ δ / 3 := by
      rcases le_total |b| (1 / 3) with x | x
      · have := mul_le_mul_of_nonneg_left x dn; linarith
      · have := mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr x); linarith
    rw [hh] at fin ⊢
    linarith

theorem fx_tot (L : ℝ) (l : List Sq) : tot ((l.map (Sq.fx L)).reverse) = tot l := by
  rw [perm_tot (List.reverse_perm _)]; unfold tot; rw [List.map_map]; rfl
theorem fx_defect (L : ℝ) (l : List Sq) : defect ((l.map (Sq.fx L)).reverse) = defect l := by
  rw [perm_defect (List.reverse_perm _)]; unfold defect; rw [List.map_map]; rfl

theorem out_left {L : ℝ} {c : Sq} {l : List Sq} (ic : c.In L) (hB : ∀ R ∈ l, R.In L) (d1 : defect l ≤ 1) (hc : defect l ≤ c.s)
    (ch : List.IsChain Before (l ++ [c])) : tot l ≤ c.x - c.h + defect l / 3 := by
  have hr : List.IsChain Before (c.fx L :: (l.map (Sq.fx L)).reverse) := by
    have h := List.isChain_reverse.mpr ch
    rw [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append] at h
    have h2 := List.isChain_map_of_isChain (f := Sq.fx L) (S := Before) (fun a b (h : Before b a) => h.fx L) h
    rw [List.map_cons, List.map_reverse] at h2
    exact h2
  have B' : ∀ R ∈ (l.map (Sq.fx L)).reverse, R.In L := by
    intro R hR; rw [List.mem_reverse, List.mem_map] at hR; obtain ⟨Q, hQ, rfl⟩ := hR
    exact In.fx (hB Q hQ)
  have := out_right (In.fx ic) B' (by rw [fx_defect]; exact d1) (by rw [fx_defect]; exact hc) hr
  rw [fx_tot, fx_defect] at this
  have e1 : (c.fx L).x = L - c.x := rfl
  have e2 : (c.fx L).h = c.h := by unfold Sq.h Sq.fx; simp only; ring
  rw [e1, e2] at this
  linarith
end Stanley
