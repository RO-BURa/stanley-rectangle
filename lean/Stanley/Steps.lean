/- Sharper bounds for `K`, and the chain argument one step at a time. -/
import Stanley.Half
namespace Stanley

/-- same sign: the gain `√(1 + q²) - 1`, in tangent form -/
theorem K_tan {c m : ℝ} (hc : 0 ≤ c) (hm : 0 ≤ m) (h : c ^ 2 + m ^ 2 = 1) {q r x y : ℝ} (hq : 0 ≤ q) (hr : 0 ≤ r)
    (hxy : x ^ 2 + y ^ 2 ≤ 1) : x + y * q + r ≤ K c m (q + r) q := by
  have hu := u_ge hc hm h
  have c1 := c_le hc h
  have m1 := c_le hm (by linarith : m ^ 2 + c ^ 2 = 1)
  obtain ⟨N, hN⟩ : ∃ N, N = √(1 + q ^ 2) := ⟨_, rfl⟩
  have N2 : N ^ 2 = 1 + q ^ 2 := by rw [hN]; exact Real.sq_sqrt (by positivity)
  have N0 : 0 ≤ N := by rw [hN]; exact Real.sqrt_nonneg _
  have N1 : 1 ≤ N := by nlinarith [sq_nonneg q]
  have t : x + y * q ≤ N := by
    refine abs_le_of_sq_le_sq' ?_ N0 |>.2
    rw [N2]
    nlinarith [sq_nonneg (x * q - y), mul_le_mul_of_nonneg_right hxy (show 0 ≤ 1 + q ^ 2 by positivity)]
  have a1 := rho1 c m (q + r); have a2 := rho2 c m (q + r)
  have b1 := rho1 c m q; have b2 := rho2 c m q
  unfold K
  rw [show q + r - q = r by ring, abs_of_nonneg hr]
  have norm : (c + q * m) ^ 2 + (m - q * c) ^ 2 = N ^ 2 := by rw [N2]; linear_combination (1 + q ^ 2) * h
  have A0 : 0 ≤ c + q * m := by positivity
  have ru : r ≤ r * (c + m) := by nlinarith
  rcases le_total (m - q * c) 0 with g | g
  · have : N ≤ (c + q * m) - (m - q * c) := by
      refine abs_le_of_sq_le_sq' ?_ (by linarith) |>.2
      nlinarith [mul_nonneg A0 (neg_nonneg.mpr g)]
    linarith
  · rcases hc.lt_or_eq with c0 | c0
    swap
    · subst c0
      have : m = 1 := by nlinarith
      subst this
      have : N ≤ 1 + q := by nlinarith
      nlinarith
    · -- weight `λ = (u - 1)/c`
      have key : c * N ≤ c * (c + q * m) + (c + m - 1) * (m - q * c) := by
        -- `B (1 + c) ≤ m (A + N)`
        have e1 : (m - q * c) * (1 + c) ≤ m * ((c + q * m) + N) := by
          have : m * 1 ≤ m * N := mul_le_mul_of_nonneg_left N1 hm
          have : 0 ≤ q * (1 + c) := by positivity
          nlinarith
        -- `(N - A)(N + A) = B²`
        have e2 : (N - (c + q * m)) * (N + (c + q * m)) = (m - q * c) ^ 2 := by nlinarith
        have pos : 0 < N + (c + q * m) := by linarith
        have e3 : (1 + c) * (N - (c + q * m)) ≤ m * (m - q * c) := by
          refine le_of_mul_le_mul_right ?_ pos
          have := mul_le_mul_of_nonneg_left e1 g
          nlinarith
        -- `m/(1+c) ≤ (u-1)/c`
        have e4 : c * m ≤ (1 + c) * (c + m - 1) := by nlinarith
        have e5 : (1 + c) * (c * (N - (c + q * m))) ≤ (1 + c) * ((c + m - 1) * (m - q * c)) := by
          have := mul_le_mul_of_nonneg_left e3 hc
          have := mul_le_mul_of_nonneg_right e4 g
          nlinarith
        have := le_of_mul_le_mul_left e5 (by linarith : (0:ℝ) < 1 + c)
        linarith
      have f1 := mul_le_mul_of_nonneg_left (add_le_add a2 b2) (show 0 ≤ c + m - 1 by linarith)
      have f2 := mul_le_mul_of_nonneg_left (add_le_add a1 b2) (show 0 ≤ 1 - m by linarith)
      have goal : c * (2 * N + 2 * r) ≤ c * (rho c m (q + r) + rho c m q + r * (c + m)) := by nlinarith
      have := le_of_mul_le_mul_left goal c0
      linarith

/-- opposite signs: both slopes gain 7/8 -/
theorem K_opp {c m : ℝ} (hc : 0 ≤ c) (hm : 0 ≤ m) (h : c ^ 2 + m ^ 2 = 1) {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    1 + 7 / 8 * (p + q) ≤ K c m (-p) q ∧ 1 + 7 / 8 * (p + q) ≤ K c m p (-q) := by
  -- the exact slack in `E1`
  have A : ∀ c m p q : ℝ, 0 ≤ c → 0 ≤ m → c ^ 2 + m ^ 2 = 1 → 0 ≤ p → 0 ≤ q → (1 + c) * (1 + p) + q * (c + m) ≤ (1 + c) * K c m (-p) q := by
    intro c m p q hc hm h hp hq
    have m1 := c_le hm (by linarith : m ^ 2 + c ^ 2 = 1)
    unfold K
    rw [show -p - q = -(p + q) by ring, abs_neg, abs_of_nonneg (by linarith : 0 ≤ p + q)]
    have f1 := mul_le_mul_of_nonneg_left (rho3 c m (-p)) hm
    have f2 := mul_le_mul_of_nonneg_left (rho2 c m (-p)) (show 0 ≤ 1 + c - m by linarith)
    have f3 := mul_le_mul_of_nonneg_left (rho1 c m q) (show 0 ≤ 1 - m by linarith)
    have f4 := mul_le_mul_of_nonneg_left (rho2 c m q) (show 0 ≤ c + m by linarith)
    nlinarith
  have B : ∀ c m p q : ℝ, 0 ≤ c → 0 ≤ m → c ^ 2 + m ^ 2 = 1 → 0 ≤ p → 0 ≤ q → 1 + 7 / 8 * (p + q) ≤ K c m (-p) q := by
    intro c m p q hc hm h hp hq
    have a := A c m p q hc hm h hp hq
    have b := A m c q p hm hc (by linarith) hq hp
    rw [show K m c (-q) p = K c m (-p) q by rw [← K_swap, neg_neg, K_comm]] at b
    have c1 := c_le hc h
    have m1 := c_le hm (by linarith : m ^ 2 + c ^ 2 = 1)
    -- divide
    have a' : 1 + p + q * ((c + m) / (1 + c)) ≤ K c m (-p) q := by
      have : (1 + c) * (1 + p + q * ((c + m) / (1 + c))) ≤ (1 + c) * K c m (-p) q := by
        have e : (1 + c) * (1 + p + q * ((c + m) / (1 + c))) = (1 + c) * (1 + p) + q * (c + m) := by field_simp
        rw [e]; exact a
      exact le_of_mul_le_mul_left this (by linarith)
    have b' : 1 + q + p * ((c + m) / (1 + m)) ≤ K c m (-p) q := by
      have : (1 + m) * (1 + q + p * ((c + m) / (1 + m))) ≤ (1 + m) * K c m (-p) q := by
        have e : (1 + m) * (1 + q + p * ((c + m) / (1 + m))) = (1 + m) * (1 + q) + p * (m + c) := by field_simp; ring
        rw [e]; exact b
      exact le_of_mul_le_mul_left this (by linarith)
    rcases le_total (84 / 100) c with x | x
    · have : 7 / 8 ≤ (c + m) / (1 + m) := by rw [le_div_iff₀ (by linarith)]; nlinarith
      have := mul_le_mul_of_nonneg_left this hp
      linarith
    rcases le_total (84 / 100) m with y | y
    · have : 7 / 8 ≤ (c + m) / (1 + c) := by rw [le_div_iff₀ (by linarith)]; nlinarith
      have := mul_le_mul_of_nonneg_left this hq
      linarith
    · have mm : 54 / 100 ≤ m := by nlinarith
      have cc : 54 / 100 ≤ c := by nlinarith
      have uu : 138 / 100 ≤ c + m := by nlinarith [mul_nonneg (sub_nonneg.mpr x) (sub_nonneg.mpr cc), mul_nonneg (sub_nonneg.mpr y) (sub_nonneg.mpr mm)]
      have k1 : 3 / 4 ≤ (c + m) / (1 + c) := by rw [le_div_iff₀ (by linarith)]; linarith
      have k2 : 3 / 4 ≤ (c + m) / (1 + m) := by rw [le_div_iff₀ (by linarith)]; linarith
      have := mul_le_mul_of_nonneg_left k1 hq
      have := mul_le_mul_of_nonneg_left k2 hp
      linarith
  refine ⟨B c m p q hc hm h hp hq, ?_⟩
  have := B m c p q hm hc (by linarith) hp hq
  rwa [← K_swap, neg_neg] at this

/-- same sign, inner window: 3/4 of the change is gained -/
theorem K_core {c m : ℝ} (hc : 0 ≤ c) (hm : 0 ≤ m) (h : c ^ 2 + m ^ 2 = 1) {q r : ℝ} (hq : 0 ≤ q) (hr : 0 ≤ r) :
    1 + 3 / 4 * r ≤ (rho c m (q + r) + rho c m q + r / (c + m)) / 2 := by
  have hu := u_ge hc hm h
  have c1 := c_le hc h
  have m1 := c_le hm (by linarith : m ^ 2 + c ^ 2 = 1)
  -- compare with the case `q = 0`, which is `Ke1`
  have k := Ke1_aux hc hm h hr
  have a1 := rho1 c m (q + r); have a2 := rho2 c m (q + r); have b2 := rho2 c m q
  have e : r / (c + m) = r * (1 / (c + m)) := by ring
  rw [e]
  obtain ⟨i, hi⟩ : ∃ i, i = 1 / (c + m) := ⟨_, rfl⟩
  rw [← hi]
  have iu : i * (c + m) = 1 := by rw [hi]; field_simp
  have f1 := mul_le_mul_of_nonneg_left a1 (show 0 ≤ 1 + c - m by linarith)
  have f2 := mul_le_mul_of_nonneg_left a2 hm
  have f3 := mul_le_mul_of_nonneg_left b2 (show 0 ≤ 1 + c by linarith)
  have hc0 : 0 < 1 + c := by linarith
  have cf : 0 ≤ (1 + c) * (c + m) - 2 * c * m + (1 + c) * i - 3 / 2 * (1 + c) := by
    have i1 : 0 < i := by rw [hi]; positivity
    have : 0 ≤ ((1 + c) * (c + m) - 2 * c * m - 3 / 2 * (1 + c)) * (c + m) + (1 + c) := by
      nlinarith [sq_nonneg (c - m), mul_nonneg hc hm, sq_nonneg (c + m - 3/2), sq_nonneg (5 * m - 3), sq_nonneg (5 * c - 4), mul_nonneg hc (sq_nonneg (c + m - 7/5)), mul_nonneg hm (sq_nonneg (c + m - 7/5))]
    have := mul_nonneg i1.le this
    nlinarith
  have g := mul_nonneg hr cf
  have g2 : 0 ≤ q * m := mul_nonneg hq hm
  have key : (1 + c) * (2 + 3 / 2 * r) ≤ (1 + c) * (rho c m (q + r) + rho c m q + r * i) := by nlinarith
  have := le_of_mul_le_mul_left key hc0
  linarith

/-- a bound for the part of a chain from `S` on, when the incoming slope is `a` -/
def Suf (L : ℝ) (V : ℝ → ℝ) (C : ℝ) : List Sq → Prop
  | [] => False
  | S :: l => ∀ a : ℝ, tot (S :: l) ≤ L - S.x - a * (S.y - 1 / 2) + S.s * rho S.c S.m a / 2 + V a + C

/-- condition for adding `Q` in front -/
def Cond (Q : Sq) (V' : ℝ → ℝ) (C' : ℝ) (V : ℝ → ℝ) (C : ℝ) : Prop :=
  ∀ a b : ℝ, Q.s + V' b + C' ≤ V a + C + Q.s * (rho Q.c Q.m a + rho Q.c Q.m b) / 2 + (b - a) * (Q.y - 1 / 2)

theorem suf_step {L C C' : ℝ} {V V' : ℝ → ℝ} {Q S : Sq} {l : List Sq} (h : Suf L V' C' (S :: l)) (hb : Before Q S) (hc : Cond Q V' C' V C) :
    Suf L V C (Q :: S :: l) := by
  intro a
  obtain ⟨b, hb⟩ := hb
  have h1 := h b
  have h2 := hc a b
  have e : tot (Q :: S :: l) = Q.s + tot (S :: l) := by simp [tot]
  rw [e]; linarith

theorem suf_base {L C C' : ℝ} {V V' : ℝ → ℝ} {Q : Sq} (hQ : Q.In L) (h0 : 0 ≤ V' 0) (hC : 0 ≤ C') (hc : Cond Q V' C' V C) : Suf L V C [Q] := by
  intro a
  have h2 := hc a 0
  have := hQ.right
  rw [rho_zero] at h2
  have e : tot [Q] = Q.s := by simp [tot]
  rw [e]; linarith

/-- end of the argument -/
theorem suf_end {L C : ℝ} {V : ℝ → ℝ} {S : Sq} {l : List Sq} (hS : S.In L) (h : Suf L V C (S :: l)) (h0 : V 0 ≤ 0) : tot (S :: l) ≤ L + C := by
  have := h 0
  have := hS.left
  rw [rho_zero] at *; linarith

theorem suf_mono {L C C' : ℝ} {V V' : ℝ → ℝ} {l : List Sq} (h : Suf L V' C' l) (hV : ∀ a, V' a ≤ V a) (hC : C' ≤ C) : Suf L V C l := by
  cases l with
  | nil => exact h
  | cons S l => intro a; have := h a; have := hV a; linarith

/-- full window, in terms of `K` -/
theorem full_window {Q : Sq} {L : ℝ} (hQ : Q.In L) (a b : ℝ) :
    Q.s * K Q.c Q.m a b - |a - b| / 2 ≤ Q.s * (rho Q.c Q.m a + rho Q.c Q.m b) / 2 + (b - a) * (Q.y - 1 / 2) := by
  have := shift hQ (a - b)
  unfold K; linarith

/-- the general step for a square with full window and symmetric potentials -/
theorem cond_pass {Q : Sq} {L n n' C : ℝ} (hQ : Q.In L) (h1 : 1 / 2 - Q.s ≤ n) (h2 : 1 / 2 - Q.s + n' ≤ 0) (h3 : n' ≤ n)
    (h4 : 1 - 3 / 2 * Q.s + n' ≤ n) : Cond Q (fun a => n' * |a|) C (fun a => n * |a|) C := by
  intro a b
  have w := full_window hQ a b
  have s0 := Q.s_pos
  have hc := Q.c_nonneg; have hm := Q.m_nonneg; have hu := Q.unit
  simp only
  have same : ∀ p q : ℝ, 0 ≤ p → 0 ≤ q → |a| = p → |b| = q → |a - b| = |p - q| → 1 + |a - b| ≤ K Q.c Q.m a b →
      Q.s + n' * |b| + C ≤ n * |a| + C + Q.s * (rho Q.c Q.m a + rho Q.c Q.m b) / 2 + (b - a) * (Q.y - 1 / 2) := by
    intro p q hp hq ha hb hab k
    have k' := mul_le_mul_of_nonneg_left k s0.le
    rw [ha, hb]; rw [hab] at k' w
    rcases le_total p q with r | r
    · rw [abs_of_nonpos (by linarith : p - q ≤ 0)] at k' w
      have := mul_nonneg (sub_nonneg.mpr r) (neg_nonneg.mpr h2)
      have := mul_nonneg hp (sub_nonneg.mpr h3)
      linarith
    · rw [abs_of_nonneg (by linarith : 0 ≤ p - q)] at k' w
      have := mul_nonneg (sub_nonneg.mpr r) (sub_nonneg.mpr h1)
      have := mul_nonneg hq (sub_nonneg.mpr h3)
      linarith
  have opp : ∀ p q : ℝ, 0 ≤ p → 0 ≤ q → |a| = p → |b| = q → |a - b| = p + q → 1 + p + q / 2 ≤ K Q.c Q.m a b → 1 + q + p / 2 ≤ K Q.c Q.m a b →
      Q.s + n' * |b| + C ≤ n * |a| + C + Q.s * (rho Q.c Q.m a + rho Q.c Q.m b) / 2 + (b - a) * (Q.y - 1 / 2) := by
    intro p q hp hq ha hb hab k1 k2
    have k1' := mul_le_mul_of_nonneg_left k1 s0.le
    have k2' := mul_le_mul_of_nonneg_left k2 s0.le
    rw [ha, hb]; rw [hab] at w
    rcases le_total p q with r | r
    · have := mul_nonneg (sub_nonneg.mpr r) (neg_nonneg.mpr h2)
      have := mul_nonneg hp (sub_nonneg.mpr h4)
      linarith
    · have := mul_nonneg (sub_nonneg.mpr r) (sub_nonneg.mpr h1)
      have := mul_nonneg hq (sub_nonneg.mpr h4)
      linarith
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
  · exact same a b ha hb (abs_of_nonneg ha) (abs_of_nonneg hb) rfl (K_same Q (mul_nonneg ha hb))
  · obtain ⟨-, k1, -, k2⟩ := E1 hc hm hu ha (neg_nonneg.mpr hb)
    rw [neg_neg] at k1 k2
    exact opp a (-b) ha (by linarith) (abs_of_nonneg ha) (abs_of_nonpos hb) (by rw [abs_of_nonneg (by linarith)]; ring) k1 k2
  · obtain ⟨k1, -, k2, -⟩ := E1 hc hm hu (neg_nonneg.mpr ha) hb
    rw [neg_neg] at k1 k2
    exact opp (-a) b (by linarith) hb (abs_of_nonpos ha) (abs_of_nonneg hb) (by rw [abs_of_nonpos (by linarith)]; ring) k1 k2
  · exact same (-a) (-b) (by linarith) (by linarith) (abs_of_nonpos ha) (abs_of_nonpos hb)
      (by rw [show -a - -b = -(a - b) by ring, abs_neg]) (K_same Q (mul_nonneg_of_nonpos_of_nonpos ha hb))

/-- the step at a big square between the two small ones: a fixed amount `(1 - x) s` is paid once -/
theorem cond_mid {Q : Sq} {L n n' x y C C' : ℝ} (hQ : Q.In L) (hxy : x ^ 2 + y ^ 2 ≤ 1) (x1 : x ≤ 1)
    (h1 : 1 / 2 - Q.s ≤ n) (h2 : 1 / 2 - Q.s + n' ≤ 0) (h3 : n' - n ≤ y * Q.s) (h4 : 1 / 2 - 7 / 8 * Q.s ≤ n) (h5 : 1 / 2 - 7 / 8 * Q.s + n' ≤ 0)
    (hC : (1 - x) * Q.s + C' ≤ C) : Cond Q (fun a => n' * |a|) C' (fun a => n * |a|) C := by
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
  have opp : ∀ p q : ℝ, 0 ≤ p → 0 ≤ q → |a| = p → |b| = q → |a - b| = p + q → 1 + 7 / 8 * (p + q) ≤ K Q.c Q.m a b →
      Q.s + n' * |b| + C' ≤ n * |a| + C + Q.s * (rho Q.c Q.m a + rho Q.c Q.m b) / 2 + (b - a) * (Q.y - 1 / 2) := by
    intro p q hp hq ha hb hab k
    have k' := mul_le_mul_of_nonneg_left k s0.le
    rw [ha, hb]; rw [hab] at w
    have := mul_nonneg hp (sub_nonneg.mpr h4)
    have := mul_nonneg hq (neg_nonneg.mpr h5)
    have := mul_nonneg (sub_nonneg.mpr x1) s0.le
    linarith
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
  · refine same a b ha hb (abs_of_nonneg ha) (abs_of_nonneg hb) rfl ?_ ?_
    · intro r hr e; rw [e]; exact K_tan hc hm hu hb hr hxy
    · intro r hr e; rw [e, K_comm]; exact K_tan hc hm hu ha hr hxy
  · have k := (K_opp hc hm hu ha (neg_nonneg.mpr hb)).2
    rw [neg_neg] at k
    exact opp a (-b) ha (by linarith) (abs_of_nonneg ha) (abs_of_nonpos hb) (by rw [abs_of_nonneg (by linarith)]; ring) k
  · have k := (K_opp hc hm hu (neg_nonneg.mpr ha) hb).1
    rw [neg_neg] at k
    exact opp (-a) b (by linarith) hb (abs_of_nonpos ha) (abs_of_nonneg hb) (by rw [abs_of_nonpos (by linarith)]; ring) k
  · have hu' : Q.m ^ 2 + Q.c ^ 2 = 1 := by linarith
    refine same (-a) (-b) (by linarith) (by linarith) (abs_of_nonpos ha) (abs_of_nonpos hb) (by rw [show -a - -b = -(a - b) by ring, abs_neg]) ?_ ?_
    · intro r hr e; rw [← K_swap, e]; exact K_tan hm hc hu' (by linarith) hr hxy
    · intro r hr e; rw [← K_swap, e, K_comm]; exact K_tan hm hc hu' (by linarith) hr hxy
end Stanley
