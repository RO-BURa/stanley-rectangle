/- The shape P3: A before B and D, both before C, B below D. -/
import Stanley.P1
namespace Stanley

theorem Z_aux {b c m β : ℝ} (hc : 0 ≤ c) (hm : 0 ≤ m) (h : c ^ 2 + m ^ 2 = 1) (k : m ≤ c) (hb : 2927 / 10000 ≤ b)
    (h0 : 0 ≤ β) (h1 : β ≤ 2073 / 10000) : m * β - c * β ^ 2 ≤ b * ((1 - c) * (1 - m) + m ^ 2) := by
  have c1 := c_le hc h
  have m1 := c_le hm (by linarith : m ^ 2 + c ^ 2 = 1)
  have c7 : 707 / 1000 ≤ c := by nlinarith
  have Q0 : 0 ≤ (1 - c) * (1 - m) + m ^ 2 := by have := mul_nonneg (sub_nonneg.mpr c1) (sub_nonneg.mpr m1); positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hb Q0)
  rcases le_total m (65 / 100) with g | g
  · -- discriminant
    have c76 : 759 / 1000 ≤ c := by nlinarith
    have q1 : m ^ 2 / 2 ≤ 1 - c := by nlinarith
    have q2 : m ^ 2 * (1 + (1 - m) / 2) ≤ (1 - c) * (1 - m) + m ^ 2 := by nlinarith [mul_le_mul_of_nonneg_right q1 (sub_nonneg.mpr m1)]
    have q3 : m ^ 2 * (1175 / 1000) ≤ (1 - c) * (1 - m) + m ^ 2 := by nlinarith [mul_nonneg (sq_nonneg m) (sub_nonneg.mpr g)]
    have q4 : m * β - c * β ^ 2 ≤ m * β - 759 / 1000 * β ^ 2 := by nlinarith [mul_le_mul_of_nonneg_right c76 (sq_nonneg β)]
    nlinarith [sq_nonneg (m - 2 * (759 / 1000) * β)]
  · have q1 : (1 - c) * (1 - m) = (c + m - 1) ^ 2 / 2 := by nlinarith
    have q2 : m * β - c * β ^ 2 ≤ m * β - 707 / 1000 * β ^ 2 := by nlinarith [mul_le_mul_of_nonneg_right c7 (sq_nonneg β)]
    have q3 : m * β - 707 / 1000 * β ^ 2 ≤ m * (2073 / 10000) - 707 / 1000 * (2073 / 10000) ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr h1) (show 0 ≤ m - 707 / 1000 * (β + 2073 / 10000) by linarith)]
    have q4 : 0 ≤ (1 - c) * (1 - m) := mul_nonneg (sub_nonneg.mpr c1) (sub_nonneg.mpr m1)
    nlinarith [sq_nonneg (m - 65 / 100)]

/-- two losses sharing the gaps -/
theorem double {b c m β F x y p q M : ℝ} (hc : 0 < c) (hm : 0 ≤ m) (h : c ^ 2 + m ^ 2 = 1) (k : m ≤ c) (hb : 2927 / 10000 ≤ b)
    (h0 : 0 ≤ β) (h1 : β ≤ 2073 / 10000) (hF : F * (c + m) = b * (c * m)) (hx : x ≤ F) (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q ≤ M)
    (e1 : m * x ≤ c * p) (e2 : c * y ≤ m * q) (hM : M ≤ β - b * (c + m - 1)) :
    x + y ≤ F + M ∧ x + y ≤ b * (c + m - 1) + β ^ 2 := by
  have y1 := cancel hc hm k hq e2
  refine ⟨by linarith, ?_⟩
  have z := Z_aux hc.le hm h k hb h0 h1
  have s1 := mul_le_mul_of_nonneg_left e1 hm
  have s2 := mul_le_mul_of_nonneg_left e2 hc.le
  have cm := mul_nonneg hc.le hm
  have s3 := mul_le_mul_of_nonneg_left hpq cm
  have s4 := mul_le_mul_of_nonneg_left hM cm
  have s5 : (c ^ 2 - m ^ 2) * x ≤ (c ^ 2 - m ^ 2) * F := mul_le_mul_of_nonneg_left hx (by nlinarith)
  have s6 : (c ^ 2 - m ^ 2) * F = (c - m) * (b * (c * m)) := by rw [← hF]; ring
  have s7 := mul_le_mul_of_nonneg_left z hc.le
  have key : c ^ 2 * (x + y) ≤ c ^ 2 * (b * (c + m - 1) + β ^ 2) := by
    have e : c * (b * ((1 - c) * (1 - m) + m ^ 2)) = c ^ 2 * (b * (c + m - 1)) + c * m * (b * (c + m - 1)) - (c - m) * (b * (c * m)) := by
      linear_combination (- b * c : ℝ) * h
    rw [e] at s7
    nlinarith
  exact le_of_mul_le_mul_left key (by positivity)

/-- one low and one high neighbour -/
theorem mixed_kind {b c m x η δ : ℝ} (hb : 0 ≤ b) (hc : 0 < c) (hm : 0 ≤ m) (h : c ^ 2 + m ^ 2 = 1) (hbu : b * (c + m) ≤ 1)
    (hη : η ≤ 1 / 2 + δ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 6) (hx : 0 < x) (e : c * x ≤ m * (b * (c - m) + η - 1)) :
    x ≤ b * (c + m - 1) / 2 + δ := by
  have c1 := c_le hc.le h
  have hu := u_ge hc.le hm h
  have k1 := mul_le_mul_of_nonneg_left (show b * (c - m) + η - 1 ≤ b * (c - m) - 1 / 2 + δ by linarith) hm
  rcases le_total m c with k | k
  · have k2 := mul_nonneg h0 (sub_nonneg.mpr k)
    have k3 : 0 ≤ b * (1 - c + 2 * m ^ 2) := mul_nonneg hb (by nlinarith [sq_nonneg m])
    have k4 := mul_le_mul_of_nonneg_left hbu hm
    refine le_of_mul_le_mul_left (?_ : c * x ≤ c * (b * (c + m - 1) / 2 + δ)) hc
    have e3 : b * (1 - c + 2 * m ^ 2) = b * (c ^ 2 - c + 3 * m ^ 2) := by linear_combination (- b : ℝ) * h
    rw [e3] at k3
    nlinarith
  · exfalso
    have := mul_nonneg hb (sub_nonneg.mpr k)
    have : m * (b * (c - m) - 1 / 2 + δ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hm (by linarith)
    have := mul_pos hc hx
    linarith

theorem pos_of_max {c m l t : ℝ} (hc : 0 ≤ c) (hl : 0 < l) (e : c * l ≤ m * max 0 t) (c0 : 0 < c) : 0 < t := by
  by_contra k; rw [not_lt] at k
  rw [max_eq_left k, mul_zero] at e
  have := mul_pos c0 hl; linarith

/-- the lower one of the two middle squares -/
theorem mid {A B C D : Sq} {L β δ : ℝ} (iA : A.In L) (iB : B.In L) (iC : C.In L) (iD : D.In L)
    (e1 : XE A B) (e2 : XE B C) (e3 : YE B D)
    (hη : 2 - A.s - C.s ≤ 1 / 2 + δ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 6) (hb : 2927 / 10000 ≤ B.s) (hbβ : 1 / 2 + δ - β ≤ B.s)
    (b0' : 0 ≤ β) (b1' : β ≤ 2073 / 10000) (hd : 1 / 2 + δ < 2 * D.s + 2 * B.g) :
    A.s + C.s + B.s * (B.c + B.m) - L ≤ B.F ∨ A.s + C.s + B.s * (B.c + B.m) - L ≤ B.s * (B.c + B.m - 1) / 2 + δ ∨
    (A.s + C.s + B.s * (B.c + B.m) - L ≤ B.s * (B.c + B.m - 1) + (2 - A.s - C.s - B.s * (B.c + B.m)) ∧
      A.s + C.s + B.s * (B.c + B.m) - L ≤ B.s * (B.c + B.m - 1) + β ^ 2) := by
  have sl := side_left iA e1
  have sr := side_right iC e2
  have F0 := F_nonneg B
  have F1 := F_le B
  have F2 := F_eq B
  have hu := B.u1
  have hbu : B.s * (B.c + B.m) ≤ 1 := by linarith [iB.bot, iB.top]
  have hh : 2 * B.h = B.s * (B.c + B.m) := by unfold Sq.h; ring
  have low := below iD e3
  have bot := iB.bot
  obtain ⟨x, hx⟩ : ∃ x, x = A.s + B.h - B.x := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = C.s + B.h - (L - B.x) := ⟨_, rfl⟩
  have xy : A.s + C.s + B.s * (B.c + B.m) - L = x + y := by rw [hx, hy, ← hh]; ring
  rw [xy]
  rw [← hx] at sl; rw [← hy] at sr
  obtain ⟨xF, kl⟩ := sl; obtain ⟨yF, kr⟩ := sr
  rcases le_or_gt x 0 with x0 | x0
  · left; linarith
  rcases le_or_gt y 0 with y0 | y0
  · left; linarith
  have Fp : 0 < B.F := lt_of_lt_of_le x0 xF
  have cp : 0 < B.c := by
    rcases B.c_nonneg.lt_or_eq with r | r
    · exact r
    · rw [← r, zero_mul, mul_zero, zero_add] at F2; have := B.unit; rw [← r] at this hu; nlinarith
  have mp : 0 < B.m := by
    rcases B.m_nonneg.lt_or_eq with r | r
    · exact r
    · rw [← r, mul_zero, mul_zero, add_zero] at F2; rw [← r] at hu; nlinarith
  rcases kl with kl | kl <;> rcases kr with kr | kr
  · -- both low
    have p1 := pos_of_max cp.le x0 kl cp
    have p2 := pos_of_max mp.le y0 kr mp
    exfalso; linarith
  · have p1 := pos_of_max cp.le x0 kl cp
    have p2 := pos_of_max cp.le y0 kr cp
    rw [max_eq_right p1.le] at kl; rw [max_eq_right p2.le] at kr
    right; left
    exact mixed_kind (η := 2 - A.s - C.s) B.s_pos.le cp mp.le B.unit hbu hη h0 h1 (add_pos x0 y0) (by linarith)
  · have p1 := pos_of_max mp.le x0 kl mp
    have p2 := pos_of_max mp.le y0 kr mp
    rw [max_eq_right p1.le] at kl; rw [max_eq_right p2.le] at kr
    right; left
    have := mixed_kind (η := 2 - A.s - C.s) (c := B.m) (m := B.c) B.s_pos.le mp cp.le (by linarith [B.unit]) (by rwa [add_comm]) hη h0 h1 (add_pos x0 y0) (by linarith)
    rwa [add_comm B.m B.c] at this
  · have p1 := pos_of_max mp.le x0 kl mp
    have p2 := pos_of_max cp.le y0 kr cp
    rw [max_eq_right p1.le] at kl; rw [max_eq_right p2.le] at kr
    right; right
    have pq : (1 - A.s - (B.y + B.s * (B.c - B.m) / 2)) + (1 - C.s - (B.y - B.s * (B.c - B.m) / 2)) ≤ 2 - A.s - C.s - B.s * (B.c + B.m) := by linarith
    have hM : 2 - A.s - C.s - B.s * (B.c + B.m) ≤ β - B.s * (B.c + B.m - 1) := by linarith
    rcases le_total B.m B.c with k | k
    · obtain ⟨r1, r2⟩ := double (M := 2 - A.s - C.s - B.s * (B.c + B.m)) cp mp.le B.unit k hb b0' b1' F2 xF p1.le p2.le pq kl kr hM
      exact ⟨by linarith, r2⟩
    · obtain ⟨r1, r2⟩ := double (F := B.F) (M := 2 - A.s - C.s - B.s * (B.c + B.m)) mp cp.le (by linarith [B.unit]) k hb b0' b1' (by rw [add_comm, F2]; ring) yF p2.le p1.le (by linarith) kr kl
        (by rw [add_comm B.m B.c]; exact hM)
      rw [add_comm B.m B.c] at r2
      exact ⟨by linarith, by linarith⟩

/-- what the other middle square leaves over -/
theorem leftover {D : Sq} (h : D.s - D.b ≤ 1 / 2) :
    D.F ≤ D.s * (D.c + D.m - 1) - D.b ^ 2 ∧ D.s * (D.c + D.m - 1) / 2 ≤ D.s * (D.c + D.m - 1) - D.b ^ 2 := by
  have hu := D.u1
  have u0 : D.c + D.m ≠ 0 := by linarith
  have d0 := D.s_pos
  have β0 := b0 D
  have βu : D.b * (D.c + D.m) = D.s * (D.c + D.m - 1) := by rw [b_eq]; field_simp
  have k : D.b ≤ (D.c + D.m - 1) / 2 := by nlinarith [mul_le_mul_of_nonneg_left h (show 0 ≤ D.c + D.m - 1 by linarith)]
  have bs : D.b ≤ D.s := by have := D.g_pos; unfold Sq.b; linarith
  have eF : D.F = D.s * (D.c + D.m - 1) - D.b * (D.c + D.m - 1) / 2 := by
    have e := D.unit
    have := F_eq D
    refine mul_right_cancel₀ u0 ?_
    rw [this]; linear_combination (-(D.s / 2) : ℝ) * e + (D.c + D.m - 1) / 2 * βu
  constructor
  · rw [eF]; nlinarith [mul_le_mul_of_nonneg_left k β0]
  · nlinarith [mul_le_mul_of_nonneg_left k β0, mul_le_mul_of_nonneg_right bs β0, mul_le_mul_of_nonneg_left k d0.le]

theorem g_ge (S : Sq) : 3535 / 10000 * S.s ≤ S.g := by have := b1 S; unfold Sq.b at this; linarith

theorem shP3 {A B C D : Sq} {L : ℝ} (hL : 4 / 3 ≤ L) (hL2 : L ≤ 2) (iA : A.In L) (iB : B.In L) (iC : C.In L) (iD : D.In L)
    (hT : Big L (A.s + B.s + C.s + D.s))
    (e1 : XE A B) (e2 : XE A D) (e3 : XE B C) (e4 : XE D C) (e5 : YE B D) : False := by
  have f1 := X3 iA iC e1 e3
  have f2 := X3 iA iC e2 e4
  have f3 := Y2 iB iD e5
  have f4 := b1 B
  have f5 := b1 D
  have f6 := s_le_one iA
  have f7 := s_le_one iC
  have f8 := b0 B
  have f9 := b0 D
  rcases hT with ⟨x, hT⟩ | ⟨x, hT⟩
  · linarith
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = (2 - L) / 2 := ⟨_, rfl⟩
  have d0 : 0 ≤ δ := by linarith
  have d1 : δ ≤ 1 / 6 := by linarith
  have gB := g_ge B; have gD := g_ge D
  have mB := mid (β := D.b) (δ := δ) iA iB iC iD e1 e3 e5 (by linarith) d0 d1 (by linarith) (by linarith) f9 (by linarith) (by linarith)
  have mD := mid (L := L) (β := B.b) (δ := δ) (In.fy iA) (In.fy iD) (In.fy iC) (In.fy iB) e2.fy e4.fy e5.fy (by show 2 - A.s - C.s ≤ _; linarith) d0 d1
    (by show _ ≤ D.s; linarith) (by show _ ≤ D.s; linarith) f8 (by linarith) (by rw [g_fy]; show _ < 2 * B.s + _; linarith)
  have eF : D.fy.F = D.F := by unfold Sq.F Sq.h; rw [g_fy]; unfold Sq.fy; simp only; ring
  rw [eF] at mD
  simp only [Sq.fy] at mD
  rw [add_comm D.m D.c] at mD
  have oD := leftover (D := D) (by linarith)
  have oB := leftover (D := B) (by linarith)
  obtain ⟨oD1, oD2⟩ := oD; obtain ⟨oB1, oB2⟩ := oB
  have sB := sq_nonneg B.b; have sD := sq_nonneg D.b
  have nB := mul_nonneg B.s_pos.le (show 0 ≤ B.c + B.m - 1 by linarith [B.u1])
  have nD := mul_nonneg D.s_pos.le (show 0 ≤ D.c + D.m - 1 by linarith [D.u1])
  rcases mB with mB | mB | ⟨mB, mB'⟩ <;> rcases mD with mD | mD | ⟨mD, mD'⟩ <;> linarith
end Stanley
