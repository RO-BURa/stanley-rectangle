/- Losses on the two sides of a middle square, for all four directions. -/
import Stanley.Loss5
set_option linter.unusedVariables false
namespace Stanley

/-- half of the extra width of a tilted square -/
noncomputable def Sq.q (S : Sq) : ℝ := S.s * (S.c + S.m - 1) / 2
/-- loss of the left neighbour `A` and of the right neighbour `O` -/
noncomputable def LL (A B : Sq) : ℝ := A.s + B.h - B.x
noncomputable def LR (B O : Sq) (L : ℝ) : ℝ := O.s + B.h - (L - B.x)

theorem q_fx (S : Sq) (L : ℝ) : (S.fx L).q = S.q := by unfold Sq.q Sq.fx; simp only; ring
theorem q_fy (S : Sq) : S.fy.q = S.q := by unfold Sq.q Sq.fy; simp only; ring
theorem b_fx (S : Sq) (L : ℝ) : (S.fx L).b = S.b := by unfold Sq.b; rw [g_fx]; rfl
theorem b_fy (S : Sq) : S.fy.b = S.b := by unfold Sq.b; rw [g_fy]; rfl
theorem h_fx (S : Sq) (L : ℝ) : (S.fx L).h = S.h := by unfold Sq.h Sq.fx; simp only; ring
theorem h_fy (S : Sq) : S.fy.h = S.h := by unfold Sq.h Sq.fy; simp only; ring
theorem LL_fx (O B : Sq) (L : ℝ) : LL (O.fx L) (B.fx L) = LR B O L := by unfold LL LR; rw [h_fx]; rfl
theorem LL_fy (A B : Sq) : LL A.fy B.fy = LL A B := by unfold LL; rw [h_fy]; rfl

theorem F_half (S : Sq) : S.F = S.q + S.b / 2 := by
  have := S.u1
  have u0 : S.c + S.m ≠ 0 := by linarith
  unfold Sq.F Sq.q Sq.b Sq.h; ring
theorem bud_eq (S : Sq) : S.s * ((S.c + S.m - 1) ^ 2 / (2 * (S.c + S.m))) = S.q - S.b / 2 := by
  have := S.u1
  have u0 : S.c + S.m ≠ 0 := by linarith
  unfold Sq.q; rw [b_eq]; field_simp

/-- total of a row from the two losses -/
theorem comb {A B O : Sq} {L p r : ℝ} (h1 : LL A B ≤ B.q + p) (h2 : LR B O L ≤ B.q + r) : A.s + B.s + O.s ≤ L + p + r := by
  unfold LL at h1; unfold LR at h2; unfold Sq.q Sq.h at *; linarith
theorem combL {A A' B O : Sq} {L p r : ℝ} (h1 : LL A B + LL A' B ≤ 2 * B.q + p) (h2 : LR B O L ≤ B.q + r) : (A.s + A'.s) / 2 + B.s + O.s ≤ L + p / 2 + r := by
  unfold LL at h1; unfold LR at h2; unfold Sq.q Sq.h at *; linarith
theorem combR {A B O O' : Sq} {L p r : ℝ} (h1 : LL A B ≤ B.q + p) (h2 : LR B O L + LR B O' L ≤ 2 * B.q + r) : A.s + B.s + (O.s + O'.s) / 2 ≤ L + p + r / 2 := by
  unfold LL at h1; unfold LR at h2; unfold Sq.q Sq.h at *; linarith
theorem combLR {A A' B O O' : Sq} {L p r : ℝ} (h1 : LL A B + LL A' B ≤ 2 * B.q + p) (h2 : LR B O L + LR B O' L ≤ 2 * B.q + r) :
    (A.s + A'.s) / 2 + B.s + (O.s + O'.s) / 2 ≤ L + p / 2 + r / 2 := by
  unfold LL at h1; unfold LR at h2; unfold Sq.q Sq.h at *; linarith

section left
variable {A B U D : Sq} {L : ℝ}

theorem lF (iA : A.In L) (e : XE A B) : LL A B ≤ B.q + B.b / 2 := by
  have := (side_left iA e).cap; rw [F_half] at this; exact this

/-- the plain kinds with the height of the band -/
theorem left_kind (iA : A.In L) (iB : B.In L) (e : XE A B) :
    B.c * LL A B ≤ B.m * max 0 ((1 - A.s) - B.s * B.m) ∨ B.m * LL A B ≤ B.c * max 0 ((1 - A.s) - B.s * B.c) := by
  rcases (side_left iA e).kind with k | k
  · exact Or.inl (k.trans (mul_le_mul_of_nonneg_left (max_le_max le_rfl (by linarith [iB.top])) B.m_nonneg))
  · exact Or.inr (k.trans (mul_le_mul_of_nonneg_left (max_le_max le_rfl (by linarith [iB.bot])) B.c_nonneg))

theorem zero_c (S : Sq) {l : ℝ} (h : l ≤ S.F) (z : S.c = 0) : l ≤ 0 := h.trans (by have F0 := F_eq S; have := S.u1; rw [z] at F0 this; nlinarith)
theorem zero_m (S : Sq) {l : ℝ} (h : l ≤ S.F) (z : S.m = 0) : l ≤ 0 := h.trans (by have F0 := F_eq S; have := S.u1; rw [z] at F0 this; nlinarith)

theorem lO (iA : A.In L) (iB : B.In L) (e : XE A B) (h : 1 - A.s ≤ B.s / 2) : LL A B ≤ B.q + 0 := by
  have cap := (side_left iA e).cap
  have b0 := B.s_pos.le
  rw [add_zero]; unfold Sq.q
  rcases left_kind iA iB e with k | k
  · have := one_half b0 B.m_nonneg B.c_nonneg (by linarith [B.unit]) (zero_c B cap) h k
    rwa [add_comm B.m] at this
  · exact one_half b0 B.c_nonneg B.m_nonneg B.unit (zero_m B cap) h k

/-- either `A` ends at `U`, or its free height is counted from `D` -/
theorem stack_kind (iA : A.In L) (iB : B.In L) (iU : U.In L) (iD : D.In L) (e1 : XE A B) (y1 : YE A U) (y2 : YE B D) :
    (∃ q : ℝ, 0 ≤ q ∧ B.s * rho B.c B.m (-q) / 2 + q * (B.s * (B.c + B.m) / 2 - (1 - A.s - U.s) - A.s / 4) ≤ B.x - A.s ∧
      B.s * rho B.c B.m (-q) / 2 + q * (B.s * (B.c + B.m) / 2 - (1 - A.s - U.s)) - A.s * q ^ 2 / 2 ≤ B.x - A.s) ∨
    B.c * LL A B ≤ B.m * max 0 ((1 - A.s - D.s) - B.s * (B.m ^ 2 / (B.c + B.m))) := by
  have k := right_upper3 (L := L) (B := (B.fx L).fy) (C := (U.fx L).fy) (D := (A.fx L).fy) (In.fy (In.fx iB)) (In.fy (In.fx iU)) (In.fy (In.fx iA))
    (e1.fx L).fy ((y1.fx L).fy)
  have eh : ((B.fx L).fy).h = B.h := by unfold Sq.h Sq.fy Sq.fx; simp only
  rw [eh] at k
  simp only [Sq.fy, Sq.fx] at k
  rcases k with ⟨q, q0, h1, h2⟩ | k
  · left
    rw [show 1 - U.s - A.s = 1 - A.s - U.s by ring, show L - (L - B.x) - A.s = B.x - A.s by ring] at h1 h2
    exact ⟨q, q0, h1, h2⟩
  · right
    have by' := below iD y2
    have hu := B.unit
    have u0 : 0 < B.c + B.m := by linarith [B.u1]
    obtain ⟨i, hi⟩ : ∃ i, i = 1 / (B.c + B.m) := ⟨_, rfl⟩
    have iu : i * (B.c + B.m) = 1 := by rw [hi]; field_simp
    have g1 : B.g = B.s * i / 2 := by unfold Sq.g; rw [hi]; ring
    have g2 : B.m ^ 2 / (B.c + B.m) = B.m ^ 2 * i := by rw [hi]; ring
    have eg : B.s * (B.c - B.m) / 2 - B.g = -(B.s * (B.m ^ 2 * i)) := by
      rw [g1]; linear_combination (B.s * i / 2) * hu - B.s / 2 * (B.c - B.m) * iu
    rw [g2]
    unfold LL
    rw [show A.s + B.h - B.x = A.s + B.h - (L - (L - B.x)) by ring]
    refine k.trans (mul_le_mul_of_nonneg_left (max_le_max le_rfl ?_) B.m_nonneg)
    linarith

theorem lS (iA : A.In L) (iB : B.In L) (iU : U.In L) (iD : D.In L) (e1 : XE A B) (y1 : YE A U) (y2 : YE B D)
    (h1 : A.s ≤ 4 / 3 * B.s) (h2 : 1 - A.s - U.s ≤ B.s / 3) (h3 : 1 - A.s - D.s ≤ B.s / 3) : LL A B ≤ B.q + 0 := by
  rw [add_zero]
  rcases stack_kind iA iB iU iD e1 y1 y2 with ⟨q, q0, a, b⟩ | k
  · have := half_core B.s_pos B.c_nonneg B.m_nonneg B.unit A.s_pos.le h1 h2 q0 a b
    unfold LL Sq.q Sq.h; linarith
  · exact plain_half B.s_pos.le B.c_nonneg B.m_nonneg B.unit (zero_c B (side_left iA e1).cap) h3 k

/-- a tight stack: only a small loss beyond the smallest possible budget -/
theorem lT (iA : A.In L) (iB : B.In L) (iU : U.In L) (iD : D.In L) (e1 : XE A B) (y1 : YE A U) (y2 : YE B D) {R wc lam : ℝ}
    (hp : (wc = 1 / 2 ∧ R = 6 / 5 ∧ lam = 1 / 3) ∨ (wc = 1 / 5 ∧ R = 4 / 3 ∧ lam = 3 / 20))
    (h1 : A.s ≤ R * B.s) (h2 : 1 - A.s - U.s ≤ wc * B.s) (h3 : 1 - A.s - D.s ≤ B.s / 2) :
    LL A B ≤ B.q - B.b / 2 + lam * (1 - A.s - U.s) + 3 / 5 * (max 0 (1 - A.s - D.s)) ^ 2 / B.s := by
  have w0 := Y2 iA iU y1
  have b0 := B.s_pos
  have hc := B.c_nonneg; have hm := B.m_nonneg; have hu := B.unit
  have lam0 : 0 ≤ lam := by rcases hp with ⟨-, -, h⟩ | ⟨-, -, h⟩ <;> rw [h] <;> norm_num
  have t1 : 0 ≤ lam * (1 - A.s - U.s) := mul_nonneg lam0 (by linarith)
  have t2 : 0 ≤ 3 / 5 * (max 0 (1 - A.s - D.s)) ^ 2 / B.s := by positivity
  rw [← bud_eq]
  rcases stack_kind iA iB iU iD e1 y1 y2 with ⟨q, q0, a, b⟩ | k
  · have key := cap_small (c := B.c) (m := B.m) (A := A.s / B.s) (w := (1 - A.s - U.s) / B.s) (q := q) (V := (B.x - A.s) / B.s) hc hm hu
      (div_nonneg (by linarith) b0.le) (by rw [div_le_iff₀ b0]; exact h2) (by rw [div_le_iff₀ b0]; exact h1) q0 hp
      (by have := div_le_div_of_nonneg_right a b0.le
          refine le_trans (le_of_eq ?_) this
          field_simp)
      (by have := div_le_div_of_nonneg_right b b0.le
          refine le_trans (le_of_eq ?_) this
          field_simp)
    have := mul_le_mul_of_nonneg_left key b0.le
    have e1 : B.s * ((B.c + B.m) / 2 - (B.x - A.s) / B.s) = LL A B := by unfold LL Sq.h; field_simp; ring
    have e2 : B.s * ((B.c + B.m - 1) ^ 2 / (2 * (B.c + B.m)) + lam * ((1 - A.s - U.s) / B.s)) = B.s * ((B.c + B.m - 1) ^ 2 / (2 * (B.c + B.m))) + lam * (1 - A.s - U.s) := by
      rw [mul_add]; congr 1; field_simp
    rw [e1, e2] at this
    linarith
  · have cap := (side_left iA e1).cap
    have mx : ∀ t : ℝ, max 0 (t / B.s) = max 0 t / B.s := by
      intro t
      rcases le_total 0 t with g | g
      · rw [max_eq_right g, max_eq_right (div_nonneg g b0.le)]
      · rw [max_eq_left g, max_eq_left (div_nonpos_of_nonpos_of_nonneg g b0.le), zero_div]
    have key := plain_small (c := B.c) (m := B.m) (k := (1 - A.s - D.s) / B.s) (l := LL A B / B.s) hc hm hu
      (fun z => div_nonpos_of_nonpos_of_nonneg (zero_c B cap z) b0.le) (by rw [div_le_iff₀ b0]; linarith)
      (by rw [show (1 - A.s - D.s) / B.s - B.m ^ 2 / (B.c + B.m) = ((1 - A.s - D.s) - B.s * (B.m ^ 2 / (B.c + B.m))) / B.s by field_simp, mx]
          have := div_le_div_of_nonneg_right k b0.le
          rw [mul_div_assoc, mul_div_assoc] at this; exact this)
    rw [mx] at key
    have := mul_le_mul_of_nonneg_left key b0.le
    have e1 : B.s * (LL A B / B.s) = LL A B := by field_simp
    have e2 : B.s * ((B.c + B.m - 1) ^ 2 / (2 * (B.c + B.m)) + 3 / 5 * (max 0 (1 - A.s - D.s) / B.s) ^ 2)
        = B.s * ((B.c + B.m - 1) ^ 2 / (2 * (B.c + B.m))) + 3 / 5 * (max 0 (1 - A.s - D.s)) ^ 2 / B.s := by
      rw [mul_add]; congr 1; field_simp
    rw [e1, e2] at this
    linarith

theorem lT1 (iA : A.In L) (iB : B.In L) (iU : U.In L) (iD : D.In L) (e1 : XE A B) (y1 : YE A U) (y2 : YE B D)
    (h2 : 1 - A.s - U.s ≤ 1 / 2 * B.s) (h1 : A.s ≤ 6 / 5 * B.s) (h3 : 1 - A.s - D.s ≤ 1 / 2 * B.s) (h4 : A.s + D.s ≤ 1) :
    LL A B ≤ B.q + (-(B.b / 2) + 1 / 3 * (1 - A.s - U.s) + 1 / 3 * (1 - A.s - D.s)) := by
  have := lT iA iB iU iD e1 y1 y2 (Or.inl ⟨rfl, rfl, rfl⟩) h1 h2 (by linarith)
  have b0 := B.s_pos
  rw [max_eq_right (by linarith)] at this
  have e : 3 / 5 * (1 - A.s - D.s) ^ 2 / B.s ≤ 1 / 3 * (1 - A.s - D.s) := by
    rw [div_le_iff₀ b0]; nlinarith
  linarith
theorem lT2 (iA : A.In L) (iB : B.In L) (iU : U.In L) (iD : D.In L) (e1 : XE A B) (y1 : YE A U) (y2 : YE B D)
    (h2 : 1 - A.s - U.s ≤ 1 / 5 * B.s) (h1 : A.s ≤ 4 / 3 * B.s) (h3 : 1 - A.s - D.s ≤ 1 / 5 * B.s) (h4 : A.s + D.s ≤ 1) :
    LL A B ≤ B.q + (-(B.b / 2) + 3 / 20 * (1 - A.s - U.s) + 3 / 25 * (1 - A.s - D.s)) := by
  have b0 := B.s_pos
  have := lT iA iB iU iD e1 y1 y2 (Or.inr ⟨rfl, rfl, rfl⟩) h1 h2 (by linarith)
  rw [max_eq_right (by linarith)] at this
  have e : 3 / 5 * (1 - A.s - D.s) ^ 2 / B.s ≤ 3 / 25 * (1 - A.s - D.s) := by
    rw [div_le_iff₀ b0]; nlinarith
  linarith
theorem lZ1 (iA : A.In L) (iB : B.In L) (iU : U.In L) (iD : D.In L) (e1 : XE A B) (y1 : YE A U) (y2 : YE B D)
    (h2 : 1 - A.s - U.s ≤ 1 / 2 * B.s) (h1 : A.s ≤ 6 / 5 * B.s) (h4 : 1 ≤ A.s + D.s) :
    LL A B ≤ B.q + (-(B.b / 2) + 1 / 3 * (1 - A.s - U.s)) := by
  have b0 := B.s_pos
  have := lT iA iB iU iD e1 y1 y2 (Or.inl ⟨rfl, rfl, rfl⟩) h1 h2 (by linarith)
  rw [max_eq_left (by linarith)] at this
  norm_num at this ⊢; linarith
theorem lZ2 (iA : A.In L) (iB : B.In L) (iU : U.In L) (iD : D.In L) (e1 : XE A B) (y1 : YE A U) (y2 : YE B D)
    (h2 : 1 - A.s - U.s ≤ 1 / 5 * B.s) (h1 : A.s ≤ 4 / 3 * B.s) (h4 : 1 ≤ A.s + D.s) :
    LL A B ≤ B.q + (-(B.b / 2) + 3 / 20 * (1 - A.s - U.s)) := by
  have b0 := B.s_pos
  have := lT iA iB iU iD e1 y1 y2 (Or.inr ⟨rfl, rfl, rfl⟩) h1 h2 (by linarith)
  rw [max_eq_left (by linarith)] at this
  norm_num at this ⊢; linarith
end left

theorem rP {B C D : Sq} {L : ℝ} (iB : B.In L) (iC : C.In L) (iD : D.In L) (e2 : XE B C) (e3 : XE B D) (e4 : YE C D)
    (hc : C.s ≤ 1293 / 1000 * B.s) (hd : D.s ≤ 1293 / 1000 * B.s) : LR B C L + LR B D L ≤ 2 * B.q + (1 - C.s - D.s) := by
  have := right_pair2 iB iC iD e2 e3 e4 hc hd
  unfold LR Sq.q; linarith
theorem lP {B C D : Sq} {L : ℝ} (iB : B.In L) (iC : C.In L) (iD : D.In L) (e2 : XE C B) (e3 : XE D B) (e4 : YE C D)
    (hc : C.s ≤ 1293 / 1000 * B.s) (hd : D.s ≤ 1293 / 1000 * B.s) : LL C B + LL D B ≤ 2 * B.q + (1 - C.s - D.s) := by
  have := rP (In.fx iB) (In.fx iC) (In.fx iD) (e2.fx L) (e3.fx L) (e4.fx L) hc hd
  rw [q_fx, ← LL_fx, ← LL_fx] at this
  unfold LL at this ⊢; simp only [h_fx] at this; simp only [Sq.fx] at this; linarith

/-- a square between two others on the y-axis direction cannot tilt much -/
theorem tilt_aux {A B : Sq} {H : ℝ} (hh : A.s + B.g + B.h ≤ H) {t : ℝ} (t0 : 0 < t) : B.b ≤ (H - B.s - A.s) / t + t / 2 * B.s := by
  have hu := B.u1
  have b0 := B.s_pos
  have u0 : 0 < B.c + B.m := by linarith
  obtain ⟨u, hu'⟩ : ∃ u, u = B.c + B.m := ⟨_, rfl⟩
  have e1 : B.b = B.s * ((u - 1) / u) := by rw [b_eq, ← hu']; rw [← hu'] at u0; field_simp
  have e2 : B.g + B.h = B.s + B.s * ((u - 1) ^ 2 / (2 * u)) := by unfold Sq.g Sq.h; rw [← hu']; rw [← hu'] at u0; field_simp; ring
  rw [← hu'] at u0 hu
  have p : B.s * ((u - 1) ^ 2 / (2 * u)) ≤ H - B.s - A.s := by linarith
  have q : (u - 1) / u ≤ (u - 1) ^ 2 / (2 * u) / t + t / 2 := by
    have : (u - 1) ^ 2 / (2 * u) / t + t / 2 - (u - 1) / u = ((u - 1 - t) ^ 2 + t ^ 2 * (u - 1)) / (2 * u * t) := by field_simp; ring
    have : 0 ≤ ((u - 1 - t) ^ 2 + t ^ 2 * (u - 1)) / (2 * u * t) := by
      have := mul_nonneg (sq_nonneg t) (sub_nonneg.mpr hu); positivity
    linarith
  rw [e1]
  have := mul_le_mul_of_nonneg_left q b0.le
  have r := div_le_div_of_nonneg_right p t0.le
  have e3 : B.s * ((u - 1) ^ 2 / (2 * u) / t + t / 2) = B.s * ((u - 1) ^ 2 / (2 * u)) / t + t / 2 * B.s := by ring
  rw [e3] at this; linarith

section tilt
variable {A B : Sq} {L : ℝ} (iA : A.In L) (iB : B.In L) {t : ℝ} (t0 : 0 < t)
include iA iB t0
theorem tyu (h : YE A B) : B.b ≤ (1 - B.s - A.s) / t + t / 2 * B.s := by
  refine tilt_aux ?_ t0
  have := h.1; have := A.gh; have := iA.bot; have := iB.top
  rw [g_sw, g_sw] at *; simp only [Sq.sw] at *; unfold Sq.h at *; linarith
theorem tyd (h : YE A B) : A.b ≤ (1 - A.s - B.s) / t + t / 2 * A.s := by
  refine tilt_aux ?_ t0
  have := h.1; have := B.gh; have := iB.top; have := iA.bot
  rw [g_sw, g_sw] at *; simp only [Sq.sw] at *; unfold Sq.h at *; linarith
theorem txu (h : XE A B) : B.b ≤ (L - B.s - A.s) / t + t / 2 * B.s := by
  refine tilt_aux ?_ t0
  have := h.1; have := A.gh; have := iA.left; have := iB.right
  unfold Sq.h at *; linarith
theorem txd (h : XE A B) : A.b ≤ (L - A.s - B.s) / t + t / 2 * A.s := by
  refine tilt_aux ?_ t0
  have := h.1; have := B.gh; have := iB.right; have := iA.left
  unfold Sq.h at *; linarith
end tilt
end Stanley
