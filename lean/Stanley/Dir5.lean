/- All directions of the loss lemmas, longer paths, and the size facts for five squares. -/
import Stanley.Conf5
set_option linter.unusedVariables false
namespace Stanley

theorem b_tan6 {Q : Sq} {L : ℝ} (i : Q.In L) : Q.b ≤ 293 / 1000 * Q.s ∧ Q.b ≤ 1 / 4 ∧ Q.b ≤ 36 / 100 - 1 / 5 * Q.s ∧ Q.b ≤ 1 / 2 - 414 / 1000 * Q.s ∧
    Q.b ≤ 16 / 100 + 1 / 5 * Q.s ∧ Q.b ≤ 9 / 100 + 2 / 5 * Q.s := by
  obtain ⟨a, b, c, d⟩ := b_tan i
  have := b2 i
  exact ⟨a, b, c, d, by nlinarith [sq_nonneg (Q.s - 4 / 10)], by nlinarith [sq_nonneg (Q.s - 3 / 10)]⟩

theorem Y4 {A B C D : Sq} {L : ℝ} (a : A.In L) (d : D.In L) (h : YE A B) (h' : YE B C) (h'' : YE C D) : A.s + B.s + C.s + D.s ≤ 1 + B.b + C.b := by
  have := h.1; have := h'.1; have := h''.1; have := A.gh; have := D.gh; have := a.bot; have := d.top
  rw [g_sw, g_sw] at *; simp only [Sq.sw] at *; unfold Sq.b Sq.h at *; linarith
theorem Y5 {A B C D E : Sq} {L : ℝ} (a : A.In L) (e : E.In L) (h : YE A B) (h' : YE B C) (h'' : YE C D) (h3 : YE D E) :
    A.s + B.s + C.s + D.s + E.s ≤ 1 + B.b + C.b + D.b := by
  have := h.1; have := h'.1; have := h''.1; have := h3.1; have := A.gh; have := E.gh; have := a.bot; have := e.top
  rw [g_sw, g_sw] at *; simp only [Sq.sw] at *; unfold Sq.b Sq.h at *; linarith

section
variable {A B U D : Sq} {L : ℝ}
theorem rF (iA : A.In L) (e : XE B A) : LR B A L ≤ B.q + B.b / 2 := by
  have := lF (In.fx iA) (e.fx L); rwa [LL_fx, q_fx, b_fx] at this
theorem rO (iA : A.In L) (iB : B.In L) (e : XE B A) (h : 1 - A.s ≤ B.s / 2) : LR B A L ≤ B.q + 0 := by
  have := lO (In.fx iA) (In.fx iB) (e.fx L) h; rwa [LL_fx, q_fx] at this
theorem lSu (iA : A.In L) (iB : B.In L) (iU : U.In L) (iD : D.In L) (e1 : XE A B) (y1 : YE A U) (y2 : YE B D) (h1 : A.s ≤ 4 / 3 * B.s) (h2 : 1 - A.s - U.s ≤ B.s / 3) (h3 : 1 - A.s - D.s ≤ B.s / 3) : LL A B ≤ B.q + 0 := lS iA iB iU iD e1 y1 y2 h1 h2 h3
theorem lSd (iA : A.In L) (iB : B.In L) (iU : U.In L) (iD : D.In L) (e1 : XE A B) (y1 : YE U A) (y2 : YE D B) (h1 : A.s ≤ 4 / 3 * B.s) (h2 : 1 - A.s - U.s ≤ B.s / 3) (h3 : 1 - A.s - D.s ≤ B.s / 3) : LL A B ≤ B.q + 0 := by
  have := lS (In.fy iA) (In.fy iB) (In.fy iU) (In.fy iD) e1.fy y1.fy y2.fy h1 h2 h3
  rw [LL_fy, q_fy] at this; exact this
theorem rSu (iA : A.In L) (iB : B.In L) (iU : U.In L) (iD : D.In L) (e1 : XE B A) (y1 : YE A U) (y2 : YE B D) (h1 : A.s ≤ 4 / 3 * B.s) (h2 : 1 - A.s - U.s ≤ B.s / 3) (h3 : 1 - A.s - D.s ≤ B.s / 3) : LR B A L ≤ B.q + 0 := by
  have := lSu (In.fx iA) (In.fx iB) (In.fx iU) (In.fx iD) (e1.fx L) (y1.fx L) (y2.fx L) h1 h2 h3
  rw [LL_fx, q_fx] at this; exact this
theorem rSd (iA : A.In L) (iB : B.In L) (iU : U.In L) (iD : D.In L) (e1 : XE B A) (y1 : YE U A) (y2 : YE D B) (h1 : A.s ≤ 4 / 3 * B.s) (h2 : 1 - A.s - U.s ≤ B.s / 3) (h3 : 1 - A.s - D.s ≤ B.s / 3) : LR B A L ≤ B.q + 0 := by
  have := lSd (In.fx iA) (In.fx iB) (In.fx iU) (In.fx iD) (e1.fx L) (y1.fx L) (y2.fx L) h1 h2 h3
  rw [LL_fx, q_fx] at this; exact this
theorem lT1u (iA : A.In L) (iB : B.In L) (iU : U.In L) (iD : D.In L) (e1 : XE A B) (y1 : YE A U) (y2 : YE B D) (h2 : 1 - A.s - U.s ≤ 1 / 2 * B.s) (h1 : A.s ≤ 6 / 5 * B.s) (h3 : 1 - A.s - D.s ≤ 1 / 2 * B.s) (h4 : A.s + D.s ≤ 1) : LL A B ≤ B.q + (-(B.b / 2) + 1 / 3 * (1 - A.s - U.s) + 1 / 3 * (1 - A.s - D.s)) := lT1 iA iB iU iD e1 y1 y2 h2 h1 h3 h4
theorem lT1d (iA : A.In L) (iB : B.In L) (iU : U.In L) (iD : D.In L) (e1 : XE A B) (y1 : YE U A) (y2 : YE D B) (h2 : 1 - A.s - U.s ≤ 1 / 2 * B.s) (h1 : A.s ≤ 6 / 5 * B.s) (h3 : 1 - A.s - D.s ≤ 1 / 2 * B.s) (h4 : A.s + D.s ≤ 1) : LL A B ≤ B.q + (-(B.b / 2) + 1 / 3 * (1 - A.s - U.s) + 1 / 3 * (1 - A.s - D.s)) := by
  have := lT1 (In.fy iA) (In.fy iB) (In.fy iU) (In.fy iD) e1.fy y1.fy y2.fy h2 h1 h3 h4
  rw [LL_fy, q_fy, b_fy] at this; exact this
theorem rT1u (iA : A.In L) (iB : B.In L) (iU : U.In L) (iD : D.In L) (e1 : XE B A) (y1 : YE A U) (y2 : YE B D) (h2 : 1 - A.s - U.s ≤ 1 / 2 * B.s) (h1 : A.s ≤ 6 / 5 * B.s) (h3 : 1 - A.s - D.s ≤ 1 / 2 * B.s) (h4 : A.s + D.s ≤ 1) : LR B A L ≤ B.q + (-(B.b / 2) + 1 / 3 * (1 - A.s - U.s) + 1 / 3 * (1 - A.s - D.s)) := by
  have := lT1u (In.fx iA) (In.fx iB) (In.fx iU) (In.fx iD) (e1.fx L) (y1.fx L) (y2.fx L) h2 h1 h3 h4
  rw [LL_fx, q_fx, b_fx] at this; exact this
theorem rT1d (iA : A.In L) (iB : B.In L) (iU : U.In L) (iD : D.In L) (e1 : XE B A) (y1 : YE U A) (y2 : YE D B) (h2 : 1 - A.s - U.s ≤ 1 / 2 * B.s) (h1 : A.s ≤ 6 / 5 * B.s) (h3 : 1 - A.s - D.s ≤ 1 / 2 * B.s) (h4 : A.s + D.s ≤ 1) : LR B A L ≤ B.q + (-(B.b / 2) + 1 / 3 * (1 - A.s - U.s) + 1 / 3 * (1 - A.s - D.s)) := by
  have := lT1d (In.fx iA) (In.fx iB) (In.fx iU) (In.fx iD) (e1.fx L) (y1.fx L) (y2.fx L) h2 h1 h3 h4
  rw [LL_fx, q_fx, b_fx] at this; exact this
theorem lZ1u (iA : A.In L) (iB : B.In L) (iU : U.In L) (iD : D.In L) (e1 : XE A B) (y1 : YE A U) (y2 : YE B D) (h2 : 1 - A.s - U.s ≤ 1 / 2 * B.s) (h1 : A.s ≤ 6 / 5 * B.s) (h4 : 1 ≤ A.s + D.s) : LL A B ≤ B.q + (-(B.b / 2) + 1 / 3 * (1 - A.s - U.s)) := lZ1 iA iB iU iD e1 y1 y2 h2 h1 h4
theorem lZ1d (iA : A.In L) (iB : B.In L) (iU : U.In L) (iD : D.In L) (e1 : XE A B) (y1 : YE U A) (y2 : YE D B) (h2 : 1 - A.s - U.s ≤ 1 / 2 * B.s) (h1 : A.s ≤ 6 / 5 * B.s) (h4 : 1 ≤ A.s + D.s) : LL A B ≤ B.q + (-(B.b / 2) + 1 / 3 * (1 - A.s - U.s)) := by
  have := lZ1 (In.fy iA) (In.fy iB) (In.fy iU) (In.fy iD) e1.fy y1.fy y2.fy h2 h1 h4
  rw [LL_fy, q_fy, b_fy] at this; exact this
theorem rZ1u (iA : A.In L) (iB : B.In L) (iU : U.In L) (iD : D.In L) (e1 : XE B A) (y1 : YE A U) (y2 : YE B D) (h2 : 1 - A.s - U.s ≤ 1 / 2 * B.s) (h1 : A.s ≤ 6 / 5 * B.s) (h4 : 1 ≤ A.s + D.s) : LR B A L ≤ B.q + (-(B.b / 2) + 1 / 3 * (1 - A.s - U.s)) := by
  have := lZ1u (In.fx iA) (In.fx iB) (In.fx iU) (In.fx iD) (e1.fx L) (y1.fx L) (y2.fx L) h2 h1 h4
  rw [LL_fx, q_fx, b_fx] at this; exact this
theorem rZ1d (iA : A.In L) (iB : B.In L) (iU : U.In L) (iD : D.In L) (e1 : XE B A) (y1 : YE U A) (y2 : YE D B) (h2 : 1 - A.s - U.s ≤ 1 / 2 * B.s) (h1 : A.s ≤ 6 / 5 * B.s) (h4 : 1 ≤ A.s + D.s) : LR B A L ≤ B.q + (-(B.b / 2) + 1 / 3 * (1 - A.s - U.s)) := by
  have := lZ1d (In.fx iA) (In.fx iB) (In.fx iU) (In.fx iD) (e1.fx L) (y1.fx L) (y2.fx L) h2 h1 h4
  rw [LL_fx, q_fx, b_fx] at this; exact this
theorem lT2u (iA : A.In L) (iB : B.In L) (iU : U.In L) (iD : D.In L) (e1 : XE A B) (y1 : YE A U) (y2 : YE B D) (h2 : 1 - A.s - U.s ≤ 1 / 5 * B.s) (h1 : A.s ≤ 4 / 3 * B.s) (h3 : 1 - A.s - D.s ≤ 1 / 5 * B.s) (h4 : A.s + D.s ≤ 1) : LL A B ≤ B.q + (-(B.b / 2) + 3 / 20 * (1 - A.s - U.s) + 3 / 25 * (1 - A.s - D.s)) := lT2 iA iB iU iD e1 y1 y2 h2 h1 h3 h4
theorem lT2d (iA : A.In L) (iB : B.In L) (iU : U.In L) (iD : D.In L) (e1 : XE A B) (y1 : YE U A) (y2 : YE D B) (h2 : 1 - A.s - U.s ≤ 1 / 5 * B.s) (h1 : A.s ≤ 4 / 3 * B.s) (h3 : 1 - A.s - D.s ≤ 1 / 5 * B.s) (h4 : A.s + D.s ≤ 1) : LL A B ≤ B.q + (-(B.b / 2) + 3 / 20 * (1 - A.s - U.s) + 3 / 25 * (1 - A.s - D.s)) := by
  have := lT2 (In.fy iA) (In.fy iB) (In.fy iU) (In.fy iD) e1.fy y1.fy y2.fy h2 h1 h3 h4
  rw [LL_fy, q_fy, b_fy] at this; exact this
theorem rT2u (iA : A.In L) (iB : B.In L) (iU : U.In L) (iD : D.In L) (e1 : XE B A) (y1 : YE A U) (y2 : YE B D) (h2 : 1 - A.s - U.s ≤ 1 / 5 * B.s) (h1 : A.s ≤ 4 / 3 * B.s) (h3 : 1 - A.s - D.s ≤ 1 / 5 * B.s) (h4 : A.s + D.s ≤ 1) : LR B A L ≤ B.q + (-(B.b / 2) + 3 / 20 * (1 - A.s - U.s) + 3 / 25 * (1 - A.s - D.s)) := by
  have := lT2u (In.fx iA) (In.fx iB) (In.fx iU) (In.fx iD) (e1.fx L) (y1.fx L) (y2.fx L) h2 h1 h3 h4
  rw [LL_fx, q_fx, b_fx] at this; exact this
theorem rT2d (iA : A.In L) (iB : B.In L) (iU : U.In L) (iD : D.In L) (e1 : XE B A) (y1 : YE U A) (y2 : YE D B) (h2 : 1 - A.s - U.s ≤ 1 / 5 * B.s) (h1 : A.s ≤ 4 / 3 * B.s) (h3 : 1 - A.s - D.s ≤ 1 / 5 * B.s) (h4 : A.s + D.s ≤ 1) : LR B A L ≤ B.q + (-(B.b / 2) + 3 / 20 * (1 - A.s - U.s) + 3 / 25 * (1 - A.s - D.s)) := by
  have := lT2d (In.fx iA) (In.fx iB) (In.fx iU) (In.fx iD) (e1.fx L) (y1.fx L) (y2.fx L) h2 h1 h3 h4
  rw [LL_fx, q_fx, b_fx] at this; exact this
theorem lZ2u (iA : A.In L) (iB : B.In L) (iU : U.In L) (iD : D.In L) (e1 : XE A B) (y1 : YE A U) (y2 : YE B D) (h2 : 1 - A.s - U.s ≤ 1 / 5 * B.s) (h1 : A.s ≤ 4 / 3 * B.s) (h4 : 1 ≤ A.s + D.s) : LL A B ≤ B.q + (-(B.b / 2) + 3 / 20 * (1 - A.s - U.s)) := lZ2 iA iB iU iD e1 y1 y2 h2 h1 h4
theorem lZ2d (iA : A.In L) (iB : B.In L) (iU : U.In L) (iD : D.In L) (e1 : XE A B) (y1 : YE U A) (y2 : YE D B) (h2 : 1 - A.s - U.s ≤ 1 / 5 * B.s) (h1 : A.s ≤ 4 / 3 * B.s) (h4 : 1 ≤ A.s + D.s) : LL A B ≤ B.q + (-(B.b / 2) + 3 / 20 * (1 - A.s - U.s)) := by
  have := lZ2 (In.fy iA) (In.fy iB) (In.fy iU) (In.fy iD) e1.fy y1.fy y2.fy h2 h1 h4
  rw [LL_fy, q_fy, b_fy] at this; exact this
theorem rZ2u (iA : A.In L) (iB : B.In L) (iU : U.In L) (iD : D.In L) (e1 : XE B A) (y1 : YE A U) (y2 : YE B D) (h2 : 1 - A.s - U.s ≤ 1 / 5 * B.s) (h1 : A.s ≤ 4 / 3 * B.s) (h4 : 1 ≤ A.s + D.s) : LR B A L ≤ B.q + (-(B.b / 2) + 3 / 20 * (1 - A.s - U.s)) := by
  have := lZ2u (In.fx iA) (In.fx iB) (In.fx iU) (In.fx iD) (e1.fx L) (y1.fx L) (y2.fx L) h2 h1 h4
  rw [LL_fx, q_fx, b_fx] at this; exact this
theorem rZ2d (iA : A.In L) (iB : B.In L) (iU : U.In L) (iD : D.In L) (e1 : XE B A) (y1 : YE U A) (y2 : YE D B) (h2 : 1 - A.s - U.s ≤ 1 / 5 * B.s) (h1 : A.s ≤ 4 / 3 * B.s) (h4 : 1 ≤ A.s + D.s) : LR B A L ≤ B.q + (-(B.b / 2) + 3 / 20 * (1 - A.s - U.s)) := by
  have := lZ2d (In.fx iA) (In.fx iB) (In.fx iU) (In.fx iD) (e1.fx L) (y1.fx L) (y2.fx L) h2 h1 h4
  rw [LL_fx, q_fx, b_fx] at this; exact this
end

section
variable {A B C D O : Sq} {L : ℝ}
theorem cornery (iA : A.In L) (iB : B.In L) (iC : C.In L) (iD : D.In L) (iO : O.In L) (y1 : YE B A) (y2 : YE D C) (x1 : XE A C) (x2 : XE B D) (x3 : XE B C) (x4 : XE C O) (x5 : XE D O)
    (h1 : 2 - A.s - B.s - C.s - D.s ≤ 4 / 25 * C.s) (h2 : 1 - B.s ≤ C.s) (h3 : 1 - A.s - D.s ≤ 1 / 2 * C.s) (h4 : 1 - A.s - B.s ≤ 2 / 5 * D.s)
    (h5 : 1 - A.s - B.s ≤ 2 / 5 * C.s) (h6 : A.s ≤ 6 / 5 * C.s) (h7 : B.s ≤ 6 / 5 * D.s) (h8 : 1 - O.s ≤ C.s) (h9 : 2 ≤ B.s + C.s + D.s + O.s) :
    A.s + B.s + C.s + D.s + O.s ≤ L + 1 := by
  have := corner (In.fy iA) (In.fy iB) (In.fy iC) (In.fy iD) (In.fy iO) y1.fy y2.fy x1.fy x2.fy x3.fy x4.fy x5.fy h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact this
theorem cornerx (iA : A.In L) (iB : B.In L) (iC : C.In L) (iD : D.In L) (iO : O.In L) (y1 : YE A B) (y2 : YE C D) (x1 : XE C A) (x2 : XE D B) (x3 : XE C B) (x4 : XE O C) (x5 : XE O D)
    (h1 : 2 - A.s - B.s - C.s - D.s ≤ 4 / 25 * C.s) (h2 : 1 - B.s ≤ C.s) (h3 : 1 - A.s - D.s ≤ 1 / 2 * C.s) (h4 : 1 - A.s - B.s ≤ 2 / 5 * D.s)
    (h5 : 1 - A.s - B.s ≤ 2 / 5 * C.s) (h6 : A.s ≤ 6 / 5 * C.s) (h7 : B.s ≤ 6 / 5 * D.s) (h8 : 1 - O.s ≤ C.s) (h9 : 2 ≤ B.s + C.s + D.s + O.s) :
    A.s + B.s + C.s + D.s + O.s ≤ L + 1 := by
  have := corner (In.fx iA) (In.fx iB) (In.fx iC) (In.fx iD) (In.fx iO) (y1.fx L) (y2.fx L) (x1.fx L) (x2.fx L) (x3.fx L) (x4.fx L) (x5.fx L) h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact this
theorem cornerxy (iA : A.In L) (iB : B.In L) (iC : C.In L) (iD : D.In L) (iO : O.In L) (y1 : YE B A) (y2 : YE D C) (x1 : XE C A) (x2 : XE D B) (x3 : XE C B) (x4 : XE O C) (x5 : XE O D)
    (h1 : 2 - A.s - B.s - C.s - D.s ≤ 4 / 25 * C.s) (h2 : 1 - B.s ≤ C.s) (h3 : 1 - A.s - D.s ≤ 1 / 2 * C.s) (h4 : 1 - A.s - B.s ≤ 2 / 5 * D.s)
    (h5 : 1 - A.s - B.s ≤ 2 / 5 * C.s) (h6 : A.s ≤ 6 / 5 * C.s) (h7 : B.s ≤ 6 / 5 * D.s) (h8 : 1 - O.s ≤ C.s) (h9 : 2 ≤ B.s + C.s + D.s + O.s) :
    A.s + B.s + C.s + D.s + O.s ≤ L + 1 := by
  have := cornery (In.fx iA) (In.fx iB) (In.fx iC) (In.fx iD) (In.fx iO) (y1.fx L) (y2.fx L) (x1.fx L) (x2.fx L) (x3.fx L) (x4.fx L) (x5.fx L) h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact this
end

/-- upper bounds for four, three and two of the five squares -/
structure Sz (S : Fin 5 → Sq) (L c4 c3 : ℝ) : Prop where
  q : ∀ i, (S 0).s + (S 1).s + (S 2).s + (S 3).s + (S 4).s - (S i).s ≤ c4
  t : ∀ i j, i ≠ j → (S 0).s + (S 1).s + (S 2).s + (S 3).s + (S 4).s - (S i).s - (S j).s ≤ c3
  p : ∀ i j k, (i ≠ j ∧ i ≠ k ∧ j ≠ k) → (S 0).s + (S 1).s + (S 2).s + (S 3).s + (S 4).s - (S i).s - (S j).s - (S k).s ≤ L
end Stanley
