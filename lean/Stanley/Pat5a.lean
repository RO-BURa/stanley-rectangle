/- Generated: the graphs for five squares, one case per range of `X`. The case trees come from a linear program; Lean checks every step. -/
import Stanley.Dir5
set_option linter.unusedVariables false
namespace Stanley

set_option maxHeartbeats 4000000 in
theorem pat0_0 {S : Fin 5 → Sq} {L : ℝ} (iS : ∀ i, (S i).In L) (h1 : 3 / 2 ≤ L) (h2 : L ≤ 5 / 3) (hz : Sz S L (L + 2 / 3) (2))
    (hT : L + 1 < (S 0).s + (S 1).s + (S 2).s + (S 3).s + (S 4).s) (x01 : XE (S 0) (S 1)) (x12 : XE (S 1) (S 2)) (x23 : XE (S 2) (S 3)) (x34 : XE (S 3) (S 4))  : False := by
  linarith only [hT, h2, (b_tan6 (iS 1)).1, (b_tan6 (iS 2)).1, (b_tan6 (iS 2)).2.2.2.1, (b_tan6 (iS 3)).1, X3 (iS 1) (iS 3) x12 x23, X5 (iS 0) (iS 4) x01 x12 x23 x34]

set_option maxHeartbeats 4000000 in
theorem pat0_1 {S : Fin 5 → Sq} {L : ℝ} (iS : ∀ i, (S i).In L) (h1 : 4 / 3 ≤ L) (h2 : L ≤ 3 / 2) (hz : Sz S L (L + 2 / 3) (L + 1 / 2))
    (hT : 2 + L / 3 < (S 0).s + (S 1).s + (S 2).s + (S 3).s + (S 4).s) (x01 : XE (S 0) (S 1)) (x12 : XE (S 1) (S 2)) (x23 : XE (S 2) (S 3)) (x34 : XE (S 3) (S 4))  : False := by
  linarith only [hT, h2, (b_tan6 (iS 1)).1, (b_tan6 (iS 2)).1, (b_tan6 (iS 2)).2.2.2.1, (b_tan6 (iS 3)).1, X3 (iS 1) (iS 3) x12 x23, X5 (iS 0) (iS 4) x01 x12 x23 x34]

set_option maxHeartbeats 4000000 in
theorem pat0_2 {S : Fin 5 → Sq} {L : ℝ} (iS : ∀ i, (S i).In L) (h1 : 6 / 5 ≤ L) (h2 : L ≤ 4 / 3) (hz : Sz S L (2) (L + 1 / 2))
    (hT : 2 + L / 3 < (S 0).s + (S 1).s + (S 2).s + (S 3).s + (S 4).s) (x01 : XE (S 0) (S 1)) (x12 : XE (S 1) (S 2)) (x23 : XE (S 2) (S 3)) (x34 : XE (S 3) (S 4))  : False := by
  linarith only [hT, h2, (b_tan6 (iS 1)).1, (b_tan6 (iS 2)).1, (b_tan6 (iS 2)).2.2.2.1, (b_tan6 (iS 3)).1, X3 (iS 1) (iS 3) x12 x23, X5 (iS 0) (iS 4) x01 x12 x23 x34]

set_option maxHeartbeats 4000000 in
theorem pat1_0 {S : Fin 5 → Sq} {L : ℝ} (iS : ∀ i, (S i).In L) (h1 : 3 / 2 ≤ L) (h2 : L ≤ 5 / 3) (hz : Sz S L (L + 2 / 3) (2))
    (hT : L + 1 < (S 0).s + (S 1).s + (S 2).s + (S 3).s + (S 4).s) (x02 : XE (S 0) (S 2)) (x12 : XE (S 1) (S 2)) (x23 : XE (S 2) (S 3)) (x34 : XE (S 3) (S 4)) (y01 : YE (S 0) (S 1)) : False := by
  linarith only [hT, h2, (b_tan6 (iS 2)).1, (b_tan6 (iS 3)).1, hz.q 4, X4 (iS 0) (iS 4) x02 x23 x34, X4 (iS 1) (iS 4) x12 x23 x34, Y2 (iS 0) (iS 1) y01]

set_option maxHeartbeats 4000000 in
theorem pat1_1 {S : Fin 5 → Sq} {L : ℝ} (iS : ∀ i, (S i).In L) (h1 : 4 / 3 ≤ L) (h2 : L ≤ 3 / 2) (hz : Sz S L (L + 2 / 3) (L + 1 / 2))
    (hT : 2 + L / 3 < (S 0).s + (S 1).s + (S 2).s + (S 3).s + (S 4).s) (x02 : XE (S 0) (S 2)) (x12 : XE (S 1) (S 2)) (x23 : XE (S 2) (S 3)) (x34 : XE (S 3) (S 4)) (y01 : YE (S 0) (S 1)) : False := by
  linarith only [hT, h2, (b_tan6 (iS 2)).1, (b_tan6 (iS 3)).1, hz.q 4, X4 (iS 0) (iS 4) x02 x23 x34, X4 (iS 1) (iS 4) x12 x23 x34, Y2 (iS 0) (iS 1) y01]

set_option maxHeartbeats 4000000 in
theorem pat1_2 {S : Fin 5 → Sq} {L : ℝ} (iS : ∀ i, (S i).In L) (h1 : 6 / 5 ≤ L) (h2 : L ≤ 4 / 3) (hz : Sz S L (2) (L + 1 / 2))
    (hT : 2 + L / 3 < (S 0).s + (S 1).s + (S 2).s + (S 3).s + (S 4).s) (x02 : XE (S 0) (S 2)) (x12 : XE (S 1) (S 2)) (x23 : XE (S 2) (S 3)) (x34 : XE (S 3) (S 4)) (y01 : YE (S 0) (S 1)) : False := by
  linarith only [hT, h2, (b_tan6 (iS 2)).1, (b_tan6 (iS 3)).1, hz.q 4, X4 (iS 0) (iS 4) x02 x23 x34, X4 (iS 1) (iS 4) x12 x23 x34, Y2 (iS 0) (iS 1) y01]

set_option maxHeartbeats 4000000 in
theorem pat2_0 {S : Fin 5 → Sq} {L : ℝ} (iS : ∀ i, (S i).In L) (h1 : 3 / 2 ≤ L) (h2 : L ≤ 5 / 3) (hz : Sz S L (L + 2 / 3) (2))
    (hT : L + 1 < (S 0).s + (S 1).s + (S 2).s + (S 3).s + (S 4).s) (x12 : XE (S 1) (S 2)) (x23 : XE (S 2) (S 3)) (x34 : XE (S 3) (S 4)) (y02 : YE (S 0) (S 2)) : False := by
  linarith only [hT, (b_tan6 (iS 2)).1, hz.q 2, (b_tan6 (iS 3)).1, (b_tan6 (iS 3)).2.2.2.1, X4 (iS 1) (iS 4) x12 x23 x34, tyu (iS 0) (iS 2) (t := 3/10) (by norm_num) y02]

set_option maxHeartbeats 4000000 in
theorem pat2_1 {S : Fin 5 → Sq} {L : ℝ} (iS : ∀ i, (S i).In L) (h1 : 4 / 3 ≤ L) (h2 : L ≤ 3 / 2) (hz : Sz S L (L + 2 / 3) (L + 1 / 2))
    (hT : 2 + L / 3 < (S 0).s + (S 1).s + (S 2).s + (S 3).s + (S 4).s) (x12 : XE (S 1) (S 2)) (x23 : XE (S 2) (S 3)) (x34 : XE (S 3) (S 4)) (y02 : YE (S 0) (S 2)) : False := by
  linarith only [hT, h2, (b_tan6 (iS 2)).1, hz.q 2, (b_tan6 (iS 3)).1, (b_tan6 (iS 3)).2.2.2.1, X4 (iS 1) (iS 4) x12 x23 x34, tyu (iS 0) (iS 2) (t := 3/10) (by norm_num) y02]

set_option maxHeartbeats 4000000 in
theorem pat2_2 {S : Fin 5 → Sq} {L : ℝ} (iS : ∀ i, (S i).In L) (h1 : 6 / 5 ≤ L) (h2 : L ≤ 4 / 3) (hz : Sz S L (2) (L + 1 / 2))
    (hT : 2 + L / 3 < (S 0).s + (S 1).s + (S 2).s + (S 3).s + (S 4).s) (x12 : XE (S 1) (S 2)) (x23 : XE (S 2) (S 3)) (x34 : XE (S 3) (S 4)) (y02 : YE (S 0) (S 2)) : False := by
  linarith only [hT, h2, (b_tan6 (iS 2)).1, hz.q 2, (b_tan6 (iS 3)).1, hz.p 1 2 4 (by decide), X4 (iS 1) (iS 4) x12 x23 x34, tyu (iS 0) (iS 2) (t := 3/10) (by norm_num) y02]

set_option maxHeartbeats 4000000 in
theorem pat3_0 {S : Fin 5 → Sq} {L : ℝ} (iS : ∀ i, (S i).In L) (h1 : 3 / 2 ≤ L) (h2 : L ≤ 5 / 3) (hz : Sz S L (L + 2 / 3) (2))
    (hT : L + 1 < (S 0).s + (S 1).s + (S 2).s + (S 3).s + (S 4).s) (x13 : XE (S 1) (S 3)) (x34 : XE (S 3) (S 4)) (y01 : YE (S 0) (S 1)) (y12 : YE (S 1) (S 2)) : False := by
  linarith only [hT, (b_tan6 (iS 1)).1, hz.q 1, (b_tan6 (iS 3)).1, (b_tan6 (iS 3)).2.2.2.1, X3 (iS 1) (iS 4) x13 x34, Y3 (iS 0) (iS 2) y01 y12]

set_option maxHeartbeats 4000000 in
theorem pat3_1 {S : Fin 5 → Sq} {L : ℝ} (iS : ∀ i, (S i).In L) (h1 : 4 / 3 ≤ L) (h2 : L ≤ 3 / 2) (hz : Sz S L (L + 2 / 3) (L + 1 / 2))
    (hT : 2 + L / 3 < (S 0).s + (S 1).s + (S 2).s + (S 3).s + (S 4).s) (x13 : XE (S 1) (S 3)) (x34 : XE (S 3) (S 4)) (y01 : YE (S 0) (S 1)) (y12 : YE (S 1) (S 2)) : False := by
  linarith only [hT, h2, (b_tan6 (iS 1)).1, hz.q 1, (b_tan6 (iS 3)).1, (b_tan6 (iS 3)).2.2.2.1, X3 (iS 1) (iS 4) x13 x34, Y3 (iS 0) (iS 2) y01 y12]

set_option maxHeartbeats 4000000 in
theorem pat3_2 {S : Fin 5 → Sq} {L : ℝ} (iS : ∀ i, (S i).In L) (h1 : 6 / 5 ≤ L) (h2 : L ≤ 4 / 3) (hz : Sz S L (2) (L + 1 / 2))
    (hT : 2 + L / 3 < (S 0).s + (S 1).s + (S 2).s + (S 3).s + (S 4).s) (x13 : XE (S 1) (S 3)) (x34 : XE (S 3) (S 4)) (y01 : YE (S 0) (S 1)) (y12 : YE (S 1) (S 2)) : False := by
  linarith only [hT, h2, (b_tan6 (iS 1)).1, hz.q 1, (b_tan6 (iS 3)).1, (b_tan6 (iS 3)).2.2.2.1, X3 (iS 1) (iS 4) x13 x34, Y3 (iS 0) (iS 2) y01 y12]

set_option maxHeartbeats 4000000 in
theorem pat4_0 {S : Fin 5 → Sq} {L : ℝ} (iS : ∀ i, (S i).In L) (h1 : 3 / 2 ≤ L) (h2 : L ≤ 5 / 3) (hz : Sz S L (L + 2 / 3) (2))
    (hT : L + 1 < (S 0).s + (S 1).s + (S 2).s + (S 3).s + (S 4).s) (x23 : XE (S 2) (S 3)) (x34 : XE (S 3) (S 4)) (y03 : YE (S 0) (S 3)) (y10 : YE (S 1) (S 0)) : False := by
  linarith only [hT, (b_tan6 (iS 0)).1, hz.q 1, (b_tan6 (iS 3)).1, hz.q 3, X3 (iS 2) (iS 4) x23 x34, Y3 (iS 1) (iS 3) y10 y03]

set_option maxHeartbeats 4000000 in
theorem pat4_1 {S : Fin 5 → Sq} {L : ℝ} (iS : ∀ i, (S i).In L) (h1 : 4 / 3 ≤ L) (h2 : L ≤ 3 / 2) (hz : Sz S L (L + 2 / 3) (L + 1 / 2))
    (hT : 2 + L / 3 < (S 0).s + (S 1).s + (S 2).s + (S 3).s + (S 4).s) (x23 : XE (S 2) (S 3)) (x34 : XE (S 3) (S 4)) (y03 : YE (S 0) (S 3)) (y10 : YE (S 1) (S 0)) : False := by
  linarith only [hT, h2, (b_tan6 (iS 0)).1, hz.q 1, (b_tan6 (iS 3)).1, hz.q 3, X3 (iS 2) (iS 4) x23 x34, Y3 (iS 1) (iS 3) y10 y03]

set_option maxHeartbeats 4000000 in
theorem pat4_2 {S : Fin 5 → Sq} {L : ℝ} (iS : ∀ i, (S i).In L) (h1 : 6 / 5 ≤ L) (h2 : L ≤ 4 / 3) (hz : Sz S L (2) (L + 1 / 2))
    (hT : 2 + L / 3 < (S 0).s + (S 1).s + (S 2).s + (S 3).s + (S 4).s) (x23 : XE (S 2) (S 3)) (x34 : XE (S 3) (S 4)) (y03 : YE (S 0) (S 3)) (y10 : YE (S 1) (S 0)) : False := by
  linarith only [hT, h2, (b_tan6 (iS 0)).1, hz.q 1, (b_tan6 (iS 3)).1, hz.q 3, X3 (iS 2) (iS 4) x23 x34, Y3 (iS 1) (iS 3) y10 y03]

set_option maxHeartbeats 4000000 in
theorem pat5_0 {S : Fin 5 → Sq} {L : ℝ} (iS : ∀ i, (S i).In L) (h1 : 3 / 2 ≤ L) (h2 : L ≤ 5 / 3) (hz : Sz S L (L + 2 / 3) (2))
    (hT : L + 1 < (S 0).s + (S 1).s + (S 2).s + (S 3).s + (S 4).s)  (y04 : YE (S 0) (S 4)) (y12 : YE (S 1) (S 2)) (y30 : YE (S 3) (S 0)) : False := by
  linarith only [hT, h1, (b_tan6 (iS 0)).1, (b_tan6 (iS 0)).2.2.2.1, Y2 (iS 1) (iS 2) y12, Y3 (iS 3) (iS 4) y30 y04]

set_option maxHeartbeats 4000000 in
theorem pat5_1 {S : Fin 5 → Sq} {L : ℝ} (iS : ∀ i, (S i).In L) (h1 : 4 / 3 ≤ L) (h2 : L ≤ 3 / 2) (hz : Sz S L (L + 2 / 3) (L + 1 / 2))
    (hT : 2 + L / 3 < (S 0).s + (S 1).s + (S 2).s + (S 3).s + (S 4).s)  (y04 : YE (S 0) (S 4)) (y12 : YE (S 1) (S 2)) (y30 : YE (S 3) (S 0)) : False := by
  linarith only [hT, h1, (b_tan6 (iS 0)).1, (b_tan6 (iS 0)).2.2.2.1, Y2 (iS 1) (iS 2) y12, Y3 (iS 3) (iS 4) y30 y04]

set_option maxHeartbeats 4000000 in
theorem pat5_2 {S : Fin 5 → Sq} {L : ℝ} (iS : ∀ i, (S i).In L) (h1 : 6 / 5 ≤ L) (h2 : L ≤ 4 / 3) (hz : Sz S L (2) (L + 1 / 2))
    (hT : 2 + L / 3 < (S 0).s + (S 1).s + (S 2).s + (S 3).s + (S 4).s)  (y04 : YE (S 0) (S 4)) (y12 : YE (S 1) (S 2)) (y30 : YE (S 3) (S 0)) : False := by
  linarith only [hT, h1, (b_tan6 (iS 0)).1, hz.p 1 3 4 (by decide), hz.p 2 3 4 (by decide), Y2 (iS 1) (iS 2) y12, Y3 (iS 3) (iS 4) y30 y04]

set_option maxHeartbeats 4000000 in
theorem pat6_0 {S : Fin 5 → Sq} {L : ℝ} (iS : ∀ i, (S i).In L) (h1 : 3 / 2 ≤ L) (h2 : L ≤ 5 / 3) (hz : Sz S L (L + 2 / 3) (2))
    (hT : L + 1 < (S 0).s + (S 1).s + (S 2).s + (S 3).s + (S 4).s) (x23 : XE (S 2) (S 3)) (x34 : XE (S 3) (S 4)) (y13 : YE (S 1) (S 3)) (y30 : YE (S 3) (S 0)) : False := by
  linarith only [hT, (b_tan6 (iS 3)).1, hz.q 3, X3 (iS 2) (iS 4) x23 x34, Y3 (iS 1) (iS 0) y13 y30]

set_option maxHeartbeats 4000000 in
theorem pat6_1 {S : Fin 5 → Sq} {L : ℝ} (iS : ∀ i, (S i).In L) (h1 : 4 / 3 ≤ L) (h2 : L ≤ 3 / 2) (hz : Sz S L (L + 2 / 3) (L + 1 / 2))
    (hT : 2 + L / 3 < (S 0).s + (S 1).s + (S 2).s + (S 3).s + (S 4).s) (x23 : XE (S 2) (S 3)) (x34 : XE (S 3) (S 4)) (y13 : YE (S 1) (S 3)) (y30 : YE (S 3) (S 0)) : False := by
  linarith only [hT, h2, (b_tan6 (iS 3)).1, hz.q 3, X3 (iS 2) (iS 4) x23 x34, Y3 (iS 1) (iS 0) y13 y30]

set_option maxHeartbeats 4000000 in
theorem pat6_2 {S : Fin 5 → Sq} {L : ℝ} (iS : ∀ i, (S i).In L) (h1 : 6 / 5 ≤ L) (h2 : L ≤ 4 / 3) (hz : Sz S L (2) (L + 1 / 2))
    (hT : 2 + L / 3 < (S 0).s + (S 1).s + (S 2).s + (S 3).s + (S 4).s) (x23 : XE (S 2) (S 3)) (x34 : XE (S 3) (S 4)) (y13 : YE (S 1) (S 3)) (y30 : YE (S 3) (S 0)) : False := by
  linarith only [hT, h2, (b_tan6 (iS 3)).1, hz.q 3, X3 (iS 2) (iS 4) x23 x34, Y3 (iS 1) (iS 0) y13 y30]

set_option maxHeartbeats 4000000 in
theorem pat7_0 {S : Fin 5 → Sq} {L : ℝ} (iS : ∀ i, (S i).In L) (h1 : 3 / 2 ≤ L) (h2 : L ≤ 5 / 3) (hz : Sz S L (L + 2 / 3) (2))
    (hT : L + 1 < (S 0).s + (S 1).s + (S 2).s + (S 3).s + (S 4).s)  (y01 : YE (S 0) (S 1)) (y12 : YE (S 1) (S 2)) (y23 : YE (S 2) (S 3)) : False := by
  linarith only [hT, h1, (b_tan6 (iS 1)).1, (b_tan6 (iS 2)).1, s_le_one (iS 4), Y4 (iS 0) (iS 3) y01 y12 y23, tyu (iS 1) (iS 2) (t := 3/10) (by norm_num) y12, tyd (iS 1) (iS 2) (t := 3/10) (by norm_num) y12]

set_option maxHeartbeats 4000000 in
theorem pat7_1 {S : Fin 5 → Sq} {L : ℝ} (iS : ∀ i, (S i).In L) (h1 : 4 / 3 ≤ L) (h2 : L ≤ 3 / 2) (hz : Sz S L (L + 2 / 3) (L + 1 / 2))
    (hT : 2 + L / 3 < (S 0).s + (S 1).s + (S 2).s + (S 3).s + (S 4).s)  (y01 : YE (S 0) (S 1)) (y12 : YE (S 1) (S 2)) (y23 : YE (S 2) (S 3)) : False := by
  linarith only [hT, (b_tan6 (iS 1)).1, (b_tan6 (iS 2)).1, s_le_one (iS 4), hz.p 0 1 3 (by decide), hz.p 0 2 3 (by decide), Y4 (iS 0) (iS 3) y01 y12 y23, tyd (iS 1) (iS 2) (t := 3/10) (by norm_num) y12]

set_option maxHeartbeats 4000000 in
theorem pat7_2 {S : Fin 5 → Sq} {L : ℝ} (iS : ∀ i, (S i).In L) (h1 : 6 / 5 ≤ L) (h2 : L ≤ 4 / 3) (hz : Sz S L (2) (L + 1 / 2))
    (hT : 2 + L / 3 < (S 0).s + (S 1).s + (S 2).s + (S 3).s + (S 4).s)  (y01 : YE (S 0) (S 1)) (y12 : YE (S 1) (S 2)) (y23 : YE (S 2) (S 3)) : False := by
  linarith only [hT, h2, (b_tan6 (iS 1)).1, (b_tan6 (iS 2)).1, s_le_one (iS 4), hz.p 0 1 3 (by decide), hz.p 0 2 3 (by decide), Y4 (iS 0) (iS 3) y01 y12 y23]

set_option maxHeartbeats 4000000 in
theorem pat10_0 {S : Fin 5 → Sq} {L : ℝ} (iS : ∀ i, (S i).In L) (h1 : 3 / 2 ≤ L) (h2 : L ≤ 5 / 3) (hz : Sz S L (L + 2 / 3) (2))
    (hT : L + 1 < (S 0).s + (S 1).s + (S 2).s + (S 3).s + (S 4).s) (x13 : XE (S 1) (S 3)) (x23 : XE (S 2) (S 3)) (x30 : XE (S 3) (S 0)) (x34 : XE (S 3) (S 4)) (y04 : YE (S 0) (S 4)) (y12 : YE (S 1) (S 2)) : False := by
  rcases le_total ((S 1).s - 1293/1000 * (S 3).s) 0 with k1 | k1
  swap
  · linarith only [hT, h1, (b_tan6 (iS 3)).1, X3 (iS 1) (iS 0) x13 x30, X3 (iS 1) (iS 4) x13 x34, Y2 (iS 0) (iS 4) y04, Y2 (iS 1) (iS 2) y12, k1]
  rcases le_total ((S 2).s - 1293/1000 * (S 3).s) 0 with k2 | k2
  swap
  · linarith only [hT, h1, (b_tan6 (iS 3)).1, X3 (iS 2) (iS 0) x23 x30, X3 (iS 2) (iS 4) x23 x34, Y2 (iS 0) (iS 4) y04, Y2 (iS 1) (iS 2) y12, k2]
  rcases le_total ((S 0).s - 1293/1000 * (S 3).s) 0 with k3 | k3
  swap
  · linarith only [hT, h1, (b_tan6 (iS 3)).1, X3 (iS 1) (iS 0) x13 x30, X3 (iS 2) (iS 0) x23 x30, Y2 (iS 0) (iS 4) y04, Y2 (iS 1) (iS 2) y12, k3]
  rcases le_total (- 1293/1000 * (S 3).s + (S 4).s) 0 with k4 | k4
  swap
  · linarith only [hT, h1, (b_tan6 (iS 3)).1, X3 (iS 1) (iS 4) x13 x34, X3 (iS 2) (iS 4) x23 x34, Y2 (iS 0) (iS 4) y04, Y2 (iS 1) (iS 2) y12, k4]
  have k5 := combLR (lP (iS 3) (iS 1) (iS 2) x13 x23 y12 (by linarith only [k1]) (by linarith only [k2])) (rP (iS 3) (iS 0) (iS 4) x30 x34 y04 (by linarith only [k3]) (by linarith only [k4]))
  linarith only [hT, k5]

set_option maxHeartbeats 4000000 in
theorem pat10_1 {S : Fin 5 → Sq} {L : ℝ} (iS : ∀ i, (S i).In L) (h1 : 4 / 3 ≤ L) (h2 : L ≤ 3 / 2) (hz : Sz S L (L + 2 / 3) (L + 1 / 2))
    (hT : 2 + L / 3 < (S 0).s + (S 1).s + (S 2).s + (S 3).s + (S 4).s) (x13 : XE (S 1) (S 3)) (x23 : XE (S 2) (S 3)) (x30 : XE (S 3) (S 0)) (x34 : XE (S 3) (S 4)) (y04 : YE (S 0) (S 4)) (y12 : YE (S 1) (S 2)) : False := by
  rcases le_total ((S 1).s - 1293/1000 * (S 3).s) 0 with k1 | k1
  swap
  · linarith only [hT, h2, (b_tan6 (iS 3)).1, X3 (iS 1) (iS 0) x13 x30, X3 (iS 1) (iS 4) x13 x34, Y2 (iS 0) (iS 4) y04, Y2 (iS 1) (iS 2) y12, k1]
  rcases le_total ((S 2).s - 1293/1000 * (S 3).s) 0 with k2 | k2
  swap
  · linarith only [hT, h2, (b_tan6 (iS 3)).1, X3 (iS 2) (iS 0) x23 x30, X3 (iS 2) (iS 4) x23 x34, Y2 (iS 0) (iS 4) y04, Y2 (iS 1) (iS 2) y12, k2]
  rcases le_total ((S 0).s - 1293/1000 * (S 3).s) 0 with k3 | k3
  swap
  · linarith only [hT, h2, (b_tan6 (iS 3)).1, X3 (iS 1) (iS 0) x13 x30, X3 (iS 2) (iS 0) x23 x30, Y2 (iS 0) (iS 4) y04, Y2 (iS 1) (iS 2) y12, k3]
  rcases le_total (- 1293/1000 * (S 3).s + (S 4).s) 0 with k4 | k4
  swap
  · linarith only [hT, h2, (b_tan6 (iS 3)).1, X3 (iS 1) (iS 4) x13 x34, X3 (iS 2) (iS 4) x23 x34, Y2 (iS 0) (iS 4) y04, Y2 (iS 1) (iS 2) y12, k4]
  have k5 := combLR (lP (iS 3) (iS 1) (iS 2) x13 x23 y12 (by linarith only [k1]) (by linarith only [k2])) (rP (iS 3) (iS 0) (iS 4) x30 x34 y04 (by linarith only [k3]) (by linarith only [k4]))
  linarith only [hT, h2, k5]

set_option maxHeartbeats 4000000 in
theorem pat10_2 {S : Fin 5 → Sq} {L : ℝ} (iS : ∀ i, (S i).In L) (h1 : 6 / 5 ≤ L) (h2 : L ≤ 4 / 3) (hz : Sz S L (2) (L + 1 / 2))
    (hT : 2 + L / 3 < (S 0).s + (S 1).s + (S 2).s + (S 3).s + (S 4).s) (x13 : XE (S 1) (S 3)) (x23 : XE (S 2) (S 3)) (x30 : XE (S 3) (S 0)) (x34 : XE (S 3) (S 4)) (y04 : YE (S 0) (S 4)) (y12 : YE (S 1) (S 2)) : False := by
  rcases le_total ((S 0).s - 1293/1000 * (S 3).s) 0 with k1 | k1
  swap
  · linarith only [hT, h2, (b_tan6 (iS 3)).1, hz.q 3, X3 (iS 1) (iS 0) x13 x30, X3 (iS 2) (iS 0) x23 x30, Y2 (iS 0) (iS 4) y04, k1]
  rcases le_total (- 1293/1000 * (S 3).s + (S 4).s) 0 with k2 | k2
  swap
  · linarith only [hT, h2, (b_tan6 (iS 3)).1, hz.q 3, X3 (iS 1) (iS 4) x13 x34, X3 (iS 2) (iS 4) x23 x34, Y2 (iS 0) (iS 4) y04, k2]
  have k3 := combR (lF (iS 1) x13) (rP (iS 3) (iS 0) (iS 4) x30 x34 y04 (by linarith only [k1]) (by linarith only [k2]))
  linarith only [hT, h2, (b_tan6 (iS 3)).1, hz.q 3, X3 (iS 2) (iS 0) x23 x30, X3 (iS 2) (iS 4) x23 x34, Y2 (iS 1) (iS 2) y12, k3]

set_option maxHeartbeats 4000000 in
theorem pat11_0 {S : Fin 5 → Sq} {L : ℝ} (iS : ∀ i, (S i).In L) (h1 : 3 / 2 ≤ L) (h2 : L ≤ 5 / 3) (hz : Sz S L (L + 2 / 3) (2))
    (hT : L + 1 < (S 0).s + (S 1).s + (S 2).s + (S 3).s + (S 4).s) (x13 : XE (S 1) (S 3)) (x23 : XE (S 2) (S 3)) (x34 : XE (S 3) (S 4)) (y03 : YE (S 0) (S 3)) (y04 : YE (S 0) (S 4)) (y12 : YE (S 1) (S 2)) : False := by
  rcases le_total ((S 1).s - 1293/1000 * (S 3).s) 0 with k1 | k1
  swap
  · linarith only [hT, h1, (b_tan6 (iS 3)).1, X3 (iS 1) (iS 4) x13 x34, Y2 (iS 0) (iS 4) y04, Y2 (iS 1) (iS 2) y12, tyu (iS 0) (iS 3) (t := 3/10) (by norm_num) y03, k1]
  rcases le_total ((S 2).s - 1293/1000 * (S 3).s) 0 with k2 | k2
  swap
  · linarith only [hT, h1, (b_tan6 (iS 3)).1, X3 (iS 2) (iS 4) x23 x34, Y2 (iS 0) (iS 4) y04, Y2 (iS 1) (iS 2) y12, tyu (iS 0) (iS 3) (t := 3/10) (by norm_num) y03, k2]
  have k3 := combL (lP (iS 3) (iS 1) (iS 2) x13 x23 y12 (by linarith only [k1]) (by linarith only [k2])) (rF (iS 4) x34)
  rcases le_total (- (S 0).s - 1/3 * (S 3).s - (S 4).s) (-1) with k4 | k4
  swap
  · linarith only [hT, h1, (b_tan6 (iS 3)).1, Y2 (iS 1) (iS 2) y12, tyu (iS 0) (iS 3) (t := 3/10) (by norm_num) y03, k3, k4]
  rcases le_total (- (S 0).s - 1/3 * (S 3).s - (S 4).s) (-1) with k5 | k5
  swap
  · linarith only [hT, h1, (b_tan6 (iS 3)).1, Y2 (iS 1) (iS 2) y12, tyu (iS 0) (iS 3) (t := 3/10) (by norm_num) y03, k3, k5]
  rcases le_total (- 4/3 * (S 3).s + (S 4).s) 0 with k6 | k6
  swap
  · linarith only [hT, h1, (b_tan6 (iS 3)).1, Y2 (iS 0) (iS 4) y04, Y2 (iS 1) (iS 2) y12, k3, k6]
  have k7 := combL (lP (iS 3) (iS 1) (iS 2) x13 x23 y12 (by linarith only [k1]) (by linarith only [k2])) (rSd (iS 4) (iS 3) (iS 0) (iS 0) x34 y04 y03 (by linarith only [k6]) (by linarith only [k5]) (by linarith only [k5]))
  linarith only [hT, h1, Y2 (iS 0) (iS 3) y03, Y2 (iS 0) (iS 4) y04, Y2 (iS 1) (iS 2) y12, k7]

set_option maxHeartbeats 4000000 in
theorem pat11_1 {S : Fin 5 → Sq} {L : ℝ} (iS : ∀ i, (S i).In L) (h1 : 4 / 3 ≤ L) (h2 : L ≤ 3 / 2) (hz : Sz S L (L + 2 / 3) (L + 1 / 2))
    (hT : 2 + L / 3 < (S 0).s + (S 1).s + (S 2).s + (S 3).s + (S 4).s) (x13 : XE (S 1) (S 3)) (x23 : XE (S 2) (S 3)) (x34 : XE (S 3) (S 4)) (y03 : YE (S 0) (S 3)) (y04 : YE (S 0) (S 4)) (y12 : YE (S 1) (S 2)) : False := by
  rcases le_total ((S 1).s - 1293/1000 * (S 3).s) 0 with k1 | k1
  swap
  · linarith only [hT, hz.q 2, (b_tan6 (iS 3)).1, X3 (iS 1) (iS 4) x13 x34, Y2 (iS 0) (iS 4) y04, Y2 (iS 1) (iS 2) y12, tyu (iS 0) (iS 3) (t := 3/10) (by norm_num) y03, k1]
  rcases le_total ((S 2).s - 1293/1000 * (S 3).s) 0 with k2 | k2
  swap
  · linarith only [hT, hz.q 1, (b_tan6 (iS 3)).1, X3 (iS 2) (iS 4) x23 x34, Y2 (iS 0) (iS 4) y04, Y2 (iS 1) (iS 2) y12, tyu (iS 0) (iS 3) (t := 3/10) (by norm_num) y03, k2]
  have k3 := combL (lP (iS 3) (iS 1) (iS 2) x13 x23 y12 (by linarith only [k1]) (by linarith only [k2])) (rF (iS 4) x34)
  rcases le_total (- (S 0).s - 1/3 * (S 3).s - (S 4).s) (-1) with k4 | k4
  swap
  · linarith only [hT, h2, (b_tan6 (iS 3)).1, Y2 (iS 1) (iS 2) y12, tyu (iS 0) (iS 3) (t := 3/10) (by norm_num) y03, k3, k4]
  rcases le_total (- (S 0).s - 1/3 * (S 3).s - (S 4).s) (-1) with k5 | k5
  swap
  · linarith only [hT, h2, (b_tan6 (iS 3)).1, Y2 (iS 1) (iS 2) y12, tyu (iS 0) (iS 3) (t := 3/10) (by norm_num) y03, k3, k5]
  rcases le_total (- 4/3 * (S 3).s + (S 4).s) 0 with k6 | k6
  swap
  · linarith only [hT, h2, (b_tan6 (iS 3)).1, Y2 (iS 0) (iS 4) y04, Y2 (iS 1) (iS 2) y12, k3, k6]
  have k7 := combL (lP (iS 3) (iS 1) (iS 2) x13 x23 y12 (by linarith only [k1]) (by linarith only [k2])) (rSd (iS 4) (iS 3) (iS 0) (iS 0) x34 y04 y03 (by linarith only [k6]) (by linarith only [k5]) (by linarith only [k5]))
  linarith only [hT, h2, Y2 (iS 0) (iS 3) y03, Y2 (iS 0) (iS 4) y04, Y2 (iS 1) (iS 2) y12, k7]

set_option maxHeartbeats 4000000 in
theorem pat11_2 {S : Fin 5 → Sq} {L : ℝ} (iS : ∀ i, (S i).In L) (h1 : 6 / 5 ≤ L) (h2 : L ≤ 4 / 3) (hz : Sz S L (2) (L + 1 / 2))
    (hT : 2 + L / 3 < (S 0).s + (S 1).s + (S 2).s + (S 3).s + (S 4).s) (x13 : XE (S 1) (S 3)) (x23 : XE (S 2) (S 3)) (x34 : XE (S 3) (S 4)) (y03 : YE (S 0) (S 3)) (y04 : YE (S 0) (S 4)) (y12 : YE (S 1) (S 2)) : False := by
  rcases le_total ((S 1).s - 1293/1000 * (S 3).s) 0 with k1 | k1
  swap
  · linarith only [hT, h1, (b_tan6 (iS 3)).1, hz.q 3, X3 (iS 1) (iS 4) x13 x34, Y2 (iS 1) (iS 2) y12, tyu (iS 0) (iS 3) (t := 3/10) (by norm_num) y03, k1]
  rcases le_total ((S 2).s - 1293/1000 * (S 3).s) 0 with k2 | k2
  swap
  · linarith only [hT, h1, (b_tan6 (iS 3)).1, hz.q 3, X3 (iS 2) (iS 4) x23 x34, Y2 (iS 1) (iS 2) y12, tyu (iS 0) (iS 3) (t := 3/10) (by norm_num) y03, k2]
  have k3 := combL (lP (iS 3) (iS 1) (iS 2) x13 x23 y12 (by linarith only [k1]) (by linarith only [k2])) (rF (iS 4) x34)
  linarith only [hT, h2, (b_tan6 (iS 3)).1, hz.q 3, tyu (iS 0) (iS 3) (t := 3/10) (by norm_num) y03, k3]

set_option maxHeartbeats 4000000 in
theorem pat13_0 {S : Fin 5 → Sq} {L : ℝ} (iS : ∀ i, (S i).In L) (h1 : 3 / 2 ≤ L) (h2 : L ≤ 5 / 3) (hz : Sz S L (L + 2 / 3) (2))
    (hT : L + 1 < (S 0).s + (S 1).s + (S 2).s + (S 3).s + (S 4).s) (x23 : XE (S 2) (S 3)) (x34 : XE (S 3) (S 4)) (y03 : YE (S 0) (S 3)) (y04 : YE (S 0) (S 4)) (y12 : YE (S 1) (S 2)) (y13 : YE (S 1) (S 3)) : False := by
  rcases le_total (- (S 0).s - 1/5 * (S 3).s - (S 4).s) (-1) with k1 | k1
  swap
  · linarith only [hT, h1, (b_tan6 (iS 3)).1, X3 (iS 2) (iS 4) x23 x34, Y2 (iS 1) (iS 2) y12, tyu (iS 0) (iS 3) (t := 3/10) (by norm_num) y03, tyu (iS 1) (iS 3) (t := 3/10) (by norm_num) y13, k1]
  rcases le_total (- 4/3 * (S 3).s + (S 4).s) 0 with k2 | k2
  swap
  · linarith only [hT, h1, (b_tan6 (iS 3)).1, X3 (iS 2) (iS 4) x23 x34, Y2 (iS 0) (iS 4) y04, Y2 (iS 1) (iS 2) y12, tyu (iS 1) (iS 3) (t := 3/10) (by norm_num) y13, k2]
  rcases le_total (- (S 0).s - (S 4).s) (-1) with k3 | k3
  swap
  · have k4 := comb (lF (iS 2) x23) (rT2d (iS 4) (iS 3) (iS 0) (iS 0) x34 y04 y03 (by linarith only [k1]) (by linarith only [k2]) (by linarith only [k1]) (by linarith only [k3]))
    linarith only [hT, h1, Y2 (iS 0) (iS 3) y03, Y2 (iS 0) (iS 4) y04, Y2 (iS 1) (iS 2) y12, Y2 (iS 1) (iS 3) y13, k4]
  have k5 := comb (lF (iS 2) x23) (rZ2d (iS 4) (iS 3) (iS 0) (iS 0) x34 y04 y03 (by linarith only [k1]) (by linarith only [k2]) (by linarith only [k3]))
  linarith only [hT, h1, Y2 (iS 0) (iS 3) y03, Y2 (iS 0) (iS 4) y04, Y2 (iS 1) (iS 2) y12, Y2 (iS 1) (iS 3) y13, k5]

set_option maxHeartbeats 4000000 in
theorem pat13_1 {S : Fin 5 → Sq} {L : ℝ} (iS : ∀ i, (S i).In L) (h1 : 4 / 3 ≤ L) (h2 : L ≤ 3 / 2) (hz : Sz S L (L + 2 / 3) (L + 1 / 2))
    (hT : 2 + L / 3 < (S 0).s + (S 1).s + (S 2).s + (S 3).s + (S 4).s) (x23 : XE (S 2) (S 3)) (x34 : XE (S 3) (S 4)) (y03 : YE (S 0) (S 3)) (y04 : YE (S 0) (S 4)) (y12 : YE (S 1) (S 2)) (y13 : YE (S 1) (S 3)) : False := by
  rcases le_total (- (S 0).s - 1/5 * (S 3).s - (S 4).s) (-1) with k1 | k1
  swap
  · linarith only [hT, h1, (b_tan6 (iS 3)).1, X3 (iS 2) (iS 4) x23 x34, Y2 (iS 1) (iS 2) y12, tyu (iS 0) (iS 3) (t := 3/10) (by norm_num) y03, tyu (iS 1) (iS 3) (t := 3/10) (by norm_num) y13, k1]
  rcases le_total (- 4/3 * (S 3).s + (S 4).s) 0 with k2 | k2
  swap
  · linarith only [hT, hz.q 0, (b_tan6 (iS 3)).1, X3 (iS 2) (iS 4) x23 x34, Y2 (iS 0) (iS 4) y04, Y2 (iS 1) (iS 2) y12, tyu (iS 1) (iS 3) (t := 3/10) (by norm_num) y13, k2]
  rcases le_total (- (S 0).s - (S 4).s) (-1) with k3 | k3
  swap
  · have k4 := comb (lF (iS 2) x23) (rT2d (iS 4) (iS 3) (iS 0) (iS 0) x34 y04 y03 (by linarith only [k1]) (by linarith only [k2]) (by linarith only [k1]) (by linarith only [k3]))
    linarith only [hT, Y2 (iS 0) (iS 3) y03, Y2 (iS 0) (iS 4) y04, Y2 (iS 1) (iS 2) y12, Y2 (iS 1) (iS 3) y13, k4]
  have k5 := comb (lF (iS 2) x23) (rZ2d (iS 4) (iS 3) (iS 0) (iS 0) x34 y04 y03 (by linarith only [k1]) (by linarith only [k2]) (by linarith only [k3]))
  linarith only [hT, Y2 (iS 0) (iS 3) y03, Y2 (iS 0) (iS 4) y04, Y2 (iS 1) (iS 2) y12, Y2 (iS 1) (iS 3) y13, k5]

set_option maxHeartbeats 4000000 in
theorem pat13_2 {S : Fin 5 → Sq} {L : ℝ} (iS : ∀ i, (S i).In L) (h1 : 6 / 5 ≤ L) (h2 : L ≤ 4 / 3) (hz : Sz S L (2) (L + 1 / 2))
    (hT : 2 + L / 3 < (S 0).s + (S 1).s + (S 2).s + (S 3).s + (S 4).s) (x23 : XE (S 2) (S 3)) (x34 : XE (S 3) (S 4)) (y03 : YE (S 0) (S 3)) (y04 : YE (S 0) (S 4)) (y12 : YE (S 1) (S 2)) (y13 : YE (S 1) (S 3)) : False := by
  rcases le_total (- (S 0).s - 1/5 * (S 3).s - (S 4).s) (-1) with k1 | k1
  swap
  · linarith only [hT, h1, (b_tan6 (iS 3)).1, X3 (iS 2) (iS 4) x23 x34, Y2 (iS 1) (iS 2) y12, tyu (iS 0) (iS 3) (t := 3/10) (by norm_num) y03, tyu (iS 1) (iS 3) (t := 3/10) (by norm_num) y13, k1]
  rcases le_total (- 4/3 * (S 3).s + (S 4).s) 0 with k2 | k2
  swap
  · linarith only [hT, h1, (b_tan6 (iS 3)).1, hz.q 3, X3 (iS 2) (iS 4) x23 x34, Y2 (iS 0) (iS 4) y04, tyu (iS 1) (iS 3) (t := 3/10) (by norm_num) y13, k2]
  rcases le_total (- (S 0).s - (S 4).s) (-1) with k3 | k3
  swap
  · have k4 := comb (lF (iS 2) x23) (rT2d (iS 4) (iS 3) (iS 0) (iS 0) x34 y04 y03 (by linarith only [k1]) (by linarith only [k2]) (by linarith only [k1]) (by linarith only [k3]))
    linarith only [hT, hz.q 2, hz.q 4, Y2 (iS 0) (iS 4) y04, Y2 (iS 1) (iS 2) y12, k4]
  have k5 := comb (lF (iS 2) x23) (rZ2d (iS 4) (iS 3) (iS 0) (iS 0) x34 y04 y03 (by linarith only [k1]) (by linarith only [k2]) (by linarith only [k3]))
  linarith only [hT, hz.q 2, hz.q 3, hz.q 4, k3, k5]
end Stanley
