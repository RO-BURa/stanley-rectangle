/- Generated: the graphs for five squares, one case per range of `X`. The case trees come from a linear program; Lean checks every step. -/
import Stanley.Dir5
set_option linter.unusedVariables false
namespace Stanley

set_option maxHeartbeats 4000000 in
theorem pat12_0 {S : Fin 5 → Sq} {L : ℝ} (iS : ∀ i, (S i).In L) (h1 : 3 / 2 ≤ L) (h2 : L ≤ 5 / 3) (hz : Sz S L (L + 2 / 3) (2))
    (hT : L + 1 < (S 0).s + (S 1).s + (S 2).s + (S 3).s + (S 4).s) (x01 : XE (S 0) (S 1)) (x14 : XE (S 1) (S 4)) (x23 : XE (S 2) (S 3)) (x34 : XE (S 3) (S 4)) (y02 : YE (S 0) (S 2)) (y03 : YE (S 0) (S 3)) (y12 : YE (S 1) (S 2)) (y13 : YE (S 1) (S 3)) : False := by
  rcases le_total (- (S 1).s - (S 2).s - 1/3 * (S 3).s) (-1) with k1 | k1
  swap
  · rcases le_total (- (S 0).s - 1/3 * (S 1).s - (S 3).s) (-1) with k2 | k2
    swap
    · linarith only [hT, (b_tan6 (iS 1)).1, (b_tan6 (iS 3)).1, X3 (iS 0) (iS 4) x01 x14, X3 (iS 2) (iS 4) x23 x34, Y2 (iS 0) (iS 2) y02, k1, k2]
    rcases le_total (- (S 0).s - 1/3 * (S 1).s - (S 3).s) (-1) with k3 | k3
    swap
    · linarith only [hT, (b_tan6 (iS 1)).1, (b_tan6 (iS 3)).1, X3 (iS 0) (iS 4) x01 x14, X3 (iS 2) (iS 4) x23 x34, Y2 (iS 0) (iS 2) y02, k1, k3]
    rcases le_total ((S 0).s - 4/3 * (S 1).s) 0 with k4 | k4
    swap
    · rcases le_total (- 1/2 * (S 1).s - (S 4).s) (-1) with k5 | k5
      swap
      · rcases le_total (- (S 0).s - (S 2).s - 1/3 * (S 3).s) (-1) with k6 | k6
        swap
        · linarith only [hT, (b_tan6 (iS 1)).1, (b_tan6 (iS 3)).1, X3 (iS 0) (iS 4) x01 x14, X3 (iS 2) (iS 4) x23 x34, tyu (iS 0) (iS 3) (t := 3/10) (by norm_num) y03, k4, k6]
        rcases le_total (- (S 0).s - (S 2).s - 1/3 * (S 3).s) (-1) with k7 | k7
        swap
        · linarith only [hT, (b_tan6 (iS 1)).1, (b_tan6 (iS 3)).1, X3 (iS 0) (iS 4) x01 x14, X3 (iS 2) (iS 4) x23 x34, tyu (iS 0) (iS 3) (t := 3/10) (by norm_num) y03, k4, k7]
        rcases le_total ((S 2).s - 4/3 * (S 3).s) 0 with k8 | k8
        swap
        · linarith only [hT, (b_tan6 (iS 1)).1, (b_tan6 (iS 3)).1, X3 (iS 0) (iS 4) x01 x14, X3 (iS 2) (iS 4) x23 x34, Y2 (iS 0) (iS 2) y02, k1, k8]
        have k9 := comb (lSd (iS 2) (iS 3) (iS 0) (iS 0) x23 y02 y03 (by linarith only [k8]) (by linarith only [k7]) (by linarith only [k7])) (rF (iS 4) x34)
        rcases le_total (- 1/2 * (S 3).s - (S 4).s) (-1) with k10 | k10
        swap
        · rcases le_total (- (S 0).s - (S 2).s - 1/5 * (S 3).s) (-1) with k11 | k11
          swap
          · linarith only [hT, (b_tan6 (iS 1)).1, (b_tan6 (iS 3)).1, X3 (iS 0) (iS 4) x01 x14, tyu (iS 0) (iS 3) (t := 3/10) (by norm_num) y03, k4, k9, k11]
          rcases le_total (- (S 0).s - (S 2).s - 1/5 * (S 3).s) (-1) with k12 | k12
          swap
          · linarith only [hT, (b_tan6 (iS 1)).1, (b_tan6 (iS 3)).1, X3 (iS 0) (iS 4) x01 x14, tyu (iS 0) (iS 3) (t := 3/10) (by norm_num) y03, k4, k9, k12]
          rcases le_total ((S 0).s + (S 2).s) 1 with k13 | k13
          swap
          · have k14 := comb (lZ2d (iS 2) (iS 3) (iS 0) (iS 0) x23 y02 y03 (by linarith only [k12]) (by linarith only [k8]) (by linarith only [k13])) (rF (iS 4) x34)
            linarith only [hT, (b_tan6 (iS 1)).1, X3 (iS 0) (iS 4) x01 x14, Y2 (iS 0) (iS 3) y03, k1, k13, k14]
          have k15 := comb (lT2d (iS 2) (iS 3) (iS 0) (iS 0) x23 y02 y03 (by linarith only [k12]) (by linarith only [k8]) (by linarith only [k12]) (by linarith only [k13])) (rF (iS 4) x34)
          linarith only [hT, (b_tan6 (iS 1)).1, X3 (iS 0) (iS 4) x01 x14, Y2 (iS 0) (iS 3) y03, k1, k4, k15]
        have k16 := comb (lSd (iS 2) (iS 3) (iS 0) (iS 0) x23 y02 y03 (by linarith only [k8]) (by linarith only [k7]) (by linarith only [k7])) (rO (iS 4) (iS 3) x34 (by linarith only [k10]))
        linarith only [hT, (b_tan6 (iS 1)).1, X3 (iS 0) (iS 4) x01 x14, Y2 (iS 0) (iS 2) y02, Y2 (iS 0) (iS 3) y03, k1, k16]
      have k17 := comb (lF (iS 0) x01) (rO (iS 4) (iS 1) x14 (by linarith only [k5]))
      rcases le_total (- 1/2 * (S 3).s - (S 4).s) (-1) with k18 | k18
      swap
      · linarith only [hT, (b_tan6 (iS 1)).1, Y2 (iS 0) (iS 2) y02, k1, k2, k5, k17, k18]
      have k19 := comb (lF (iS 2) x23) (rO (iS 4) (iS 3) x34 (by linarith only [k18]))
      linarith only [hT, (b_tan6 (iS 1)).1, (b_tan6 (iS 3)).1, Y2 (iS 0) (iS 2) y02, tyu (iS 0) (iS 3) (t := 3/10) (by norm_num) y03, k1, k17, k19]
    have k20 := comb (lSu (iS 0) (iS 1) (iS 3) (iS 3) x01 y03 y13 (by linarith only [k4]) (by linarith only [k3]) (by linarith only [k3])) (rF (iS 4) x14)
    rcases le_total (- (S 0).s - 1/5 * (S 1).s - (S 3).s) (-1) with k21 | k21
    swap
    · linarith only [hT, (b_tan6 (iS 1)).1, (b_tan6 (iS 3)).1, X3 (iS 2) (iS 4) x23 x34, k1, k4, k20, k21]
    rcases le_total (- (S 0).s - 1/5 * (S 1).s - (S 3).s) (-1) with k22 | k22
    swap
    · linarith only [hT, (b_tan6 (iS 1)).1, (b_tan6 (iS 3)).1, X3 (iS 2) (iS 4) x23 x34, k1, k4, k20, k22]
    rcases le_total ((S 0).s + (S 3).s) 1 with k23 | k23
    swap
    · linarith only [hT, (b_tan6 (iS 1)).1, X3 (iS 2) (iS 4) x23 x34, tyu (iS 0) (iS 3) (t := 1/20) (by norm_num) y03, k1, k4, k20, k23]
    have k24 := comb (lT2u (iS 0) (iS 1) (iS 3) (iS 3) x01 y03 y13 (by linarith only [k22]) (by linarith only [k4]) (by linarith only [k22]) (by linarith only [k23])) (rF (iS 4) x14)
    linarith only [hT, (b_tan6 (iS 3)).1, X3 (iS 2) (iS 4) x23 x34, tyu (iS 0) (iS 3) (t := 3/10) (by norm_num) y03, k1, k4, k24]
  rcases le_total (- (S 1).s - (S 2).s - 1/3 * (S 3).s) (-1) with k25 | k25
  swap
  · rcases le_total ((S 2).s - 4/3 * (S 3).s) 0 with k26 | k26
    swap
    · linarith only [hT, (b_tan6 (iS 1)).1, (b_tan6 (iS 3)).1, X3 (iS 0) (iS 4) x01 x14, X3 (iS 2) (iS 4) x23 x34, Y2 (iS 0) (iS 2) y02, k25, k26]
    rcases le_total (- 1/2 * (S 3).s - (S 4).s) (-1) with k27 | k27
    swap
    · rcases le_total (- (S 0).s - (S 2).s - 1/3 * (S 3).s) (-1) with k28 | k28
      swap
      · rcases le_total (- 1/2 * (S 3).s - (S 4).s) (-1) with k29 | k29
        swap
        · rcases le_total (- (S 0).s - 1/3 * (S 1).s - (S 3).s) (-1) with k30 | k30
          swap
          · linarith only [hT, (b_tan6 (iS 1)).1, (b_tan6 (iS 3)).1, X3 (iS 0) (iS 4) x01 x14, X3 (iS 2) (iS 4) x23 x34, k25, k28, k30]
          rcases le_total (- (S 0).s - 1/3 * (S 1).s - (S 3).s) (-1) with k31 | k31
          swap
          · linarith only [hT, (b_tan6 (iS 1)).1, (b_tan6 (iS 3)).1, X3 (iS 0) (iS 4) x01 x14, X3 (iS 2) (iS 4) x23 x34, k25, k28, k31]
          rcases le_total ((S 0).s - 4/3 * (S 1).s) 0 with k32 | k32
          swap
          · linarith only [hT, X3 (iS 2) (iS 4) x23 x34, tyu (iS 1) (iS 3) (t := 1/20) (by norm_num) y13, k1, k28, k30, k32]
          have k33 := comb (lSu (iS 0) (iS 1) (iS 3) (iS 3) x01 y03 y13 (by linarith only [k32]) (by linarith only [k31]) (by linarith only [k31])) (rF (iS 4) x14)
          rcases le_total (- (S 0).s - 1/5 * (S 1).s - (S 3).s) (-1) with k34 | k34
          swap
          · linarith only [hT, (b_tan6 (iS 1)).1, (b_tan6 (iS 3)).1, X3 (iS 2) (iS 4) x23 x34, k25, k28, k33, k34]
          rcases le_total (- (S 0).s - 1/5 * (S 1).s - (S 3).s) (-1) with k35 | k35
          swap
          · linarith only [hT, (b_tan6 (iS 1)).1, (b_tan6 (iS 3)).1, X3 (iS 2) (iS 4) x23 x34, k25, k28, k33, k35]
          rcases le_total ((S 0).s + (S 3).s) 1 with k36 | k36
          swap
          · linarith only [hT, X3 (iS 2) (iS 4) x23 x34, tyu (iS 0) (iS 3) (t := 1/20) (by norm_num) y03, tyd (iS 1) (iS 3) (t := 1/20) (by norm_num) y13, k1, k28, k33, k36]
          have k37 := comb (lT2u (iS 0) (iS 1) (iS 3) (iS 3) x01 y03 y13 (by linarith only [k35]) (by linarith only [k32]) (by linarith only [k35]) (by linarith only [k36])) (rF (iS 4) x14)
          linarith only [hT, (b_tan6 (iS 3)).1, X3 (iS 2) (iS 4) x23 x34, tyu (iS 0) (iS 3) (t := 3/10) (by norm_num) y03, k25, k28, k37]
        have k38 := comb (lF (iS 2) x23) (rO (iS 4) (iS 3) x34 (by linarith only [k29]))
        rcases le_total (- (S 0).s - 1/3 * (S 1).s - (S 3).s) (-1) with k39 | k39
        swap
        · linarith only [hT, (b_tan6 (iS 1)).1, (b_tan6 (iS 3)).1, X3 (iS 0) (iS 4) x01 x14, k25, k28, k38, k39]
        rcases le_total (- (S 0).s - 1/3 * (S 1).s - (S 3).s) (-1) with k40 | k40
        swap
        · linarith only [hT, (b_tan6 (iS 1)).1, (b_tan6 (iS 3)).1, X3 (iS 0) (iS 4) x01 x14, k25, k28, k38, k40]
        rcases le_total ((S 0).s - 4/3 * (S 1).s) 0 with k41 | k41
        swap
        · linarith only [h2, (b_tan6 (iS 3)).1, k1, k28, k29, k38, k39, k41]
        have k42 := comb (lSu (iS 0) (iS 1) (iS 3) (iS 3) x01 y03 y13 (by linarith only [k41]) (by linarith only [k40]) (by linarith only [k40])) (rF (iS 4) x14)
        linarith only [hT, (b_tan6 (iS 1)).1, (b_tan6 (iS 3)).1, tyu (iS 1) (iS 3) (t := 3/10) (by norm_num) y13, k25, k28, k38, k42]
      have k43 := comb (lSd (iS 2) (iS 3) (iS 0) (iS 1) x23 y02 y13 (by linarith only [k26]) (by linarith only [k28]) (by linarith only [k1])) (rF (iS 4) x34)
      rcases le_total (- (S 0).s - 1/3 * (S 1).s - (S 3).s) (-1) with k44 | k44
      swap
      · linarith only [hT, (b_tan6 (iS 1)).1, (b_tan6 (iS 3)).1, X3 (iS 0) (iS 4) x01 x14, k25, k26, k43, k44]
      rcases le_total (- (S 0).s - 1/3 * (S 1).s - (S 3).s) (-1) with k45 | k45
      swap
      · linarith only [hT, (b_tan6 (iS 1)).1, (b_tan6 (iS 3)).1, X3 (iS 0) (iS 4) x01 x14, k25, k26, k43, k45]
      rcases le_total ((S 0).s - 4/3 * (S 1).s) 0 with k46 | k46
      swap
      · rcases le_total (- (S 0).s - (S 2).s - 1/5 * (S 3).s) (-1) with k47 | k47
        swap
        · linarith only [hT, (b_tan6 (iS 3)).1, tyu (iS 0) (iS 3) (t := 3/10) (by norm_num) y03, k1, k43, k46, k47]
        rcases le_total (- (S 0).s - (S 2).s - 1/5 * (S 3).s) (-1) with k48 | k48
        swap
        · linarith only [hT, (b_tan6 (iS 3)).1, tyu (iS 0) (iS 3) (t := 3/10) (by norm_num) y03, k1, k43, k46, k48]
        rcases le_total ((S 0).s + (S 2).s) 1 with k49 | k49
        swap
        · have k50 := comb (lZ2d (iS 2) (iS 3) (iS 0) (iS 0) x23 y02 y03 (by linarith only [k48]) (by linarith only [k26]) (by linarith only [k49])) (rF (iS 4) x34)
          linarith only [hT, (b_tan6 (iS 1)).1, X3 (iS 0) (iS 4) x01 x14, Y2 (iS 0) (iS 3) y03, k25, k49, k50]
        have k51 := comb (lT2d (iS 2) (iS 3) (iS 0) (iS 0) x23 y02 y03 (by linarith only [k48]) (by linarith only [k26]) (by linarith only [k48]) (by linarith only [k49])) (rF (iS 4) x34)
        linarith only [hT, (b_tan6 (iS 1)).1, X3 (iS 0) (iS 4) x01 x14, Y2 (iS 0) (iS 3) y03, k25, k46, k51]
      have k52 := comb (lSu (iS 0) (iS 1) (iS 3) (iS 3) x01 y03 y13 (by linarith only [k46]) (by linarith only [k45]) (by linarith only [k45])) (rF (iS 4) x14)
      linarith only [hT, (b_tan6 (iS 1)).1, (b_tan6 (iS 3)).1, tyu (iS 0) (iS 3) (t := 3/10) (by norm_num) y03, k25, k43, k46, k52]
    have k53 := comb (lSd (iS 2) (iS 3) (iS 1) (iS 1) x23 y12 y13 (by linarith only [k26]) (by linarith only [k1]) (by linarith only [k1])) (rO (iS 4) (iS 3) x34 (by linarith only [k27]))
    linarith only [hT, (b_tan6 (iS 1)).1, X3 (iS 0) (iS 4) x01 x14, Y2 (iS 0) (iS 2) y02, Y2 (iS 0) (iS 3) y03, k25, k53]
  rcases le_total ((S 2).s - 4/3 * (S 3).s) 0 with k54 | k54
  swap
  · rcases le_total (- (S 0).s - 1/5 * (S 1).s - (S 2).s) (-1) with k55 | k55
    swap
    · rcases le_total (- 1/2 * (S 1).s - (S 4).s) (-1) with k56 | k56
      swap
      · rcases le_total (- (S 0).s - 1/3 * (S 1).s - (S 2).s) (-1) with k57 | k57
        swap
        · linarith only [hT, h1, (b_tan6 (iS 3)).1, X3 (iS 0) (iS 4) x01 x14, X3 (iS 2) (iS 4) x23 x34, tyd (iS 1) (iS 2) (t := 1/5) (by norm_num) y12, k54, k56, k57]
        rcases le_total (- (S 0).s - 1/3 * (S 1).s - (S 2).s) (-1) with k58 | k58
        swap
        · linarith only [hT, h1, (b_tan6 (iS 3)).1, X3 (iS 0) (iS 4) x01 x14, X3 (iS 2) (iS 4) x23 x34, tyd (iS 1) (iS 2) (t := 1/5) (by norm_num) y12, k54, k56, k58]
        rcases le_total ((S 0).s - 4/3 * (S 1).s) 0 with k59 | k59
        swap
        · linarith only [hT, (b_tan6 (iS 3)).1, X3 (iS 2) (iS 4) x23 x34, k1, k54, k55, k59]
        have k60 := comb (lSu (iS 0) (iS 1) (iS 2) (iS 2) x01 y02 y12 (by linarith only [k59]) (by linarith only [k58]) (by linarith only [k58])) (rF (iS 4) x14)
        linarith only [hT, (b_tan6 (iS 1)).1, (b_tan6 (iS 3)).1, X3 (iS 2) (iS 4) x23 x34, tyd (iS 1) (iS 2) (t := 3/10) (by norm_num) y12, k54, k55, k60]
      have k61 := comb (lF (iS 0) x01) (rO (iS 4) (iS 1) x14 (by linarith only [k56]))
      linarith only [hT, (b_tan6 (iS 1)).1, (b_tan6 (iS 3)).1, X3 (iS 2) (iS 4) x23 x34, tyd (iS 1) (iS 2) (t := 3/10) (by norm_num) y12, k54, k55, k61]
    rcases le_total ((S 0).s - 4/3 * (S 1).s) 0 with k62 | k62
    swap
    · linarith only [hT, (b_tan6 (iS 1)).1, (b_tan6 (iS 3)).1, X3 (iS 0) (iS 4) x01 x14, X3 (iS 2) (iS 4) x23 x34, Y2 (iS 0) (iS 2) y02, k54, k62]
    rcases le_total (- (S 0).s - (S 2).s) (-1) with k63 | k63
    swap
    · have k64 := comb (lT2u (iS 0) (iS 1) (iS 2) (iS 2) x01 y02 y12 (by linarith only [k55]) (by linarith only [k62]) (by linarith only [k55]) (by linarith only [k63])) (rF (iS 4) x14)
      linarith only [hT, (b_tan6 (iS 3)).1, X3 (iS 2) (iS 4) x23 x34, Y2 (iS 0) (iS 2) y02, Y2 (iS 1) (iS 2) y12, k54, k64]
    have k65 := comb (lZ2u (iS 0) (iS 1) (iS 2) (iS 2) x01 y02 y12 (by linarith only [k55]) (by linarith only [k62]) (by linarith only [k63])) (rF (iS 4) x14)
    linarith only [hT, (b_tan6 (iS 3)).1, X3 (iS 2) (iS 4) x23 x34, Y2 (iS 0) (iS 2) y02, Y2 (iS 1) (iS 2) y12, k54, k65]
  have k66 := comb (lSd (iS 2) (iS 3) (iS 1) (iS 1) x23 y12 y13 (by linarith only [k54]) (by linarith only [k25]) (by linarith only [k25])) (rF (iS 4) x34)
  rcases le_total (- 1/2 * (S 1).s - (S 4).s) (-1) with k67 | k67
  swap
  · rcases le_total (- (S 0).s - (S 1).s - (S 2).s - (S 4).s) (-2) with k68 | k68
    swap
    · rcases le_total (- (S 0).s - (S 2).s - 1/5 * (S 3).s) (-1) with k69 | k69
      swap
      · rcases le_total (- (S 0).s - 1/3 * (S 1).s - (S 3).s) (-1) with k70 | k70
        swap
        · linarith only [hT, h1, (b_tan6 (iS 3)).1, tyu (iS 1) (iS 3) (t := 3/10) (by norm_num) y13, k66, k68, k70]
        rcases le_total (- (S 0).s - 1/3 * (S 1).s - (S 3).s) (-1) with k71 | k71
        swap
        · linarith only [hT, h1, (b_tan6 (iS 3)).1, tyu (iS 1) (iS 3) (t := 3/10) (by norm_num) y13, k66, k68, k71]
        rcases le_total ((S 0).s - 4/3 * (S 1).s) 0 with k72 | k72
        swap
        · linarith only [hT, (b_tan6 (iS 3)).1, tyu (iS 0) (iS 3) (t := 3/10) (by norm_num) y03, k1, k66, k69, k72]
        have k73 := comb (lSu (iS 0) (iS 1) (iS 3) (iS 3) x01 y03 y13 (by linarith only [k72]) (by linarith only [k71]) (by linarith only [k71])) (rF (iS 4) x14)
        rcases le_total (- (S 0).s - 1/5 * (S 1).s - (S 3).s) (-1) with k74 | k74
        swap
        · linarith only [hT, h1, (b_tan6 (iS 3)).1, tyu (iS 1) (iS 3) (t := 3/10) (by norm_num) y13, k66, k68, k74]
        rcases le_total (- (S 0).s - 1/5 * (S 1).s - (S 3).s) (-1) with k75 | k75
        swap
        · linarith only [hT, h1, (b_tan6 (iS 3)).1, tyu (iS 1) (iS 3) (t := 3/10) (by norm_num) y13, k66, k68, k75]
        rcases le_total ((S 0).s + (S 3).s) 1 with k76 | k76
        swap
        · linarith only [hT, (b_tan6 (iS 1)).1, tyu (iS 0) (iS 3) (t := 1/20) (by norm_num) y03, tyd (iS 1) (iS 3) (t := 3/10) (by norm_num) y13, k66, k69, k73, k76]
        have k77 := comb (lT2u (iS 0) (iS 1) (iS 3) (iS 3) x01 y03 y13 (by linarith only [k75]) (by linarith only [k72]) (by linarith only [k75]) (by linarith only [k76])) (rF (iS 4) x14)
        linarith only [hT, h1, (b_tan6 (iS 3)).1, tyu (iS 1) (iS 3) (t := 3/10) (by norm_num) y13, k66, k68, k69, k77]
      rcases le_total (- (S 0).s - (S 2).s) (-1) with k78 | k78
      swap
      · have k79 := comb (lT2d (iS 2) (iS 3) (iS 0) (iS 0) x23 y02 y03 (by linarith only [k69]) (by linarith only [k54]) (by linarith only [k69]) (by linarith only [k78])) (rF (iS 4) x34)
        rcases le_total (- (S 0).s - 1/2 * (S 1).s - (S 3).s) (-1) with k80 | k80
        swap
        · linarith only [hT, k1, k54, k69, k79, k80]
        rcases le_total ((S 0).s - 6/5 * (S 1).s) 0 with k81 | k81
        swap
        · linarith only [hT, h1, tyu (iS 0) (iS 3) (t := 1/10) (by norm_num) y03, k1, k66, k68, k79, k81]
        rcases le_total (- (S 0).s - 1/2 * (S 1).s - (S 2).s) (-1) with k82 | k82
        swap
        · linarith only [hT, tyu (iS 0) (iS 3) (t := 1/10) (by norm_num) y03, k66, k69, k79, k81, k82]
        have k83 := comb (lT1u (iS 0) (iS 1) (iS 3) (iS 2) x01 y03 y12 (by linarith only [k80]) (by linarith only [k81]) (by linarith only [k82]) (by linarith only [k78])) (rF (iS 4) x14)
        linarith only [hT, Y2 (iS 0) (iS 3) y03, Y2 (iS 1) (iS 2) y12, Y2 (iS 1) (iS 3) y13, k79, k83]
      have k84 := comb (lZ2d (iS 2) (iS 3) (iS 0) (iS 0) x23 y02 y03 (by linarith only [k69]) (by linarith only [k54]) (by linarith only [k78])) (rF (iS 4) x34)
      linarith only [hT, h1, Y2 (iS 0) (iS 3) y03, Y2 (iS 1) (iS 3) y13, k68, k78, k84]
    rcases le_total (- (S 0).s - (S 1).s) (-1) with k85 | k85
    swap
    · rcases le_total (- (S 0).s - 1/3 * (S 1).s - (S 2).s) (-1) with k86 | k86
      swap
      · rcases le_total (- 1/2 * (S 3).s - (S 4).s) (-1) with k87 | k87
        swap
        · rcases le_total (- (S 0).s - 1/2 * (S 1).s - (S 3).s) (-1) with k88 | k88
          swap
          · linarith only [hT, h1, (b_tan6 (iS 3)).1, X3 (iS 0) (iS 4) x01 x14, tyd (iS 1) (iS 2) (t := 3/10) (by norm_num) y12, k66, k67, k86, k88]
          rcases le_total ((S 0).s - 6/5 * (S 1).s) 0 with k89 | k89
          swap
          · linarith only [h2, (b_tan6 (iS 3)).1, k1, k66, k68, k86, k87, k89]
          rcases le_total (- (S 0).s - 1/2 * (S 1).s - (S 3).s) (-1) with k90 | k90
          swap
          · linarith only [hT, h1, (b_tan6 (iS 3)).1, X3 (iS 0) (iS 4) x01 x14, tyd (iS 1) (iS 2) (t := 3/10) (by norm_num) y12, k66, k67, k86, k90]
          rcases le_total ((S 0).s + (S 3).s) 1 with k91 | k91
          swap
          · linarith only [hT, X3 (iS 0) (iS 4) x01 x14, tyu (iS 0) (iS 3) (t := 1/20) (by norm_num) y03, tyd (iS 1) (iS 3) (t := 1/5) (by norm_num) y13, k1, k66, k86, k91]
          have k92 := comb (lT1u (iS 0) (iS 1) (iS 3) (iS 3) x01 y03 y13 (by linarith only [k90]) (by linarith only [k89]) (by linarith only [k90]) (by linarith only [k91])) (rF (iS 4) x14)
          linarith only [hT, (b_tan6 (iS 3)).1, X3 (iS 0) (iS 4) x01 x14, tyd (iS 1) (iS 2) (t := 1/5) (by norm_num) y12, tyu (iS 1) (iS 3) (t := 3/10) (by norm_num) y13, k66, k86, k92]
        have k93 := comb (lSd (iS 2) (iS 3) (iS 1) (iS 1) x23 y12 y13 (by linarith only [k54]) (by linarith only [k25]) (by linarith only [k25])) (rO (iS 4) (iS 3) x34 (by linarith only [k87]))
        linarith only [hT, X3 (iS 0) (iS 4) x01 x14, tyd (iS 1) (iS 3) (t := 3/10) (by norm_num) y13, k1, k67, k86, k87, k93]
      rcases le_total (- (S 0).s - 1/3 * (S 1).s - (S 3).s) (-1) with k94 | k94
      swap
      · rcases le_total ((S 0).s - 4/3 * (S 1).s) 0 with k95 | k95
        swap
        · linarith only [hT, (b_tan6 (iS 3)).1, Y2 (iS 0) (iS 2) y02, k1, k66, k94, k95]
        have k96 := comb (lSu (iS 0) (iS 1) (iS 2) (iS 2) x01 y02 y12 (by linarith only [k95]) (by linarith only [k86]) (by linarith only [k86])) (rF (iS 4) x14)
        linarith only [hT, (b_tan6 (iS 1)).1, (b_tan6 (iS 3)).1, tyd (iS 1) (iS 2) (t := 3/10) (by norm_num) y12, k54, k66, k94, k96]
      rcases le_total ((S 0).s - 4/3 * (S 1).s) 0 with k97 | k97
      swap
      · rcases le_total ((S 0).s - 4/3 * (S 1).s) 0 with k98 | k98
        swap
        · rcases le_total ((S 0).s - 4/3 * (S 1).s) 0 with k99 | k99
          swap
          · rcases le_total ((S 0).s - 4/3 * (S 1).s) 0 with k100 | k100
            swap
            · rcases le_total (- 1/2 * (S 3).s - (S 4).s) (-1) with k101 | k101
              swap
              · rcases le_total (- (S 0).s - (S 2).s - 1/5 * (S 3).s) (-1) with k102 | k102
                swap
                · linarith only [h2, (b_tan6 (iS 3)).1, k1, k66, k68, k97, k101, k102]
                rcases le_total (- (S 0).s - (S 2).s) (-1) with k103 | k103
                swap
                · have k104 := comb (lT2d (iS 2) (iS 3) (iS 0) (iS 0) x23 y02 y03 (by linarith only [k102]) (by linarith only [k54]) (by linarith only [k102]) (by linarith only [k103])) (rF (iS 4) x34)
                  linarith only [hT, (b_tan6 (iS 1)).1, X3 (iS 0) (iS 4) x01 x14, Y2 (iS 0) (iS 2) y02, Y2 (iS 0) (iS 3) y03, k97, k104]
                have k105 := comb (lZ2d (iS 2) (iS 3) (iS 0) (iS 0) x23 y02 y03 (by linarith only [k102]) (by linarith only [k54]) (by linarith only [k103])) (rF (iS 4) x34)
                linarith only [hT, (b_tan6 (iS 1)).1, X3 (iS 0) (iS 4) x01 x14, Y2 (iS 0) (iS 2) y02, Y2 (iS 0) (iS 3) y03, k97, k105]
              have k106 := comb (lSd (iS 2) (iS 3) (iS 1) (iS 1) x23 y12 y13 (by linarith only [k54]) (by linarith only [k25]) (by linarith only [k25])) (rO (iS 4) (iS 3) x34 (by linarith only [k101]))
              linarith only [hT, (b_tan6 (iS 1)).1, X3 (iS 0) (iS 4) x01 x14, Y2 (iS 0) (iS 2) y02, Y2 (iS 0) (iS 3) y03, k97, k106]
            have k107 := comb (lSu (iS 0) (iS 1) (iS 3) (iS 3) x01 y03 y13 (by linarith only [k100]) (by linarith only [k94]) (by linarith only [k94])) (rF (iS 4) x14)
            linarith only [hT, (b_tan6 (iS 1)).1, (b_tan6 (iS 3)).1, Y2 (iS 0) (iS 2) y02, tyu (iS 0) (iS 3) (t := 3/10) (by norm_num) y03, k66, k97, k107]
          have k108 := comb (lSu (iS 0) (iS 1) (iS 3) (iS 2) x01 y03 y12 (by linarith only [k99]) (by linarith only [k94]) (by linarith only [k86])) (rF (iS 4) x14)
          linarith only [hT, (b_tan6 (iS 1)).1, (b_tan6 (iS 3)).1, Y2 (iS 0) (iS 2) y02, tyu (iS 0) (iS 3) (t := 3/10) (by norm_num) y03, k66, k97, k108]
        have k109 := comb (lSu (iS 0) (iS 1) (iS 2) (iS 2) x01 y02 y12 (by linarith only [k98]) (by linarith only [k86]) (by linarith only [k86])) (rF (iS 4) x14)
        linarith only [hT, (b_tan6 (iS 1)).1, (b_tan6 (iS 3)).1, Y2 (iS 0) (iS 2) y02, tyu (iS 0) (iS 3) (t := 3/10) (by norm_num) y03, k66, k97, k109]
      have k110 := comb (lSu (iS 0) (iS 1) (iS 2) (iS 3) x01 y02 y13 (by linarith only [k97]) (by linarith only [k86]) (by linarith only [k94])) (rF (iS 4) x14)
      rcases le_total (- (S 0).s - 1/5 * (S 1).s - (S 3).s) (-1) with k111 | k111
      swap
      · rcases le_total (- (S 1).s - (S 2).s - 1/5 * (S 3).s) (-1) with k112 | k112
        swap
        · linarith only [hT, (b_tan6 (iS 1)).1, (b_tan6 (iS 3)).1, Y2 (iS 0) (iS 2) y02, k66, k110, k111, k112]
        rcases le_total (- (S 1).s - (S 2).s - 1/5 * (S 3).s) (-1) with k113 | k113
        swap
        · linarith only [hT, (b_tan6 (iS 1)).1, (b_tan6 (iS 3)).1, Y2 (iS 0) (iS 2) y02, k66, k110, k111, k113]
        rcases le_total ((S 1).s + (S 2).s) 1 with k114 | k114
        swap
        · linarith only [hT, (b_tan6 (iS 3)).1, Y2 (iS 0) (iS 2) y02, tyd (iS 1) (iS 2) (t := 1/20) (by norm_num) y12, k66, k110, k111, k114]
        have k115 := comb (lT2d (iS 2) (iS 3) (iS 1) (iS 1) x23 y12 y13 (by linarith only [k113]) (by linarith only [k54]) (by linarith only [k113]) (by linarith only [k114])) (rF (iS 4) x34)
        linarith only [hT, (b_tan6 (iS 1)).1, Y2 (iS 0) (iS 2) y02, tyd (iS 1) (iS 2) (t := 3/10) (by norm_num) y12, k110, k111, k115]
      rcases le_total (- (S 0).s - 1/5 * (S 1).s - (S 3).s) (-1) with k116 | k116
      swap
      · rcases le_total (- (S 1).s - (S 2).s - 1/5 * (S 3).s) (-1) with k117 | k117
        swap
        · linarith only [hT, (b_tan6 (iS 1)).1, (b_tan6 (iS 3)).1, Y2 (iS 0) (iS 2) y02, k66, k110, k116, k117]
        rcases le_total (- (S 1).s - (S 2).s - 1/5 * (S 3).s) (-1) with k118 | k118
        swap
        · linarith only [hT, (b_tan6 (iS 1)).1, (b_tan6 (iS 3)).1, Y2 (iS 0) (iS 2) y02, k66, k110, k116, k118]
        rcases le_total ((S 1).s + (S 2).s) 1 with k119 | k119
        swap
        · linarith only [hT, (b_tan6 (iS 3)).1, Y2 (iS 0) (iS 2) y02, tyd (iS 1) (iS 2) (t := 1/20) (by norm_num) y12, k66, k110, k116, k119]
        have k120 := comb (lT2d (iS 2) (iS 3) (iS 1) (iS 1) x23 y12 y13 (by linarith only [k118]) (by linarith only [k54]) (by linarith only [k118]) (by linarith only [k119])) (rF (iS 4) x34)
        linarith only [hT, (b_tan6 (iS 1)).1, Y2 (iS 0) (iS 2) y02, tyd (iS 1) (iS 2) (t := 3/10) (by norm_num) y12, k110, k116, k120]
      rcases le_total ((S 0).s + (S 3).s) 1 with k121 | k121
      swap
      · have k122 := comb (lZ2u (iS 0) (iS 1) (iS 3) (iS 3) x01 y03 y13 (by linarith only [k116]) (by linarith only [k97]) (by linarith only [k121])) (rF (iS 4) x14)
        rcases le_total (- (S 0).s - (S 2).s - 1/5 * (S 3).s) (-1) with k123 | k123
        swap
        · linarith only [hT, tyu (iS 0) (iS 3) (t := 1/20) (by norm_num) y03, tyu (iS 1) (iS 3) (t := 1/20) (by norm_num) y13, k66, k121, k122, k123]
        rcases le_total (- (S 0).s - (S 2).s) (-1) with k124 | k124
        swap
        · have k125 := comb (lT2d (iS 2) (iS 3) (iS 0) (iS 0) x23 y02 y03 (by linarith only [k123]) (by linarith only [k54]) (by linarith only [k123]) (by linarith only [k124])) (rF (iS 4) x34)
          linarith only [hT, Y2 (iS 0) (iS 3) y03, Y2 (iS 1) (iS 2) y12, Y2 (iS 1) (iS 3) y13, k122, k125]
        have k126 := comb (lZ2d (iS 2) (iS 3) (iS 0) (iS 0) x23 y02 y03 (by linarith only [k123]) (by linarith only [k54]) (by linarith only [k124])) (rF (iS 4) x34)
        linarith only [hT, Y2 (iS 0) (iS 3) y03, Y2 (iS 1) (iS 2) y12, k122, k124, k126]
      have k127 := comb (lT2u (iS 0) (iS 1) (iS 3) (iS 3) x01 y03 y13 (by linarith only [k116]) (by linarith only [k97]) (by linarith only [k116]) (by linarith only [k121])) (rF (iS 4) x14)
      rcases le_total (- (S 0).s - 1/5 * (S 1).s - (S 2).s) (-1) with k128 | k128
      swap
      · linarith only [hT, (b_tan6 (iS 3)).1, tyu (iS 1) (iS 3) (t := 3/10) (by norm_num) y13, k66, k111, k127, k128]
      have k129 := comb (lT2u (iS 0) (iS 1) (iS 2) (iS 3) x01 y02 y13 (by linarith only [k128]) (by linarith only [k97]) (by linarith only [k116]) (by linarith only [k121])) (rF (iS 4) x14)
      rcases le_total (- (S 1).s - (S 2).s - 1/5 * (S 3).s) (-1) with k130 | k130
      swap
      · linarith only [hT, (b_tan6 (iS 3)).1, tyu (iS 0) (iS 3) (t := 3/10) (by norm_num) y03, k66, k127, k129, k130]
      rcases le_total (- (S 0).s - (S 2).s) (-1) with k131 | k131
      swap
      · rcases le_total (- (S 0).s - (S 2).s - 1/5 * (S 3).s) (-1) with k132 | k132
        swap
        · linarith only [hT, (b_tan6 (iS 3)).1, tyu (iS 1) (iS 3) (t := 3/10) (by norm_num) y13, k66, k111, k129, k132]
        have k133 := comb (lT2d (iS 2) (iS 3) (iS 1) (iS 0) x23 y12 y03 (by linarith only [k130]) (by linarith only [k54]) (by linarith only [k132]) (by linarith only [k131])) (rF (iS 4) x34)
        linarith only [hT, Y2 (iS 0) (iS 3) y03, Y2 (iS 1) (iS 2) y12, Y2 (iS 1) (iS 3) y13, k129, k133]
      have k134 := comb (lZ2d (iS 2) (iS 3) (iS 1) (iS 0) x23 y12 y03 (by linarith only [k130]) (by linarith only [k54]) (by linarith only [k131])) (rF (iS 4) x34)
      linarith only [hT, Y2 (iS 0) (iS 2) y02, Y2 (iS 1) (iS 2) y12, Y2 (iS 1) (iS 3) y13, k127, k134]
    rcases le_total (- (S 1).s - (S 4).s) (-1) with k135 | k135
    swap
    · linarith only [hT, h1, Y2 (iS 0) (iS 2) y02, Y2 (iS 0) (iS 3) y03, Y2 (iS 1) (iS 3) y13, k85, k135]
    have k136 := conf_up (iS 0) (iS 1) (iS 4) (iS 2) x01 x14 y12 (by linarith only [k68]) (by linarith only [k85]) (by linarith only [k135])
    rcases le_total (- (S 0).s - 1/3 * (S 1).s - (S 2).s) (-1) with k137 | k137
    swap
    · linarith only [hT, (b_tan6 (iS 1)).1, X3 (iS 0) (iS 4) x01 x14, tyd (iS 1) (iS 3) (t := 3/10) (by norm_num) y13, k1, k85, k137]
    rcases le_total (- (S 0).s - 1/3 * (S 1).s - (S 2).s) (-1) with k138 | k138
    swap
    · linarith only [hT, (b_tan6 (iS 1)).1, X3 (iS 0) (iS 4) x01 x14, tyd (iS 1) (iS 3) (t := 3/10) (by norm_num) y13, k1, k85, k138]
    rcases le_total ((S 0).s - 4/3 * (S 1).s) 0 with k139 | k139
    swap
    · linarith only [hT, (b_tan6 (iS 1)).1, X3 (iS 0) (iS 4) x01 x14, Y2 (iS 0) (iS 2) y02, Y2 (iS 0) (iS 3) y03, k85, k139]
    have k140 := comb (lSu (iS 0) (iS 1) (iS 2) (iS 2) x01 y02 y12 (by linarith only [k139]) (by linarith only [k138]) (by linarith only [k138])) (rF (iS 4) x14)
    rcases le_total (- (S 0).s - 1/5 * (S 1).s - (S 2).s) (-1) with k141 | k141
    swap
    · linarith only [hT, (b_tan6 (iS 1)).1, Y2 (iS 0) (iS 3) y03, tyd (iS 1) (iS 3) (t := 3/10) (by norm_num) y13, k85, k140, k141]
    rcases le_total (- (S 0).s - 1/5 * (S 1).s - (S 3).s) (-1) with k142 | k142
    swap
    · linarith only [hT, (b_tan6 (iS 1)).1, Y2 (iS 0) (iS 2) y02, tyd (iS 1) (iS 2) (t := 3/10) (by norm_num) y12, k85, k140, k142]
    rcases le_total ((S 0).s + (S 3).s) 1 with k143 | k143
    swap
    · have k144 := comb (lZ2u (iS 0) (iS 1) (iS 3) (iS 3) x01 y03 y13 (by linarith only [k142]) (by linarith only [k139]) (by linarith only [k143])) (rF (iS 4) x14)
      linarith only [hT, Y2 (iS 0) (iS 3) y03, Y2 (iS 1) (iS 2) y12, k85, k144]
    have k145 := comb (lT2u (iS 0) (iS 1) (iS 2) (iS 3) x01 y02 y13 (by linarith only [k141]) (by linarith only [k139]) (by linarith only [k142]) (by linarith only [k143])) (rF (iS 4) x14)
    linarith only [hT, Y2 (iS 0) (iS 3) y03, Y2 (iS 1) (iS 2) y12, Y2 (iS 1) (iS 3) y13, k85, k145]
  have k146 := comb (lF (iS 0) x01) (rO (iS 4) (iS 1) x14 (by linarith only [k67]))
  rcases le_total (- (S 0).s - 1/3 * (S 1).s - (S 2).s) (-1) with k147 | k147
  swap
  · linarith only [hT, (b_tan6 (iS 1)).1, (b_tan6 (iS 3)).1, tyu (iS 0) (iS 3) (t := 3/10) (by norm_num) y03, tyu (iS 1) (iS 3) (t := 3/10) (by norm_num) y13, k66, k146, k147]
  rcases le_total (- (S 0).s - 1/3 * (S 1).s - (S 2).s) (-1) with k148 | k148
  swap
  · linarith only [hT, (b_tan6 (iS 1)).1, (b_tan6 (iS 3)).1, tyu (iS 0) (iS 3) (t := 3/10) (by norm_num) y03, tyu (iS 1) (iS 3) (t := 3/10) (by norm_num) y13, k66, k146, k148]
  rcases le_total ((S 0).s - 4/3 * (S 1).s) 0 with k149 | k149
  swap
  · linarith only [hT, (b_tan6 (iS 1)).1, (b_tan6 (iS 3)).1, Y2 (iS 0) (iS 2) y02, tyu (iS 0) (iS 3) (t := 3/10) (by norm_num) y03, k66, k146, k149]
  have k150 := comb (lSu (iS 0) (iS 1) (iS 2) (iS 2) x01 y02 y12 (by linarith only [k149]) (by linarith only [k148]) (by linarith only [k148])) (rO (iS 4) (iS 1) x14 (by linarith only [k67]))
  linarith only [hT, h2, (b_tan6 (iS 3)).1, Y2 (iS 1) (iS 2) y12, tyu (iS 1) (iS 3) (t := 3/10) (by norm_num) y13, k66, k67, k150]

set_option maxHeartbeats 4000000 in
theorem pat12_1 {S : Fin 5 → Sq} {L : ℝ} (iS : ∀ i, (S i).In L) (h1 : 4 / 3 ≤ L) (h2 : L ≤ 3 / 2) (hz : Sz S L (L + 2 / 3) (L + 1 / 2))
    (hT : 2 + L / 3 < (S 0).s + (S 1).s + (S 2).s + (S 3).s + (S 4).s) (x01 : XE (S 0) (S 1)) (x14 : XE (S 1) (S 4)) (x23 : XE (S 2) (S 3)) (x34 : XE (S 3) (S 4)) (y02 : YE (S 0) (S 2)) (y03 : YE (S 0) (S 3)) (y12 : YE (S 1) (S 2)) (y13 : YE (S 1) (S 3)) : False := by
  rcases le_total (- (S 1).s - (S 2).s - 1/3 * (S 3).s) (-1) with k1 | k1
  swap
  · rcases le_total (- (S 0).s - 1/3 * (S 1).s - (S 3).s) (-1) with k2 | k2
    swap
    · linarith only [hT, h2, (b_tan6 (iS 1)).1, (b_tan6 (iS 3)).1, X3 (iS 0) (iS 4) x01 x14, X3 (iS 2) (iS 4) x23 x34, Y2 (iS 0) (iS 2) y02, k1, k2]
    rcases le_total (- (S 0).s - 1/3 * (S 1).s - (S 3).s) (-1) with k3 | k3
    swap
    · linarith only [hT, h2, (b_tan6 (iS 1)).1, (b_tan6 (iS 3)).1, X3 (iS 0) (iS 4) x01 x14, X3 (iS 2) (iS 4) x23 x34, Y2 (iS 0) (iS 2) y02, k1, k3]
    rcases le_total ((S 0).s - 4/3 * (S 1).s) 0 with k4 | k4
    swap
    · rcases le_total (- (S 0).s - (S 2).s - 1/3 * (S 3).s) (-1) with k5 | k5
      swap
      · linarith only [hT, h2, (b_tan6 (iS 1)).1, (b_tan6 (iS 3)).1, X3 (iS 0) (iS 4) x01 x14, X3 (iS 2) (iS 4) x23 x34, tyu (iS 0) (iS 3) (t := 3/10) (by norm_num) y03, k4, k5]
      rcases le_total (- (S 0).s - (S 2).s - 1/3 * (S 3).s) (-1) with k6 | k6
      swap
      · linarith only [hT, h2, (b_tan6 (iS 1)).1, (b_tan6 (iS 3)).1, X3 (iS 0) (iS 4) x01 x14, X3 (iS 2) (iS 4) x23 x34, tyu (iS 0) (iS 3) (t := 3/10) (by norm_num) y03, k4, k6]
      rcases le_total ((S 2).s - 4/3 * (S 3).s) 0 with k7 | k7
      swap
      · linarith only [hT, h2, (b_tan6 (iS 1)).1, (b_tan6 (iS 3)).1, X3 (iS 0) (iS 4) x01 x14, X3 (iS 2) (iS 4) x23 x34, Y2 (iS 0) (iS 2) y02, k1, k7]
      have k8 := comb (lSd (iS 2) (iS 3) (iS 0) (iS 0) x23 y02 y03 (by linarith only [k7]) (by linarith only [k6]) (by linarith only [k6])) (rF (iS 4) x34)
      rcases le_total (- (S 0).s - (S 2).s - 1/5 * (S 3).s) (-1) with k9 | k9
      swap
      · linarith only [hT, h2, (b_tan6 (iS 1)).1, (b_tan6 (iS 3)).1, X3 (iS 0) (iS 4) x01 x14, tyu (iS 0) (iS 3) (t := 3/10) (by norm_num) y03, k4, k8, k9]
      rcases le_total (- (S 0).s - (S 2).s - 1/5 * (S 3).s) (-1) with k10 | k10
      swap
      · linarith only [hT, h2, (b_tan6 (iS 1)).1, (b_tan6 (iS 3)).1, X3 (iS 0) (iS 4) x01 x14, tyu (iS 0) (iS 3) (t := 3/10) (by norm_num) y03, k4, k8, k10]
      rcases le_total ((S 0).s + (S 2).s) 1 with k11 | k11
      swap
      · have k12 := comb (lZ2d (iS 2) (iS 3) (iS 0) (iS 0) x23 y02 y03 (by linarith only [k10]) (by linarith only [k7]) (by linarith only [k11])) (rF (iS 4) x34)
        linarith only [hT, h2, (b_tan6 (iS 1)).1, X3 (iS 0) (iS 4) x01 x14, Y2 (iS 0) (iS 3) y03, k1, k11, k12]
      have k13 := comb (lT2d (iS 2) (iS 3) (iS 0) (iS 0) x23 y02 y03 (by linarith only [k10]) (by linarith only [k7]) (by linarith only [k10]) (by linarith only [k11])) (rF (iS 4) x34)
      linarith only [hT, h2, (b_tan6 (iS 1)).1, X3 (iS 0) (iS 4) x01 x14, Y2 (iS 0) (iS 3) y03, k1, k4, k13]
    have k14 := comb (lSu (iS 0) (iS 1) (iS 3) (iS 3) x01 y03 y13 (by linarith only [k4]) (by linarith only [k3]) (by linarith only [k3])) (rF (iS 4) x14)
    rcases le_total (- (S 0).s - 1/5 * (S 1).s - (S 3).s) (-1) with k15 | k15
    swap
    · linarith only [hT, h2, (b_tan6 (iS 1)).1, (b_tan6 (iS 3)).1, X3 (iS 2) (iS 4) x23 x34, k1, k4, k14, k15]
    rcases le_total (- (S 0).s - 1/5 * (S 1).s - (S 3).s) (-1) with k16 | k16
    swap
    · linarith only [hT, h2, (b_tan6 (iS 1)).1, (b_tan6 (iS 3)).1, X3 (iS 2) (iS 4) x23 x34, k1, k4, k14, k16]
    rcases le_total ((S 0).s + (S 3).s) 1 with k17 | k17
    swap
    · linarith only [hT, h2, (b_tan6 (iS 1)).1, X3 (iS 2) (iS 4) x23 x34, tyu (iS 0) (iS 3) (t := 1/20) (by norm_num) y03, k1, k4, k14, k17]
    have k18 := comb (lT2u (iS 0) (iS 1) (iS 3) (iS 3) x01 y03 y13 (by linarith only [k16]) (by linarith only [k4]) (by linarith only [k16]) (by linarith only [k17])) (rF (iS 4) x14)
    linarith only [hT, h2, (b_tan6 (iS 3)).1, X3 (iS 2) (iS 4) x23 x34, tyu (iS 0) (iS 3) (t := 3/10) (by norm_num) y03, k1, k4, k18]
  rcases le_total (- (S 1).s - (S 2).s - 1/3 * (S 3).s) (-1) with k19 | k19
  swap
  · rcases le_total ((S 2).s - 4/3 * (S 3).s) 0 with k20 | k20
    swap
    · linarith only [hT, h2, (b_tan6 (iS 1)).1, (b_tan6 (iS 3)).1, X3 (iS 0) (iS 4) x01 x14, X3 (iS 2) (iS 4) x23 x34, Y2 (iS 0) (iS 2) y02, k19, k20]
    rcases le_total (- 1/2 * (S 3).s - (S 4).s) (-1) with k21 | k21
    swap
    · rcases le_total (- (S 0).s - (S 2).s - 1/3 * (S 3).s) (-1) with k22 | k22
      swap
      · rcases le_total (- 1/2 * (S 3).s - (S 4).s) (-1) with k23 | k23
        swap
        · rcases le_total (- (S 0).s - 1/3 * (S 1).s - (S 3).s) (-1) with k24 | k24
          swap
          · linarith only [hT, h2, (b_tan6 (iS 1)).1, (b_tan6 (iS 3)).1, X3 (iS 0) (iS 4) x01 x14, X3 (iS 2) (iS 4) x23 x34, k19, k22, k24]
          rcases le_total (- (S 0).s - 1/3 * (S 1).s - (S 3).s) (-1) with k25 | k25
          swap
          · linarith only [hT, h2, (b_tan6 (iS 1)).1, (b_tan6 (iS 3)).1, X3 (iS 0) (iS 4) x01 x14, X3 (iS 2) (iS 4) x23 x34, k19, k22, k25]
          rcases le_total ((S 0).s - 4/3 * (S 1).s) 0 with k26 | k26
          swap
          · linarith only [h2, Stanley.b0 (S 2), txd (iS 2) (iS 3) (t := 1/20) (by norm_num) x23, k1, k22, k24, k26]
          have k27 := comb (lSu (iS 0) (iS 1) (iS 3) (iS 3) x01 y03 y13 (by linarith only [k26]) (by linarith only [k25]) (by linarith only [k25])) (rF (iS 4) x14)
          rcases le_total (- (S 0).s - 1/5 * (S 1).s - (S 3).s) (-1) with k28 | k28
          swap
          · linarith only [hT, h2, (b_tan6 (iS 1)).1, (b_tan6 (iS 3)).1, X3 (iS 2) (iS 4) x23 x34, k19, k22, k27, k28]
          rcases le_total (- (S 0).s - 1/5 * (S 1).s - (S 3).s) (-1) with k29 | k29
          swap
          · linarith only [hT, h2, (b_tan6 (iS 1)).1, (b_tan6 (iS 3)).1, X3 (iS 2) (iS 4) x23 x34, k19, k22, k27, k29]
          rcases le_total ((S 0).s + (S 3).s) 1 with k30 | k30
          swap
          · linarith only [hT, h2, X3 (iS 2) (iS 4) x23 x34, tyu (iS 0) (iS 3) (t := 1/20) (by norm_num) y03, tyd (iS 1) (iS 3) (t := 1/20) (by norm_num) y13, k1, k22, k27, k30]
          have k31 := comb (lT2u (iS 0) (iS 1) (iS 3) (iS 3) x01 y03 y13 (by linarith only [k29]) (by linarith only [k26]) (by linarith only [k29]) (by linarith only [k30])) (rF (iS 4) x14)
          linarith only [hT, h2, (b_tan6 (iS 3)).1, X3 (iS 2) (iS 4) x23 x34, tyu (iS 0) (iS 3) (t := 3/10) (by norm_num) y03, k19, k22, k31]
        have k32 := comb (lF (iS 2) x23) (rO (iS 4) (iS 3) x34 (by linarith only [k23]))
        linarith only [hT, h2, (b_tan6 (iS 1)).1, (b_tan6 (iS 3)).1, X3 (iS 0) (iS 4) x01 x14, tyd (iS 1) (iS 3) (t := 3/10) (by norm_num) y13, k1, k23, k32]
      have k33 := comb (lSd (iS 2) (iS 3) (iS 0) (iS 1) x23 y02 y13 (by linarith only [k20]) (by linarith only [k22]) (by linarith only [k1])) (rF (iS 4) x34)
      rcases le_total (- (S 0).s - 1/3 * (S 1).s - (S 3).s) (-1) with k34 | k34
      swap
      · linarith only [hT, h2, (b_tan6 (iS 1)).1, (b_tan6 (iS 3)).1, X3 (iS 0) (iS 4) x01 x14, k19, k20, k33, k34]
      rcases le_total (- (S 0).s - 1/3 * (S 1).s - (S 3).s) (-1) with k35 | k35
      swap
      · linarith only [hT, h2, (b_tan6 (iS 1)).1, (b_tan6 (iS 3)).1, X3 (iS 0) (iS 4) x01 x14, k19, k20, k33, k35]
      rcases le_total ((S 0).s - 4/3 * (S 1).s) 0 with k36 | k36
      swap
      · rcases le_total (- (S 0).s - (S 2).s - 1/5 * (S 3).s) (-1) with k37 | k37
        swap
        · linarith only [hT, h2, (b_tan6 (iS 3)).1, tyu (iS 0) (iS 3) (t := 3/10) (by norm_num) y03, k1, k33, k36, k37]
        rcases le_total (- (S 0).s - (S 2).s - 1/5 * (S 3).s) (-1) with k38 | k38
        swap
        · linarith only [hT, h2, (b_tan6 (iS 3)).1, tyu (iS 0) (iS 3) (t := 3/10) (by norm_num) y03, k1, k33, k36, k38]
        rcases le_total ((S 0).s + (S 2).s) 1 with k39 | k39
        swap
        · have k40 := comb (lZ2d (iS 2) (iS 3) (iS 0) (iS 0) x23 y02 y03 (by linarith only [k38]) (by linarith only [k20]) (by linarith only [k39])) (rF (iS 4) x34)
          linarith only [hT, h2, (b_tan6 (iS 1)).1, X3 (iS 0) (iS 4) x01 x14, Y2 (iS 0) (iS 3) y03, k19, k39, k40]
        have k41 := comb (lT2d (iS 2) (iS 3) (iS 0) (iS 0) x23 y02 y03 (by linarith only [k38]) (by linarith only [k20]) (by linarith only [k38]) (by linarith only [k39])) (rF (iS 4) x34)
        linarith only [hT, h2, (b_tan6 (iS 1)).1, X3 (iS 0) (iS 4) x01 x14, Y2 (iS 0) (iS 3) y03, k19, k36, k41]
      have k42 := comb (lSu (iS 0) (iS 1) (iS 3) (iS 3) x01 y03 y13 (by linarith only [k36]) (by linarith only [k35]) (by linarith only [k35])) (rF (iS 4) x14)
      linarith only [hT, h2, (b_tan6 (iS 1)).1, (b_tan6 (iS 3)).1, tyu (iS 0) (iS 3) (t := 3/10) (by norm_num) y03, k19, k33, k36, k42]
    have k43 := comb (lSd (iS 2) (iS 3) (iS 1) (iS 1) x23 y12 y13 (by linarith only [k20]) (by linarith only [k1]) (by linarith only [k1])) (rO (iS 4) (iS 3) x34 (by linarith only [k21]))
    linarith only [hT, h2, (b_tan6 (iS 1)).1, X3 (iS 0) (iS 4) x01 x14, tyd (iS 1) (iS 3) (t := 3/10) (by norm_num) y13, k1, k21, k43]
  rcases le_total ((S 2).s - 4/3 * (S 3).s) 0 with k44 | k44
  swap
  · rcases le_total (- (S 0).s - 1/5 * (S 1).s - (S 2).s) (-1) with k45 | k45
    swap
    · rcases le_total (- (S 0).s - 1/3 * (S 1).s - (S 2).s) (-1) with k46 | k46
      swap
      · linarith only [hT, h2, (b_tan6 (iS 1)).1, (b_tan6 (iS 3)).1, X3 (iS 0) (iS 4) x01 x14, X3 (iS 2) (iS 4) x23 x34, tyd (iS 1) (iS 2) (t := 3/10) (by norm_num) y12, k44, k46]
      rcases le_total (- (S 0).s - 1/3 * (S 1).s - (S 2).s) (-1) with k47 | k47
      swap
      · linarith only [hT, h2, (b_tan6 (iS 1)).1, (b_tan6 (iS 3)).1, X3 (iS 0) (iS 4) x01 x14, X3 (iS 2) (iS 4) x23 x34, tyd (iS 1) (iS 2) (t := 3/10) (by norm_num) y12, k44, k47]
      rcases le_total ((S 0).s - 4/3 * (S 1).s) 0 with k48 | k48
      swap
      · linarith only [hT, h2, (b_tan6 (iS 3)).1, X3 (iS 2) (iS 4) x23 x34, k1, k44, k45, k48]
      have k49 := comb (lSu (iS 0) (iS 1) (iS 2) (iS 2) x01 y02 y12 (by linarith only [k48]) (by linarith only [k47]) (by linarith only [k47])) (rF (iS 4) x14)
      linarith only [hT, h2, (b_tan6 (iS 1)).1, (b_tan6 (iS 3)).1, X3 (iS 2) (iS 4) x23 x34, tyd (iS 1) (iS 2) (t := 3/10) (by norm_num) y12, k44, k45, k49]
    rcases le_total ((S 0).s - 4/3 * (S 1).s) 0 with k50 | k50
    swap
    · linarith only [hT, h2, (b_tan6 (iS 1)).1, (b_tan6 (iS 3)).1, X3 (iS 0) (iS 4) x01 x14, X3 (iS 2) (iS 4) x23 x34, Y2 (iS 0) (iS 2) y02, k44, k50]
    rcases le_total (- (S 0).s - (S 2).s) (-1) with k51 | k51
    swap
    · have k52 := comb (lT2u (iS 0) (iS 1) (iS 2) (iS 2) x01 y02 y12 (by linarith only [k45]) (by linarith only [k50]) (by linarith only [k45]) (by linarith only [k51])) (rF (iS 4) x14)
      linarith only [hT, h2, (b_tan6 (iS 3)).1, X3 (iS 2) (iS 4) x23 x34, Y2 (iS 0) (iS 2) y02, Y2 (iS 1) (iS 2) y12, k44, k52]
    have k53 := comb (lZ2u (iS 0) (iS 1) (iS 2) (iS 2) x01 y02 y12 (by linarith only [k45]) (by linarith only [k50]) (by linarith only [k51])) (rF (iS 4) x14)
    linarith only [hT, h2, (b_tan6 (iS 3)).1, X3 (iS 2) (iS 4) x23 x34, Y2 (iS 0) (iS 2) y02, Y2 (iS 1) (iS 2) y12, k44, k53]
  have k54 := comb (lSd (iS 2) (iS 3) (iS 1) (iS 1) x23 y12 y13 (by linarith only [k44]) (by linarith only [k19]) (by linarith only [k19])) (rF (iS 4) x34)
  rcases le_total (- (S 0).s - 1/3 * (S 1).s - (S 3).s) (-1) with k55 | k55
  swap
  · rcases le_total (- (S 1).s - (S 2).s - 1/5 * (S 3).s) (-1) with k56 | k56
    swap
    · linarith only [hT, h2, (b_tan6 (iS 1)).1, (b_tan6 (iS 3)).1, X3 (iS 0) (iS 4) x01 x14, k44, k54, k55, k56]
    rcases le_total (- (S 1).s - (S 2).s - 1/5 * (S 3).s) (-1) with k57 | k57
    swap
    · linarith only [hT, h2, (b_tan6 (iS 1)).1, (b_tan6 (iS 3)).1, X3 (iS 0) (iS 4) x01 x14, k44, k54, k55, k57]
    rcases le_total ((S 1).s + (S 2).s) 1 with k58 | k58
    swap
    · linarith only [hT, h2, (b_tan6 (iS 3)).1, X3 (iS 0) (iS 4) x01 x14, tyd (iS 1) (iS 2) (t := 1/20) (by norm_num) y12, k44, k54, k55, k58]
    have k59 := comb (lT2d (iS 2) (iS 3) (iS 1) (iS 1) x23 y12 y13 (by linarith only [k57]) (by linarith only [k44]) (by linarith only [k57]) (by linarith only [k58])) (rF (iS 4) x34)
    linarith only [hT, h2, (b_tan6 (iS 1)).1, X3 (iS 0) (iS 4) x01 x14, tyd (iS 1) (iS 2) (t := 3/10) (by norm_num) y12, k44, k55, k59]
  rcases le_total (- (S 0).s - 1/3 * (S 1).s - (S 3).s) (-1) with k60 | k60
  swap
  · rcases le_total (- (S 1).s - (S 2).s - 1/5 * (S 3).s) (-1) with k61 | k61
    swap
    · linarith only [hT, h2, (b_tan6 (iS 1)).1, (b_tan6 (iS 3)).1, X3 (iS 0) (iS 4) x01 x14, k44, k54, k60, k61]
    rcases le_total (- (S 1).s - (S 2).s - 1/5 * (S 3).s) (-1) with k62 | k62
    swap
    · linarith only [hT, h2, (b_tan6 (iS 1)).1, (b_tan6 (iS 3)).1, X3 (iS 0) (iS 4) x01 x14, k44, k54, k60, k62]
    rcases le_total ((S 1).s + (S 2).s) 1 with k63 | k63
    swap
    · linarith only [hT, h2, (b_tan6 (iS 3)).1, X3 (iS 0) (iS 4) x01 x14, tyd (iS 1) (iS 2) (t := 1/20) (by norm_num) y12, k44, k54, k60, k63]
    have k64 := comb (lT2d (iS 2) (iS 3) (iS 1) (iS 1) x23 y12 y13 (by linarith only [k62]) (by linarith only [k44]) (by linarith only [k62]) (by linarith only [k63])) (rF (iS 4) x34)
    linarith only [hT, h2, (b_tan6 (iS 1)).1, X3 (iS 0) (iS 4) x01 x14, tyd (iS 1) (iS 2) (t := 3/10) (by norm_num) y12, k44, k60, k64]
  rcases le_total ((S 0).s - 4/3 * (S 1).s) 0 with k65 | k65
  swap
  · rcases le_total (- (S 0).s - (S 2).s - 1/5 * (S 3).s) (-1) with k66 | k66
    swap
    · linarith only [hT, h2, (b_tan6 (iS 3)).1, tyu (iS 0) (iS 3) (t := 3/10) (by norm_num) y03, k1, k54, k65, k66]
    rcases le_total (- (S 0).s - (S 2).s) (-1) with k67 | k67
    swap
    · have k68 := comb (lT2d (iS 2) (iS 3) (iS 0) (iS 0) x23 y02 y03 (by linarith only [k66]) (by linarith only [k44]) (by linarith only [k66]) (by linarith only [k67])) (rF (iS 4) x34)
      linarith only [hT, h2, (b_tan6 (iS 1)).1, X3 (iS 0) (iS 4) x01 x14, Y2 (iS 0) (iS 2) y02, Y2 (iS 0) (iS 3) y03, k65, k68]
    have k69 := comb (lZ2d (iS 2) (iS 3) (iS 0) (iS 0) x23 y02 y03 (by linarith only [k66]) (by linarith only [k44]) (by linarith only [k67])) (rF (iS 4) x34)
    linarith only [hT, h2, (b_tan6 (iS 1)).1, X3 (iS 0) (iS 4) x01 x14, Y2 (iS 0) (iS 2) y02, Y2 (iS 0) (iS 3) y03, k65, k69]
  have k70 := comb (lSu (iS 0) (iS 1) (iS 3) (iS 3) x01 y03 y13 (by linarith only [k65]) (by linarith only [k60]) (by linarith only [k60])) (rF (iS 4) x14)
  rcases le_total (- (S 0).s - 1/5 * (S 1).s - (S 3).s) (-1) with k71 | k71
  swap
  · rcases le_total (- (S 1).s - (S 2).s - 1/5 * (S 3).s) (-1) with k72 | k72
    swap
    · linarith only [hT, h2, (b_tan6 (iS 1)).1, (b_tan6 (iS 3)).1, Y2 (iS 0) (iS 2) y02, k54, k70, k71, k72]
    rcases le_total (- (S 1).s - (S 2).s - 1/5 * (S 3).s) (-1) with k73 | k73
    swap
    · linarith only [hT, h2, (b_tan6 (iS 1)).1, (b_tan6 (iS 3)).1, Y2 (iS 0) (iS 2) y02, k54, k70, k71, k73]
    rcases le_total ((S 1).s + (S 2).s) 1 with k74 | k74
    swap
    · linarith only [hT, h2, (b_tan6 (iS 3)).1, Y2 (iS 0) (iS 2) y02, tyd (iS 1) (iS 2) (t := 1/20) (by norm_num) y12, k54, k70, k71, k74]
    have k75 := comb (lT2d (iS 2) (iS 3) (iS 1) (iS 1) x23 y12 y13 (by linarith only [k73]) (by linarith only [k44]) (by linarith only [k73]) (by linarith only [k74])) (rF (iS 4) x34)
    linarith only [hT, h2, (b_tan6 (iS 1)).1, Y2 (iS 0) (iS 2) y02, tyd (iS 1) (iS 2) (t := 3/10) (by norm_num) y12, k70, k71, k75]
  rcases le_total (- (S 0).s - 1/5 * (S 1).s - (S 3).s) (-1) with k76 | k76
  swap
  · rcases le_total (- (S 1).s - (S 2).s - 1/5 * (S 3).s) (-1) with k77 | k77
    swap
    · linarith only [hT, h2, (b_tan6 (iS 1)).1, (b_tan6 (iS 3)).1, Y2 (iS 0) (iS 2) y02, k54, k70, k76, k77]
    rcases le_total (- (S 1).s - (S 2).s - 1/5 * (S 3).s) (-1) with k78 | k78
    swap
    · linarith only [hT, h2, (b_tan6 (iS 1)).1, (b_tan6 (iS 3)).1, Y2 (iS 0) (iS 2) y02, k54, k70, k76, k78]
    rcases le_total ((S 1).s + (S 2).s) 1 with k79 | k79
    swap
    · linarith only [hT, h2, (b_tan6 (iS 3)).1, Y2 (iS 0) (iS 2) y02, tyd (iS 1) (iS 2) (t := 1/20) (by norm_num) y12, k54, k70, k76, k79]
    have k80 := comb (lT2d (iS 2) (iS 3) (iS 1) (iS 1) x23 y12 y13 (by linarith only [k78]) (by linarith only [k44]) (by linarith only [k78]) (by linarith only [k79])) (rF (iS 4) x34)
    linarith only [hT, h2, (b_tan6 (iS 1)).1, Y2 (iS 0) (iS 2) y02, tyd (iS 1) (iS 2) (t := 3/10) (by norm_num) y12, k70, k76, k80]
  rcases le_total ((S 0).s + (S 3).s) 1 with k81 | k81
  swap
  · have k82 := comb (lZ2u (iS 0) (iS 1) (iS 3) (iS 3) x01 y03 y13 (by linarith only [k76]) (by linarith only [k65]) (by linarith only [k81])) (rF (iS 4) x14)
    rcases le_total (- (S 0).s - (S 2).s - 1/5 * (S 3).s) (-1) with k83 | k83
    swap
    · linarith only [hT, h2, tyu (iS 0) (iS 3) (t := 1/20) (by norm_num) y03, tyu (iS 1) (iS 3) (t := 1/20) (by norm_num) y13, k54, k81, k82, k83]
    rcases le_total (- (S 0).s - (S 2).s) (-1) with k84 | k84
    swap
    · have k85 := comb (lT2d (iS 2) (iS 3) (iS 0) (iS 0) x23 y02 y03 (by linarith only [k83]) (by linarith only [k44]) (by linarith only [k83]) (by linarith only [k84])) (rF (iS 4) x34)
      linarith only [hT, h2, Y2 (iS 0) (iS 3) y03, Y2 (iS 1) (iS 2) y12, Y2 (iS 1) (iS 3) y13, k82, k85]
    have k86 := comb (lZ2d (iS 2) (iS 3) (iS 0) (iS 0) x23 y02 y03 (by linarith only [k83]) (by linarith only [k44]) (by linarith only [k84])) (rF (iS 4) x34)
    linarith only [hT, h2, Y2 (iS 0) (iS 3) y03, Y2 (iS 1) (iS 2) y12, k82, k84, k86]
  have k87 := comb (lT2u (iS 0) (iS 1) (iS 3) (iS 3) x01 y03 y13 (by linarith only [k76]) (by linarith only [k65]) (by linarith only [k76]) (by linarith only [k81])) (rF (iS 4) x14)
  rcases le_total (- (S 0).s - 1/5 * (S 1).s - (S 2).s) (-1) with k88 | k88
  swap
  · linarith only [hT, h2, (b_tan6 (iS 3)).1, tyu (iS 1) (iS 3) (t := 3/10) (by norm_num) y13, k54, k71, k87, k88]
  have k89 := comb (lT2u (iS 0) (iS 1) (iS 2) (iS 3) x01 y02 y13 (by linarith only [k88]) (by linarith only [k65]) (by linarith only [k76]) (by linarith only [k81])) (rF (iS 4) x14)
  rcases le_total (- (S 1).s - (S 2).s - 1/5 * (S 3).s) (-1) with k90 | k90
  swap
  · linarith only [hT, h2, (b_tan6 (iS 3)).1, tyu (iS 0) (iS 3) (t := 3/10) (by norm_num) y03, k54, k87, k89, k90]
  rcases le_total (- (S 0).s - (S 2).s) (-1) with k91 | k91
  swap
  · rcases le_total (- (S 0).s - (S 2).s - 1/5 * (S 3).s) (-1) with k92 | k92
    swap
    · linarith only [hT, h2, (b_tan6 (iS 3)).1, tyu (iS 1) (iS 3) (t := 3/10) (by norm_num) y13, k54, k71, k89, k92]
    have k93 := comb (lT2d (iS 2) (iS 3) (iS 1) (iS 0) x23 y12 y03 (by linarith only [k90]) (by linarith only [k44]) (by linarith only [k92]) (by linarith only [k91])) (rF (iS 4) x34)
    linarith only [hT, h2, Y2 (iS 0) (iS 3) y03, Y2 (iS 1) (iS 2) y12, Y2 (iS 1) (iS 3) y13, k89, k93]
  have k94 := comb (lZ2d (iS 2) (iS 3) (iS 1) (iS 0) x23 y12 y03 (by linarith only [k90]) (by linarith only [k44]) (by linarith only [k91])) (rF (iS 4) x34)
  linarith only [hT, h2, Y2 (iS 0) (iS 2) y02, Y2 (iS 1) (iS 2) y12, Y2 (iS 1) (iS 3) y13, k87, k94]

set_option maxHeartbeats 4000000 in
theorem pat12_2 {S : Fin 5 → Sq} {L : ℝ} (iS : ∀ i, (S i).In L) (h1 : 6 / 5 ≤ L) (h2 : L ≤ 4 / 3) (hz : Sz S L (2) (L + 1 / 2))
    (hT : 2 + L / 3 < (S 0).s + (S 1).s + (S 2).s + (S 3).s + (S 4).s) (x01 : XE (S 0) (S 1)) (x14 : XE (S 1) (S 4)) (x23 : XE (S 2) (S 3)) (x34 : XE (S 3) (S 4)) (y02 : YE (S 0) (S 2)) (y03 : YE (S 0) (S 3)) (y12 : YE (S 1) (S 2)) (y13 : YE (S 1) (S 3)) : False := by
  rcases le_total (- (S 0).s - 1/3 * (S 1).s - (S 2).s) (-1) with k1 | k1
  swap
  · linarith only [hT, h2, (b_tan6 (iS 1)).1, (b_tan6 (iS 3)).1, X3 (iS 0) (iS 4) x01 x14, X3 (iS 2) (iS 4) x23 x34, tyu (iS 0) (iS 3) (t := 3/10) (by norm_num) y03, tyu (iS 1) (iS 3) (t := 3/10) (by norm_num) y13, k1]
  rcases le_total (- (S 0).s - 1/3 * (S 1).s - (S 2).s) (-1) with k2 | k2
  swap
  · linarith only [hT, h2, (b_tan6 (iS 1)).1, (b_tan6 (iS 3)).1, X3 (iS 0) (iS 4) x01 x14, X3 (iS 2) (iS 4) x23 x34, tyu (iS 0) (iS 3) (t := 3/10) (by norm_num) y03, tyu (iS 1) (iS 3) (t := 3/10) (by norm_num) y13, k2]
  rcases le_total ((S 0).s - 4/3 * (S 1).s) 0 with k3 | k3
  swap
  · linarith only [hT, h2, (b_tan6 (iS 1)).1, (b_tan6 (iS 3)).1, X3 (iS 0) (iS 4) x01 x14, X3 (iS 2) (iS 4) x23 x34, Y2 (iS 0) (iS 2) y02, tyu (iS 0) (iS 3) (t := 3/10) (by norm_num) y03, k3]
  have k4 := comb (lSu (iS 0) (iS 1) (iS 2) (iS 2) x01 y02 y12 (by linarith only [k3]) (by linarith only [k2]) (by linarith only [k2])) (rF (iS 4) x14)
  linarith only [hT, h2, (b_tan6 (iS 1)).1, (b_tan6 (iS 3)).1, X3 (iS 2) (iS 4) x23 x34, tyu (iS 0) (iS 3) (t := 3/10) (by norm_num) y03, tyd (iS 1) (iS 2) (t := 3/10) (by norm_num) y12, tyu (iS 1) (iS 3) (t := 3/10) (by norm_num) y13, k4]
end Stanley
