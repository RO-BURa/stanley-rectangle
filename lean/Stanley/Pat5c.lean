/- Generated: the graphs for five squares, one case per range of `X`. The case trees come from a linear program; Lean checks every step. -/
import Stanley.Dir5
set_option linter.unusedVariables false
namespace Stanley

set_option maxHeartbeats 4000000 in
theorem pat9_0 {S : Fin 5 → Sq} {L : ℝ} (iS : ∀ i, (S i).In L) (h1 : 3 / 2 ≤ L) (h2 : L ≤ 5 / 3) (hz : Sz S L (L + 2 / 3) (2))
    (hT : L + 1 < (S 0).s + (S 1).s + (S 2).s + (S 3).s + (S 4).s) (x04 : XE (S 0) (S 4)) (x10 : XE (S 1) (S 0)) (x13 : XE (S 1) (S 3)) (x23 : XE (S 2) (S 3)) (x34 : XE (S 3) (S 4)) (y02 : YE (S 0) (S 2)) (y03 : YE (S 0) (S 3)) (y12 : YE (S 1) (S 2)) : False := by
  rcases le_total (- (S 0).s - (S 2).s - 1/3 * (S 3).s) (-1) with k1 | k1
  swap
  · linarith only [hT, (b_tan6 (iS 0)).1, (b_tan6 (iS 3)).1, X3 (iS 1) (iS 4) x10 x04, X3 (iS 1) (iS 4) x13 x34, X3 (iS 2) (iS 4) x23 x34, Y2 (iS 1) (iS 2) y12, k1]
  rcases le_total (- (S 0).s - (S 2).s - 1/3 * (S 3).s) (-1) with k2 | k2
  swap
  · linarith only [hT, (b_tan6 (iS 0)).1, (b_tan6 (iS 3)).1, X3 (iS 1) (iS 4) x10 x04, X3 (iS 1) (iS 4) x13 x34, X3 (iS 2) (iS 4) x23 x34, Y2 (iS 1) (iS 2) y12, k2]
  rcases le_total ((S 2).s - 4/3 * (S 3).s) 0 with k3 | k3
  swap
  · rcases le_total (- 1/3 * (S 0).s - (S 1).s - (S 2).s) (-1) with k4 | k4
    swap
    · linarith only [hT, (b_tan6 (iS 0)).1, (b_tan6 (iS 3)).1, X3 (iS 1) (iS 4) x10 x04, X3 (iS 2) (iS 4) x23 x34, tyd (iS 0) (iS 2) (t := 3/10) (by norm_num) y02, k3, k4]
    rcases le_total (- 1/3 * (S 0).s - (S 1).s - (S 2).s) (-1) with k5 | k5
    swap
    · linarith only [hT, (b_tan6 (iS 0)).1, (b_tan6 (iS 3)).1, X3 (iS 1) (iS 4) x10 x04, X3 (iS 2) (iS 4) x23 x34, tyd (iS 0) (iS 2) (t := 3/10) (by norm_num) y02, k3, k5]
    rcases le_total (- 4/3 * (S 0).s + (S 1).s) 0 with k6 | k6
    swap
    · linarith only [hT, (b_tan6 (iS 0)).1, (b_tan6 (iS 3)).1, X3 (iS 1) (iS 4) x10 x04, X3 (iS 2) (iS 4) x23 x34, Y2 (iS 1) (iS 2) y12, k3, k6]
    have k7 := comb (lSu (iS 1) (iS 0) (iS 2) (iS 2) x10 y12 y02 (by linarith only [k6]) (by linarith only [k5]) (by linarith only [k5])) (rF (iS 4) x04)
    rcases le_total (- 1/2 * (S 0).s - (S 1).s - (S 2).s) (-1) with k8 | k8
    swap
    · linarith only [hT, h2, (b_tan6 (iS 3)).1, X3 (iS 2) (iS 4) x23 x34, txu (iS 2) (iS 3) (t := 3/10) (by norm_num) x23, k4, k6, k8]
    rcases le_total (- 6/5 * (S 0).s + (S 1).s) 0 with k9 | k9
    swap
    · linarith only [hT, (b_tan6 (iS 0)).1, (b_tan6 (iS 3)).1, X3 (iS 2) (iS 4) x23 x34, Y2 (iS 1) (iS 2) y12, k3, k7, k9]
    rcases le_total (- (S 1).s - (S 2).s) (-1) with k10 | k10
    swap
    · have k11 := comb (lT1u (iS 1) (iS 0) (iS 2) (iS 2) x10 y12 y02 (by linarith only [k8]) (by linarith only [k9]) (by linarith only [k8]) (by linarith only [k10])) (rF (iS 4) x04)
      linarith only [hT, (b_tan6 (iS 3)).1, X3 (iS 2) (iS 4) x23 x34, Y2 (iS 0) (iS 2) y02, Y2 (iS 1) (iS 2) y12, k3, k11]
    have k12 := comb (lZ1u (iS 1) (iS 0) (iS 2) (iS 2) x10 y12 y02 (by linarith only [k8]) (by linarith only [k9]) (by linarith only [k10])) (rF (iS 4) x04)
    linarith only [hT, (b_tan6 (iS 3)).1, X3 (iS 2) (iS 4) x23 x34, Y2 (iS 0) (iS 2) y02, Y2 (iS 1) (iS 2) y12, k3, k12]
  have k13 := comb (lSd (iS 2) (iS 3) (iS 0) (iS 0) x23 y02 y03 (by linarith only [k3]) (by linarith only [k2]) (by linarith only [k2])) (rF (iS 4) x34)
  rcases le_total (- 1/2 * (S 0).s - (S 4).s) (-1) with k14 | k14
  swap
  · rcases le_total ((S 1).s - 1293/1000 * (S 3).s) 0 with k15 | k15
    swap
    · rcases le_total (- 1/3 * (S 0).s - (S 1).s - (S 2).s) (-1) with k16 | k16
      swap
      · linarith only [hT, (b_tan6 (iS 0)).1, X3 (iS 1) (iS 4) x10 x04, k1, k3, k15, k16]
      rcases le_total (- 1/3 * (S 0).s - (S 1).s - (S 2).s) (-1) with k17 | k17
      swap
      · linarith only [hT, (b_tan6 (iS 0)).1, X3 (iS 1) (iS 4) x10 x04, k1, k3, k15, k17]
      rcases le_total (- 4/3 * (S 0).s + (S 1).s) 0 with k18 | k18
      swap
      · linarith only [hT, (b_tan6 (iS 3)).1, X3 (iS 1) (iS 4) x13 x34, Y2 (iS 1) (iS 2) y12, k13, k15, k18]
      have k19 := comb (lSu (iS 1) (iS 0) (iS 2) (iS 2) x10 y12 y02 (by linarith only [k18]) (by linarith only [k17]) (by linarith only [k17])) (rF (iS 4) x04)
      linarith only [hT, (b_tan6 (iS 0)).1, Y2 (iS 1) (iS 2) y12, tyd (iS 0) (iS 2) (t := 3/10) (by norm_num) y02, k3, k15, k19]
    rcases le_total ((S 2).s - 1293/1000 * (S 3).s) 0 with k20 | k20
    swap
    · rcases le_total (- 1/3 * (S 0).s - (S 1).s - (S 2).s) (-1) with k21 | k21
      swap
      · linarith only [hT, h1, (b_tan6 (iS 3)).1, X3 (iS 1) (iS 4) x10 x04, tyd (iS 0) (iS 2) (t := 1/5) (by norm_num) y02, k13, k14, k20, k21]
      rcases le_total (- 1/3 * (S 0).s - (S 1).s - (S 2).s) (-1) with k22 | k22
      swap
      · linarith only [hT, h1, (b_tan6 (iS 3)).1, X3 (iS 1) (iS 4) x10 x04, tyd (iS 0) (iS 2) (t := 1/5) (by norm_num) y02, k13, k14, k20, k22]
      rcases le_total (- 4/3 * (S 0).s + (S 1).s) 0 with k23 | k23
      swap
      · linarith only [hT, (b_tan6 (iS 3)).1, Y2 (iS 1) (iS 2) y12, k13, k15, k20, k23]
      have k24 := comb (lSu (iS 1) (iS 0) (iS 2) (iS 2) x10 y12 y02 (by linarith only [k23]) (by linarith only [k22]) (by linarith only [k22])) (rF (iS 4) x04)
      linarith only [hT, (b_tan6 (iS 0)).1, (b_tan6 (iS 3)).1, Y2 (iS 1) (iS 2) y12, tyd (iS 0) (iS 2) (t := 3/10) (by norm_num) y02, k13, k20, k24]
    have k25 := combL (lP (iS 3) (iS 1) (iS 2) x13 x23 y12 (by linarith only [k15]) (by linarith only [k20])) (rF (iS 4) x34)
    rcases le_total (- 1/3 * (S 0).s - (S 1).s - (S 2).s) (-1) with k26 | k26
    swap
    · rcases le_total (- 1/2 * (S 0).s - (S 1).s - (S 2).s) (-1) with k27 | k27
      swap
      · linarith only [hT, (b_tan6 (iS 0)).1, (b_tan6 (iS 3)).1, X3 (iS 1) (iS 4) x10 x04, tyd (iS 0) (iS 3) (t := 3/10) (by norm_num) y03, k1, k13, k27]
      rcases le_total (- 6/5 * (S 0).s + (S 1).s) 0 with k28 | k28
      swap
      · linarith only [hT, (b_tan6 (iS 3)).1, tyu (iS 0) (iS 3) (t := 3/10) (by norm_num) y03, k1, k13, k26, k28]
      rcases le_total (- 1/2 * (S 0).s - (S 1).s - (S 3).s) (-1) with k29 | k29
      swap
      · linarith only [hT, h1, (b_tan6 (iS 3)).1, X3 (iS 1) (iS 4) x10 x04, tyd (iS 0) (iS 2) (t := 3/10) (by norm_num) y02, k13, k14, k26, k29]
      rcases le_total ((S 1).s + (S 3).s) 1 with k30 | k30
      swap
      · linarith only [hT, (b_tan6 (iS 3)).1, X3 (iS 1) (iS 4) x13 x34, tyu (iS 0) (iS 3) (t := 3/10) (by norm_num) y03, k13, k26, k30]
      have k31 := comb (lT1u (iS 1) (iS 0) (iS 2) (iS 3) x10 y12 y03 (by linarith only [k27]) (by linarith only [k28]) (by linarith only [k29]) (by linarith only [k30])) (rF (iS 4) x04)
      linarith only [hT, (b_tan6 (iS 3)).1, X3 (iS 1) (iS 4) x10 x04, tyd (iS 0) (iS 2) (t := 1/5) (by norm_num) y02, tyu (iS 0) (iS 3) (t := 3/10) (by norm_num) y03, k13, k26, k31]
    rcases le_total (- 1/3 * (S 0).s - (S 1).s - (S 3).s) (-1) with k32 | k32
    swap
    · rcases le_total (- 4/3 * (S 0).s + (S 1).s) 0 with k33 | k33
      swap
      · linarith only [hT, (b_tan6 (iS 3)).1, k1, k13, k20, k32, k33]
      have k34 := comb (lSu (iS 1) (iS 0) (iS 2) (iS 2) x10 y12 y02 (by linarith only [k33]) (by linarith only [k26]) (by linarith only [k26])) (rF (iS 4) x04)
      linarith only [hT, (b_tan6 (iS 0)).1, (b_tan6 (iS 3)).1, tyd (iS 0) (iS 2) (t := 3/10) (by norm_num) y02, k13, k20, k32, k34]
    rcases le_total (- 4/3 * (S 0).s + (S 1).s) 0 with k35 | k35
    swap
    · rcases le_total (- (S 0).s - (S 1).s - (S 3).s - (S 4).s) (-2) with k36 | k36
      swap
      · linarith only [hT, h1, (b_tan6 (iS 3)).1, Y2 (iS 1) (iS 2) y12, tyu (iS 0) (iS 3) (t := 3/10) (by norm_num) y03, k25, k35, k36]
      rcases le_total (- (S 1).s - (S 3).s) (-1) with k37 | k37
      swap
      · linarith only [hT, (b_tan6 (iS 3)).1, k15, k25, k35, k37]
      rcases le_total (- (S 3).s - (S 4).s) (-1) with k38 | k38
      swap
      · linarith only [hT, h1, X3 (iS 1) (iS 4) x13 x34, Y2 (iS 1) (iS 2) y12, tyu (iS 0) (iS 3) (t := 3/10) (by norm_num) y03, k15, k35, k38]
      have k39 := conf_dn (iS 1) (iS 3) (iS 4) (iS 0) x13 x34 y03 (by linarith only [k36]) (by linarith only [k37]) (by linarith only [k38])
      linarith only [hT, (b_tan6 (iS 3)).1, X3 (iS 1) (iS 4) x13 x34, Y2 (iS 1) (iS 2) y12, k25, k35, k39]
    have k40 := comb (lSu (iS 1) (iS 0) (iS 2) (iS 3) x10 y12 y03 (by linarith only [k35]) (by linarith only [k26]) (by linarith only [k32])) (rF (iS 4) x04)
    rcases le_total (- 1/5 * (S 0).s - (S 1).s - (S 2).s) (-1) with k41 | k41
    swap
    · rcases le_total (- 1/2 * (S 0).s - (S 1).s - (S 2).s) (-1) with k42 | k42
      swap
      · linarith only [h2, Stanley.b0 (S 3), txu (iS 2) (iS 3) (t := 1/20) (by norm_num) x23, k26, k32, k35, k42]
      rcases le_total (- 6/5 * (S 0).s + (S 1).s) 0 with k43 | k43
      swap
      · linarith only [hT, (b_tan6 (iS 3)).1, X3 (iS 1) (iS 4) x13 x34, tyu (iS 0) (iS 3) (t := 3/10) (by norm_num) y03, k13, k41, k43]
      rcases le_total (- 1/2 * (S 0).s - (S 1).s - (S 2).s) (-1) with k44 | k44
      swap
      · linarith only [h2, Stanley.b0 (S 3), txu (iS 2) (iS 3) (t := 1/20) (by norm_num) x23, k26, k32, k43, k44]
      rcases le_total ((S 1).s + (S 2).s) 1 with k45 | k45
      swap
      · linarith only [h2, Stanley.b0 (S 3), txu (iS 2) (iS 3) (t := 1/20) (by norm_num) x23, k32, k41, k43, k45]
      have k46 := comb (lT1u (iS 1) (iS 0) (iS 2) (iS 2) x10 y12 y02 (by linarith only [k44]) (by linarith only [k43]) (by linarith only [k44]) (by linarith only [k45])) (rF (iS 4) x04)
      rcases le_total (- (S 1).s - (S 2).s - 1/2 * (S 3).s) (-1) with k47 | k47
      swap
      · linarith only [hT, (b_tan6 (iS 0)).1, tyd (iS 0) (iS 3) (t := 3/10) (by norm_num) y03, k26, k32, k40, k47]
      rcases le_total ((S 2).s - 6/5 * (S 3).s) 0 with k48 | k48
      swap
      · linarith only [hT, tyd (iS 0) (iS 2) (t := 3/10) (by norm_num) y02, k32, k40, k41, k46, k48]
      rcases le_total (- (S 0).s - (S 2).s - 1/2 * (S 3).s) (-1) with k49 | k49
      swap
      · linarith only [k1, k15, k32, k47, k49]
      rcases le_total ((S 0).s + (S 2).s) 1 with k50 | k50
      swap
      · linarith only [hT, (b_tan6 (iS 3)).1, tyd (iS 0) (iS 2) (t := 1/20) (by norm_num) y02, tyu (iS 0) (iS 3) (t := 3/10) (by norm_num) y03, k13, k40, k41, k50]
      have k51 := comb (lT1d (iS 2) (iS 3) (iS 1) (iS 0) x23 y12 y03 (by linarith only [k47]) (by linarith only [k48]) (by linarith only [k49]) (by linarith only [k50])) (rF (iS 4) x34)
      rcases le_total (- 1/2 * (S 3).s - (S 4).s) (-1) with k52 | k52
      swap
      · rcases le_total (- (S 1).s - (S 3).s - (S 4).s) (-2) with k53 | k53
        swap
        · rcases le_total (- (S 1).s - (S 3).s) (-1) with k54 | k54
          swap
          · rcases le_total (- 1/2 * (S 0).s - (S 1).s - (S 3).s) (-1) with k55 | k55
            swap
            · linarith only [h2, Stanley.b0 (S 3), txu (iS 2) (iS 3) (t := 1/20) (by norm_num) x23, k26, k32, k43, k55]
            have k56 := comb (lT1u (iS 1) (iS 0) (iS 2) (iS 3) x10 y12 y03 (by linarith only [k44]) (by linarith only [k43]) (by linarith only [k55]) (by linarith only [k54])) (rF (iS 4) x04)
            linarith only [hT, tyu (iS 0) (iS 3) (t := 1/5) (by norm_num) y03, tyd (iS 0) (iS 3) (t := 1/5) (by norm_num) y03, k13, k40, k41, k51, k56]
          have k57 := comb (lZ1u (iS 1) (iS 0) (iS 2) (iS 3) x10 y12 y03 (by linarith only [k44]) (by linarith only [k43]) (by linarith only [k54])) (rF (iS 4) x04)
          rcases le_total (- (S 0).s - (S 1).s - (S 3).s - (S 4).s) (-2) with k58 | k58
          swap
          · linarith only [hT, h1, tyu (iS 0) (iS 3) (t := 1/5) (by norm_num) y03, k13, k41, k51, k54, k58]
          rcases le_total (- (S 3).s - (S 4).s) (-1) with k59 | k59
          swap
          · linarith only [hT, h1, tyd (iS 0) (iS 3) (t := 1/10) (by norm_num) y03, k40, k41, k54, k57, k59]
          have k60 := conf_dn (iS 1) (iS 3) (iS 4) (iS 0) x13 x34 y03 (by linarith only [k58]) (by linarith only [k54]) (by linarith only [k59])
          linarith only [hT, (b_tan6 (iS 3)).1, tyu (iS 0) (iS 3) (t := 3/10) (by norm_num) y03, k41, k51, k54, k60]
        have k61 := conf0 (iS 1) (iS 3) (iS 4) x13 x34 (by linarith only [k53])
        linarith only [h2, k53, k61]
      have k62 := comb (lSd (iS 2) (iS 3) (iS 0) (iS 0) x23 y02 y03 (by linarith only [k3]) (by linarith only [k2]) (by linarith only [k2])) (rO (iS 4) (iS 3) x34 (by linarith only [k52]))
      linarith only [hT, X3 (iS 1) (iS 4) x13 x34, tyu (iS 0) (iS 3) (t := 3/10) (by norm_num) y03, tyd (iS 0) (iS 3) (t := 3/10) (by norm_num) y03, k40, k41, k46, k62]
    rcases le_total (- (S 1).s - (S 2).s) (-1) with k63 | k63
    swap
    · have k64 := comb (lT2u (iS 1) (iS 0) (iS 2) (iS 2) x10 y12 y02 (by linarith only [k41]) (by linarith only [k35]) (by linarith only [k41]) (by linarith only [k63])) (rF (iS 4) x04)
      rcases le_total (- 1/2 * (S 3).s - (S 4).s) (-1) with k65 | k65
      swap
      · rcases le_total (- 1/2 * (S 3).s - (S 4).s) (-1) with k66 | k66
        swap
        · rcases le_total (- (S 1).s - (S 3).s - (S 4).s) (-2) with k67 | k67
          swap
          · rcases le_total (- (S 2).s - (S 3).s - (S 4).s) (-2) with k68 | k68
            swap
            · rcases le_total (- (S 1).s - (S 2).s - 1/3 * (S 3).s) (-1) with k69 | k69
              swap
              · linarith only [Stanley.b0 (S 2), tyu (iS 0) (iS 2) (t := 1/20) (by norm_num) y02, k15, k32, k41, k69]
              rcases le_total (- 1/2 * (S 3).s - (S 4).s) (-1) with k70 | k70
              swap
              · rcases le_total (- (S 1).s - (S 2).s - 1/5 * (S 3).s) (-1) with k71 | k71
                swap
                · linarith only [hT, (b_tan6 (iS 3)).1, tyd (iS 0) (iS 2) (t := 1/10) (by norm_num) y02, tyu (iS 0) (iS 3) (t := 3/10) (by norm_num) y03, k13, k40, k64, k71]
                rcases le_total (- (S 0).s - (S 2).s) (-1) with k72 | k72
                swap
                · rcases le_total (- (S 1).s - (S 2).s - 1/2 * (S 3).s) (-1) with k73 | k73
                  swap
                  · linarith only [Stanley.b0 (S 2), tyu (iS 0) (iS 2) (t := 1/20) (by norm_num) y02, k15, k32, k71, k73]
                  rcases le_total ((S 2).s - 6/5 * (S 3).s) 0 with k74 | k74
                  swap
                  · linarith only [hT, (b_tan6 (iS 3)).1, Y2 (iS 0) (iS 2) y02, Y2 (iS 1) (iS 2) y12, k13, k64, k74]
                  rcases le_total (- (S 0).s - (S 2).s - 1/2 * (S 3).s) (-1) with k75 | k75
                  swap
                  · linarith only [k1, k15, k32, k71, k75]
                  have k76 := comb (lT1d (iS 2) (iS 3) (iS 1) (iS 0) x23 y12 y03 (by linarith only [k73]) (by linarith only [k74]) (by linarith only [k75]) (by linarith only [k72])) (rF (iS 4) x34)
                  rcases le_total (- (S 0).s - (S 1).s - (S 3).s - (S 4).s) (-2) with k77 | k77
                  swap
                  · linarith only [hT, h1, Y2 (iS 0) (iS 3) y03, Y2 (iS 1) (iS 2) y12, k64, k76, k77]
                  rcases le_total (- (S 1).s - (S 3).s) (-1) with k78 | k78
                  swap
                  · linarith only [hT, Y2 (iS 0) (iS 2) y02, Y2 (iS 0) (iS 3) y03, k64, k76, k78]
                  rcases le_total (- (S 3).s - (S 4).s) (-1) with k79 | k79
                  swap
                  · linarith only [hT, h1, Y2 (iS 0) (iS 3) y03, Y2 (iS 1) (iS 2) y12, k64, k76, k79]
                  have k80 := conf_dn (iS 1) (iS 3) (iS 4) (iS 0) x13 x34 y03 (by linarith only [k77]) (by linarith only [k78]) (by linarith only [k79])
                  rcases le_total (- (S 0).s - (S 2).s - 1/5 * (S 3).s) (-1) with k81 | k81
                  swap
                  · linarith only [hT, (b_tan6 (iS 3)).1, Y2 (iS 1) (iS 2) y12, k64, k76, k80, k81]
                  have k82 := comb (lT2d (iS 2) (iS 3) (iS 1) (iS 0) x23 y12 y03 (by linarith only [k71]) (by linarith only [k3]) (by linarith only [k81]) (by linarith only [k72])) (rF (iS 4) x34)
                  rcases le_total (- (S 0).s - (S 1).s - (S 2).s - 29/25 * (S 3).s) (-2) with k83 | k83
                  swap
                  · linarith only [hT, tyu (iS 0) (iS 3) (t := 1/5) (by norm_num) y03, k64, k78, k80, k82, k83]
                  rcases le_total (- 2/5 * (S 0).s - (S 1).s - (S 2).s) (-1) with k84 | k84
                  swap
                  · linarith only [h2, tyu (iS 0) (iS 3) (t := 1/20) (by norm_num) y03, k13, k41, k77, k81, k82, k84]
                  rcases le_total (- (S 1).s - (S 2).s - 2/5 * (S 3).s) (-1) with k85 | k85
                  swap
                  · linarith only [h2, X3 (iS 1) (iS 4) x10 x04, tyd (iS 0) (iS 3) (t := 1/20) (by norm_num) y03, k15, k78, k79, k83, k85]
                  rcases le_total (- 6/5 * (S 0).s + (S 1).s) 0 with k86 | k86
                  swap
                  · linarith only [hT, Y2 (iS 1) (iS 2) y12, tyu (iS 0) (iS 3) (t := 3/10) (by norm_num) y03, k64, k80, k82, k86]
                  have k87 := cornery (iS 2) (iS 1) (iS 3) (iS 0) (iS 4) y12 y03 x23 x10 x13 x34 x04 (by linarith only [k83]) (by linarith only [k78]) (by linarith only [k75]) (by linarith only [k84]) (by linarith only [k85]) (by linarith only [k74]) (by linarith only [k86]) (by linarith only [k79]) (by linarith only [k77])
                  linarith only [hT, k87]
                have k88 := comb (lZ2d (iS 2) (iS 3) (iS 1) (iS 0) x23 y12 y03 (by linarith only [k71]) (by linarith only [k3]) (by linarith only [k72])) (rF (iS 4) x34)
                linarith only [hT, Y2 (iS 0) (iS 3) y03, Y2 (iS 1) (iS 2) y12, k64, k88]
              have k89 := comb (lSd (iS 2) (iS 3) (iS 1) (iS 0) x23 y12 y03 (by linarith only [k3]) (by linarith only [k69]) (by linarith only [k2])) (rO (iS 4) (iS 3) x34 (by linarith only [k70]))
              linarith only [hT, h2, X3 (iS 1) (iS 4) x13 x34, tyu (iS 0) (iS 3) (t := 3/10) (by norm_num) y03, k1, k64, k70, k89]
            have k90 := conf0 (iS 2) (iS 3) (iS 4) x23 x34 (by linarith only [k68])
            linarith only [h2, k68, k90]
          have k91 := conf0 (iS 1) (iS 3) (iS 4) x13 x34 (by linarith only [k67])
          linarith only [h2, k67, k91]
        have k92 := combL (lP (iS 3) (iS 1) (iS 2) x13 x23 y12 (by linarith only [k15]) (by linarith only [k20])) (rO (iS 4) (iS 3) x34 (by linarith only [k66]))
        linarith only [hT, h2, tyu (iS 0) (iS 3) (t := 1/5) (by norm_num) y03, k13, k14, k64, k66, k92]
      have k93 := comb (lSd (iS 2) (iS 3) (iS 0) (iS 0) x23 y02 y03 (by linarith only [k3]) (by linarith only [k2]) (by linarith only [k2])) (rO (iS 4) (iS 3) x34 (by linarith only [k65]))
      linarith only [hT, h2, X3 (iS 1) (iS 4) x13 x34, tyu (iS 0) (iS 3) (t := 3/10) (by norm_num) y03, k1, k64, k65, k93]
    have k94 := comb (lZ2u (iS 1) (iS 0) (iS 2) (iS 2) x10 y12 y02 (by linarith only [k41]) (by linarith only [k35]) (by linarith only [k63])) (rF (iS 4) x04)
    rcases le_total (- 1/2 * (S 3).s - (S 4).s) (-1) with k95 | k95
    swap
    · rcases le_total (- 1/2 * (S 3).s - (S 4).s) (-1) with k96 | k96
      swap
      · rcases le_total (- (S 2).s - (S 3).s - (S 4).s) (-2) with k97 | k97
        swap
        · rcases le_total (- (S 1).s - (S 3).s - (S 4).s) (-2) with k98 | k98
          swap
          · rcases le_total (- (S 1).s - (S 2).s - 1/3 * (S 3).s) (-1) with k99 | k99
            swap
            · linarith only [k15, k20, k63, k99]
            rcases le_total (- 1/2 * (S 3).s - (S 4).s) (-1) with k100 | k100
            swap
            · rcases le_total (- (S 1).s - (S 2).s - 1/5 * (S 3).s) (-1) with k101 | k101
              swap
              · linarith only [k15, k20, k63, k101]
              rcases le_total (- (S 0).s - (S 2).s) (-1) with k102 | k102
              swap
              · rcases le_total (- (S 1).s - (S 2).s - 1/2 * (S 3).s) (-1) with k103 | k103
                swap
                · linarith only [k15, k20, k63, k103]
                rcases le_total ((S 2).s - 6/5 * (S 3).s) 0 with k104 | k104
                swap
                · linarith only [hT, (b_tan6 (iS 3)).1, Y2 (iS 0) (iS 2) y02, Y2 (iS 1) (iS 2) y12, k13, k94, k104]
                rcases le_total (- (S 0).s - (S 2).s - 1/2 * (S 3).s) (-1) with k105 | k105
                swap
                · linarith only [k1, k15, k63, k104, k105]
                have k106 := comb (lT1d (iS 2) (iS 3) (iS 1) (iS 0) x23 y12 y03 (by linarith only [k103]) (by linarith only [k104]) (by linarith only [k105]) (by linarith only [k102])) (rF (iS 4) x34)
                rcases le_total (- (S 0).s - (S 1).s - (S 3).s - (S 4).s) (-2) with k107 | k107
                swap
                · linarith only [hT, h1, Y2 (iS 0) (iS 3) y03, Y2 (iS 1) (iS 2) y12, k94, k106, k107]
                rcases le_total (- (S 1).s - (S 3).s) (-1) with k108 | k108
                swap
                · linarith only [hT, Y2 (iS 0) (iS 3) y03, Y2 (iS 1) (iS 2) y12, k94, k106, k108]
                rcases le_total (- (S 3).s - (S 4).s) (-1) with k109 | k109
                swap
                · linarith only [hT, h1, Y2 (iS 0) (iS 3) y03, Y2 (iS 1) (iS 2) y12, k94, k106, k109]
                have k110 := conf_dn (iS 1) (iS 3) (iS 4) (iS 0) x13 x34 y03 (by linarith only [k107]) (by linarith only [k108]) (by linarith only [k109])
                rcases le_total (- (S 0).s - (S 2).s - 1/5 * (S 3).s) (-1) with k111 | k111
                swap
                · linarith only [hT, (b_tan6 (iS 3)).1, Y2 (iS 1) (iS 2) y12, k94, k106, k110, k111]
                have k112 := comb (lT2d (iS 2) (iS 3) (iS 1) (iS 0) x23 y12 y03 (by linarith only [k101]) (by linarith only [k3]) (by linarith only [k111]) (by linarith only [k102])) (rF (iS 4) x34)
                rcases le_total (- (S 0).s - (S 1).s - (S 2).s - 29/25 * (S 3).s) (-2) with k113 | k113
                swap
                · linarith only [hT, k63, k94, k111, k112, k113]
                rcases le_total (- 2/5 * (S 0).s - (S 1).s - (S 2).s) (-1) with k114 | k114
                swap
                · linarith only [h2, k35, k63, k107, k112, k114]
                rcases le_total (- (S 1).s - (S 2).s - 2/5 * (S 3).s) (-1) with k115 | k115
                swap
                · linarith only [k15, k63, k108, k115]
                rcases le_total (- 6/5 * (S 0).s + (S 1).s) 0 with k116 | k116
                swap
                · linarith only [hT, Y2 (iS 1) (iS 2) y12, tyu (iS 0) (iS 3) (t := 3/10) (by norm_num) y03, k94, k110, k112, k116]
                have k117 := cornery (iS 2) (iS 1) (iS 3) (iS 0) (iS 4) y12 y03 x23 x10 x13 x34 x04 (by linarith only [k113]) (by linarith only [k108]) (by linarith only [k105]) (by linarith only [k114]) (by linarith only [k115]) (by linarith only [k104]) (by linarith only [k116]) (by linarith only [k109]) (by linarith only [k107])
                linarith only [hT, k117]
              have k118 := comb (lZ2d (iS 2) (iS 3) (iS 1) (iS 0) x23 y12 y03 (by linarith only [k101]) (by linarith only [k3]) (by linarith only [k102])) (rF (iS 4) x34)
              linarith only [hT, Y2 (iS 0) (iS 3) y03, Y2 (iS 1) (iS 2) y12, k94, k118]
            have k119 := comb (lSd (iS 2) (iS 3) (iS 1) (iS 0) x23 y12 y03 (by linarith only [k3]) (by linarith only [k99]) (by linarith only [k2])) (rO (iS 4) (iS 3) x34 (by linarith only [k100]))
            linarith only [h2, k1, k15, k63, k94, k100, k119]
          have k120 := conf0 (iS 1) (iS 3) (iS 4) x13 x34 (by linarith only [k98])
          linarith only [h2, k98, k120]
        have k121 := conf0 (iS 2) (iS 3) (iS 4) x23 x34 (by linarith only [k97])
        linarith only [h2, k97, k121]
      have k122 := combL (lP (iS 3) (iS 1) (iS 2) x13 x23 y12 (by linarith only [k15]) (by linarith only [k20])) (rO (iS 4) (iS 3) x34 (by linarith only [k96]))
      linarith only [h2, k15, k20, k63, k96, k122]
    have k123 := comb (lSd (iS 2) (iS 3) (iS 0) (iS 0) x23 y02 y03 (by linarith only [k3]) (by linarith only [k2]) (by linarith only [k2])) (rO (iS 4) (iS 3) x34 (by linarith only [k95]))
    linarith only [h2, k1, k15, k63, k94, k95, k123]
  have k124 := comb (lF (iS 1) x10) (rO (iS 4) (iS 0) x04 (by linarith only [k14]))
  rcases le_total (- 1/3 * (S 0).s - (S 1).s - (S 2).s) (-1) with k125 | k125
  swap
  · linarith only [hT, (b_tan6 (iS 0)).1, (b_tan6 (iS 3)).1, X3 (iS 1) (iS 4) x13 x34, tyu (iS 0) (iS 3) (t := 3/10) (by norm_num) y03, k13, k124, k125]
  rcases le_total (- 1/3 * (S 0).s - (S 1).s - (S 2).s) (-1) with k126 | k126
  swap
  · linarith only [hT, (b_tan6 (iS 0)).1, (b_tan6 (iS 3)).1, X3 (iS 1) (iS 4) x13 x34, tyu (iS 0) (iS 3) (t := 3/10) (by norm_num) y03, k13, k124, k126]
  rcases le_total (- 4/3 * (S 0).s + (S 1).s) 0 with k127 | k127
  swap
  · linarith only [hT, h2, (b_tan6 (iS 0)).1, (b_tan6 (iS 3)).1, X3 (iS 1) (iS 4) x13 x34, k13, k14, k124, k127]
  have k128 := comb (lSu (iS 1) (iS 0) (iS 2) (iS 2) x10 y12 y02 (by linarith only [k127]) (by linarith only [k126]) (by linarith only [k126])) (rO (iS 4) (iS 0) x04 (by linarith only [k14]))
  linarith only [hT, h2, (b_tan6 (iS 3)).1, Y2 (iS 0) (iS 2) y02, tyu (iS 0) (iS 3) (t := 3/10) (by norm_num) y03, k13, k14, k128]

set_option maxHeartbeats 4000000 in
theorem pat9_1 {S : Fin 5 → Sq} {L : ℝ} (iS : ∀ i, (S i).In L) (h1 : 4 / 3 ≤ L) (h2 : L ≤ 3 / 2) (hz : Sz S L (L + 2 / 3) (L + 1 / 2))
    (hT : 2 + L / 3 < (S 0).s + (S 1).s + (S 2).s + (S 3).s + (S 4).s) (x04 : XE (S 0) (S 4)) (x10 : XE (S 1) (S 0)) (x13 : XE (S 1) (S 3)) (x23 : XE (S 2) (S 3)) (x34 : XE (S 3) (S 4)) (y02 : YE (S 0) (S 2)) (y03 : YE (S 0) (S 3)) (y12 : YE (S 1) (S 2)) : False := by
  rcases le_total (- (S 0).s - (S 2).s - 1/3 * (S 3).s) (-1) with k1 | k1
  swap
  · linarith only [hT, h2, (b_tan6 (iS 0)).1, (b_tan6 (iS 3)).1, X3 (iS 1) (iS 4) x10 x04, X3 (iS 1) (iS 4) x13 x34, X3 (iS 2) (iS 4) x23 x34, Y2 (iS 1) (iS 2) y12, k1]
  rcases le_total (- (S 0).s - (S 2).s - 1/3 * (S 3).s) (-1) with k2 | k2
  swap
  · linarith only [hT, h2, (b_tan6 (iS 0)).1, (b_tan6 (iS 3)).1, X3 (iS 1) (iS 4) x10 x04, X3 (iS 1) (iS 4) x13 x34, X3 (iS 2) (iS 4) x23 x34, Y2 (iS 1) (iS 2) y12, k2]
  rcases le_total ((S 2).s - 4/3 * (S 3).s) 0 with k3 | k3
  swap
  · rcases le_total (- 1/3 * (S 0).s - (S 1).s - (S 2).s) (-1) with k4 | k4
    swap
    · linarith only [hT, h2, (b_tan6 (iS 0)).1, (b_tan6 (iS 3)).1, X3 (iS 1) (iS 4) x10 x04, X3 (iS 2) (iS 4) x23 x34, tyd (iS 0) (iS 2) (t := 3/10) (by norm_num) y02, k3, k4]
    rcases le_total (- 1/3 * (S 0).s - (S 1).s - (S 2).s) (-1) with k5 | k5
    swap
    · linarith only [hT, h2, (b_tan6 (iS 0)).1, (b_tan6 (iS 3)).1, X3 (iS 1) (iS 4) x10 x04, X3 (iS 2) (iS 4) x23 x34, tyd (iS 0) (iS 2) (t := 3/10) (by norm_num) y02, k3, k5]
    rcases le_total (- 4/3 * (S 0).s + (S 1).s) 0 with k6 | k6
    swap
    · linarith only [hT, h2, (b_tan6 (iS 0)).1, (b_tan6 (iS 3)).1, X3 (iS 1) (iS 4) x10 x04, X3 (iS 2) (iS 4) x23 x34, Y2 (iS 1) (iS 2) y12, k3, k6]
    have k7 := comb (lSu (iS 1) (iS 0) (iS 2) (iS 2) x10 y12 y02 (by linarith only [k6]) (by linarith only [k5]) (by linarith only [k5])) (rF (iS 4) x04)
    rcases le_total (- 1/5 * (S 0).s - (S 1).s - (S 2).s) (-1) with k8 | k8
    swap
    · linarith only [hT, h2, (b_tan6 (iS 0)).1, (b_tan6 (iS 3)).1, X3 (iS 2) (iS 4) x23 x34, tyd (iS 0) (iS 2) (t := 3/10) (by norm_num) y02, k3, k7, k8]
    rcases le_total (- (S 1).s - (S 2).s) (-1) with k9 | k9
    swap
    · have k10 := comb (lT2u (iS 1) (iS 0) (iS 2) (iS 2) x10 y12 y02 (by linarith only [k8]) (by linarith only [k6]) (by linarith only [k8]) (by linarith only [k9])) (rF (iS 4) x04)
      linarith only [hT, h2, (b_tan6 (iS 3)).1, X3 (iS 2) (iS 4) x23 x34, Y2 (iS 0) (iS 2) y02, Y2 (iS 1) (iS 2) y12, k3, k10]
    have k11 := comb (lZ2u (iS 1) (iS 0) (iS 2) (iS 2) x10 y12 y02 (by linarith only [k8]) (by linarith only [k6]) (by linarith only [k9])) (rF (iS 4) x04)
    linarith only [hT, h2, (b_tan6 (iS 3)).1, X3 (iS 2) (iS 4) x23 x34, Y2 (iS 0) (iS 2) y02, Y2 (iS 1) (iS 2) y12, k3, k11]
  have k12 := comb (lSd (iS 2) (iS 3) (iS 0) (iS 0) x23 y02 y03 (by linarith only [k3]) (by linarith only [k2]) (by linarith only [k2])) (rF (iS 4) x34)
  rcases le_total ((S 1).s - 1293/1000 * (S 3).s) 0 with k13 | k13
  swap
  · rcases le_total (- 1/3 * (S 0).s - (S 1).s - (S 2).s) (-1) with k14 | k14
    swap
    · linarith only [hT, h2, (b_tan6 (iS 0)).1, X3 (iS 1) (iS 4) x10 x04, k1, k3, k13, k14]
    rcases le_total (- 1/3 * (S 0).s - (S 1).s - (S 2).s) (-1) with k15 | k15
    swap
    · linarith only [hT, h2, (b_tan6 (iS 0)).1, X3 (iS 1) (iS 4) x10 x04, k1, k3, k13, k15]
    rcases le_total (- 4/3 * (S 0).s + (S 1).s) 0 with k16 | k16
    swap
    · linarith only [hT, h2, (b_tan6 (iS 3)).1, X3 (iS 1) (iS 4) x13 x34, Y2 (iS 1) (iS 2) y12, k12, k13, k16]
    have k17 := comb (lSu (iS 1) (iS 0) (iS 2) (iS 2) x10 y12 y02 (by linarith only [k16]) (by linarith only [k15]) (by linarith only [k15])) (rF (iS 4) x04)
    linarith only [hT, h2, (b_tan6 (iS 0)).1, Y2 (iS 1) (iS 2) y12, tyd (iS 0) (iS 2) (t := 3/10) (by norm_num) y02, k3, k13, k17]
  rcases le_total ((S 2).s - 1293/1000 * (S 3).s) 0 with k18 | k18
  swap
  · rcases le_total (- 1/3 * (S 0).s - (S 1).s - (S 2).s) (-1) with k19 | k19
    swap
    · linarith only [hT, h2, (b_tan6 (iS 0)).1, (b_tan6 (iS 3)).1, X3 (iS 1) (iS 4) x10 x04, tyd (iS 0) (iS 2) (t := 3/10) (by norm_num) y02, k12, k18, k19]
    rcases le_total (- 1/3 * (S 0).s - (S 1).s - (S 2).s) (-1) with k20 | k20
    swap
    · linarith only [hT, h2, (b_tan6 (iS 0)).1, (b_tan6 (iS 3)).1, X3 (iS 1) (iS 4) x10 x04, tyd (iS 0) (iS 2) (t := 3/10) (by norm_num) y02, k12, k18, k20]
    rcases le_total (- 4/3 * (S 0).s + (S 1).s) 0 with k21 | k21
    swap
    · linarith only [hT, h2, (b_tan6 (iS 3)).1, Y2 (iS 1) (iS 2) y12, k12, k13, k18, k21]
    have k22 := comb (lSu (iS 1) (iS 0) (iS 2) (iS 2) x10 y12 y02 (by linarith only [k21]) (by linarith only [k20]) (by linarith only [k20])) (rF (iS 4) x04)
    linarith only [hT, h2, (b_tan6 (iS 0)).1, (b_tan6 (iS 3)).1, Y2 (iS 1) (iS 2) y12, tyd (iS 0) (iS 2) (t := 3/10) (by norm_num) y02, k12, k18, k22]
  have k23 := combL (lP (iS 3) (iS 1) (iS 2) x13 x23 y12 (by linarith only [k13]) (by linarith only [k18])) (rF (iS 4) x34)
  rcases le_total (- 1/2 * (S 0).s - (S 1).s - (S 2).s) (-1) with k24 | k24
  swap
  · linarith only [hT, h2, (b_tan6 (iS 0)).1, (b_tan6 (iS 3)).1, X3 (iS 1) (iS 4) x10 x04, tyd (iS 0) (iS 3) (t := 3/10) (by norm_num) y03, k1, k12, k24]
  rcases le_total (- 6/5 * (S 0).s + (S 1).s) 0 with k25 | k25
  swap
  · rcases le_total (- 1/3 * (S 0).s - (S 1).s - (S 2).s) (-1) with k26 | k26
    swap
    · linarith only [hT, h2, (b_tan6 (iS 3)).1, tyu (iS 0) (iS 3) (t := 3/10) (by norm_num) y03, k1, k12, k25, k26]
    rcases le_total (- 1/3 * (S 0).s - (S 1).s - (S 2).s) (-1) with k27 | k27
    swap
    · linarith only [hT, h2, (b_tan6 (iS 3)).1, tyu (iS 0) (iS 3) (t := 3/10) (by norm_num) y03, k1, k12, k25, k27]
    rcases le_total (- 4/3 * (S 0).s + (S 1).s) 0 with k28 | k28
    swap
    · rcases le_total (- (S 0).s - (S 1).s - (S 3).s - (S 4).s) (-2) with k29 | k29
      swap
      · linarith only [hT, h2, (b_tan6 (iS 3)).1, Y2 (iS 1) (iS 2) y12, tyu (iS 0) (iS 3) (t := 3/10) (by norm_num) y03, k23, k28, k29]
      rcases le_total (- (S 1).s - (S 3).s) (-1) with k30 | k30
      swap
      · linarith only [hT, h2, (b_tan6 (iS 3)).1, k13, k23, k28, k30]
      rcases le_total (- (S 3).s - (S 4).s) (-1) with k31 | k31
      swap
      · linarith only [hT, (b_tan6 (iS 3)).1, X3 (iS 1) (iS 4) x13 x34, Y2 (iS 1) (iS 2) y12, tyu (iS 0) (iS 3) (t := 3/10) (by norm_num) y03, k13, k28, k31]
      have k32 := conf_dn (iS 1) (iS 3) (iS 4) (iS 0) x13 x34 y03 (by linarith only [k29]) (by linarith only [k30]) (by linarith only [k31])
      linarith only [hT, h2, (b_tan6 (iS 3)).1, X3 (iS 1) (iS 4) x13 x34, Y2 (iS 1) (iS 2) y12, k23, k28, k32]
    have k33 := comb (lSu (iS 1) (iS 0) (iS 2) (iS 2) x10 y12 y02 (by linarith only [k28]) (by linarith only [k27]) (by linarith only [k27])) (rF (iS 4) x04)
    rcases le_total (- 1/5 * (S 0).s - (S 1).s - (S 2).s) (-1) with k34 | k34
    swap
    · linarith only [hT, h2, (b_tan6 (iS 3)).1, X3 (iS 1) (iS 4) x13 x34, tyu (iS 0) (iS 3) (t := 3/10) (by norm_num) y03, k12, k25, k34]
    rcases le_total (- (S 1).s - (S 3).s) (-1) with k35 | k35
    swap
    · rcases le_total (- 1/5 * (S 0).s - (S 1).s - (S 3).s) (-1) with k36 | k36
      swap
      · linarith only [hT, h2, (b_tan6 (iS 0)).1, (b_tan6 (iS 3)).1, Y2 (iS 1) (iS 2) y12, k23, k25, k33, k36]
      have k37 := comb (lT2u (iS 1) (iS 0) (iS 2) (iS 3) x10 y12 y03 (by linarith only [k34]) (by linarith only [k28]) (by linarith only [k36]) (by linarith only [k35])) (rF (iS 4) x04)
      linarith only [hT, h2, (b_tan6 (iS 3)).1, Y2 (iS 1) (iS 2) y12, k23, k25, k35, k37]
    have k38 := comb (lZ2u (iS 1) (iS 0) (iS 2) (iS 3) x10 y12 y03 (by linarith only [k34]) (by linarith only [k28]) (by linarith only [k35])) (rF (iS 4) x04)
    rcases le_total (- (S 1).s - (S 2).s - 1/2 * (S 3).s) (-1) with k39 | k39
    swap
    · linarith only [k1, k25, k35, k39]
    rcases le_total ((S 2).s - 6/5 * (S 3).s) 0 with k40 | k40
    swap
    · linarith only [Stanley.b0 (S 2), tyu (iS 1) (iS 2) (t := 1/20) (by norm_num) y12, k13, k35, k40]
    rcases le_total (- (S 0).s - (S 2).s - 1/2 * (S 3).s) (-1) with k41 | k41
    swap
    · linarith only [k1, k13, k35, k41]
    rcases le_total ((S 0).s + (S 2).s) 1 with k42 | k42
    swap
    · linarith only [h2, Stanley.b0 (S 1), Stanley.b0 (S 3), txu (iS 2) (iS 3) (t := 1/20) (by norm_num) x23, tyd (iS 1) (iS 2) (t := 1/20) (by norm_num) y12, k25, k35, k42]
    have k43 := comb (lT1d (iS 2) (iS 3) (iS 1) (iS 0) x23 y12 y03 (by linarith only [k39]) (by linarith only [k40]) (by linarith only [k41]) (by linarith only [k42])) (rF (iS 4) x34)
    rcases le_total (- (S 0).s - (S 1).s - (S 3).s - (S 4).s) (-2) with k44 | k44
    swap
    · linarith only [hT, h2, Y2 (iS 1) (iS 2) y12, k25, k43, k44]
    rcases le_total (- (S 3).s - (S 4).s) (-1) with k45 | k45
    swap
    · linarith only [hT, X3 (iS 1) (iS 4) x13 x34, Y2 (iS 1) (iS 2) y12, tyu (iS 0) (iS 3) (t := 1/10) (by norm_num) y03, tyu (iS 0) (iS 3) (t := 1/5) (by norm_num) y03, k25, k38, k45]
    have k46 := conf_dn (iS 1) (iS 3) (iS 4) (iS 0) x13 x34 y03 (by linarith only [k44]) (by linarith only [k35]) (by linarith only [k45])
    rcases le_total (- (S 1).s - (S 2).s - 1/5 * (S 3).s) (-1) with k47 | k47
    swap
    · linarith only [k1, k25, k34, k35, k47]
    rcases le_total (- (S 0).s - (S 2).s - 1/5 * (S 3).s) (-1) with k48 | k48
    swap
    · linarith only [hT, h2, (b_tan6 (iS 3)).1, Y2 (iS 1) (iS 2) y12, k38, k43, k46, k48]
    have k49 := comb (lT2d (iS 2) (iS 3) (iS 1) (iS 0) x23 y12 y03 (by linarith only [k47]) (by linarith only [k3]) (by linarith only [k48]) (by linarith only [k42])) (rF (iS 4) x34)
    linarith only [hT, h2, Y2 (iS 1) (iS 2) y12, tyu (iS 0) (iS 3) (t := 3/10) (by norm_num) y03, k25, k38, k46, k49]
  rcases le_total (- (S 1).s - (S 2).s) (-1) with k50 | k50
  swap
  · have k51 := comb (lT1u (iS 1) (iS 0) (iS 2) (iS 2) x10 y12 y02 (by linarith only [k24]) (by linarith only [k25]) (by linarith only [k24]) (by linarith only [k50])) (rF (iS 4) x04)
    rcases le_total (- 1/2 * (S 3).s - (S 4).s) (-1) with k52 | k52
    swap
    · rcases le_total (- (S 1).s - (S 3).s - (S 4).s) (-2) with k53 | k53
      swap
      · rcases le_total (- (S 2).s - (S 3).s - (S 4).s) (-2) with k54 | k54
        swap
        · rcases le_total (- 1/2 * (S 3).s - (S 4).s) (-1) with k55 | k55
          swap
          · rcases le_total (- (S 1).s - (S 2).s - 1/3 * (S 3).s) (-1) with k56 | k56
            swap
            · linarith only [hT, h2, (b_tan6 (iS 3)).1, X3 (iS 1) (iS 4) x10 x04, tyd (iS 0) (iS 2) (t := 1/5) (by norm_num) y02, tyu (iS 0) (iS 3) (t := 3/10) (by norm_num) y03, k12, k51, k56]
            rcases le_total (- 1/2 * (S 3).s - (S 4).s) (-1) with k57 | k57
            swap
            · rcases le_total (- (S 1).s - (S 2).s - 1/5 * (S 3).s) (-1) with k58 | k58
              swap
              · rcases le_total (- (S 1).s - (S 3).s) (-1) with k59 | k59
                swap
                · rcases le_total (- 1/2 * (S 0).s - (S 1).s - (S 3).s) (-1) with k60 | k60
                  swap
                  · linarith only [hT, h2, (b_tan6 (iS 3)).1, k12, k18, k51, k56, k60]
                  have k61 := comb (lT1u (iS 1) (iS 0) (iS 2) (iS 3) x10 y12 y03 (by linarith only [k24]) (by linarith only [k25]) (by linarith only [k60]) (by linarith only [k59])) (rF (iS 4) x04)
                  rcases le_total (- (S 0).s - (S 2).s - 1/5 * (S 3).s) (-1) with k62 | k62
                  swap
                  · linarith only [hT, h2, (b_tan6 (iS 3)).1, tyu (iS 0) (iS 3) (t := 3/10) (by norm_num) y03, k12, k58, k61, k62]
                  rcases le_total (- (S 0).s - (S 2).s - 1/5 * (S 3).s) (-1) with k63 | k63
                  swap
                  · linarith only [hT, h2, (b_tan6 (iS 3)).1, tyu (iS 0) (iS 3) (t := 3/10) (by norm_num) y03, k12, k58, k61, k63]
                  rcases le_total ((S 0).s + (S 2).s) 1 with k64 | k64
                  swap
                  · linarith only [hT, h2, (b_tan6 (iS 3)).1, X3 (iS 1) (iS 4) x10 x04, tyd (iS 0) (iS 2) (t := 1/20) (by norm_num) y02, tyu (iS 0) (iS 3) (t := 3/10) (by norm_num) y03, k12, k58, k64]
                  have k65 := comb (lT2d (iS 2) (iS 3) (iS 0) (iS 0) x23 y02 y03 (by linarith only [k63]) (by linarith only [k3]) (by linarith only [k63]) (by linarith only [k64])) (rF (iS 4) x34)
                  linarith only [hT, h2, X3 (iS 1) (iS 4) x10 x04, tyd (iS 0) (iS 3) (t := 1/10) (by norm_num) y03, k51, k58, k61, k65]
                have k66 := comb (lZ1u (iS 1) (iS 0) (iS 2) (iS 3) x10 y12 y03 (by linarith only [k24]) (by linarith only [k25]) (by linarith only [k59])) (rF (iS 4) x04)
                linarith only [hT, h2, (b_tan6 (iS 3)).1, tyu (iS 0) (iS 3) (t := 3/10) (by norm_num) y03, k12, k58, k59, k66]
              rcases le_total (- (S 0).s - (S 2).s) (-1) with k67 | k67
              swap
              · rcases le_total (- (S 1).s - (S 2).s - 1/2 * (S 3).s) (-1) with k68 | k68
                swap
                · linarith only [k13, k18, k58, k68]
                rcases le_total ((S 2).s - 6/5 * (S 3).s) 0 with k69 | k69
                swap
                · linarith only [hT, h2, (b_tan6 (iS 3)).1, Y2 (iS 0) (iS 2) y02, Y2 (iS 1) (iS 2) y12, k12, k51, k69]
                rcases le_total (- (S 0).s - (S 2).s - 1/2 * (S 3).s) (-1) with k70 | k70
                swap
                · linarith only [k1, k13, k58, k69, k70]
                have k71 := comb (lT1d (iS 2) (iS 3) (iS 1) (iS 0) x23 y12 y03 (by linarith only [k68]) (by linarith only [k69]) (by linarith only [k70]) (by linarith only [k67])) (rF (iS 4) x34)
                rcases le_total (- 1/3 * (S 0).s - (S 1).s - (S 2).s) (-1) with k72 | k72
                swap
                · linarith only [hT, h2, (b_tan6 (iS 3)).1, tyu (iS 0) (iS 3) (t := 3/10) (by norm_num) y03, k12, k25, k58, k72]
                rcases le_total (- 1/3 * (S 0).s - (S 1).s - (S 2).s) (-1) with k73 | k73
                swap
                · linarith only [hT, h2, (b_tan6 (iS 3)).1, tyu (iS 0) (iS 3) (t := 3/10) (by norm_num) y03, k12, k25, k58, k73]
                rcases le_total (- 4/3 * (S 0).s + (S 1).s) 0 with k74 | k74
                swap
                · linarith only [h2, Stanley.b0 (S 3), txu (iS 2) (iS 3) (t := 1/20) (by norm_num) x23, k25, k69, k72, k74]
                have k75 := comb (lSu (iS 1) (iS 0) (iS 2) (iS 2) x10 y12 y02 (by linarith only [k74]) (by linarith only [k73]) (by linarith only [k73])) (rF (iS 4) x04)
                rcases le_total (- (S 0).s - (S 1).s - (S 3).s - (S 4).s) (-2) with k76 | k76
                swap
                · linarith only [hT, h2, Y2 (iS 0) (iS 3) y03, Y2 (iS 1) (iS 2) y12, k51, k71, k76]
                rcases le_total (- (S 1).s - (S 3).s) (-1) with k77 | k77
                swap
                · rcases le_total (- 1/2 * (S 0).s - (S 1).s - (S 3).s) (-1) with k78 | k78
                  swap
                  · linarith only [h2, (b_tan6 (iS 3)).1, k12, k51, k58, k76, k78]
                  have k79 := comb (lT1u (iS 1) (iS 0) (iS 2) (iS 3) x10 y12 y03 (by linarith only [k24]) (by linarith only [k25]) (by linarith only [k78]) (by linarith only [k77])) (rF (iS 4) x04)
                  linarith only [hT, h2, Y2 (iS 0) (iS 3) y03, k71, k79]
                rcases le_total (- (S 3).s - (S 4).s) (-1) with k80 | k80
                swap
                · linarith only [hT, h2, Y2 (iS 0) (iS 3) y03, Y2 (iS 1) (iS 2) y12, k51, k71, k80]
                have k81 := conf_dn (iS 1) (iS 3) (iS 4) (iS 0) x13 x34 y03 (by linarith only [k76]) (by linarith only [k77]) (by linarith only [k80])
                rcases le_total (- (S 0).s - (S 2).s - 1/5 * (S 3).s) (-1) with k82 | k82
                swap
                · linarith only [hT, h2, (b_tan6 (iS 3)).1, k51, k71, k77, k81, k82]
                have k83 := comb (lT2d (iS 2) (iS 3) (iS 1) (iS 0) x23 y12 y03 (by linarith only [k58]) (by linarith only [k3]) (by linarith only [k82]) (by linarith only [k67])) (rF (iS 4) x34)
                rcases le_total (- (S 0).s - (S 1).s - (S 2).s - 29/25 * (S 3).s) (-2) with k84 | k84
                swap
                · linarith only [hT, h2, tyu (iS 0) (iS 3) (t := 3/10) (by norm_num) y03, k51, k77, k81, k83, k84]
                rcases le_total (- 2/5 * (S 0).s - (S 1).s - (S 2).s) (-1) with k85 | k85
                swap
                · linarith only [h2, tyu (iS 0) (iS 3) (t := 1/20) (by norm_num) y03, k12, k76, k82, k83, k84, k85]
                rcases le_total (- (S 1).s - (S 2).s - 2/5 * (S 3).s) (-1) with k86 | k86
                swap
                · linarith only [h2, X3 (iS 1) (iS 4) x10 x04, tyd (iS 0) (iS 3) (t := 1/20) (by norm_num) y03, k75, k77, k80, k84, k86]
                have k87 := cornery (iS 2) (iS 1) (iS 3) (iS 0) (iS 4) y12 y03 x23 x10 x13 x34 x04 (by linarith only [k84]) (by linarith only [k77]) (by linarith only [k70]) (by linarith only [k85]) (by linarith only [k86]) (by linarith only [k69]) (by linarith only [k25]) (by linarith only [k80]) (by linarith only [k76])
                linarith only [hT, h2, k87]
              have k88 := comb (lZ2d (iS 2) (iS 3) (iS 1) (iS 0) x23 y12 y03 (by linarith only [k58]) (by linarith only [k3]) (by linarith only [k67])) (rF (iS 4) x34)
              linarith only [hT, h2, Y2 (iS 0) (iS 3) y03, Y2 (iS 1) (iS 2) y12, k51, k88]
            have k89 := comb (lSd (iS 2) (iS 3) (iS 1) (iS 0) x23 y12 y03 (by linarith only [k3]) (by linarith only [k56]) (by linarith only [k2])) (rO (iS 4) (iS 3) x34 (by linarith only [k57]))
            linarith only [h2, X3 (iS 1) (iS 4) x13 x34, tyu (iS 0) (iS 3) (t := 3/10) (by norm_num) y03, k1, k51, k56, k57, k89]
          have k90 := combL (lP (iS 3) (iS 1) (iS 2) x13 x23 y12 (by linarith only [k13]) (by linarith only [k18])) (rO (iS 4) (iS 3) x34 (by linarith only [k55]))
          linarith only [h2, (b_tan6 (iS 0)).1, (b_tan6 (iS 3)).1, X3 (iS 1) (iS 4) x10 x04, tyd (iS 0) (iS 3) (t := 3/10) (by norm_num) y03, k1, k12, k24, k55]
        have k91 := conf0 (iS 2) (iS 3) (iS 4) x23 x34 (by linarith only [k54])
        linarith only [h2, k54, k91]
      have k92 := conf0 (iS 1) (iS 3) (iS 4) x13 x34 (by linarith only [k53])
      linarith only [h2, k53, k92]
    have k93 := comb (lSd (iS 2) (iS 3) (iS 0) (iS 0) x23 y02 y03 (by linarith only [k3]) (by linarith only [k2]) (by linarith only [k2])) (rO (iS 4) (iS 3) x34 (by linarith only [k52]))
    linarith only [h2, (b_tan6 (iS 0)).1, X3 (iS 1) (iS 4) x10 x04, k1, k18, k24, k52, k93]
  have k94 := comb (lZ1u (iS 1) (iS 0) (iS 2) (iS 2) x10 y12 y02 (by linarith only [k24]) (by linarith only [k25]) (by linarith only [k50])) (rF (iS 4) x04)
  rcases le_total (- 1/2 * (S 3).s - (S 4).s) (-1) with k95 | k95
  swap
  · rcases le_total (- (S 1).s - (S 3).s - (S 4).s) (-2) with k96 | k96
    swap
    · rcases le_total (- (S 2).s - (S 3).s - (S 4).s) (-2) with k97 | k97
      swap
      · rcases le_total (- 1/2 * (S 3).s - (S 4).s) (-1) with k98 | k98
        swap
        · rcases le_total (- (S 1).s - (S 2).s - 1/3 * (S 3).s) (-1) with k99 | k99
          swap
          · linarith only [k13, k18, k50, k99]
          rcases le_total (- 1/2 * (S 3).s - (S 4).s) (-1) with k100 | k100
          swap
          · rcases le_total (- (S 1).s - (S 2).s - 1/5 * (S 3).s) (-1) with k101 | k101
            swap
            · linarith only [k13, k18, k50, k101]
            rcases le_total (- (S 0).s - (S 2).s) (-1) with k102 | k102
            swap
            · rcases le_total (- (S 0).s - (S 2).s - 1/5 * (S 3).s) (-1) with k103 | k103
              swap
              · linarith only [hT, h2, k18, k25, k50, k94, k103]
              have k104 := comb (lT2d (iS 2) (iS 3) (iS 1) (iS 0) x23 y12 y03 (by linarith only [k101]) (by linarith only [k3]) (by linarith only [k103]) (by linarith only [k102])) (rF (iS 4) x34)
              rcases le_total (- (S 0).s - (S 1).s - (S 2).s - 29/25 * (S 3).s) (-2) with k105 | k105
              swap
              · linarith only [hT, h2, k25, k50, k94, k104, k105]
              rcases le_total (- (S 1).s - (S 3).s) (-1) with k106 | k106
              swap
              · linarith only [hT, h2, Y2 (iS 0) (iS 3) y03, Y2 (iS 1) (iS 2) y12, k94, k104, k106]
              rcases le_total (- (S 0).s - (S 2).s - 1/2 * (S 3).s) (-1) with k107 | k107
              swap
              · linarith only [k13, k103, k105, k107]
              rcases le_total (- 2/5 * (S 0).s - (S 1).s - (S 2).s) (-1) with k108 | k108
              swap
              · linarith only [h2, Stanley.b0 (S 3), txu (iS 2) (iS 3) (t := 1/20) (by norm_num) x23, k25, k50, k106, k108]
              rcases le_total (- (S 1).s - (S 2).s - 2/5 * (S 3).s) (-1) with k109 | k109
              swap
              · linarith only [k13, k50, k106, k109]
              rcases le_total ((S 2).s - 6/5 * (S 3).s) 0 with k110 | k110
              swap
              · linarith only [Stanley.b0 (S 2), tyu (iS 1) (iS 2) (t := 1/20) (by norm_num) y12, k13, k106, k110]
              rcases le_total (- (S 3).s - (S 4).s) (-1) with k111 | k111
              swap
              · linarith only [hT, h2, Y2 (iS 0) (iS 3) y03, Y2 (iS 1) (iS 2) y12, k94, k104, k111]
              rcases le_total (- (S 0).s - (S 1).s - (S 3).s - (S 4).s) (-2) with k112 | k112
              swap
              · linarith only [hT, h2, Y2 (iS 0) (iS 3) y03, Y2 (iS 1) (iS 2) y12, k94, k104, k112]
              have k113 := cornery (iS 2) (iS 1) (iS 3) (iS 0) (iS 4) y12 y03 x23 x10 x13 x34 x04 (by linarith only [k105]) (by linarith only [k106]) (by linarith only [k107]) (by linarith only [k108]) (by linarith only [k109]) (by linarith only [k110]) (by linarith only [k25]) (by linarith only [k111]) (by linarith only [k112])
              linarith only [hT, h2, k113]
            have k114 := comb (lZ2d (iS 2) (iS 3) (iS 1) (iS 0) x23 y12 y03 (by linarith only [k101]) (by linarith only [k3]) (by linarith only [k102])) (rF (iS 4) x34)
            linarith only [hT, h2, Y2 (iS 0) (iS 3) y03, Y2 (iS 1) (iS 2) y12, k94, k114]
          have k115 := comb (lSd (iS 2) (iS 3) (iS 1) (iS 0) x23 y12 y03 (by linarith only [k3]) (by linarith only [k99]) (by linarith only [k2])) (rO (iS 4) (iS 3) x34 (by linarith only [k100]))
          linarith only [h2, k1, k18, k50, k94, k100, k115]
        have k116 := combL (lP (iS 3) (iS 1) (iS 2) x13 x23 y12 (by linarith only [k13]) (by linarith only [k18])) (rO (iS 4) (iS 3) x34 (by linarith only [k98]))
        linarith only [h2, k18, k25, k50, k94, k98, k116]
      have k117 := conf0 (iS 2) (iS 3) (iS 4) x23 x34 (by linarith only [k97])
      linarith only [h2, k97, k117]
    have k118 := conf0 (iS 1) (iS 3) (iS 4) x13 x34 (by linarith only [k96])
    linarith only [h2, k96, k118]
  have k119 := comb (lSd (iS 2) (iS 3) (iS 0) (iS 0) x23 y02 y03 (by linarith only [k3]) (by linarith only [k2]) (by linarith only [k2])) (rO (iS 4) (iS 3) x34 (by linarith only [k95]))
  linarith only [h2, k1, k18, k50, k94, k95, k119]

set_option maxHeartbeats 4000000 in
theorem pat9_2 {S : Fin 5 → Sq} {L : ℝ} (iS : ∀ i, (S i).In L) (h1 : 6 / 5 ≤ L) (h2 : L ≤ 4 / 3) (hz : Sz S L (2) (L + 1 / 2))
    (hT : 2 + L / 3 < (S 0).s + (S 1).s + (S 2).s + (S 3).s + (S 4).s) (x04 : XE (S 0) (S 4)) (x10 : XE (S 1) (S 0)) (x13 : XE (S 1) (S 3)) (x23 : XE (S 2) (S 3)) (x34 : XE (S 3) (S 4)) (y02 : YE (S 0) (S 2)) (y03 : YE (S 0) (S 3)) (y12 : YE (S 1) (S 2)) : False := by
  rcases le_total ((S 1).s - 1293/1000 * (S 3).s) 0 with k1 | k1
  swap
  · linarith only [hT, h2, (b_tan6 (iS 0)).1, X3 (iS 1) (iS 4) x10 x04, Y2 (iS 1) (iS 2) y12, tyd (iS 0) (iS 2) (t := 3/10) (by norm_num) y02, tyd (iS 0) (iS 3) (t := 3/10) (by norm_num) y03, k1]
  rcases le_total ((S 2).s - 1293/1000 * (S 3).s) 0 with k2 | k2
  swap
  · linarith only [hT, h2, (b_tan6 (iS 0)).1, (b_tan6 (iS 3)).1, X3 (iS 1) (iS 4) x10 x04, X3 (iS 2) (iS 4) x23 x34, Y2 (iS 1) (iS 2) y12, tyd (iS 0) (iS 2) (t := 3/10) (by norm_num) y02, k2]
  have k3 := combL (lP (iS 3) (iS 1) (iS 2) x13 x23 y12 (by linarith only [k1]) (by linarith only [k2])) (rF (iS 4) x34)
  linarith only [hT, h2, (b_tan6 (iS 0)).1, (b_tan6 (iS 3)).1, X3 (iS 1) (iS 4) x10 x04, tyd (iS 0) (iS 2) (t := 3/10) (by norm_num) y02, tyd (iS 0) (iS 3) (t := 3/10) (by norm_num) y03, k3]
end Stanley
