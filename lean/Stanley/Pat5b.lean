/- Generated: the graphs for five squares, one case per range of `X`. The case trees come from a linear program; Lean checks every step. -/
import Stanley.Dir5
set_option linter.unusedVariables false
namespace Stanley

set_option maxHeartbeats 4000000 in
theorem pat8_0 {S : Fin 5 → Sq} {L : ℝ} (iS : ∀ i, (S i).In L) (h1 : 3 / 2 ≤ L) (h2 : L ≤ 5 / 3) (hz : Sz S L (L + 2 / 3) (2))
    (hT : L + 1 < (S 0).s + (S 1).s + (S 2).s + (S 3).s + (S 4).s) (x04 : XE (S 0) (S 4)) (x10 : XE (S 1) (S 0)) (x13 : XE (S 1) (S 3)) (x20 : XE (S 2) (S 0)) (x23 : XE (S 2) (S 3)) (x34 : XE (S 3) (S 4)) (y03 : YE (S 0) (S 3)) (y12 : YE (S 1) (S 2)) : False := by
  rcases le_total (- 1/3 * (S 0).s - (S 1).s - (S 2).s) (-1) with k1 | k1
  swap
  · rcases le_total (- 1/2 * (S 3).s - (S 4).s) (-1) with k2 | k2
    swap
    · rcases le_total (- (S 1).s - (S 3).s - (S 4).s) (-2) with k3 | k3
      swap
      · rcases le_total (- (S 2).s - (S 3).s - (S 4).s) (-2) with k4 | k4
        swap
        · rcases le_total (- (S 1).s - (S 2).s - 1/2 * (S 3).s) (-1) with k5 | k5
          swap
          · rcases le_total (- 1/2 * (S 0).s - (S 4).s) (-1) with k6 | k6
            swap
            · linarith only [hT, h1, X3 (iS 1) (iS 4) x10 x04, X3 (iS 1) (iS 4) x13 x34, X3 (iS 2) (iS 4) x20 x04, tyu (iS 0) (iS 3) (t := 3/10) (by norm_num) y03, tyd (iS 0) (iS 3) (t := 3/10) (by norm_num) y03, k5, k6]
            have k7 := comb (lF (iS 1) x10) (rO (iS 4) (iS 0) x04 (by linarith only [k6]))
            linarith only [hT, (b_tan6 (iS 0)).1, (b_tan6 (iS 3)).1, X3 (iS 2) (iS 4) x20 x04, X3 (iS 2) (iS 4) x23 x34, tyu (iS 0) (iS 3) (t := 3/10) (by norm_num) y03, k5, k7]
          rcases le_total ((S 2).s - 6/5 * (S 3).s) 0 with k8 | k8
          swap
          · linarith only [hT, (b_tan6 (iS 0)).1, (b_tan6 (iS 3)).1, X3 (iS 1) (iS 4) x10 x04, X3 (iS 2) (iS 4) x20 x04, X3 (iS 2) (iS 4) x23 x34, k1, k8]
          rcases le_total (- (S 0).s - (S 2).s - 1/2 * (S 3).s) (-1) with k9 | k9
          swap
          · linarith only [hT, (b_tan6 (iS 0)).1, (b_tan6 (iS 3)).1, X3 (iS 1) (iS 4) x10 x04, X3 (iS 1) (iS 4) x13 x34, X3 (iS 2) (iS 4) x20 x04, k1, k9]
          rcases le_total ((S 0).s + (S 2).s) 1 with k10 | k10
          swap
          · linarith only [hT, (b_tan6 (iS 0)).1, X3 (iS 2) (iS 4) x20 x04, X3 (iS 2) (iS 4) x23 x34, tyu (iS 0) (iS 3) (t := 3/10) (by norm_num) y03, tyd (iS 0) (iS 3) (t := 3/10) (by norm_num) y03, k1, k10]
          have k11 := comb (lT1d (iS 2) (iS 3) (iS 1) (iS 0) x23 y12 y03 (by linarith only [k5]) (by linarith only [k8]) (by linarith only [k9]) (by linarith only [k10])) (rF (iS 4) x34)
          rcases le_total (- 1/2 * (S 0).s - (S 4).s) (-1) with k12 | k12
          swap
          · rcases le_total (- 1/2 * (S 0).s - (S 1).s - (S 2).s) (-1) with k13 | k13
            swap
            · linarith only [hT, h1, X3 (iS 1) (iS 4) x10 x04, X3 (iS 1) (iS 4) x13 x34, X3 (iS 2) (iS 4) x23 x34, tyu (iS 0) (iS 3) (t := 3/10) (by norm_num) y03, tyd (iS 0) (iS 3) (t := 3/10) (by norm_num) y03, k2, k13]
            rcases le_total (- 6/5 * (S 0).s + (S 1).s) 0 with k14 | k14
            swap
            · linarith only [hT, (b_tan6 (iS 3)).1, X3 (iS 1) (iS 4) x13 x34, tyu (iS 0) (iS 3) (t := 3/10) (by norm_num) y03, k1, k11, k14]
            rcases le_total (- 1/2 * (S 0).s - (S 1).s - (S 3).s) (-1) with k15 | k15
            swap
            · linarith only [hT, (b_tan6 (iS 0)).1, X3 (iS 1) (iS 4) x10 x04, X3 (iS 2) (iS 4) x20 x04, k11, k15]
            rcases le_total ((S 1).s + (S 3).s) 1 with k16 | k16
            swap
            · linarith only [hT, (b_tan6 (iS 3)).1, X3 (iS 1) (iS 4) x13 x34, tyu (iS 0) (iS 3) (t := 3/10) (by norm_num) y03, k1, k11, k16]
            have k17 := comb (lT1u (iS 1) (iS 0) (iS 2) (iS 3) x10 y12 y03 (by linarith only [k13]) (by linarith only [k14]) (by linarith only [k15]) (by linarith only [k16])) (rF (iS 4) x04)
            linarith only [hT, X3 (iS 2) (iS 4) x20 x04, X3 (iS 2) (iS 4) x23 x34, tyu (iS 0) (iS 3) (t := 1/5) (by norm_num) y03, tyd (iS 0) (iS 3) (t := 1/5) (by norm_num) y03, k1, k11, k17]
          have k18 := comb (lF (iS 1) x10) (rO (iS 4) (iS 0) x04 (by linarith only [k12]))
          linarith only [hT, (b_tan6 (iS 0)).1, tyd (iS 0) (iS 3) (t := 3/10) (by norm_num) y03, k1, k2, k11, k12, k18]
        have k19 := conf0 (iS 2) (iS 3) (iS 4) x23 x34 (by linarith only [k4])
        linarith only [h2, k4, k19]
      have k20 := conf0 (iS 1) (iS 3) (iS 4) x13 x34 (by linarith only [k3])
      linarith only [h2, k3, k20]
    have k21 := comb (lF (iS 1) x13) (rO (iS 4) (iS 3) x34 (by linarith only [k2]))
    have k22 := comb (lF (iS 2) x23) (rO (iS 4) (iS 3) x34 (by linarith only [k2]))
    rcases le_total (- 1/2 * (S 0).s - (S 4).s) (-1) with k23 | k23
    swap
    · linarith only [hT, (b_tan6 (iS 3)).1, tyu (iS 0) (iS 3) (t := 3/10) (by norm_num) y03, k1, k2, k21, k22, k23]
    have k24 := comb (lF (iS 2) x20) (rO (iS 4) (iS 0) x04 (by linarith only [k23]))
    linarith only [hT, (b_tan6 (iS 0)).1, (b_tan6 (iS 3)).1, tyu (iS 0) (iS 3) (t := 3/10) (by norm_num) y03, k1, k21, k22, k24]
  rcases le_total (- 1/3 * (S 0).s - (S 1).s - (S 3).s) (-1) with k25 | k25
  swap
  · linarith only [hT, (b_tan6 (iS 0)).1, (b_tan6 (iS 3)).1, X3 (iS 1) (iS 4) x13 x34, X3 (iS 2) (iS 4) x20 x04, X3 (iS 2) (iS 4) x23 x34, Y2 (iS 1) (iS 2) y12, k25]
  rcases le_total (- 4/3 * (S 0).s + (S 1).s) 0 with k26 | k26
  swap
  · rcases le_total ((S 1).s - 1293/1000 * (S 3).s) 0 with k27 | k27
    swap
    · linarith only [hT, (b_tan6 (iS 3)).1, X3 (iS 1) (iS 4) x13 x34, X3 (iS 2) (iS 4) x23 x34, Y2 (iS 1) (iS 2) y12, k26, k27]
    rcases le_total ((S 2).s - 1293/1000 * (S 3).s) 0 with k28 | k28
    swap
    · linarith only [hT, (b_tan6 (iS 3)).1, X3 (iS 1) (iS 4) x13 x34, X3 (iS 2) (iS 4) x23 x34, Y2 (iS 1) (iS 2) y12, k26, k28]
    have k29 := combL (lP (iS 3) (iS 1) (iS 2) x13 x23 y12 (by linarith only [k27]) (by linarith only [k28])) (rF (iS 4) x34)
    rcases le_total (- (S 0).s - (S 1).s - (S 3).s - (S 4).s) (-2) with k30 | k30
    swap
    · linarith only [hT, h1, (b_tan6 (iS 3)).1, Y2 (iS 1) (iS 2) y12, tyu (iS 0) (iS 3) (t := 3/10) (by norm_num) y03, k26, k29, k30]
    rcases le_total (- (S 1).s - (S 3).s) (-1) with k31 | k31
    swap
    · linarith only [hT, (b_tan6 (iS 3)).1, X3 (iS 1) (iS 4) x13 x34, Y2 (iS 1) (iS 2) y12, k26, k29, k31]
    rcases le_total (- (S 3).s - (S 4).s) (-1) with k32 | k32
    swap
    · linarith only [hT, h1, X3 (iS 1) (iS 4) x13 x34, Y2 (iS 1) (iS 2) y12, tyu (iS 0) (iS 3) (t := 3/10) (by norm_num) y03, k26, k27, k32]
    have k33 := conf_dn (iS 1) (iS 3) (iS 4) (iS 0) x13 x34 y03 (by linarith only [k30]) (by linarith only [k31]) (by linarith only [k32])
    linarith only [hT, (b_tan6 (iS 3)).1, X3 (iS 1) (iS 4) x13 x34, Y2 (iS 1) (iS 2) y12, k26, k29, k33]
  have k34 := comb (lSu (iS 1) (iS 0) (iS 2) (iS 3) x10 y12 y03 (by linarith only [k26]) (by linarith only [k1]) (by linarith only [k25])) (rF (iS 4) x04)
  rcases le_total ((S 1).s - 1293/1000 * (S 3).s) 0 with k35 | k35
  swap
  · linarith only [hT, (b_tan6 (iS 0)).1, X3 (iS 2) (iS 4) x20 x04, Y2 (iS 1) (iS 2) y12, tyd (iS 0) (iS 3) (t := 3/10) (by norm_num) y03, k34, k35]
  rcases le_total ((S 2).s - 1293/1000 * (S 3).s) 0 with k36 | k36
  swap
  · rcases le_total (- 1293/1000 * (S 0).s + (S 1).s) 0 with k37 | k37
    swap
    · linarith only [hT, (b_tan6 (iS 0)).1, (b_tan6 (iS 3)).1, X3 (iS 2) (iS 4) x23 x34, Y2 (iS 1) (iS 2) y12, k34, k36, k37]
    rcases le_total (- 1293/1000 * (S 0).s + (S 2).s) 0 with k38 | k38
    swap
    · linarith only [hT, (b_tan6 (iS 0)).1, X3 (iS 2) (iS 4) x20 x04, Y2 (iS 1) (iS 2) y12, k36, k38]
    have k39 := combL (lP (iS 0) (iS 1) (iS 2) x10 x20 y12 (by linarith only [k37]) (by linarith only [k38])) (rF (iS 4) x04)
    rcases le_total (- (S 0).s - (S 2).s - (S 3).s - (S 4).s) (-2) with k40 | k40
    swap
    · linarith only [hT, h1, (b_tan6 (iS 0)).1, Y2 (iS 1) (iS 2) y12, tyd (iS 0) (iS 3) (t := 3/10) (by norm_num) y03, k36, k39, k40]
    rcases le_total (- (S 0).s - (S 2).s) (-1) with k41 | k41
    swap
    · linarith only [hT, (b_tan6 (iS 0)).1, X3 (iS 2) (iS 4) x20 x04, Y2 (iS 1) (iS 2) y12, k36, k39, k41]
    rcases le_total (- (S 0).s - (S 4).s) (-1) with k42 | k42
    swap
    · linarith only [hT, h1, X3 (iS 2) (iS 4) x23 x34, Y2 (iS 1) (iS 2) y12, tyu (iS 0) (iS 3) (t := 3/10) (by norm_num) y03, k36, k38, k42]
    have k43 := conf_up (iS 2) (iS 0) (iS 4) (iS 3) x20 x04 y03 (by linarith only [k40]) (by linarith only [k41]) (by linarith only [k42])
    linarith only [hT, (b_tan6 (iS 0)).1, Y2 (iS 1) (iS 2) y12, k36, k39, k41, k43]
  have k44 := combL (lP (iS 3) (iS 1) (iS 2) x13 x23 y12 (by linarith only [k35]) (by linarith only [k36])) (rF (iS 4) x34)
  rcases le_total (- 1/2 * (S 3).s - (S 4).s) (-1) with k45 | k45
  swap
  · rcases le_total (- (S 1).s - (S 2).s - 1/3 * (S 3).s) (-1) with k46 | k46
    swap
    · rcases le_total (- (S 1).s - (S 2).s - 1/2 * (S 3).s) (-1) with k47 | k47
      swap
      · linarith only [hT, (b_tan6 (iS 0)).1, tyd (iS 0) (iS 3) (t := 3/10) (by norm_num) y03, k1, k25, k34, k47]
      rcases le_total ((S 2).s - 6/5 * (S 3).s) 0 with k48 | k48
      swap
      · linarith only [hT, (b_tan6 (iS 0)).1, tyd (iS 0) (iS 3) (t := 3/10) (by norm_num) y03, k25, k34, k46, k48]
      rcases le_total (- (S 0).s - (S 2).s - 1/2 * (S 3).s) (-1) with k49 | k49
      swap
      · linarith only [hT, (b_tan6 (iS 0)).1, k1, k25, k34, k46, k49]
      rcases le_total ((S 0).s + (S 2).s) 1 with k50 | k50
      swap
      · linarith only [hT, (b_tan6 (iS 0)).1, X3 (iS 2) (iS 4) x20 x04, tyd (iS 0) (iS 3) (t := 3/10) (by norm_num) y03, k34, k46, k50]
      have k51 := comb (lT1d (iS 2) (iS 3) (iS 1) (iS 0) x23 y12 y03 (by linarith only [k47]) (by linarith only [k48]) (by linarith only [k49]) (by linarith only [k50])) (rF (iS 4) x34)
      linarith only [hT, (b_tan6 (iS 0)).1, tyd (iS 0) (iS 3) (t := 3/10) (by norm_num) y03, k1, k34, k46, k51]
    rcases le_total (- (S 0).s - (S 2).s - 1/3 * (S 3).s) (-1) with k52 | k52
    swap
    · linarith only [hT, (b_tan6 (iS 0)).1, (b_tan6 (iS 3)).1, X3 (iS 1) (iS 4) x13 x34, k34, k44, k52]
    rcases le_total ((S 2).s - 4/3 * (S 3).s) 0 with k53 | k53
    swap
    · linarith only [k35, k36, k46, k53]
    have k54 := comb (lSd (iS 2) (iS 3) (iS 1) (iS 0) x23 y12 y03 (by linarith only [k53]) (by linarith only [k46]) (by linarith only [k52])) (rF (iS 4) x34)
    rcases le_total (- 1/2 * (S 0).s - (S 4).s) (-1) with k55 | k55
    swap
    · rcases le_total (- (S 0).s - (S 1).s - (S 4).s) (-2) with k56 | k56
      swap
      · rcases le_total (- 1/2 * (S 3).s - (S 4).s) (-1) with k57 | k57
        swap
        · rcases le_total (- (S 0).s - (S 2).s - (S 4).s) (-2) with k58 | k58
          swap
          · rcases le_total (- (S 2).s - (S 3).s - (S 4).s) (-2) with k59 | k59
            swap
            · rcases le_total (- (S 1).s - (S 3).s - (S 4).s) (-2) with k60 | k60
              swap
              · rcases le_total (- 1/5 * (S 0).s - (S 1).s - (S 2).s) (-1) with k61 | k61
                swap
                · rcases le_total (- 1/2 * (S 0).s - (S 1).s - (S 2).s) (-1) with k62 | k62
                  swap
                  · linarith only [h2, Stanley.b0 (S 3), txu (iS 2) (iS 3) (t := 1/20) (by norm_num) x23, k1, k25, k26, k62]
                  rcases le_total (- 6/5 * (S 0).s + (S 1).s) 0 with k63 | k63
                  swap
                  · linarith only [hT, (b_tan6 (iS 3)).1, X3 (iS 1) (iS 4) x13 x34, tyu (iS 0) (iS 3) (t := 3/10) (by norm_num) y03, k54, k61, k63]
                  rcases le_total (- (S 1).s - (S 3).s) (-1) with k64 | k64
                  swap
                  · rcases le_total (- 1/2 * (S 0).s - (S 1).s - (S 3).s) (-1) with k65 | k65
                    swap
                    · linarith only [h2, Stanley.b0 (S 3), txu (iS 2) (iS 3) (t := 1/20) (by norm_num) x23, k1, k25, k63, k65]
                    have k66 := comb (lT1u (iS 1) (iS 0) (iS 2) (iS 3) x10 y12 y03 (by linarith only [k62]) (by linarith only [k63]) (by linarith only [k65]) (by linarith only [k64])) (rF (iS 4) x04)
                    rcases le_total (- (S 1).s - (S 2).s - 1/2 * (S 3).s) (-1) with k67 | k67
                    swap
                    · linarith only [k35, k36, k46, k67]
                    rcases le_total ((S 2).s - 6/5 * (S 3).s) 0 with k68 | k68
                    swap
                    · linarith only [hT, (b_tan6 (iS 0)).1, tyd (iS 0) (iS 3) (t := 3/10) (by norm_num) y03, k25, k34, k61, k68]
                    rcases le_total (- (S 0).s - (S 2).s - 1/2 * (S 3).s) (-1) with k69 | k69
                    swap
                    · linarith only [k25, k35, k46, k52, k69]
                    rcases le_total ((S 0).s + (S 2).s) 1 with k70 | k70
                    swap
                    · have k71 := comb (lZ1d (iS 2) (iS 3) (iS 1) (iS 0) x23 y12 y03 (by linarith only [k67]) (by linarith only [k68]) (by linarith only [k70])) (rF (iS 4) x34)
                      linarith only [hT, (b_tan6 (iS 0)).1, tyd (iS 0) (iS 3) (t := 3/10) (by norm_num) y03, k34, k61, k70, k71]
                    have k72 := comb (lT1d (iS 2) (iS 3) (iS 1) (iS 0) x23 y12 y03 (by linarith only [k67]) (by linarith only [k68]) (by linarith only [k69]) (by linarith only [k70])) (rF (iS 4) x34)
                    linarith only [hT, tyu (iS 0) (iS 3) (t := 1/5) (by norm_num) y03, tyd (iS 0) (iS 3) (t := 1/5) (by norm_num) y03, k34, k54, k61, k66, k72]
                  have k73 := comb (lZ1u (iS 1) (iS 0) (iS 2) (iS 3) x10 y12 y03 (by linarith only [k62]) (by linarith only [k63]) (by linarith only [k64])) (rF (iS 4) x04)
                  rcases le_total (- (S 0).s - (S 1).s - (S 3).s - (S 4).s) (-2) with k74 | k74
                  swap
                  · linarith only [hT, h1, (b_tan6 (iS 3)).1, tyu (iS 0) (iS 3) (t := 3/10) (by norm_num) y03, k54, k61, k64, k74]
                  rcases le_total (- (S 3).s - (S 4).s) (-1) with k75 | k75
                  swap
                  · linarith only [hT, h1, tyd (iS 0) (iS 3) (t := 1/10) (by norm_num) y03, k34, k61, k64, k73, k75]
                  have k76 := conf_dn (iS 1) (iS 3) (iS 4) (iS 0) x13 x34 y03 (by linarith only [k74]) (by linarith only [k64]) (by linarith only [k75])
                  linarith only [hT, (b_tan6 (iS 3)).1, tyu (iS 0) (iS 3) (t := 3/10) (by norm_num) y03, k54, k61, k64, k76]
                rcases le_total (- (S 1).s - (S 3).s) (-1) with k77 | k77
                swap
                · rcases le_total (- 1/2 * (S 0).s - (S 1).s - (S 2).s) (-1) with k78 | k78
                  swap
                  · linarith only [h2, Stanley.b0 (S 3), txu (iS 2) (iS 3) (t := 1/20) (by norm_num) x23, k25, k26, k61, k78]
                  rcases le_total (- 6/5 * (S 0).s + (S 1).s) 0 with k79 | k79
                  swap
                  · rcases le_total (- 1/5 * (S 0).s - (S 1).s - (S 3).s) (-1) with k80 | k80
                    swap
                    · linarith only [hT, (b_tan6 (iS 0)).1, (b_tan6 (iS 3)).1, Y2 (iS 1) (iS 2) y12, k34, k54, k79, k80]
                    have k81 := comb (lT2u (iS 1) (iS 0) (iS 2) (iS 3) x10 y12 y03 (by linarith only [k61]) (by linarith only [k26]) (by linarith only [k80]) (by linarith only [k77])) (rF (iS 4) x04)
                    linarith only [hT, (b_tan6 (iS 3)).1, Y2 (iS 1) (iS 2) y12, k44, k77, k79, k81]
                  rcases le_total (- 1/2 * (S 0).s - (S 1).s - (S 3).s) (-1) with k82 | k82
                  swap
                  · linarith only [h2, Stanley.b0 (S 3), txu (iS 2) (iS 3) (t := 1/20) (by norm_num) x23, k25, k61, k79, k82]
                  have k83 := comb (lT1u (iS 1) (iS 0) (iS 2) (iS 3) x10 y12 y03 (by linarith only [k78]) (by linarith only [k79]) (by linarith only [k82]) (by linarith only [k77])) (rF (iS 4) x04)
                  rcases le_total (- 1293/1000 * (S 0).s + (S 1).s) 0 with k84 | k84
                  swap
                  · linarith only [h2, Stanley.b0 (S 3), txu (iS 2) (iS 3) (t := 1/20) (by norm_num) x23, k25, k61, k79, k84]
                  rcases le_total (- 1293/1000 * (S 0).s + (S 2).s) 0 with k85 | k85
                  swap
                  · linarith only [hT, (b_tan6 (iS 3)).1, Y2 (iS 1) (iS 2) y12, k54, k77, k79, k85]
                  have k86 := combL (lP (iS 0) (iS 1) (iS 2) x10 x20 y12 (by linarith only [k84]) (by linarith only [k85])) (rF (iS 4) x04)
                  rcases le_total (- 1/2 * (S 0).s - (S 4).s) (-1) with k87 | k87
                  swap
                  · rcases le_total (- 1/5 * (S 0).s - (S 1).s - (S 3).s) (-1) with k88 | k88
                    swap
                    · rcases le_total (- 1/2 * (S 0).s - (S 4).s) (-1) with k89 | k89
                      swap
                      · rcases le_total (- 1/2 * (S 0).s - (S 2).s) (-1) with k90 | k90
                        swap
                        · rcases le_total (- 1/2 * (S 0).s - (S 2).s) (-1) with k91 | k91
                          swap
                          · rcases le_total (- (S 0).s - (S 2).s - (S 3).s - (S 4).s) (-2) with k92 | k92
                            swap
                            · linarith only [hT, h1, (b_tan6 (iS 3)).1, Y2 (iS 1) (iS 2) y12, k54, k83, k88, k92]
                            rcases le_total (- (S 0).s - (S 2).s) (-1) with k93 | k93
                            swap
                            · rcases le_total (- (S 1).s - (S 2).s - 1/2 * (S 3).s) (-1) with k94 | k94
                              swap
                              · linarith only [k25, k35, k46, k93, k94]
                              rcases le_total ((S 2).s - 6/5 * (S 3).s) 0 with k95 | k95
                              swap
                              · rcases le_total (- (S 1).s - (S 2).s - 1/5 * (S 3).s) (-1) with k96 | k96
                                swap
                                · linarith only [hT, (b_tan6 (iS 0)).1, X3 (iS 2) (iS 4) x20 x04, k34, k93, k95, k96]
                                rcases le_total (- (S 0).s - (S 2).s - 1/5 * (S 3).s) (-1) with k97 | k97
                                swap
                                · linarith only [hT, (b_tan6 (iS 3)).1, k54, k79, k83, k95, k97]
                                have k98 := comb (lT2d (iS 2) (iS 3) (iS 1) (iS 0) x23 y12 y03 (by linarith only [k96]) (by linarith only [k53]) (by linarith only [k97]) (by linarith only [k93])) (rF (iS 4) x34)
                                linarith only [hT, k83, k88, k93, k95, k98]
                              rcases le_total (- (S 0).s - (S 2).s - 1/2 * (S 3).s) (-1) with k99 | k99
                              swap
                              · linarith only [k25, k35, k52, k61, k99]
                              have k100 := comb (lT1d (iS 2) (iS 3) (iS 1) (iS 0) x23 y12 y03 (by linarith only [k94]) (by linarith only [k95]) (by linarith only [k99]) (by linarith only [k93])) (rF (iS 4) x34)
                              linarith only [hT, tyd (iS 0) (iS 3) (t := 1/5) (by norm_num) y03, k34, k83, k88, k93, k100]
                            rcases le_total (- (S 0).s - (S 4).s) (-1) with k101 | k101
                            swap
                            · linarith only [hT, h1, (b_tan6 (iS 3)).1, Y2 (iS 1) (iS 2) y12, tyu (iS 0) (iS 3) (t := 3/10) (by norm_num) y03, k54, k88, k101]
                            have k102 := conf_up (iS 2) (iS 0) (iS 4) (iS 3) x20 x04 y03 (by linarith only [k92]) (by linarith only [k93]) (by linarith only [k101])
                            rcases le_total (- (S 1).s - (S 2).s - 1/5 * (S 3).s) (-1) with k103 | k103
                            swap
                            · linarith only [hT, (b_tan6 (iS 0)).1, tyd (iS 0) (iS 3) (t := 3/10) (by norm_num) y03, k83, k93, k102, k103]
                            have k104 := comb (lZ2d (iS 2) (iS 3) (iS 1) (iS 0) x23 y12 y03 (by linarith only [k103]) (by linarith only [k53]) (by linarith only [k93])) (rF (iS 4) x34)
                            linarith only [hT, (b_tan6 (iS 0)).1, Y2 (iS 1) (iS 2) y12, k83, k88, k102, k104]
                          rcases le_total (- 1/2 * (S 0).s - (S 4).s) (-1) with k105 | k105
                          swap
                          · linarith only [Stanley.b0 (S 3), tyu (iS 0) (iS 3) (t := 1/20) (by norm_num) y03, k36, k85, k91]
                          have k106 := comb (lO (iS 2) (iS 0) x20 (by linarith only [k91])) (rO (iS 4) (iS 0) x04 (by linarith only [k105]))
                          linarith only [h2, k91, k105, k106]
                        have k107 := comb (lO (iS 2) (iS 0) x20 (by linarith only [k90])) (rF (iS 4) x04)
                        linarith only [Stanley.b0 (S 3), tyu (iS 0) (iS 3) (t := 1/20) (by norm_num) y03, k36, k85, k90]
                      have k108 := comb (lF (iS 2) x20) (rO (iS 4) (iS 0) x04 (by linarith only [k89]))
                      linarith only [hT, h2, (b_tan6 (iS 0)).1, (b_tan6 (iS 3)).1, k54, k83, k88, k89, k108]
                    have k109 := comb (lT2u (iS 1) (iS 0) (iS 2) (iS 3) x10 y12 y03 (by linarith only [k61]) (by linarith only [k26]) (by linarith only [k88]) (by linarith only [k77])) (rF (iS 4) x04)
                    rcases le_total (- (S 1).s - (S 2).s - 1/5 * (S 3).s) (-1) with k110 | k110
                    swap
                    · linarith only [hT, (b_tan6 (iS 3)).1, tyu (iS 0) (iS 3) (t := 3/10) (by norm_num) y03, k54, k88, k109, k110]
                    rcases le_total (- (S 0).s - (S 2).s - 1/5 * (S 3).s) (-1) with k111 | k111
                    swap
                    · linarith only [hT, (b_tan6 (iS 3)).1, tyu (iS 0) (iS 3) (t := 3/10) (by norm_num) y03, k54, k77, k109, k111]
                    rcases le_total ((S 0).s + (S 2).s) 1 with k112 | k112
                    swap
                    · have k113 := comb (lZ2d (iS 2) (iS 3) (iS 1) (iS 0) x23 y12 y03 (by linarith only [k110]) (by linarith only [k53]) (by linarith only [k112])) (rF (iS 4) x34)
                      rcases le_total (- (S 0).s - (S 2).s - (S 3).s - (S 4).s) (-2) with k114 | k114
                      swap
                      · linarith only [hT, h1, Y2 (iS 0) (iS 3) y03, Y2 (iS 1) (iS 2) y12, k109, k113, k114]
                      rcases le_total (- (S 0).s - (S 4).s) (-1) with k115 | k115
                      swap
                      · linarith only [hT, h1, Y2 (iS 0) (iS 3) y03, Y2 (iS 1) (iS 2) y12, k109, k113, k115]
                      have k116 := conf_up (iS 2) (iS 0) (iS 4) (iS 3) x20 x04 y03 (by linarith only [k114]) (by linarith only [k112]) (by linarith only [k115])
                      rcases le_total (- 29/25 * (S 0).s - (S 1).s - (S 2).s - (S 3).s) (-2) with k117 | k117
                      swap
                      · linarith only [hT, tyd (iS 0) (iS 3) (t := 1/5) (by norm_num) y03, k109, k112, k113, k116, k117]
                      rcases le_total (- (S 1).s - (S 2).s - 2/5 * (S 3).s) (-1) with k118 | k118
                      swap
                      · linarith only [Stanley.b0 (S 3), tyu (iS 0) (iS 3) (t := 1/20) (by norm_num) y03, k35, k88, k110, k118]
                      rcases le_total (- 2/5 * (S 0).s - (S 1).s - (S 2).s) (-1) with k119 | k119
                      swap
                      · linarith only [h2, X3 (iS 2) (iS 4) x23 x34, tyu (iS 0) (iS 3) (t := 1/20) (by norm_num) y03, k85, k112, k115, k117, k119]
                      rcases le_total ((S 2).s - 6/5 * (S 3).s) 0 with k120 | k120
                      swap
                      · linarith only [hT, Y2 (iS 1) (iS 2) y12, tyd (iS 0) (iS 3) (t := 3/10) (by norm_num) y03, k109, k113, k116, k120]
                      have k121 := corner (iS 1) (iS 2) (iS 0) (iS 3) (iS 4) y12 y03 x10 x23 x20 x04 x34 (by linarith only [k117]) (by linarith only [k112]) (by linarith only [k82]) (by linarith only [k118]) (by linarith only [k119]) (by linarith only [k79]) (by linarith only [k120]) (by linarith only [k115]) (by linarith only [k114])
                      linarith only [hT, k121]
                    have k122 := comb (lT2d (iS 2) (iS 3) (iS 1) (iS 0) x23 y12 y03 (by linarith only [k110]) (by linarith only [k53]) (by linarith only [k111]) (by linarith only [k112])) (rF (iS 4) x34)
                    linarith only [hT, Y2 (iS 0) (iS 3) y03, k77, k109, k112, k122]
                  have k123 := combL (lP (iS 0) (iS 1) (iS 2) x10 x20 y12 (by linarith only [k84]) (by linarith only [k85])) (rO (iS 4) (iS 0) x04 (by linarith only [k87]))
                  linarith only [hT, h2, tyu (iS 0) (iS 3) (t := 1/5) (by norm_num) y03, tyd (iS 0) (iS 3) (t := 1/5) (by norm_num) y03, k34, k45, k54, k87, k123]
                have k124 := comb (lZ2u (iS 1) (iS 0) (iS 2) (iS 3) x10 y12 y03 (by linarith only [k61]) (by linarith only [k26]) (by linarith only [k77])) (rF (iS 4) x04)
                rcases le_total (- (S 1).s - (S 2).s - 1/5 * (S 3).s) (-1) with k125 | k125
                swap
                · linarith only [hT, tyd (iS 0) (iS 3) (t := 1/20) (by norm_num) y03, k34, k61, k77, k124, k125]
                rcases le_total (- (S 0).s - (S 2).s) (-1) with k126 | k126
                swap
                · rcases le_total (- (S 1).s - (S 2).s - 1/2 * (S 3).s) (-1) with k127 | k127
                  swap
                  · linarith only [k35, k77, k125, k127]
                  rcases le_total ((S 2).s - 6/5 * (S 3).s) 0 with k128 | k128
                  swap
                  · linarith only [Stanley.b0 (S 2), tyu (iS 1) (iS 2) (t := 1/20) (by norm_num) y12, k35, k77, k128]
                  rcases le_total (- (S 0).s - (S 2).s - 1/2 * (S 3).s) (-1) with k129 | k129
                  swap
                  · linarith only [k35, k52, k77, k129]
                  have k130 := comb (lT1d (iS 2) (iS 3) (iS 1) (iS 0) x23 y12 y03 (by linarith only [k127]) (by linarith only [k128]) (by linarith only [k129]) (by linarith only [k126])) (rF (iS 4) x34)
                  rcases le_total (- (S 0).s - (S 1).s - (S 3).s - (S 4).s) (-2) with k131 | k131
                  swap
                  · linarith only [hT, h1, Y2 (iS 0) (iS 3) y03, Y2 (iS 1) (iS 2) y12, k124, k130, k131]
                  rcases le_total (- (S 3).s - (S 4).s) (-1) with k132 | k132
                  swap
                  · linarith only [hT, h1, Y2 (iS 0) (iS 3) y03, Y2 (iS 1) (iS 2) y12, k124, k130, k132]
                  have k133 := conf_dn (iS 1) (iS 3) (iS 4) (iS 0) x13 x34 y03 (by linarith only [k131]) (by linarith only [k77]) (by linarith only [k132])
                  rcases le_total (- (S 0).s - (S 2).s - 1/5 * (S 3).s) (-1) with k134 | k134
                  swap
                  · linarith only [hT, (b_tan6 (iS 3)).1, Y2 (iS 1) (iS 2) y12, k124, k130, k133, k134]
                  have k135 := comb (lT2d (iS 2) (iS 3) (iS 1) (iS 0) x23 y12 y03 (by linarith only [k125]) (by linarith only [k53]) (by linarith only [k134]) (by linarith only [k126])) (rF (iS 4) x34)
                  rcases le_total (- (S 0).s - (S 1).s - (S 2).s - 29/25 * (S 3).s) (-2) with k136 | k136
                  swap
                  · linarith only [hT, tyu (iS 0) (iS 3) (t := 1/5) (by norm_num) y03, k77, k124, k133, k135, k136]
                  rcases le_total (- 2/5 * (S 0).s - (S 1).s - (S 2).s) (-1) with k137 | k137
                  swap
                  · linarith only [h2, tyu (iS 0) (iS 3) (t := 1/20) (by norm_num) y03, k54, k61, k131, k134, k135, k137]
                  rcases le_total (- (S 1).s - (S 2).s - 2/5 * (S 3).s) (-1) with k138 | k138
                  swap
                  · linarith only [h2, X3 (iS 1) (iS 4) x10 x04, tyd (iS 0) (iS 3) (t := 1/20) (by norm_num) y03, k35, k77, k132, k136, k138]
                  rcases le_total (- 6/5 * (S 0).s + (S 1).s) 0 with k139 | k139
                  swap
                  · linarith only [hT, Y2 (iS 1) (iS 2) y12, tyu (iS 0) (iS 3) (t := 3/10) (by norm_num) y03, k124, k133, k135, k139]
                  have k140 := cornery (iS 2) (iS 1) (iS 3) (iS 0) (iS 4) y12 y03 x23 x10 x13 x34 x04 (by linarith only [k136]) (by linarith only [k77]) (by linarith only [k129]) (by linarith only [k137]) (by linarith only [k138]) (by linarith only [k128]) (by linarith only [k139]) (by linarith only [k132]) (by linarith only [k131])
                  linarith only [hT, k140]
                have k141 := comb (lZ2d (iS 2) (iS 3) (iS 1) (iS 0) x23 y12 y03 (by linarith only [k125]) (by linarith only [k53]) (by linarith only [k126])) (rF (iS 4) x34)
                linarith only [hT, Y2 (iS 0) (iS 3) y03, Y2 (iS 1) (iS 2) y12, k124, k141]
              have k142 := conf0 (iS 1) (iS 3) (iS 4) x13 x34 (by linarith only [k60])
              linarith only [h2, k60, k142]
            have k143 := conf0 (iS 2) (iS 3) (iS 4) x23 x34 (by linarith only [k59])
            linarith only [h2, k59, k143]
          have k144 := conf0 (iS 2) (iS 0) (iS 4) x20 x04 (by linarith only [k58])
          linarith only [h2, k58, k144]
        have k145 := comb (lSd (iS 2) (iS 3) (iS 1) (iS 0) x23 y12 y03 (by linarith only [k53]) (by linarith only [k46]) (by linarith only [k52])) (rO (iS 4) (iS 3) x34 (by linarith only [k57]))
        linarith only [hT, h2, (b_tan6 (iS 0)).1, (b_tan6 (iS 3)).1, X3 (iS 1) (iS 4) x13 x34, tyu (iS 0) (iS 3) (t := 3/10) (by norm_num) y03, k34, k57, k145]
      have k146 := conf0 (iS 1) (iS 0) (iS 4) x10 x04 (by linarith only [k56])
      linarith only [h2, k56, k146]
    have k147 := comb (lSu (iS 1) (iS 0) (iS 2) (iS 3) x10 y12 y03 (by linarith only [k26]) (by linarith only [k1]) (by linarith only [k25])) (rO (iS 4) (iS 0) x04 (by linarith only [k55]))
    linarith only [hT, h2, (b_tan6 (iS 0)).1, (b_tan6 (iS 3)).1, X3 (iS 2) (iS 4) x20 x04, tyd (iS 0) (iS 3) (t := 3/10) (by norm_num) y03, k54, k55, k147]
  have k148 := combL (lP (iS 3) (iS 1) (iS 2) x13 x23 y12 (by linarith only [k35]) (by linarith only [k36])) (rO (iS 4) (iS 3) x34 (by linarith only [k45]))
  rcases le_total (- 1293/1000 * (S 0).s + (S 1).s) 0 with k149 | k149
  swap
  · linarith only [hT, h2, (b_tan6 (iS 0)).1, (b_tan6 (iS 3)).1, X3 (iS 1) (iS 4) x13 x34, k34, k45, k148, k149]
  rcases le_total (- 1293/1000 * (S 0).s + (S 2).s) 0 with k150 | k150
  swap
  · linarith only [hT, h2, (b_tan6 (iS 3)).1, X3 (iS 2) (iS 4) x23 x34, k25, k45, k148, k150]
  rcases le_total (- 1/2 * (S 0).s - (S 4).s) (-1) with k151 | k151
  swap
  · linarith only [hT, h2, X3 (iS 2) (iS 4) x23 x34, tyu (iS 0) (iS 3) (t := 1/10) (by norm_num) y03, tyd (iS 0) (iS 3) (t := 1/10) (by norm_num) y03, k34, k45, k148, k151]
  have k152 := combL (lP (iS 0) (iS 1) (iS 2) x10 x20 y12 (by linarith only [k149]) (by linarith only [k150])) (rO (iS 4) (iS 0) x04 (by linarith only [k151]))
  linarith only [hT, h2, X3 (iS 2) (iS 4) x23 x34, tyu (iS 0) (iS 3) (t := 1/10) (by norm_num) y03, tyd (iS 0) (iS 3) (t := 1/10) (by norm_num) y03, k34, k45, k148, k152]

set_option maxHeartbeats 4000000 in
theorem pat8_1 {S : Fin 5 → Sq} {L : ℝ} (iS : ∀ i, (S i).In L) (h1 : 4 / 3 ≤ L) (h2 : L ≤ 3 / 2) (hz : Sz S L (L + 2 / 3) (L + 1 / 2))
    (hT : 2 + L / 3 < (S 0).s + (S 1).s + (S 2).s + (S 3).s + (S 4).s) (x04 : XE (S 0) (S 4)) (x10 : XE (S 1) (S 0)) (x13 : XE (S 1) (S 3)) (x20 : XE (S 2) (S 0)) (x23 : XE (S 2) (S 3)) (x34 : XE (S 3) (S 4)) (y03 : YE (S 0) (S 3)) (y12 : YE (S 1) (S 2)) : False := by
  rcases le_total (- (S 1).s - (S 2).s - 1/3 * (S 3).s) (-1) with k1 | k1
  swap
  · rcases le_total (- (S 0).s - (S 2).s - (S 4).s) (-2) with k2 | k2
    swap
    · rcases le_total (- (S 0).s - (S 1).s - (S 4).s) (-2) with k3 | k3
      swap
      · rcases le_total (- 1/2 * (S 0).s - (S 1).s - (S 2).s) (-1) with k4 | k4
        swap
        · rcases le_total (- 1/2 * (S 3).s - (S 4).s) (-1) with k5 | k5
          swap
          · linarith only [hT, (b_tan6 (iS 0)).1, (b_tan6 (iS 3)).1, X3 (iS 1) (iS 4) x10 x04, X3 (iS 1) (iS 4) x13 x34, X3 (iS 2) (iS 4) x23 x34, tyu (iS 0) (iS 3) (t := 3/10) (by norm_num) y03, k4, k5]
          have k6 := comb (lF (iS 1) x13) (rO (iS 4) (iS 3) x34 (by linarith only [k5]))
          linarith only [hT, h2, (b_tan6 (iS 0)).1, (b_tan6 (iS 3)).1, X3 (iS 2) (iS 4) x20 x04, X3 (iS 2) (iS 4) x23 x34, tyu (iS 0) (iS 3) (t := 3/10) (by norm_num) y03, k5, k6]
        rcases le_total (- 6/5 * (S 0).s + (S 1).s) 0 with k7 | k7
        swap
        · linarith only [hT, h2, (b_tan6 (iS 0)).1, (b_tan6 (iS 3)).1, X3 (iS 1) (iS 4) x13 x34, X3 (iS 2) (iS 4) x20 x04, X3 (iS 2) (iS 4) x23 x34, k1, k7]
        rcases le_total (- 1/2 * (S 0).s - (S 1).s - (S 3).s) (-1) with k8 | k8
        swap
        · linarith only [hT, h2, (b_tan6 (iS 0)).1, (b_tan6 (iS 3)).1, X3 (iS 1) (iS 4) x13 x34, X3 (iS 2) (iS 4) x20 x04, X3 (iS 2) (iS 4) x23 x34, k1, k8]
        rcases le_total ((S 1).s + (S 3).s) 1 with k9 | k9
        swap
        · linarith only [hT, h2, (b_tan6 (iS 3)).1, X3 (iS 1) (iS 4) x10 x04, X3 (iS 1) (iS 4) x13 x34, tyu (iS 0) (iS 3) (t := 3/10) (by norm_num) y03, tyd (iS 0) (iS 3) (t := 3/10) (by norm_num) y03, k1, k9]
        have k10 := comb (lT1u (iS 1) (iS 0) (iS 2) (iS 3) x10 y12 y03 (by linarith only [k4]) (by linarith only [k7]) (by linarith only [k8]) (by linarith only [k9])) (rF (iS 4) x04)
        rcases le_total (- (S 1).s - (S 2).s - 1/2 * (S 3).s) (-1) with k11 | k11
        swap
        · rcases le_total (- 1/2 * (S 0).s - (S 4).s) (-1) with k12 | k12
          swap
          · linarith only [hT, (b_tan6 (iS 0)).1, X3 (iS 2) (iS 4) x20 x04, X3 (iS 2) (iS 4) x23 x34, tyu (iS 0) (iS 3) (t := 3/10) (by norm_num) y03, tyd (iS 0) (iS 3) (t := 3/10) (by norm_num) y03, k10, k11, k12]
          have k13 := comb (lF (iS 2) x20) (rO (iS 4) (iS 0) x04 (by linarith only [k12]))
          linarith only [h2, (b_tan6 (iS 0)).1, (b_tan6 (iS 3)).1, X3 (iS 1) (iS 4) x10 x04, X3 (iS 1) (iS 4) x13 x34, k4, k8, k12, k13]
        rcases le_total ((S 2).s - 6/5 * (S 3).s) 0 with k14 | k14
        swap
        · linarith only [hT, h2, (b_tan6 (iS 0)).1, X3 (iS 2) (iS 4) x20 x04, tyd (iS 0) (iS 3) (t := 3/10) (by norm_num) y03, k1, k10, k14]
        rcases le_total (- (S 0).s - (S 2).s - 1/2 * (S 3).s) (-1) with k15 | k15
        swap
        · linarith only [hT, h2, (b_tan6 (iS 3)).1, X3 (iS 1) (iS 4) x13 x34, X3 (iS 2) (iS 4) x23 x34, k10, k15]
        rcases le_total ((S 0).s + (S 2).s) 1 with k16 | k16
        swap
        · linarith only [hT, h2, (b_tan6 (iS 0)).1, X3 (iS 2) (iS 4) x20 x04, tyd (iS 0) (iS 3) (t := 3/10) (by norm_num) y03, k1, k10, k16]
        have k17 := comb (lT1d (iS 2) (iS 3) (iS 1) (iS 0) x23 y12 y03 (by linarith only [k11]) (by linarith only [k14]) (by linarith only [k15]) (by linarith only [k16])) (rF (iS 4) x34)
        linarith only [hT, h2, X3 (iS 1) (iS 4) x10 x04, X3 (iS 1) (iS 4) x13 x34, tyu (iS 0) (iS 3) (t := 1/5) (by norm_num) y03, tyd (iS 0) (iS 3) (t := 1/5) (by norm_num) y03, k1, k10, k17]
      have k18 := conf0 (iS 1) (iS 0) (iS 4) x10 x04 (by linarith only [k3])
      linarith only [h2, k3, k18]
    have k19 := conf0 (iS 2) (iS 0) (iS 4) x20 x04 (by linarith only [k2])
    linarith only [h2, k2, k19]
  rcases le_total (- (S 0).s - (S 2).s - 1/3 * (S 3).s) (-1) with k20 | k20
  swap
  · linarith only [hT, h2, (b_tan6 (iS 0)).1, (b_tan6 (iS 3)).1, X3 (iS 1) (iS 4) x10 x04, X3 (iS 1) (iS 4) x13 x34, X3 (iS 2) (iS 4) x23 x34, Y2 (iS 1) (iS 2) y12, k20]
  rcases le_total ((S 2).s - 4/3 * (S 3).s) 0 with k21 | k21
  swap
  · rcases le_total (- 1293/1000 * (S 0).s + (S 1).s) 0 with k22 | k22
    swap
    · linarith only [hT, h2, (b_tan6 (iS 0)).1, X3 (iS 1) (iS 4) x10 x04, X3 (iS 2) (iS 4) x20 x04, Y2 (iS 1) (iS 2) y12, k21, k22]
    rcases le_total (- 1293/1000 * (S 0).s + (S 2).s) 0 with k23 | k23
    swap
    · linarith only [hT, h2, (b_tan6 (iS 0)).1, X3 (iS 2) (iS 4) x20 x04, Y2 (iS 1) (iS 2) y12, k21, k22, k23]
    have k24 := combL (lP (iS 0) (iS 1) (iS 2) x10 x20 y12 (by linarith only [k22]) (by linarith only [k23])) (rF (iS 4) x04)
    rcases le_total (- (S 0).s - (S 2).s - (S 3).s - (S 4).s) (-2) with k25 | k25
    swap
    · linarith only [hT, h2, (b_tan6 (iS 0)).1, Y2 (iS 1) (iS 2) y12, tyd (iS 0) (iS 3) (t := 3/10) (by norm_num) y03, k21, k24, k25]
    rcases le_total (- (S 0).s - (S 2).s) (-1) with k26 | k26
    swap
    · linarith only [hT, h2, (b_tan6 (iS 0)).1, k21, k23, k24, k26]
    rcases le_total (- (S 0).s - (S 4).s) (-1) with k27 | k27
    swap
    · linarith only [hT, (b_tan6 (iS 0)).1, X3 (iS 2) (iS 4) x20 x04, Y2 (iS 1) (iS 2) y12, tyd (iS 0) (iS 3) (t := 3/10) (by norm_num) y03, k21, k23, k27]
    have k28 := conf_up (iS 2) (iS 0) (iS 4) (iS 3) x20 x04 y03 (by linarith only [k25]) (by linarith only [k26]) (by linarith only [k27])
    linarith only [hT, h2, (b_tan6 (iS 0)).1, X3 (iS 2) (iS 4) x20 x04, Y2 (iS 1) (iS 2) y12, k21, k24, k28]
  have k29 := comb (lSd (iS 2) (iS 3) (iS 1) (iS 0) x23 y12 y03 (by linarith only [k21]) (by linarith only [k1]) (by linarith only [k20])) (rF (iS 4) x34)
  rcases le_total (- 1293/1000 * (S 0).s + (S 1).s) 0 with k30 | k30
  swap
  · rcases le_total ((S 1).s - 1293/1000 * (S 3).s) 0 with k31 | k31
    swap
    · linarith only [hT, h2, (b_tan6 (iS 0)).1, X3 (iS 1) (iS 4) x10 x04, Y2 (iS 1) (iS 2) y12, k30, k31]
    rcases le_total ((S 2).s - 1293/1000 * (S 3).s) 0 with k32 | k32
    swap
    · linarith only [hT, h2, (b_tan6 (iS 3)).1, Y2 (iS 1) (iS 2) y12, k29, k30, k31, k32]
    have k33 := combL (lP (iS 3) (iS 1) (iS 2) x13 x23 y12 (by linarith only [k31]) (by linarith only [k32])) (rF (iS 4) x34)
    rcases le_total (- (S 0).s - (S 1).s - (S 3).s - (S 4).s) (-2) with k34 | k34
    swap
    · linarith only [hT, h2, (b_tan6 (iS 3)).1, Y2 (iS 1) (iS 2) y12, tyu (iS 0) (iS 3) (t := 3/10) (by norm_num) y03, k30, k33, k34]
    rcases le_total (- (S 1).s - (S 3).s) (-1) with k35 | k35
    swap
    · linarith only [hT, h2, (b_tan6 (iS 0)).1, (b_tan6 (iS 3)).1, X3 (iS 1) (iS 4) x10 x04, Y2 (iS 1) (iS 2) y12, k30, k33, k35]
    rcases le_total (- (S 3).s - (S 4).s) (-1) with k36 | k36
    swap
    · linarith only [hT, (b_tan6 (iS 3)).1, X3 (iS 1) (iS 4) x13 x34, Y2 (iS 1) (iS 2) y12, tyu (iS 0) (iS 3) (t := 3/10) (by norm_num) y03, k30, k31, k36]
    have k37 := conf_dn (iS 1) (iS 3) (iS 4) (iS 0) x13 x34 y03 (by linarith only [k34]) (by linarith only [k35]) (by linarith only [k36])
    linarith only [hT, h2, (b_tan6 (iS 0)).1, (b_tan6 (iS 3)).1, X3 (iS 1) (iS 4) x10 x04, Y2 (iS 1) (iS 2) y12, k30, k33, k37]
  rcases le_total (- 1293/1000 * (S 0).s + (S 2).s) 0 with k38 | k38
  swap
  · linarith only [hT, h2, (b_tan6 (iS 3)).1, Y2 (iS 1) (iS 2) y12, tyu (iS 0) (iS 3) (t := 3/10) (by norm_num) y03, k29, k30, k38]
  have k39 := combL (lP (iS 0) (iS 1) (iS 2) x10 x20 y12 (by linarith only [k30]) (by linarith only [k38])) (rF (iS 4) x04)
  rcases le_total (- 1/3 * (S 0).s - (S 1).s - (S 2).s) (-1) with k40 | k40
  swap
  · rcases le_total (- 1/2 * (S 0).s - (S 1).s - (S 2).s) (-1) with k41 | k41
    swap
    · linarith only [hT, h2, (b_tan6 (iS 3)).1, tyu (iS 0) (iS 3) (t := 3/10) (by norm_num) y03, k1, k20, k29, k41]
    rcases le_total (- 6/5 * (S 0).s + (S 1).s) 0 with k42 | k42
    swap
    · linarith only [hT, h2, (b_tan6 (iS 3)).1, tyu (iS 0) (iS 3) (t := 3/10) (by norm_num) y03, k20, k29, k40, k42]
    rcases le_total (- 1/2 * (S 0).s - (S 1).s - (S 3).s) (-1) with k43 | k43
    swap
    · linarith only [hT, h2, (b_tan6 (iS 3)).1, k1, k20, k29, k40, k43]
    rcases le_total ((S 1).s + (S 3).s) 1 with k44 | k44
    swap
    · linarith only [hT, h2, (b_tan6 (iS 3)).1, X3 (iS 1) (iS 4) x13 x34, tyu (iS 0) (iS 3) (t := 3/10) (by norm_num) y03, k29, k40, k44]
    have k45 := comb (lT1u (iS 1) (iS 0) (iS 2) (iS 3) x10 y12 y03 (by linarith only [k41]) (by linarith only [k42]) (by linarith only [k43]) (by linarith only [k44])) (rF (iS 4) x04)
    linarith only [hT, h2, (b_tan6 (iS 3)).1, tyu (iS 0) (iS 3) (t := 3/10) (by norm_num) y03, k1, k29, k40, k45]
  rcases le_total (- 1/3 * (S 0).s - (S 1).s - (S 3).s) (-1) with k46 | k46
  swap
  · linarith only [hT, h2, (b_tan6 (iS 0)).1, (b_tan6 (iS 3)).1, X3 (iS 2) (iS 4) x20 x04, k29, k39, k46]
  rcases le_total (- 4/3 * (S 0).s + (S 1).s) 0 with k47 | k47
  swap
  · linarith only [k30, k38, k40, k47]
  have k48 := comb (lSu (iS 1) (iS 0) (iS 2) (iS 3) x10 y12 y03 (by linarith only [k47]) (by linarith only [k40]) (by linarith only [k46])) (rF (iS 4) x04)
  rcases le_total (- 1/2 * (S 0).s - (S 4).s) (-1) with k49 | k49
  swap
  · rcases le_total (- (S 0).s - (S 1).s - (S 4).s) (-2) with k50 | k50
    swap
    · rcases le_total (- 1/2 * (S 0).s - (S 4).s) (-1) with k51 | k51
      swap
      · rcases le_total (- 1/2 * (S 3).s - (S 4).s) (-1) with k52 | k52
        swap
        · rcases le_total (- (S 1).s - (S 3).s - (S 4).s) (-2) with k53 | k53
          swap
          · rcases le_total (- (S 2).s - (S 3).s - (S 4).s) (-2) with k54 | k54
            swap
            · rcases le_total (- (S 0).s - (S 2).s - (S 4).s) (-2) with k55 | k55
              swap
              · rcases le_total (- (S 1).s - (S 2).s - 1/5 * (S 3).s) (-1) with k56 | k56
                swap
                · rcases le_total (- (S 1).s - (S 2).s - 1/2 * (S 3).s) (-1) with k57 | k57
                  swap
                  · linarith only [h2, Stanley.b0 (S 0), txu (iS 1) (iS 0) (t := 1/20) (by norm_num) x10, k1, k20, k21, k57]
                  rcases le_total ((S 2).s - 6/5 * (S 3).s) 0 with k58 | k58
                  swap
                  · linarith only [hT, h2, (b_tan6 (iS 0)).1, X3 (iS 2) (iS 4) x20 x04, tyd (iS 0) (iS 3) (t := 3/10) (by norm_num) y03, k48, k56, k58]
                  rcases le_total (- (S 0).s - (S 2).s) (-1) with k59 | k59
                  swap
                  · rcases le_total (- (S 0).s - (S 2).s - 1/2 * (S 3).s) (-1) with k60 | k60
                    swap
                    · linarith only [h2, Stanley.b0 (S 0), txu (iS 1) (iS 0) (t := 1/20) (by norm_num) x10, k1, k20, k58, k60]
                    have k61 := comb (lT1d (iS 2) (iS 3) (iS 1) (iS 0) x23 y12 y03 (by linarith only [k57]) (by linarith only [k58]) (by linarith only [k60]) (by linarith only [k59])) (rF (iS 4) x34)
                    rcases le_total (- 1/2 * (S 0).s - (S 1).s - (S 2).s) (-1) with k62 | k62
                    swap
                    · linarith only [k30, k38, k40, k62]
                    rcases le_total (- 6/5 * (S 0).s + (S 1).s) 0 with k63 | k63
                    swap
                    · linarith only [hT, h2, (b_tan6 (iS 3)).1, tyu (iS 0) (iS 3) (t := 3/10) (by norm_num) y03, k20, k29, k56, k63]
                    rcases le_total (- 1/2 * (S 0).s - (S 1).s - (S 3).s) (-1) with k64 | k64
                    swap
                    · linarith only [k20, k38, k40, k46, k64]
                    rcases le_total ((S 1).s + (S 3).s) 1 with k65 | k65
                    swap
                    · have k66 := comb (lZ1u (iS 1) (iS 0) (iS 2) (iS 3) x10 y12 y03 (by linarith only [k62]) (by linarith only [k63]) (by linarith only [k65])) (rF (iS 4) x04)
                      linarith only [hT, h2, (b_tan6 (iS 3)).1, tyu (iS 0) (iS 3) (t := 3/10) (by norm_num) y03, k29, k56, k65, k66]
                    have k67 := comb (lT1u (iS 1) (iS 0) (iS 2) (iS 3) x10 y12 y03 (by linarith only [k62]) (by linarith only [k63]) (by linarith only [k64]) (by linarith only [k65])) (rF (iS 4) x04)
                    linarith only [hT, h2, tyu (iS 0) (iS 3) (t := 1/5) (by norm_num) y03, tyd (iS 0) (iS 3) (t := 1/5) (by norm_num) y03, k29, k48, k56, k61, k67]
                  have k68 := comb (lZ1d (iS 2) (iS 3) (iS 1) (iS 0) x23 y12 y03 (by linarith only [k57]) (by linarith only [k58]) (by linarith only [k59])) (rF (iS 4) x34)
                  rcases le_total (- (S 0).s - (S 2).s - (S 3).s - (S 4).s) (-2) with k69 | k69
                  swap
                  · linarith only [hT, h2, (b_tan6 (iS 0)).1, tyd (iS 0) (iS 3) (t := 3/10) (by norm_num) y03, k48, k56, k59, k69]
                  rcases le_total (- (S 0).s - (S 4).s) (-1) with k70 | k70
                  swap
                  · linarith only [hT, tyu (iS 0) (iS 3) (t := 1/10) (by norm_num) y03, k29, k56, k59, k68, k69, k70]
                  have k71 := conf_up (iS 2) (iS 0) (iS 4) (iS 3) x20 x04 y03 (by linarith only [k69]) (by linarith only [k59]) (by linarith only [k70])
                  linarith only [hT, h2, (b_tan6 (iS 0)).1, tyd (iS 0) (iS 3) (t := 3/10) (by norm_num) y03, k48, k56, k59, k71]
                rcases le_total (- (S 0).s - (S 2).s) (-1) with k72 | k72
                swap
                · rcases le_total (- (S 1).s - (S 2).s - 1/2 * (S 3).s) (-1) with k73 | k73
                  swap
                  · linarith only [h2, Stanley.b0 (S 0), txu (iS 1) (iS 0) (t := 1/20) (by norm_num) x10, k20, k21, k56, k73]
                  rcases le_total ((S 2).s - 6/5 * (S 3).s) 0 with k74 | k74
                  swap
                  · rcases le_total (- (S 0).s - (S 2).s - 1/5 * (S 3).s) (-1) with k75 | k75
                    swap
                    · linarith only [hT, h2, (b_tan6 (iS 0)).1, (b_tan6 (iS 3)).1, Y2 (iS 1) (iS 2) y12, k29, k39, k74, k75]
                    have k76 := comb (lT2d (iS 2) (iS 3) (iS 1) (iS 0) x23 y12 y03 (by linarith only [k56]) (by linarith only [k21]) (by linarith only [k75]) (by linarith only [k72])) (rF (iS 4) x34)
                    linarith only [hT, h2, (b_tan6 (iS 0)).1, Y2 (iS 1) (iS 2) y12, k39, k72, k74, k76]
                  rcases le_total (- (S 0).s - (S 2).s - 1/2 * (S 3).s) (-1) with k77 | k77
                  swap
                  · linarith only [h2, Stanley.b0 (S 0), txu (iS 1) (iS 0) (t := 1/20) (by norm_num) x10, k20, k56, k74, k77]
                  have k78 := comb (lT1d (iS 2) (iS 3) (iS 1) (iS 0) x23 y12 y03 (by linarith only [k73]) (by linarith only [k74]) (by linarith only [k77]) (by linarith only [k72])) (rF (iS 4) x34)
                  rcases le_total ((S 1).s - 1293/1000 * (S 3).s) 0 with k79 | k79
                  swap
                  · linarith only [hT, h2, (b_tan6 (iS 0)).1, Y2 (iS 1) (iS 2) y12, k48, k72, k74, k79]
                  rcases le_total ((S 2).s - 1293/1000 * (S 3).s) 0 with k80 | k80
                  swap
                  · linarith only [k56, k74, k79, k80]
                  have k81 := combL (lP (iS 3) (iS 1) (iS 2) x13 x23 y12 (by linarith only [k79]) (by linarith only [k80])) (rF (iS 4) x34)
                  rcases le_total (- 1/2 * (S 3).s - (S 4).s) (-1) with k82 | k82
                  swap
                  · rcases le_total (- (S 0).s - (S 2).s - 1/5 * (S 3).s) (-1) with k83 | k83
                    swap
                    · rcases le_total (- 1/2 * (S 3).s - (S 4).s) (-1) with k84 | k84
                      swap
                      · rcases le_total (- (S 1).s - 1/2 * (S 3).s) (-1) with k85 | k85
                        swap
                        · rcases le_total (- (S 0).s - (S 1).s - (S 3).s - (S 4).s) (-2) with k86 | k86
                          swap
                          · linarith only [hT, h2, (b_tan6 (iS 0)).1, Y2 (iS 1) (iS 2) y12, k48, k78, k83, k86]
                          rcases le_total (- (S 1).s - (S 3).s) (-1) with k87 | k87
                          swap
                          · rcases le_total (- 1/2 * (S 0).s - (S 1).s - (S 2).s) (-1) with k88 | k88
                            swap
                            · linarith only [h2, (b_tan6 (iS 3)).1, k20, k29, k40, k86, k87, k88]
                            rcases le_total (- 6/5 * (S 0).s + (S 1).s) 0 with k89 | k89
                            swap
                            · rcases le_total (- 1/5 * (S 0).s - (S 1).s - (S 2).s) (-1) with k90 | k90
                              swap
                              · linarith only [hT, h2, (b_tan6 (iS 3)).1, X3 (iS 1) (iS 4) x13 x34, k29, k87, k89, k90]
                              rcases le_total (- 1/5 * (S 0).s - (S 1).s - (S 3).s) (-1) with k91 | k91
                              swap
                              · linarith only [h2, (b_tan6 (iS 0)).1, (b_tan6 (iS 3)).1, k20, k29, k48, k86, k89, k91]
                              have k92 := comb (lT2u (iS 1) (iS 0) (iS 2) (iS 3) x10 y12 y03 (by linarith only [k90]) (by linarith only [k47]) (by linarith only [k91]) (by linarith only [k87])) (rF (iS 4) x04)
                              linarith only [hT, h2, k78, k86, k87, k89, k92]
                            rcases le_total (- 1/2 * (S 0).s - (S 1).s - (S 3).s) (-1) with k93 | k93
                            swap
                            · linarith only [h2, (b_tan6 (iS 3)).1, k20, k29, k46, k86, k89, k93]
                            have k94 := comb (lT1u (iS 1) (iS 0) (iS 2) (iS 3) x10 y12 y03 (by linarith only [k88]) (by linarith only [k89]) (by linarith only [k93]) (by linarith only [k87])) (rF (iS 4) x04)
                            linarith only [hT, h2, tyu (iS 0) (iS 3) (t := 1/5) (by norm_num) y03, k29, k78, k83, k87, k94]
                          rcases le_total (- (S 3).s - (S 4).s) (-1) with k95 | k95
                          swap
                          · linarith only [hT, h2, (b_tan6 (iS 0)).1, Y2 (iS 1) (iS 2) y12, tyd (iS 0) (iS 3) (t := 3/10) (by norm_num) y03, k48, k83, k95]
                          have k96 := conf_dn (iS 1) (iS 3) (iS 4) (iS 0) x13 x34 y03 (by linarith only [k86]) (by linarith only [k87]) (by linarith only [k95])
                          rcases le_total (- 1/5 * (S 0).s - (S 1).s - (S 2).s) (-1) with k97 | k97
                          swap
                          · linarith only [hT, h2, (b_tan6 (iS 3)).1, tyu (iS 0) (iS 3) (t := 3/10) (by norm_num) y03, k78, k87, k96, k97]
                          have k98 := comb (lZ2u (iS 1) (iS 0) (iS 2) (iS 3) x10 y12 y03 (by linarith only [k97]) (by linarith only [k47]) (by linarith only [k87])) (rF (iS 4) x04)
                          linarith only [hT, h2, (b_tan6 (iS 3)).1, Y2 (iS 1) (iS 2) y12, k78, k83, k96, k98]
                        have k99 := comb (lO (iS 1) (iS 3) x13 (by linarith only [k85])) (rF (iS 4) x34)
                        linarith only [Stanley.b0 (S 0), tyd (iS 0) (iS 3) (t := 1/20) (by norm_num) y03, k30, k79, k85]
                      have k100 := comb (lF (iS 1) x13) (rO (iS 4) (iS 3) x34 (by linarith only [k84]))
                      linarith only [h2, (b_tan6 (iS 0)).1, (b_tan6 (iS 3)).1, k20, k29, k48, k56, k84, k100]
                    have k101 := comb (lT2d (iS 2) (iS 3) (iS 1) (iS 0) x23 y12 y03 (by linarith only [k56]) (by linarith only [k21]) (by linarith only [k83]) (by linarith only [k72])) (rF (iS 4) x34)
                    rcases le_total (- 1/5 * (S 0).s - (S 1).s - (S 2).s) (-1) with k102 | k102
                    swap
                    · linarith only [hT, h2, (b_tan6 (iS 0)).1, tyd (iS 0) (iS 3) (t := 3/10) (by norm_num) y03, k48, k83, k101, k102]
                    rcases le_total (- 1/5 * (S 0).s - (S 1).s - (S 3).s) (-1) with k103 | k103
                    swap
                    · linarith only [hT, h2, (b_tan6 (iS 0)).1, tyd (iS 0) (iS 3) (t := 3/10) (by norm_num) y03, k48, k72, k101, k103]
                    rcases le_total ((S 1).s + (S 3).s) 1 with k104 | k104
                    swap
                    · have k105 := comb (lZ2u (iS 1) (iS 0) (iS 2) (iS 3) x10 y12 y03 (by linarith only [k102]) (by linarith only [k47]) (by linarith only [k104])) (rF (iS 4) x04)
                      rcases le_total (- (S 0).s - (S 1).s - (S 3).s - (S 4).s) (-2) with k106 | k106
                      swap
                      · linarith only [hT, h2, Y2 (iS 0) (iS 3) y03, Y2 (iS 1) (iS 2) y12, k101, k105, k106]
                      rcases le_total (- (S 3).s - (S 4).s) (-1) with k107 | k107
                      swap
                      · linarith only [hT, h2, Y2 (iS 0) (iS 3) y03, Y2 (iS 1) (iS 2) y12, k101, k105, k107]
                      have k108 := conf_dn (iS 1) (iS 3) (iS 4) (iS 0) x13 x34 y03 (by linarith only [k106]) (by linarith only [k104]) (by linarith only [k107])
                      rcases le_total (- (S 0).s - (S 1).s - (S 2).s - 29/25 * (S 3).s) (-2) with k109 | k109
                      swap
                      · linarith only [hT, h2, tyu (iS 0) (iS 3) (t := 1/5) (by norm_num) y03, k101, k104, k105, k108, k109]
                      rcases le_total (- 2/5 * (S 0).s - (S 1).s - (S 2).s) (-1) with k110 | k110
                      swap
                      · linarith only [h2, tyu (iS 0) (iS 3) (t := 1/20) (by norm_num) y03, k29, k83, k101, k102, k106, k110]
                      rcases le_total (- (S 1).s - (S 2).s - 2/5 * (S 3).s) (-1) with k111 | k111
                      swap
                      · linarith only [h2, X3 (iS 1) (iS 4) x10 x04, tyd (iS 0) (iS 3) (t := 1/20) (by norm_num) y03, k48, k104, k107, k109, k111]
                      rcases le_total (- 6/5 * (S 0).s + (S 1).s) 0 with k112 | k112
                      swap
                      · linarith only [hT, h2, Y2 (iS 1) (iS 2) y12, tyu (iS 0) (iS 3) (t := 3/10) (by norm_num) y03, k101, k105, k108, k112]
                      have k113 := cornery (iS 2) (iS 1) (iS 3) (iS 0) (iS 4) y12 y03 x23 x10 x13 x34 x04 (by linarith only [k109]) (by linarith only [k104]) (by linarith only [k77]) (by linarith only [k110]) (by linarith only [k111]) (by linarith only [k74]) (by linarith only [k112]) (by linarith only [k107]) (by linarith only [k106])
                      linarith only [hT, h2, k113]
                    have k114 := comb (lT2u (iS 1) (iS 0) (iS 2) (iS 3) x10 y12 y03 (by linarith only [k102]) (by linarith only [k47]) (by linarith only [k103]) (by linarith only [k104])) (rF (iS 4) x04)
                    linarith only [hT, h2, Y2 (iS 0) (iS 3) y03, k72, k101, k104, k114]
                  have k115 := combL (lP (iS 3) (iS 1) (iS 2) x13 x23 y12 (by linarith only [k79]) (by linarith only [k80])) (rO (iS 4) (iS 3) x34 (by linarith only [k82]))
                  linarith only [h2, (b_tan6 (iS 0)).1, k20, k46, k48, k56, k82, k115]
                have k116 := comb (lZ2d (iS 2) (iS 3) (iS 1) (iS 0) x23 y12 y03 (by linarith only [k56]) (by linarith only [k21]) (by linarith only [k72])) (rF (iS 4) x34)
                rcases le_total (- 1/5 * (S 0).s - (S 1).s - (S 2).s) (-1) with k117 | k117
                swap
                · linarith only [hT, h2, tyu (iS 0) (iS 3) (t := 1/20) (by norm_num) y03, k29, k56, k72, k116, k117]
                rcases le_total (- (S 1).s - (S 3).s) (-1) with k118 | k118
                swap
                · rcases le_total (- 1/2 * (S 0).s - (S 1).s - (S 2).s) (-1) with k119 | k119
                  swap
                  · linarith only [k38, k72, k117, k119]
                  rcases le_total (- 6/5 * (S 0).s + (S 1).s) 0 with k120 | k120
                  swap
                  · linarith only [Stanley.b0 (S 1), tyd (iS 1) (iS 2) (t := 1/20) (by norm_num) y12, k38, k72, k120]
                  rcases le_total (- 1/2 * (S 0).s - (S 1).s - (S 3).s) (-1) with k121 | k121
                  swap
                  · linarith only [k38, k46, k72, k121]
                  have k122 := comb (lT1u (iS 1) (iS 0) (iS 2) (iS 3) x10 y12 y03 (by linarith only [k119]) (by linarith only [k120]) (by linarith only [k121]) (by linarith only [k118])) (rF (iS 4) x04)
                  rcases le_total (- (S 0).s - (S 2).s - (S 3).s - (S 4).s) (-2) with k123 | k123
                  swap
                  · linarith only [hT, h2, Y2 (iS 0) (iS 3) y03, Y2 (iS 1) (iS 2) y12, k116, k122, k123]
                  rcases le_total (- (S 0).s - (S 4).s) (-1) with k124 | k124
                  swap
                  · linarith only [hT, h2, Y2 (iS 0) (iS 3) y03, Y2 (iS 1) (iS 2) y12, k116, k122, k124]
                  have k125 := conf_up (iS 2) (iS 0) (iS 4) (iS 3) x20 x04 y03 (by linarith only [k123]) (by linarith only [k72]) (by linarith only [k124])
                  rcases le_total (- 1/5 * (S 0).s - (S 1).s - (S 3).s) (-1) with k126 | k126
                  swap
                  · linarith only [hT, h2, (b_tan6 (iS 0)).1, Y2 (iS 1) (iS 2) y12, k116, k122, k125, k126]
                  have k127 := comb (lT2u (iS 1) (iS 0) (iS 2) (iS 3) x10 y12 y03 (by linarith only [k117]) (by linarith only [k47]) (by linarith only [k126]) (by linarith only [k118])) (rF (iS 4) x04)
                  rcases le_total (- 29/25 * (S 0).s - (S 1).s - (S 2).s - (S 3).s) (-2) with k128 | k128
                  swap
                  · linarith only [hT, h2, tyd (iS 0) (iS 3) (t := 1/5) (by norm_num) y03, k72, k116, k125, k127, k128]
                  rcases le_total (- (S 1).s - (S 2).s - 2/5 * (S 3).s) (-1) with k129 | k129
                  swap
                  · linarith only [h2, tyd (iS 0) (iS 3) (t := 1/20) (by norm_num) y03, k48, k56, k123, k126, k127, k129]
                  rcases le_total (- 2/5 * (S 0).s - (S 1).s - (S 2).s) (-1) with k130 | k130
                  swap
                  · linarith only [h2, X3 (iS 2) (iS 4) x23 x34, tyu (iS 0) (iS 3) (t := 1/20) (by norm_num) y03, k29, k72, k124, k128, k130]
                  rcases le_total ((S 2).s - 6/5 * (S 3).s) 0 with k131 | k131
                  swap
                  · linarith only [hT, h2, Y2 (iS 1) (iS 2) y12, tyd (iS 0) (iS 3) (t := 3/10) (by norm_num) y03, k116, k125, k127, k131]
                  have k132 := corner (iS 1) (iS 2) (iS 0) (iS 3) (iS 4) y12 y03 x10 x23 x20 x04 x34 (by linarith only [k128]) (by linarith only [k72]) (by linarith only [k121]) (by linarith only [k129]) (by linarith only [k130]) (by linarith only [k120]) (by linarith only [k131]) (by linarith only [k124]) (by linarith only [k123])
                  linarith only [hT, h2, k132]
                have k133 := comb (lZ2u (iS 1) (iS 0) (iS 2) (iS 3) x10 y12 y03 (by linarith only [k117]) (by linarith only [k47]) (by linarith only [k118])) (rF (iS 4) x04)
                linarith only [hT, h2, Y2 (iS 0) (iS 3) y03, Y2 (iS 1) (iS 2) y12, k116, k133]
              have k134 := conf0 (iS 2) (iS 0) (iS 4) x20 x04 (by linarith only [k55])
              linarith only [h2, k55, k134]
            have k135 := conf0 (iS 2) (iS 3) (iS 4) x23 x34 (by linarith only [k54])
            linarith only [h2, k54, k135]
          have k136 := conf0 (iS 1) (iS 3) (iS 4) x13 x34 (by linarith only [k53])
          linarith only [h2, k53, k136]
        have k137 := comb (lSd (iS 2) (iS 3) (iS 1) (iS 0) x23 y12 y03 (by linarith only [k21]) (by linarith only [k1]) (by linarith only [k20])) (rO (iS 4) (iS 3) x34 (by linarith only [k52]))
        linarith only [h2, (b_tan6 (iS 0)).1, k1, k20, k40, k48, k52, k137]
      have k138 := combL (lP (iS 0) (iS 1) (iS 2) x10 x20 y12 (by linarith only [k30]) (by linarith only [k38])) (rO (iS 4) (iS 0) x04 (by linarith only [k51]))
      linarith only [h2, (b_tan6 (iS 0)).1, (b_tan6 (iS 3)).1, k1, k29, k46, k48, k51, k138]
    have k139 := conf0 (iS 1) (iS 0) (iS 4) x10 x04 (by linarith only [k50])
    linarith only [h2, k50, k139]
  have k140 := comb (lSu (iS 1) (iS 0) (iS 2) (iS 3) x10 y12 y03 (by linarith only [k47]) (by linarith only [k40]) (by linarith only [k46])) (rO (iS 4) (iS 0) x04 (by linarith only [k49]))
  linarith only [h2, (b_tan6 (iS 3)).1, k1, k29, k40, k46, k49, k140]

set_option maxHeartbeats 4000000 in
theorem pat8_2 {S : Fin 5 → Sq} {L : ℝ} (iS : ∀ i, (S i).In L) (h1 : 6 / 5 ≤ L) (h2 : L ≤ 4 / 3) (hz : Sz S L (2) (L + 1 / 2))
    (hT : 2 + L / 3 < (S 0).s + (S 1).s + (S 2).s + (S 3).s + (S 4).s) (x04 : XE (S 0) (S 4)) (x10 : XE (S 1) (S 0)) (x13 : XE (S 1) (S 3)) (x20 : XE (S 2) (S 0)) (x23 : XE (S 2) (S 3)) (x34 : XE (S 3) (S 4)) (y03 : YE (S 0) (S 3)) (y12 : YE (S 1) (S 2)) : False := by
  rcases le_total ((S 1).s - 1293/1000 * (S 3).s) 0 with k1 | k1
  swap
  · linarith only [hT, h2, (b_tan6 (iS 0)).1, hz.q 3, X3 (iS 1) (iS 4) x10 x04, Y2 (iS 1) (iS 2) y12, tyd (iS 0) (iS 3) (t := 3/10) (by norm_num) y03, k1]
  rcases le_total ((S 2).s - 1293/1000 * (S 3).s) 0 with k2 | k2
  swap
  · linarith only [hT, h2, (b_tan6 (iS 0)).1, hz.q 3, X3 (iS 2) (iS 4) x20 x04, Y2 (iS 1) (iS 2) y12, tyd (iS 0) (iS 3) (t := 3/10) (by norm_num) y03, k2]
  have k3 := combL (lP (iS 3) (iS 1) (iS 2) x13 x23 y12 (by linarith only [k1]) (by linarith only [k2])) (rF (iS 4) x34)
  linarith only [hT, h2, (b_tan6 (iS 0)).1, (b_tan6 (iS 3)).1, X3 (iS 1) (iS 4) x10 x04, X3 (iS 2) (iS 4) x20 x04, Y2 (iS 1) (iS 2) y12, tyd (iS 0) (iS 3) (t := 3/10) (by norm_num) y03, k3]
end Stanley
