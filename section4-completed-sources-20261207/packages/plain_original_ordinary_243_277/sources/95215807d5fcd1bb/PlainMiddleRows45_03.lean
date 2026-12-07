import Section4.PlainMiddleRows45_02
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
namespace Section4.PlainMiddleRows45
open scoped BigOperators Classical
open PlainMiddleWindows PlainMiddleSource45 PlainMiddleNumeric45 PlainMiddleCertificate
open PlainPsiWindowRational PlainFoldTableCertificate PlainRows45Values
noncomputable section
theorem bound_69_70 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 61) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    PlainMiddleWindows45.windowSum N 69 70 ≤ (1823822065753987/250000000000000000:ℝ)+960348294/w+335218254041/w^2 := by
  have hg : 0 ≤ rowGap 169 := by norm_num [rowGap,PlainRows45Values.gap_169,PlainGap45.S]
  have hm : windowMass 69 70 ≤ (14325799204016254381708071:ℝ)/1000000000000000000000000000 := by
    rw [show 69 = 70-1 by omega, mass_eq_oddBin 70 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_70 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 69 70 ≤ 85 := by
    rw [show 69 = 70-1 by omega, count_eq_oddBin 70 (by omega) (by omega), PlainFiniteMass76.count_70 165 (by omega)]
    norm_num
  exact PlainMiddleScaled45.row_window_bound_coeffs hlo hhi w hw hs (a:=69) (b:=70)
    (by omega) (by omega) 169 (by omega) hg (14325799204016254381708071/1000000000000000000000000000:ℝ) 85
    (1823822065753987/250000000000000000:ℝ) 960348294 335218254041 hm hc
    (by norm_num [rowGap,PlainRows45Values.gap_169,PlainGap45.S])
    (by norm_num [rowGap,rowMass,rowMoment,PlainRows45Values.row_169,PlainRows45Values.gap_169,PlainGap45.S])
    (by norm_num [rowMass,PlainRows45Values.row_169])

theorem bound_70_71 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 61) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    PlainMiddleWindows45.windowSum N 70 71 ≤ (7138203115012857/1000000000000000000:ℝ)+987109391/w+344493174111/w^2 := by
  have hg : 0 ≤ rowGap 168 := by norm_num [rowGap,PlainRows45Values.gap_168,PlainGap45.S]
  have hm : windowMass 70 71 ≤ (875255104977173603420677:ℝ)/62500000000000000000000000 := by
    rw [show 70 = 71-1 by omega, mass_eq_oddBin 71 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_71 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 70 71 ≤ 94 := by
    rw [show 70 = 71-1 by omega, count_eq_oddBin 71 (by omega) (by omega), PlainFiniteMass76.count_71 165 (by omega)]
    norm_num
  exact PlainMiddleScaled45.row_window_bound_coeffs hlo hhi w hw hs (a:=70) (b:=71)
    (by omega) (by omega) 168 (by omega) hg (875255104977173603420677/62500000000000000000000000:ℝ) 94
    (7138203115012857/1000000000000000000:ℝ) 987109391 344493174111 hm hc
    (by norm_num [rowGap,PlainRows45Values.gap_168,PlainGap45.S])
    (by norm_num [rowGap,rowMass,rowMoment,PlainRows45Values.row_168,PlainRows45Values.gap_168,PlainGap45.S])
    (by norm_num [rowMass,PlainRows45Values.row_168])

theorem bound_71_72 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 61) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    PlainMiddleWindows45.windowSum N 71 72 ≤ (3516936934400719/500000000000000000:ℝ)+1023443735/w+357121665897/w^2 := by
  have hg : 0 ≤ rowGap 167 := by norm_num [rowGap,PlainRows45Values.gap_167,PlainGap45.S]
  have hm : windowMass 71 72 ≤ (27571337410785399302720961:ℝ)/2000000000000000000000000000 := by
    rw [show 71 = 72-1 by omega, mass_eq_oddBin 72 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_72 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 71 72 ≤ 105 := by
    rw [show 71 = 72-1 by omega, count_eq_oddBin 72 (by omega) (by omega), PlainFiniteMass76.count_72 165 (by omega)]
    norm_num
  exact PlainMiddleScaled45.row_window_bound_coeffs hlo hhi w hw hs (a:=71) (b:=72)
    (by omega) (by omega) 167 (by omega) hg (27571337410785399302720961/2000000000000000000000000000:ℝ) 105
    (3516936934400719/500000000000000000:ℝ) 1023443735 357121665897 hm hc
    (by norm_num [rowGap,PlainRows45Values.gap_167,PlainGap45.S])
    (by norm_num [rowGap,rowMass,rowMoment,PlainRows45Values.row_167,PlainRows45Values.gap_167,PlainGap45.S])
    (by norm_num [rowMass,PlainRows45Values.row_167])

theorem bound_72_73 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 61) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    PlainMiddleWindows45.windowSum N 72 73 ≤ (3518297131875123/500000000000000000:ℝ)+1072825564/w+374333375531/w^2 := by
  have hg : 0 ≤ rowGap 166 := by norm_num [rowGap,PlainRows45Values.gap_166,PlainGap45.S]
  have hm : windowMass 72 73 ≤ (27552319672216330518885459:ℝ)/2000000000000000000000000000 := by
    rw [show 72 = 73-1 by omega, mass_eq_oddBin 73 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_73 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 72 73 ≤ 119 := by
    rw [show 72 = 73-1 by omega, count_eq_oddBin 73 (by omega) (by omega), PlainFiniteMass76.count_73 165 (by omega)]
    norm_num
  exact PlainMiddleScaled45.row_window_bound_coeffs hlo hhi w hw hs (a:=72) (b:=73)
    (by omega) (by omega) 166 (by omega) hg (27552319672216330518885459/2000000000000000000000000000:ℝ) 119
    (3518297131875123/500000000000000000:ℝ) 1072825564 374333375531 hm hc
    (by norm_num [rowGap,PlainRows45Values.gap_166,PlainGap45.S])
    (by norm_num [rowGap,rowMass,rowMoment,PlainRows45Values.row_166,PlainRows45Values.gap_166,PlainGap45.S])
    (by norm_num [rowMass,PlainRows45Values.row_166])

theorem bound_73_74 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 61) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    PlainMiddleWindows45.windowSum N 73 74 ≤ (3558170987980173/500000000000000000:ℝ)+1140512728/w+397852514552/w^2 := by
  have hg : 0 ≤ rowGap 165 := by norm_num [rowGap,PlainRows45Values.gap_165,PlainGap45.S]
  have hm : windowMass 73 74 ≤ (8698314766273113900159821:ℝ)/625000000000000000000000000 := by
    rw [show 73 = 74-1 by omega, mass_eq_oddBin 74 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_74 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 73 74 ≤ 136 := by
    rw [show 73 = 74-1 by omega, count_eq_oddBin 74 (by omega) (by omega), PlainFiniteMass76.count_74 165 (by omega)]
    norm_num
  exact PlainMiddleScaled45.row_window_bound_coeffs hlo hhi w hw hs (a:=73) (b:=74)
    (by omega) (by omega) 165 (by omega) hg (8698314766273113900159821/625000000000000000000000000:ℝ) 136
    (3558170987980173/500000000000000000:ℝ) 1140512728 397852514552 hm hc
    (by norm_num [rowGap,PlainRows45Values.gap_165,PlainGap45.S])
    (by norm_num [rowGap,rowMass,rowMoment,PlainRows45Values.row_165,PlainRows45Values.gap_165,PlainGap45.S])
    (by norm_num [rowMass,PlainRows45Values.row_165])

theorem bound_74_75 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 61) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    PlainMiddleWindows45.windowSum N 74 75 ≤ (6424878967157361/1000000000000000000:ℝ)+1083103432/w+377741411173/w^2 := by
  have hg : 0 ≤ rowGap 164 := by norm_num [rowGap,PlainRows45Values.gap_164,PlainGap45.S]
  have hm : windowMass 74 75 ≤ (62753023808805889765694089:ℝ)/5000000000000000000000000000 := by
    rw [show 74 = 75-1 by omega, mass_eq_oddBin 75 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_75 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 74 75 ≤ 139 := by
    rw [show 74 = 75-1 by omega, count_eq_oddBin 75 (by omega) (by omega), PlainFiniteMass76.count_75 165 (by omega)]
    norm_num
  exact PlainMiddleScaled45.row_window_bound_coeffs hlo hhi w hw hs (a:=74) (b:=75)
    (by omega) (by omega) 164 (by omega) hg (62753023808805889765694089/5000000000000000000000000000:ℝ) 139
    (6424878967157361/1000000000000000000:ℝ) 1083103432 377741411173 hm hc
    (by norm_num [rowGap,PlainRows45Values.gap_164,PlainGap45.S])
    (by norm_num [rowGap,rowMass,rowMoment,PlainRows45Values.row_164,PlainRows45Values.gap_164,PlainGap45.S])
    (by norm_num [rowMass,PlainRows45Values.row_164])

theorem bound_75_76 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 61) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    PlainMiddleWindows45.windowSum N 75 76 ≤ (7027475220026851/1000000000000000000:ℝ)+1244439980/w+433907553539/w^2 := by
  have hg : 0 ≤ rowGap 163 := by norm_num [rowGap,PlainRows45Values.gap_163,PlainGap45.S]
  have hm : windowMass 75 76 ≤ (137111909577597479647673393:ℝ)/10000000000000000000000000000 := by
    rw [show 75 = 76-1 by omega, mass_eq_oddBin 76 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_76 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 75 76 ≤ 172 := by
    rw [show 75 = 76-1 by omega, count_eq_oddBin 76 (by omega) (by omega), PlainFiniteMass76.count_76 165 (by omega)]
    norm_num
  exact PlainMiddleScaled45.row_window_bound_coeffs hlo hhi w hw hs (a:=75) (b:=76)
    (by omega) (by omega) 163 (by omega) hg (137111909577597479647673393/10000000000000000000000000000:ℝ) 172
    (7027475220026851/1000000000000000000:ℝ) 1244439980 433907553539 hm hc
    (by norm_num [rowGap,PlainRows45Values.gap_163,PlainGap45.S])
    (by norm_num [rowGap,rowMass,rowMoment,PlainRows45Values.row_163,PlainRows45Values.gap_163,PlainGap45.S])
    (by norm_num [rowMass,PlainRows45Values.row_163])

theorem bound_76_91 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 61) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    PlainMiddleWindows45.windowSum N 76 91 ≤ (99859843993517127/1000000000000000000:ℝ)+28468769246/w+9653089297321/w^2 := by
  have hg : 0 ≤ rowGap 153 := by norm_num [rowGap,PlainRows45Values.gap_153,PlainGap45.S]
  have hm := (inputs_76_91).1
  have hc := (inputs_76_91).2
  exact PlainMiddleScaled45.row_window_bound_coeffs hlo hhi w hw hs (a:=76) (b:=91)
    (by omega) (by omega) 153 (by omega) hg (383670146024837/2000000000000000:ℝ) 7970
    (99859843993517127/1000000000000000000:ℝ) 28468769246 9653089297321 hm hc
    (by norm_num [rowGap,PlainRows45Values.gap_153,PlainGap45.S])
    (by norm_num [rowGap,rowMass,rowMoment,PlainRows45Values.row_153,PlainRows45Values.gap_153,PlainGap45.S])
    (by norm_num [rowMass,PlainRows45Values.row_153])

theorem bound_91_103 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 61) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    PlainMiddleWindows45.windowSum N 91 103 ≤ (2779023294643641/40000000000000000:ℝ)+36973705989/w+12570383333271/w^2 := by
  have hg : 0 ≤ rowGap 140 := by norm_num [rowGap,PlainRows45Values.gap_140,PlainGap45.S]
  have hm := (inputs_91_103).1
  have hc := (inputs_91_103).2
  exact PlainMiddleScaled45.row_window_bound_coeffs hlo hhi w hw hs (a:=91) (b:=103)
    (by omega) (by omega) 140 (by omega) hg (1287556022383173/10000000000000000:ℝ) 27164
    (2779023294643641/40000000000000000:ℝ) 36973705989 12570383333271 hm hc
    (by norm_num [rowGap,PlainRows45Values.gap_140,PlainGap45.S])
    (by norm_num [rowGap,rowMass,rowMoment,PlainRows45Values.row_140,PlainRows45Values.gap_140,PlainGap45.S])
    (by norm_num [rowMass,PlainRows45Values.row_140])

theorem bound_103_112 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 61) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    PlainMiddleWindows45.windowSum N 103 112 ≤ (49110686434285651/1000000000000000000:ℝ)+35730842271/w+12151008891992/w^2 := by
  have hg : 0 ≤ rowGap 131 := by norm_num [rowGap,PlainRows45Values.gap_131,PlainGap45.S]
  have hm := (inputs_103_112).1
  have hc := (inputs_103_112).2
  exact PlainMiddleScaled45.row_window_bound_coeffs hlo hhi w hw hs (a:=103) (b:=112)
    (by omega) (by omega) 131 (by omega) hg (43053486995003/500000000000000:ℝ) 64072
    (49110686434285651/1000000000000000000:ℝ) 35730842271 12151008891992 hm hc
    (by norm_num [rowGap,PlainRows45Values.gap_131,PlainGap45.S])
    (by norm_num [rowGap,rowMass,rowMoment,PlainRows45Values.row_131,PlainRows45Values.gap_131,PlainGap45.S])
    (by norm_num [rowMass,PlainRows45Values.row_131])

theorem bound_112_120 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 61) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    PlainMiddleWindows45.windowSum N 112 120 ≤ (42797115034960777/1000000000000000000:ℝ)+32434751964/w+11057941585534/w^2 := by
  have hg : 0 ≤ rowGap 123 := by norm_num [rowGap,PlainRows45Values.gap_123,PlainGap45.S]
  have hm := (inputs_112_120).1
  have hc := (inputs_112_120).2
  exact PlainMiddleScaled45.row_window_bound_coeffs hlo hhi w hw hs (a:=112) (b:=120)
    (by omega) (by omega) 123 (by omega) hg (351915912901333/5000000000000000:ℝ) 149379
    (42797115034960777/1000000000000000000:ℝ) 32434751964 11057941585534 hm hc
    (by norm_num [rowGap,PlainRows45Values.gap_123,PlainGap45.S])
    (by norm_num [rowGap,rowMass,rowMoment,PlainRows45Values.row_123,PlainRows45Values.gap_123,PlainGap45.S])
    (by norm_num [rowMass,PlainRows45Values.row_123])

theorem bound_120_127 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 61) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    PlainMiddleWindows45.windowSum N 120 127 ≤ (7481659684272871/200000000000000000:ℝ)+27267971089/w+9391543773230/w^2 := by
  have hg : 0 ≤ rowGap 114 := by norm_num [rowGap,PlainRows45Values.gap_114,PlainGap45.S]
  have hm := (inputs_120_127).1
  have hc := (inputs_120_127).2
  exact PlainMiddleScaled45.row_window_bound_coeffs hlo hhi w hw hs (a:=120) (b:=127)
    (by omega) (by omega) 114 (by omega) hg (575637399200687/10000000000000000:ℝ) 307832
    (7481659684272871/200000000000000000:ℝ) 27267971089 9391543773230 hm hc
    (by norm_num [rowGap,PlainRows45Values.gap_114,PlainGap45.S])
    (by norm_num [rowGap,rowMass,rowMoment,PlainRows45Values.row_114,PlainRows45Values.gap_114,PlainGap45.S])
    (by norm_num [rowMass,PlainRows45Values.row_114])

end
end Section4.PlainMiddleRows45
