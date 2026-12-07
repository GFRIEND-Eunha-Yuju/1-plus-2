import Section4.PlainMiddleRows45_03
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
namespace Section4.PlainMiddleRows45
open scoped BigOperators Classical
open PlainMiddleWindows PlainMiddleSource45 PlainMiddleNumeric45 PlainMiddleCertificate
open PlainPsiWindowRational PlainFoldTableCertificate PlainRows45Values
noncomputable section
theorem bound_127_133 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 61) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    PlainMiddleWindows45.windowSum N 127 133 ≤ (1268603272836263/40000000000000000:ℝ)+29203562542/w+10028982990691/w^2 := by
  have hg : 0 ≤ rowGap 108 := by norm_num [rowGap,PlainRows45Values.gap_108,PlainGap45.S]
  have hm := (inputs_127_133).1
  have hc := (inputs_127_133).2
  exact PlainMiddleScaled45.row_window_bound_coeffs hlo hhi w hw hs (a:=127) (b:=133)
    (by omega) (by omega) 108 (by omega) hg (467328672487579/10000000000000000:ℝ) 556395
    (1268603272836263/40000000000000000:ℝ) 29203562542 10028982990691 hm hc
    (by norm_num [rowGap,PlainRows45Values.gap_108,PlainGap45.S])
    (by norm_num [rowGap,rowMass,rowMoment,PlainRows45Values.row_108,PlainRows45Values.gap_108,PlainGap45.S])
    (by norm_num [rowMass,PlainRows45Values.row_108])

theorem bound_133_138 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 61) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    PlainMiddleWindows45.windowSum N 133 138 ≤ (26630116513858153/1000000000000000000:ℝ)+25123274612/w+8668809638233/w^2 := by
  have hg : 0 ≤ rowGap 102 := by norm_num [rowGap,PlainRows45Values.gap_102,PlainGap45.S]
  have hm := (inputs_133_138).1
  have hc := (inputs_133_138).2
  exact PlainMiddleScaled45.row_window_bound_coeffs hlo hhi w hw hs (a:=133) (b:=138)
    (by omega) (by omega) 102 (by omega) hg (186499224799729/5000000000000000:ℝ) 873714
    (26630116513858153/1000000000000000000:ℝ) 25123274612 8668809638233 hm hc
    (by norm_num [rowGap,PlainRows45Values.gap_102,PlainGap45.S])
    (by norm_num [rowGap,rowMass,rowMoment,PlainRows45Values.row_102,PlainRows45Values.gap_102,PlainGap45.S])
    (by norm_num [rowMass,PlainRows45Values.row_102])

theorem bound_138_143 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 61) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    PlainMiddleWindows45.windowSum N 138 143 ≤ (26981690953995083/1000000000000000000:ℝ)+25054832135/w+8704340664438/w^2 := by
  have hg : 0 ≤ rowGap 96 := by norm_num [rowGap,PlainRows45Values.gap_96,PlainGap45.S]
  have hm := (inputs_138_143).1
  have hc := (inputs_138_143).2
  exact PlainMiddleScaled45.row_window_bound_coeffs hlo hhi w hw hs (a:=138) (b:=143)
    (by omega) (by omega) 96 (by omega) hg (22431689871643/625000000000000:ℝ) 1570594
    (26981690953995083/1000000000000000000:ℝ) 25054832135 8704340664438 hm hc
    (by norm_num [rowGap,PlainRows45Values.gap_96,PlainGap45.S])
    (by norm_num [rowGap,rowMass,rowMoment,PlainRows45Values.row_96,PlainRows45Values.gap_96,PlainGap45.S])
    (by norm_num [rowMass,PlainRows45Values.row_96])

theorem bound_143_147 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 61) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    PlainMiddleWindows45.windowSum N 143 147 ≤ (2164022815409063/100000000000000000:ℝ)+22963006703/w+7960352987100/w^2 := by
  have hg : 0 ≤ rowGap 93 := by norm_num [rowGap,PlainRows45Values.gap_93,PlainGap45.S]
  have hm := (inputs_143_147).1
  have hc := (inputs_143_147).2
  exact PlainMiddleScaled45.row_window_bound_coeffs hlo hhi w hw hs (a:=143) (b:=147)
    (by omega) (by omega) 93 (by omega) hg (55613359783487/2000000000000000:ℝ) 2115765
    (2164022815409063/100000000000000000:ℝ) 22963006703 7960352987100 hm hc
    (by norm_num [rowGap,PlainRows45Values.gap_93,PlainGap45.S])
    (by norm_num [rowGap,rowMass,rowMoment,PlainRows45Values.row_93,PlainRows45Values.gap_93,PlainGap45.S])
    (by norm_num [rowMass,PlainRows45Values.row_93])

theorem bound_147_151 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 61) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    PlainMiddleWindows45.windowSum N 147 151 ≤ (21559014428366337/1000000000000000000:ℝ)+28297441386/w+9772527976538/w^2 := by
  have hg : 0 ≤ rowGap 90 := by norm_num [rowGap,PlainRows45Values.gap_90,PlainGap45.S]
  have hm := (inputs_147_151).1
  have hc := (inputs_147_151).2
  exact PlainMiddleScaled45.row_window_bound_coeffs hlo hhi w hw hs (a:=147) (b:=151)
    (by omega) (by omega) 90 (by omega) hg (270222551900827/10000000000000000:ℝ) 3389729
    (21559014428366337/1000000000000000000:ℝ) 28297441386 9772527976538 hm hc
    (by norm_num [rowGap,PlainRows45Values.gap_90,PlainGap45.S])
    (by norm_num [rowGap,rowMass,rowMoment,PlainRows45Values.row_90,PlainRows45Values.gap_90,PlainGap45.S])
    (by norm_num [rowMass,PlainRows45Values.row_90])

theorem bound_151_155 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 61) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    PlainMiddleWindows45.windowSum N 151 155 ≤ (22235199824714391/1000000000000000000:ℝ)+25674206291/w+8984528560677/w^2 := by
  have hg : 0 ≤ rowGap 84 := by norm_num [rowGap,PlainRows45Values.gap_84,PlainGap45.S]
  have hm := (inputs_151_155).1
  have hc := (inputs_151_155).2
  exact PlainMiddleScaled45.row_window_bound_coeffs hlo hhi w hw hs (a:=151) (b:=155)
    (by omega) (by omega) 84 (by omega) hg (262852077649009/10000000000000000:ℝ) 5435814
    (22235199824714391/1000000000000000000:ℝ) 25674206291 8984528560677 hm hc
    (by norm_num [rowGap,PlainRows45Values.gap_84,PlainGap45.S])
    (by norm_num [rowGap,rowMass,rowMoment,PlainRows45Values.row_84,PlainRows45Values.gap_84,PlainGap45.S])
    (by norm_num [rowMass,PlainRows45Values.row_84])

theorem bound_155_159 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 61) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    PlainMiddleWindows45.windowSum N 155 159 ≤ (11219319367980633/500000000000000000:ℝ)+29903781108/w+10474033083598/w^2 := by
  have hg : 0 ≤ rowGap 81 := by norm_num [rowGap,PlainRows45Values.gap_81,PlainGap45.S]
  have hm := (inputs_155_159).1
  have hc := (inputs_155_159).2
  exact PlainMiddleScaled45.row_window_bound_coeffs hlo hhi w hw hs (a:=155) (b:=159)
    (by omega) (by omega) 81 (by omega) hg (255908912953889/10000000000000000:ℝ) 8724413
    (11219319367980633/500000000000000000:ℝ) 29903781108 10474033083598 hm hc
    (by norm_num [rowGap,PlainRows45Values.gap_81,PlainGap45.S])
    (by norm_num [rowGap,rowMass,rowMoment,PlainRows45Values.row_81,PlainRows45Values.gap_81,PlainGap45.S])
    (by norm_num [rowMass,PlainRows45Values.row_81])

theorem bound_159_162 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 61) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    PlainMiddleWindows45.windowSum N 159 162 ≤ (8590074640153739/500000000000000000:ℝ)+23540218561/w+8326931733934/w^2 := by
  have hg : 0 ≤ rowGap 77 := by norm_num [rowGap,PlainRows45Values.gap_77,PlainGap45.S]
  have hm := (inputs_159_162).1
  have hc := (inputs_159_162).2
  exact PlainMiddleScaled45.row_window_bound_coeffs hlo hhi w hw hs (a:=159) (b:=162)
    (by omega) (by omega) 77 (by omega) hg (93890710865819/5000000000000000:ℝ) 9838693
    (8590074640153739/500000000000000000:ℝ) 23540218561 8326931733934 hm hc
    (by norm_num [rowGap,PlainRows45Values.gap_77,PlainGap45.S])
    (by norm_num [rowGap,rowMass,rowMoment,PlainRows45Values.row_77,PlainRows45Values.gap_77,PlainGap45.S])
    (by norm_num [rowMass,PlainRows45Values.row_77])

theorem bound_162_165 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 61) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    PlainMiddleWindows45.windowSum N 162 165 ≤ (177881964612611/10000000000000000:ℝ)+22161241646/w+7975768505990/w^2 := by
  have hg : 0 ≤ rowGap 72 := by norm_num [rowGap,PlainRows45Values.gap_72,PlainGap45.S]
  have hm := (inputs_162_165).1
  have hc := (inputs_162_165).2
  exact PlainMiddleScaled45.row_window_bound_coeffs hlo hhi w hw hs (a:=162) (b:=165)
    (by omega) (by omega) 72 (by omega) hg (36843532081699/2000000000000000:ℝ) 14042725
    (177881964612611/10000000000000000:ℝ) 22161241646 7975768505990 hm hc
    (by norm_num [rowGap,PlainRows45Values.gap_72,PlainGap45.S])
    (by norm_num [rowGap,rowMass,rowMoment,PlainRows45Values.row_72,PlainRows45Values.gap_72,PlainGap45.S])
    (by norm_num [rowMass,PlainRows45Values.row_72])

theorem bound_165_166 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 61) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    PlainMiddleWindows45.windowSum N 165 166 ≤ (6182431020196793/1000000000000000000:ℝ)+5855141037/w+2184320009078/w^2 := by
  have hg : 0 ≤ rowGap 69 := by norm_num [rowGap,PlainRows45Values.gap_69,PlainGap45.S]
  have hm := PlainMiddle166Inputs.inputs_165_166.1
  have hc := PlainMiddle166Inputs.inputs_165_166.2
  exact PlainMiddleScaled45.row_window_bound_coeffs hlo hhi w hw hs (a:=165) (b:=166)
    (by omega) (by omega) 69 (by omega) hg (2439683106777/400000000000000:ℝ) 5903082
    (6182431020196793/1000000000000000000:ℝ) 5855141037 2184320009078 hm hc
    (by norm_num [rowGap,PlainRows45Values.gap_69,PlainGap45.S])
    (by norm_num [rowGap,rowMass,rowMoment,PlainRows45Values.row_69,PlainRows45Values.gap_69,PlainGap45.S])
    (by norm_num [rowMass,PlainRows45Values.row_69])

theorem bound_166_167 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 61) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    PlainMiddleWindows45.windowSum N 166 167 ≤ (383904845742651/62500000000000000:ℝ)+6625216370/w+2459190458275/w^2 := by
  have hg : 0 ≤ rowGap 69 := by norm_num [rowGap,PlainRows45Values.gap_69,PlainGap45.S]
  have hm := PlainMiddle167Inputs.inputs_166_167.1
  have hc := PlainMiddle167Inputs.inputs_166_167.2
  exact PlainMiddleScaled45.row_window_bound_coeffs hlo hhi w hw hs (a:=166) (b:=167)
    (by omega) (by omega) 69 (by omega) hg (12119584205093/2000000000000000:ℝ) 6645914
    (383904845742651/62500000000000000:ℝ) 6625216370 2459190458275 hm hc
    (by norm_num [rowGap,PlainRows45Values.gap_69,PlainGap45.S])
    (by norm_num [rowGap,rowMass,rowMoment,PlainRows45Values.row_69,PlainRows45Values.gap_69,PlainGap45.S])
    (by norm_num [rowMass,PlainRows45Values.row_69])

end
end Section4.PlainMiddleRows45
