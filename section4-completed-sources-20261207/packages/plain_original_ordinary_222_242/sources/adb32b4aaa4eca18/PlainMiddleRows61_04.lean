import Section4.PlainMiddle167Inputs
import Section4.PlainMiddleRows61_03
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
namespace Section4.PlainMiddleScaledRows61
open scoped BigOperators Classical
open PlainMiddleWindows PlainMiddleNumeric PlainMiddleSource PlainMiddleCertificate
open PlainPsiWindowRational PlainFoldTableCertificate
noncomputable section

/-- Frozen finite row k=111, same exact prime window. -/
theorem bound_120_127 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 61)
    (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    windowSum N 120 127 ≤ ((4666880827691309:ℝ)/125000000000000000)+20320564175/w+(11/10)*6600047539172/w^2 := by
  have hg : 0 ≤ rowGap 111 := by norm_num [rowGap,gap_111,PlainPrimeBins44.sourceScale]
  have hm := (inputs_120_127).1
  have hc := (inputs_120_127).2
  exact PlainMiddleScaled61.row_window_bound_coeffs hlo hhi w hw hs (a:=120) (b:=127)
    (by omega) (by omega) 111 (by omega) hg ((575637399200687:ℝ)/10000000000000000) 307832
    ((4666880827691309:ℝ)/125000000000000000) 20320564175 6600047539172 hm hc
    (by norm_num [rowGap,gap_111,PlainPrimeBins44.sourceScale])
    (by norm_num [rowGap,rowMass,rowMoment,row_111,gap_111,PlainPrimeBins44.sourceScale])
    (by norm_num [rowMass,row_111])

/-- Frozen finite row k=105, same exact prime window. -/
theorem bound_127_133 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 61)
    (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    windowSum N 127 133 ≤ ((32007701623098769:ℝ)/1000000000000000000)+19140738614/w+(11/10)*6216758910527/w^2 := by
  have hg : 0 ≤ rowGap 105 := by norm_num [rowGap,gap_105,PlainPrimeBins44.sourceScale]
  have hm := (inputs_127_133).1
  have hc := (inputs_127_133).2
  exact PlainMiddleScaled61.row_window_bound_coeffs hlo hhi w hw hs (a:=127) (b:=133)
    (by omega) (by omega) 105 (by omega) hg ((467328672487579:ℝ)/10000000000000000) 556395
    ((32007701623098769:ℝ)/1000000000000000000) 19140738614 6216758910527 hm hc
    (by norm_num [rowGap,gap_105,PlainPrimeBins44.sourceScale])
    (by norm_num [rowGap,rowMass,rowMoment,row_105,gap_105,PlainPrimeBins44.sourceScale])
    (by norm_num [rowMass,row_105])

/-- Frozen finite row k=98, same exact prime window. -/
theorem bound_133_138 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 61)
    (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    windowSum N 133 138 ≤ ((1076672809677981:ℝ)/40000000000000000)+16370974195/w+(11/10)*5368580344092/w^2 := by
  have hg : 0 ≤ rowGap 98 := by norm_num [rowGap,gap_98,PlainPrimeBins44.sourceScale]
  have hm := (inputs_133_138).1
  have hc := (inputs_133_138).2
  exact PlainMiddleScaled61.row_window_bound_coeffs hlo hhi w hw hs (a:=133) (b:=138)
    (by omega) (by omega) 98 (by omega) hg ((186499224799729:ℝ)/5000000000000000) 873714
    ((1076672809677981:ℝ)/40000000000000000) 16370974195 5368580344092 hm hc
    (by norm_num [rowGap,gap_98,PlainPrimeBins44.sourceScale])
    (by norm_num [rowGap,rowMass,rowMoment,row_98,gap_98,PlainPrimeBins44.sourceScale])
    (by norm_num [rowMass,row_98])

/-- Frozen finite row k=93, same exact prime window. -/
theorem bound_138_143 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 61)
    (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    windowSum N 138 143 ≤ ((13648679378993499:ℝ)/500000000000000000)+16345682176/w+(11/10)*5377406822587/w^2 := by
  have hg : 0 ≤ rowGap 93 := by norm_num [rowGap,gap_93,PlainPrimeBins44.sourceScale]
  have hm := (inputs_138_143).1
  have hc := (inputs_138_143).2
  exact PlainMiddleScaled61.row_window_bound_coeffs hlo hhi w hw hs (a:=138) (b:=143)
    (by omega) (by omega) 93 (by omega) hg ((22431689871643:ℝ)/625000000000000) 1570594
    ((13648679378993499:ℝ)/500000000000000000) 16345682176 5377406822587 hm hc
    (by norm_num [rowGap,gap_93,PlainPrimeBins44.sourceScale])
    (by norm_num [rowGap,rowMass,rowMoment,row_93,gap_93,PlainPrimeBins44.sourceScale])
    (by norm_num [rowMass,row_93])

/-- Frozen finite row k=90, same exact prime window. -/
theorem bound_143_147 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 61)
    (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    windowSum N 143 147 ≤ ((21681229778486163:ℝ)/1000000000000000000)+16938512071/w+(11/10)*5550299050907/w^2 := by
  have hg : 0 ≤ rowGap 90 := by norm_num [rowGap,gap_90,PlainPrimeBins44.sourceScale]
  have hm := (inputs_143_147).1
  have hc := (inputs_143_147).2
  exact PlainMiddleScaled61.row_window_bound_coeffs hlo hhi w hw hs (a:=143) (b:=147)
    (by omega) (by omega) 90 (by omega) hg ((55613359783487:ℝ)/2000000000000000) 2115765
    ((21681229778486163:ℝ)/1000000000000000000) 16938512071 5550299050907 hm hc
    (by norm_num [rowGap,gap_90,PlainPrimeBins44.sourceScale])
    (by norm_num [rowGap,rowMass,rowMoment,row_90,gap_90,PlainPrimeBins44.sourceScale])
    (by norm_num [rowMass,row_90])

/-- Frozen finite row k=84, same exact prime window. -/
theorem bound_147_151 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 61)
    (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    windowSum N 147 151 ≤ ((22339944111445881:ℝ)/1000000000000000000)+15351641775/w+(11/10)*5096648701632/w^2 := by
  have hg : 0 ≤ rowGap 84 := by norm_num [rowGap,gap_84,PlainPrimeBins44.sourceScale]
  have hm := (inputs_147_151).1
  have hc := (inputs_147_151).2
  exact PlainMiddleScaled61.row_window_bound_coeffs hlo hhi w hw hs (a:=147) (b:=151)
    (by omega) (by omega) 84 (by omega) hg ((270222551900827:ℝ)/10000000000000000) 3389729
    ((22339944111445881:ℝ)/1000000000000000000) 15351641775 5096648701632 hm hc
    (by norm_num [rowGap,gap_84,PlainPrimeBins44.sourceScale])
    (by norm_num [rowGap,rowMass,rowMoment,row_84,gap_84,PlainPrimeBins44.sourceScale])
    (by norm_num [rowMass,row_84])

/-- Frozen finite row k=81, same exact prime window. -/
theorem bound_151_155 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 61)
    (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    windowSum N 151 155 ≤ ((4504902168946231:ℝ)/200000000000000000)+17866772186/w+(11/10)*5935087385283/w^2 := by
  have hg : 0 ≤ rowGap 81 := by norm_num [rowGap,gap_81,PlainPrimeBins44.sourceScale]
  have hm := (inputs_151_155).1
  have hc := (inputs_151_155).2
  exact PlainMiddleScaled61.row_window_bound_coeffs hlo hhi w hw hs (a:=151) (b:=155)
    (by omega) (by omega) 81 (by omega) hg ((262852077649009:ℝ)/10000000000000000) 5435814
    ((4504902168946231:ℝ)/200000000000000000) 17866772186 5935087385283 hm hc
    (by norm_num [rowGap,gap_81,PlainPrimeBins44.sourceScale])
    (by norm_num [rowGap,rowMass,rowMoment,row_81,gap_81,PlainPrimeBins44.sourceScale])
    (by norm_num [rowMass,row_81])

/-- Frozen finite row k=77, same exact prime window. -/
theorem bound_155_159 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 61)
    (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    windowSum N 155 159 ≤ ((4576409163288837:ℝ)/200000000000000000)+20117095983/w+(11/10)*6712884787943/w^2 := by
  have hg : 0 ≤ rowGap 77 := by norm_num [rowGap,gap_77,PlainPrimeBins44.sourceScale]
  have hm := (inputs_155_159).1
  have hc := (inputs_155_159).2
  exact PlainMiddleScaled61.row_window_bound_coeffs hlo hhi w hw hs (a:=155) (b:=159)
    (by omega) (by omega) 77 (by omega) hg ((255908912953889:ℝ)/10000000000000000) 8724413
    ((4576409163288837:ℝ)/200000000000000000) 20117095983 6712884787943 hm hc
    (by norm_num [rowGap,gap_77,PlainPrimeBins44.sourceScale])
    (by norm_num [rowGap,rowMass,rowMoment,row_77,gap_77,PlainPrimeBins44.sourceScale])
    (by norm_num [rowMass,row_77])

/-- Frozen finite row k=72, same exact prime window. -/
theorem bound_159_162 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 61)
    (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    windowSum N 159 162 ≤ ((3544223862096923:ℝ)/200000000000000000)+14962497224/w+(11/10)*5077137929515/w^2 := by
  have hg : 0 ≤ rowGap 72 := by norm_num [rowGap,gap_72,PlainPrimeBins44.sourceScale]
  have hm := (inputs_159_162).1
  have hc := (inputs_159_162).2
  exact PlainMiddleScaled61.row_window_bound_coeffs hlo hhi w hw hs (a:=159) (b:=162)
    (by omega) (by omega) 72 (by omega) hg ((93890710865819:ℝ)/5000000000000000) 9838693
    ((3544223862096923:ℝ)/200000000000000000) 14962497224 5077137929515 hm hc
    (by norm_num [rowGap,gap_72,PlainPrimeBins44.sourceScale])
    (by norm_num [rowGap,rowMass,rowMoment,row_72,gap_72,PlainPrimeBins44.sourceScale])
    (by norm_num [rowMass,row_72])

/-- Frozen finite row k=69, same exact prime window. -/
theorem bound_162_165 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 61)
    (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    windowSum N 162 165 ≤ ((570305228573627:ℝ)/31250000000000000)+13556921655/w+(11/10)*4716479717187/w^2 := by
  have hg : 0 ≤ rowGap 69 := by norm_num [rowGap,gap_69,PlainPrimeBins44.sourceScale]
  have hm := (inputs_162_165).1
  have hc := (inputs_162_165).2
  exact PlainMiddleScaled61.row_window_bound_coeffs hlo hhi w hw hs (a:=162) (b:=165)
    (by omega) (by omega) 69 (by omega) hg ((36843532081699:ℝ)/2000000000000000) 14042725
    ((570305228573627:ℝ)/31250000000000000) 13556921655 4716479717187 hm hc
    (by norm_num [rowGap,gap_69,PlainPrimeBins44.sourceScale])
    (by norm_num [rowGap,rowMass,rowMoment,row_69,gap_69,PlainPrimeBins44.sourceScale])
    (by norm_num [rowMass,row_69])


theorem bound_165_166 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 61)
    (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    windowSum N 165 166 ≤ ((377641326236687:ℝ)/62500000000000000)+5727780714/w+(11/10)*1982646994931/w^2 := by
  have hg : 0 ≤ rowGap 69 := by norm_num [rowGap,gap_69,PlainPrimeBins44.sourceScale]
  exact PlainMiddleScaled61.row_window_bound_coeffs hlo hhi w hw hs (a:=165) (b:=166)
    (by omega) (by omega) 69 (by omega) hg ((2439683106777:ℝ)/400000000000000) 5903082
    ((377641326236687:ℝ)/62500000000000000) 5727780714 1982646994931 PlainMiddle166Inputs.inputs_165_166.1 PlainMiddle166Inputs.inputs_165_166.2
    (by norm_num [rowGap,gap_69,PlainPrimeBins44.sourceScale])
    (by norm_num [rowGap,rowMass,rowMoment,row_69,gap_69,PlainPrimeBins44.sourceScale])
    (by norm_num [rowMass,row_69])

theorem bound_166_167 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 61)
    (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    windowSum N 166 167 ≤ ((1500803392025741:ℝ)/250000000000000000)+6481105461/w+(11/10)*2232139316491/w^2 := by
  have hg : 0 ≤ rowGap 69 := by norm_num [rowGap,gap_69,PlainPrimeBins44.sourceScale]
  exact PlainMiddleScaled61.row_window_bound_coeffs hlo hhi w hw hs (a:=166) (b:=167)
    (by omega) (by omega) 69 (by omega) hg ((12119584205093:ℝ)/2000000000000000) 6645914
    ((1500803392025741:ℝ)/250000000000000000) 6481105461 2232139316491 PlainMiddle167Inputs.inputs_166_167.1 PlainMiddle167Inputs.inputs_166_167.2
    (by norm_num [rowGap,gap_69,PlainPrimeBins44.sourceScale])
    (by norm_num [rowGap,rowMass,rowMoment,row_69,gap_69,PlainPrimeBins44.sourceScale])
    (by norm_num [rowMass,row_69])
end
end Section4.PlainMiddleScaledRows61
