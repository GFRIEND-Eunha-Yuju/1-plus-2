import Section4.Next431RowsValues51
import Section4.Next431Rows51_04
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
namespace Section4.Next431Rows51
open scoped BigOperators Classical
open PlainMiddleWindows PlainPsiWindowRational
open PlainFoldTableCertificate
open OrdinaryLowerParametric OrdinaryLowerNumerical
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section
open Next431MiddleSource51 Next431MiddleNumeric51

theorem bound_127_133_140 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1107/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 51 127 133 ≤ ((2808686671955427639:ℝ)/100000000000000000000)+1097405679177/w+515807072251463/w^2 := by
  have hg : 0 ≤ rowGap 140 := by norm_num [rowGap,Next431RowsValues51.gap_140,Next431Gap51.S]
  have hm := (PlainMiddleCertificate.inputs_127_133).1
  have hc := (PlainMiddleCertificate.inputs_127_133).2
  exact Next431Scaled51.row_window_bound_coeffs hlo hhi w hw hs (a:=127) (b:=133)
    (by omega) (by omega) 140 (by omega) hg ((467328672487579:ℝ)/10000000000000000) 556395
    ((2808686671955427639:ℝ)/100000000000000000000) 1097405679177 515807072251463 hm hc
    (by norm_num [rowGap,Next431RowsValues51.gap_140,Next431Gap51.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues51.row_140,Next431RowsValues51.gap_140,Next431Gap51.S])
    (by norm_num [rowMass,Next431RowsValues51.row_140])

theorem bound_127_133_142 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1107/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 51 127 133 ≤ ((2768057431326054461:ℝ)/100000000000000000000)+1410389417765/w+657212602174093/w^2 := by
  have hg : 0 ≤ rowGap 142 := by norm_num [rowGap,Next431RowsValues51.gap_142,Next431Gap51.S]
  have hm := (PlainMiddleCertificate.inputs_127_133).1
  have hc := (PlainMiddleCertificate.inputs_127_133).2
  exact Next431Scaled51.row_window_bound_coeffs hlo hhi w hw hs (a:=127) (b:=133)
    (by omega) (by omega) 142 (by omega) hg ((467328672487579:ℝ)/10000000000000000) 556395
    ((2768057431326054461:ℝ)/100000000000000000000) 1410389417765 657212602174093 hm hc
    (by norm_num [rowGap,Next431RowsValues51.gap_142,Next431Gap51.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues51.row_142,Next431RowsValues51.gap_142,Next431Gap51.S])
    (by norm_num [rowMass,Next431RowsValues51.row_142])

theorem bound_133_138_135 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1107/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 51 133 138 ≤ ((581486765160071071:ℝ)/25000000000000000000)+951913570862/w+447763728047261/w^2 := by
  have hg : 0 ≤ rowGap 135 := by norm_num [rowGap,Next431RowsValues51.gap_135,Next431Gap51.S]
  have hm := (PlainMiddleCertificate.inputs_133_138).1
  have hc := (PlainMiddleCertificate.inputs_133_138).2
  exact Next431Scaled51.row_window_bound_coeffs hlo hhi w hw hs (a:=133) (b:=138)
    (by omega) (by omega) 135 (by omega) hg ((186499224799729:ℝ)/5000000000000000) 873714
    ((581486765160071071:ℝ)/25000000000000000000) 951913570862 447763728047261 hm hc
    (by norm_num [rowGap,Next431RowsValues51.gap_135,Next431Gap51.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues51.row_135,Next431RowsValues51.gap_135,Next431Gap51.S])
    (by norm_num [rowMass,Next431RowsValues51.row_135])

theorem bound_133_138_136 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1107/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 51 133 138 ≤ ((2296644947288270777:ℝ)/100000000000000000000)+1167728777834/w+546587428980447/w^2 := by
  have hg : 0 ≤ rowGap 136 := by norm_num [rowGap,Next431RowsValues51.gap_136,Next431Gap51.S]
  have hm := (PlainMiddleCertificate.inputs_133_138).1
  have hc := (PlainMiddleCertificate.inputs_133_138).2
  exact Next431Scaled51.row_window_bound_coeffs hlo hhi w hw hs (a:=133) (b:=138)
    (by omega) (by omega) 136 (by omega) hg ((186499224799729:ℝ)/5000000000000000) 873714
    ((2296644947288270777:ℝ)/100000000000000000000) 1167728777834 546587428980447 hm hc
    (by norm_num [rowGap,Next431RowsValues51.gap_136,Next431Gap51.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues51.row_136,Next431RowsValues51.gap_136,Next431Gap51.S])
    (by norm_num [rowMass,Next431RowsValues51.row_136])

theorem bound_138_143_130 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1107/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 51 138 143 ≤ ((2307972438696166757:ℝ)/100000000000000000000)+1060609756316/w+498895018833075/w^2 := by
  have hg : 0 ≤ rowGap 130 := by norm_num [rowGap,Next431RowsValues51.gap_130,Next431Gap51.S]
  have hm := (PlainMiddleCertificate.inputs_138_143).1
  have hc := (PlainMiddleCertificate.inputs_138_143).2
  exact Next431Scaled51.row_window_bound_coeffs hlo hhi w hw hs (a:=138) (b:=143)
    (by omega) (by omega) 130 (by omega) hg ((22431689871643:ℝ)/625000000000000) 1570594
    ((2307972438696166757:ℝ)/100000000000000000000) 1060609756316 498895018833075 hm hc
    (by norm_num [rowGap,Next431RowsValues51.gap_130,Next431Gap51.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues51.row_130,Next431RowsValues51.gap_130,Next431Gap51.S])
    (by norm_num [rowMass,Next431RowsValues51.row_130])

theorem bound_138_143_131 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1107/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 51 138 143 ≤ ((2298493674157258551:ℝ)/100000000000000000000)+1131177820163/w+530063262827885/w^2 := by
  have hg : 0 ≤ rowGap 131 := by norm_num [rowGap,Next431RowsValues51.gap_131,Next431Gap51.S]
  have hm := (PlainMiddleCertificate.inputs_138_143).1
  have hc := (PlainMiddleCertificate.inputs_138_143).2
  exact Next431Scaled51.row_window_bound_coeffs hlo hhi w hw hs (a:=138) (b:=143)
    (by omega) (by omega) 131 (by omega) hg ((22431689871643:ℝ)/625000000000000) 1570594
    ((2298493674157258551:ℝ)/100000000000000000000) 1131177820163 530063262827885 hm hc
    (by norm_num [rowGap,Next431RowsValues51.gap_131,Next431Gap51.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues51.row_131,Next431RowsValues51.gap_131,Next431Gap51.S])
    (by norm_num [rowMass,Next431RowsValues51.row_131])

theorem bound_143_147_126 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1107/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 51 143 147 ≤ ((369886342202653789:ℝ)/20000000000000000000)+859614535936/w+404991431083032/w^2 := by
  have hg : 0 ≤ rowGap 126 := by norm_num [rowGap,Next431RowsValues51.gap_126,Next431Gap51.S]
  have hm := (PlainMiddleCertificate.inputs_143_147).1
  have hc := (PlainMiddleCertificate.inputs_143_147).2
  exact Next431Scaled51.row_window_bound_coeffs hlo hhi w hw hs (a:=143) (b:=147)
    (by omega) (by omega) 126 (by omega) hg ((55613359783487:ℝ)/2000000000000000) 2115765
    ((369886342202653789:ℝ)/20000000000000000000) 859614535936 404991431083032 hm hc
    (by norm_num [rowGap,Next431RowsValues51.gap_126,Next431Gap51.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues51.row_126,Next431RowsValues51.gap_126,Next431Gap51.S])
    (by norm_num [rowMass,Next431RowsValues51.row_126])

theorem bound_143_147_127 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1107/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 51 143 147 ≤ ((914756744421006953:ℝ)/50000000000000000000)+1017171418309/w+476890395650644/w^2 := by
  have hg : 0 ≤ rowGap 127 := by norm_num [rowGap,Next431RowsValues51.gap_127,Next431Gap51.S]
  have hm := (PlainMiddleCertificate.inputs_143_147).1
  have hc := (PlainMiddleCertificate.inputs_143_147).2
  exact Next431Scaled51.row_window_bound_coeffs hlo hhi w hw hs (a:=143) (b:=147)
    (by omega) (by omega) 127 (by omega) hg ((55613359783487:ℝ)/2000000000000000) 2115765
    ((914756744421006953:ℝ)/50000000000000000000) 1017171418309 476890395650644 hm hc
    (by norm_num [rowGap,Next431RowsValues51.gap_127,Next431Gap51.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues51.row_127,Next431RowsValues51.gap_127,Next431Gap51.S])
    (by norm_num [rowMass,Next431RowsValues51.row_127])

theorem bound_147_151_121 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1107/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 51 147 151 ≤ ((1860217608868781071:ℝ)/100000000000000000000)+841619422133/w+398437162776775/w^2 := by
  have hg : 0 ≤ rowGap 121 := by norm_num [rowGap,Next431RowsValues51.gap_121,Next431Gap51.S]
  have hm := (PlainMiddleCertificate.inputs_147_151).1
  have hc := (PlainMiddleCertificate.inputs_147_151).2
  exact Next431Scaled51.row_window_bound_coeffs hlo hhi w hw hs (a:=147) (b:=151)
    (by omega) (by omega) 121 (by omega) hg ((270222551900827:ℝ)/10000000000000000) 3389729
    ((1860217608868781071:ℝ)/100000000000000000000) 841619422133 398437162776775 hm hc
    (by norm_num [rowGap,Next431RowsValues51.gap_121,Next431Gap51.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues51.row_121,Next431RowsValues51.gap_121,Next431Gap51.S])
    (by norm_num [rowMass,Next431RowsValues51.row_121])

theorem bound_147_151_123 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1107/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 51 147 151 ≤ ((922442435952420143:ℝ)/50000000000000000000)+950850132399/w+446571056859019/w^2 := by
  have hg : 0 ≤ rowGap 123 := by norm_num [rowGap,Next431RowsValues51.gap_123,Next431Gap51.S]
  have hm := (PlainMiddleCertificate.inputs_147_151).1
  have hc := (PlainMiddleCertificate.inputs_147_151).2
  exact Next431Scaled51.row_window_bound_coeffs hlo hhi w hw hs (a:=147) (b:=151)
    (by omega) (by omega) 123 (by omega) hg ((270222551900827:ℝ)/10000000000000000) 3389729
    ((922442435952420143:ℝ)/50000000000000000000) 950850132399 446571056859019 hm hc
    (by norm_num [rowGap,Next431RowsValues51.gap_123,Next431Gap51.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues51.row_123,Next431RowsValues51.gap_123,Next431Gap51.S])
    (by norm_num [rowMass,Next431RowsValues51.row_123])

theorem bound_151_155_117 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1107/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 51 151 155 ≤ ((1862926392775066109:ℝ)/100000000000000000000)+909363841384/w+430496090757241/w^2 := by
  have hg : 0 ≤ rowGap 117 := by norm_num [rowGap,Next431RowsValues51.gap_117,Next431Gap51.S]
  have hm := (PlainMiddleCertificate.inputs_151_155).1
  have hc := (PlainMiddleCertificate.inputs_151_155).2
  exact Next431Scaled51.row_window_bound_coeffs hlo hhi w hw hs (a:=151) (b:=155)
    (by omega) (by omega) 117 (by omega) hg ((262852077649009:ℝ)/10000000000000000) 5435814
    ((1862926392775066109:ℝ)/100000000000000000000) 909363841384 430496090757241 hm hc
    (by norm_num [rowGap,Next431RowsValues51.gap_117,Next431Gap51.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues51.row_117,Next431RowsValues51.gap_117,Next431Gap51.S])
    (by norm_num [rowMass,Next431RowsValues51.row_117])

theorem bound_151_155_120 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1107/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 51 151 155 ≤ ((1834112801717841777:ℝ)/100000000000000000000)+1128866692272/w+528163238004853/w^2 := by
  have hg : 0 ≤ rowGap 120 := by norm_num [rowGap,Next431RowsValues51.gap_120,Next431Gap51.S]
  have hm := (PlainMiddleCertificate.inputs_151_155).1
  have hc := (PlainMiddleCertificate.inputs_151_155).2
  exact Next431Scaled51.row_window_bound_coeffs hlo hhi w hw hs (a:=151) (b:=155)
    (by omega) (by omega) 120 (by omega) hg ((262852077649009:ℝ)/10000000000000000) 5435814
    ((1834112801717841777:ℝ)/100000000000000000000) 1128866692272 528163238004853 hm hc
    (by norm_num [rowGap,Next431RowsValues51.gap_120,Next431Gap51.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues51.row_120,Next431RowsValues51.gap_120,Next431Gap51.S])
    (by norm_num [rowMass,Next431RowsValues51.row_120])

theorem bound_155_159_114 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1107/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 51 155 159 ≤ ((1867176878011818489:ℝ)/100000000000000000000)+1003961100322/w+473750559745966/w^2 := by
  have hg : 0 ≤ rowGap 114 := by norm_num [rowGap,Next431RowsValues51.gap_114,Next431Gap51.S]
  have hm := (PlainMiddleCertificate.inputs_155_159).1
  have hc := (PlainMiddleCertificate.inputs_155_159).2
  exact Next431Scaled51.row_window_bound_coeffs hlo hhi w hw hs (a:=155) (b:=159)
    (by omega) (by omega) 114 (by omega) hg ((255908912953889:ℝ)/10000000000000000) 8724413
    ((1867176878011818489:ℝ)/100000000000000000000) 1003961100322 473750559745966 hm hc
    (by norm_num [rowGap,Next431RowsValues51.gap_114,Next431Gap51.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues51.row_114,Next431RowsValues51.gap_114,Next431Gap51.S])
    (by norm_num [rowMass,Next431RowsValues51.row_114])

theorem bound_159_162_111 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1107/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 51 159 162 ≤ ((349799928999975923:ℝ)/25000000000000000000)+875223711433/w+412514981742170/w^2 := by
  have hg : 0 ≤ rowGap 111 := by norm_num [rowGap,Next431RowsValues51.gap_111,Next431Gap51.S]
  have hm := (PlainMiddleCertificate.inputs_159_162).1
  have hc := (PlainMiddleCertificate.inputs_159_162).2
  exact Next431Scaled51.row_window_bound_coeffs hlo hhi w hw hs (a:=159) (b:=162)
    (by omega) (by omega) 111 (by omega) hg ((93890710865819:ℝ)/5000000000000000) 9838693
    ((349799928999975923:ℝ)/25000000000000000000) 875223711433 412514981742170 hm hc
    (by norm_num [rowGap,Next431RowsValues51.gap_111,Next431Gap51.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues51.row_111,Next431RowsValues51.gap_111,Next431Gap51.S])
    (by norm_num [rowMass,Next431RowsValues51.row_111])

theorem bound_162_165_105 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1107/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 51 162 165 ≤ ((1449449347801619297:ℝ)/100000000000000000000)+642628689189/w+306915705239283/w^2 := by
  have hg : 0 ≤ rowGap 105 := by norm_num [rowGap,Next431RowsValues51.gap_105,Next431Gap51.S]
  have hm := (PlainMiddleCertificate.inputs_162_165).1
  have hc := (PlainMiddleCertificate.inputs_162_165).2
  exact Next431Scaled51.row_window_bound_coeffs hlo hhi w hw hs (a:=162) (b:=165)
    (by omega) (by omega) 105 (by omega) hg ((36843532081699:ℝ)/2000000000000000) 14042725
    ((1449449347801619297:ℝ)/100000000000000000000) 642628689189 306915705239283 hm hc
    (by norm_num [rowGap,Next431RowsValues51.gap_105,Next431Gap51.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues51.row_105,Next431RowsValues51.gap_105,Next431Gap51.S])
    (by norm_num [rowMass,Next431RowsValues51.row_105])
end
end Section4.Next431Rows51
