import Section4.Next431RowsValues52
import Section4.Next431Rows52_04
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
namespace Section4.Next431Rows52
open scoped BigOperators Classical
open PlainMiddleWindows PlainPsiWindowRational
open PlainFoldTableCertificate
open OrdinaryLowerParametric OrdinaryLowerNumerical
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section
open Next431MiddleSource52 Next431MiddleNumeric52

theorem bound_133_138_139 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1129/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 52 133 138 ≤ ((2306729171555794123:ℝ)/100000000000000000000)+1673657262390/w+853482569427574/w^2 := by
  have hg : 0 ≤ rowGap 139 := by norm_num [rowGap,Next431RowsValues52.gap_139,Next431Gap52.S]
  have hm := (PlainMiddleCertificate.inputs_133_138).1
  have hc := (PlainMiddleCertificate.inputs_133_138).2
  exact Next431Scaled52.row_window_bound_coeffs hlo hhi w hw hs (a:=133) (b:=138)
    (by omega) (by omega) 139 (by omega) hg ((186499224799729:ℝ)/5000000000000000) 873714
    ((2306729171555794123:ℝ)/100000000000000000000) 1673657262390 853482569427574 hm hc
    (by norm_num [rowGap,Next431RowsValues52.gap_139,Next431Gap52.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues52.row_139,Next431RowsValues52.gap_139,Next431Gap52.S])
    (by norm_num [rowMass,Next431RowsValues52.row_139])

theorem bound_133_138_142 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1129/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 52 133 138 ≤ ((2263738849706670567:ℝ)/100000000000000000000)+2316557913231/w+1166677589539689/w^2 := by
  have hg : 0 ≤ rowGap 142 := by norm_num [rowGap,Next431RowsValues52.gap_142,Next431Gap52.S]
  have hm := (PlainMiddleCertificate.inputs_133_138).1
  have hc := (PlainMiddleCertificate.inputs_133_138).2
  exact Next431Scaled52.row_window_bound_coeffs hlo hhi w hw hs (a:=133) (b:=138)
    (by omega) (by omega) 142 (by omega) hg ((186499224799729:ℝ)/5000000000000000) 873714
    ((2263738849706670567:ℝ)/100000000000000000000) 2316557913231 1166677589539689 hm hc
    (by norm_num [rowGap,Next431RowsValues52.gap_142,Next431Gap52.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues52.row_142,Next431RowsValues52.gap_142,Next431Gap52.S])
    (by norm_num [rowMass,Next431RowsValues52.row_142])

theorem bound_138_143_134 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1129/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 52 138 143 ≤ ((2302515139285532363:ℝ)/100000000000000000000)+1669776591866/w+852062710882204/w^2 := by
  have hg : 0 ≤ rowGap 134 := by norm_num [rowGap,Next431RowsValues52.gap_134,Next431Gap52.S]
  have hm := (PlainMiddleCertificate.inputs_138_143).1
  have hc := (PlainMiddleCertificate.inputs_138_143).2
  exact Next431Scaled52.row_window_bound_coeffs hlo hhi w hw hs (a:=138) (b:=143)
    (by omega) (by omega) 134 (by omega) hg ((22431689871643:ℝ)/625000000000000) 1570594
    ((2302515139285532363:ℝ)/100000000000000000000) 1669776591866 852062710882204 hm hc
    (by norm_num [rowGap,Next431RowsValues52.gap_134,Next431Gap52.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues52.row_134,Next431RowsValues52.gap_134,Next431Gap52.S])
    (by norm_num [rowMass,Next431RowsValues52.row_134])

theorem bound_138_143_136 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1129/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 52 138 143 ≤ ((283036016927968037:ℝ)/12500000000000000000)+2195809533285/w+1110744127747957/w^2 := by
  have hg : 0 ≤ rowGap 136 := by norm_num [rowGap,Next431RowsValues52.gap_136,Next431Gap52.S]
  have hm := (PlainMiddleCertificate.inputs_138_143).1
  have hc := (PlainMiddleCertificate.inputs_138_143).2
  exact Next431Scaled52.row_window_bound_coeffs hlo hhi w hw hs (a:=138) (b:=143)
    (by omega) (by omega) 136 (by omega) hg ((22431689871643:ℝ)/625000000000000) 1570594
    ((283036016927968037:ℝ)/12500000000000000000) 2195809533285 1110744127747957 hm hc
    (by norm_num [rowGap,Next431RowsValues52.gap_136,Next431Gap52.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues52.row_136,Next431RowsValues52.gap_136,Next431Gap52.S])
    (by norm_num [rowMass,Next431RowsValues52.row_136])

theorem bound_143_147_130 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1129/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 52 143 147 ≤ ((229016434390750931:ℝ)/12500000000000000000)+1488501965558/w+759756042188582/w^2 := by
  have hg : 0 ≤ rowGap 130 := by norm_num [rowGap,Next431RowsValues52.gap_130,Next431Gap52.S]
  have hm := (PlainMiddleCertificate.inputs_143_147).1
  have hc := (PlainMiddleCertificate.inputs_143_147).2
  exact Next431Scaled52.row_window_bound_coeffs hlo hhi w hw hs (a:=143) (b:=147)
    (by omega) (by omega) 130 (by omega) hg ((55613359783487:ℝ)/2000000000000000) 2115765
    ((229016434390750931:ℝ)/12500000000000000000) 1488501965558 759756042188582 hm hc
    (by norm_num [rowGap,Next431RowsValues52.gap_130,Next431Gap52.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues52.row_130,Next431RowsValues52.gap_130,Next431Gap52.S])
    (by norm_num [rowMass,Next431RowsValues52.row_130])

theorem bound_143_147_133 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1129/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 52 143 147 ≤ ((1791661847401148681:ℝ)/100000000000000000000)+2126448417092/w+1071629513603795/w^2 := by
  have hg : 0 ≤ rowGap 133 := by norm_num [rowGap,Next431RowsValues52.gap_133,Next431Gap52.S]
  have hm := (PlainMiddleCertificate.inputs_143_147).1
  have hc := (PlainMiddleCertificate.inputs_143_147).2
  exact Next431Scaled52.row_window_bound_coeffs hlo hhi w hw hs (a:=143) (b:=147)
    (by omega) (by omega) 133 (by omega) hg ((55613359783487:ℝ)/2000000000000000) 2115765
    ((1791661847401148681:ℝ)/100000000000000000000) 2126448417092 1071629513603795 hm hc
    (by norm_num [rowGap,Next431RowsValues52.gap_133,Next431Gap52.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues52.row_133,Next431RowsValues52.gap_133,Next431Gap52.S])
    (by norm_num [rowMass,Next431RowsValues52.row_133])

theorem bound_147_151_126 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1129/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 52 147 151 ≤ ((460369569428512953:ℝ)/25000000000000000000)+1434836464465/w+733512017092943/w^2 := by
  have hg : 0 ≤ rowGap 126 := by norm_num [rowGap,Next431RowsValues52.gap_126,Next431Gap52.S]
  have hm := (PlainMiddleCertificate.inputs_147_151).1
  have hc := (PlainMiddleCertificate.inputs_147_151).2
  exact Next431Scaled52.row_window_bound_coeffs hlo hhi w hw hs (a:=147) (b:=151)
    (by omega) (by omega) 126 (by omega) hg ((270222551900827:ℝ)/10000000000000000) 3389729
    ((460369569428512953:ℝ)/25000000000000000000) 1434836464465 733512017092943 hm hc
    (by norm_num [rowGap,Next431RowsValues52.gap_126,Next431Gap52.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues52.row_126,Next431RowsValues52.gap_126,Next431Gap52.S])
    (by norm_num [rowMass,Next431RowsValues52.row_126])

theorem bound_147_151_128 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1129/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 52 147 151 ≤ ((181376210964903047:ℝ)/10000000000000000000)+1817167765504/w+920705304483658/w^2 := by
  have hg : 0 ≤ rowGap 128 := by norm_num [rowGap,Next431RowsValues52.gap_128,Next431Gap52.S]
  have hm := (PlainMiddleCertificate.inputs_147_151).1
  have hc := (PlainMiddleCertificate.inputs_147_151).2
  exact Next431Scaled52.row_window_bound_coeffs hlo hhi w hw hs (a:=147) (b:=151)
    (by omega) (by omega) 128 (by omega) hg ((270222551900827:ℝ)/10000000000000000) 3389729
    ((181376210964903047:ℝ)/10000000000000000000) 1817167765504 920705304483658 hm hc
    (by norm_num [rowGap,Next431RowsValues52.gap_128,Next431Gap52.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues52.row_128,Next431RowsValues52.gap_128,Next431Gap52.S])
    (by norm_num [rowMass,Next431RowsValues52.row_128])

theorem bound_151_155_122 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1129/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 52 151 155 ≤ ((923072581124806039:ℝ)/50000000000000000000)+1497632852067/w+766123745926256/w^2 := by
  have hg : 0 ≤ rowGap 122 := by norm_num [rowGap,Next431RowsValues52.gap_122,Next431Gap52.S]
  have hm := (PlainMiddleCertificate.inputs_151_155).1
  have hc := (PlainMiddleCertificate.inputs_151_155).2
  exact Next431Scaled52.row_window_bound_coeffs hlo hhi w hw hs (a:=151) (b:=155)
    (by omega) (by omega) 122 (by omega) hg ((262852077649009:ℝ)/10000000000000000) 5435814
    ((923072581124806039:ℝ)/50000000000000000000) 1497632852067 766123745926256 hm hc
    (by norm_num [rowGap,Next431RowsValues52.gap_122,Next431Gap52.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues52.row_122,Next431RowsValues52.gap_122,Next431Gap52.S])
    (by norm_num [rowMass,Next431RowsValues52.row_122])

theorem bound_151_155_124 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1129/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 52 151 155 ≤ ((112942643483112377:ℝ)/6250000000000000000)+2058030783212/w+1042933851635504/w^2 := by
  have hg : 0 ≤ rowGap 124 := by norm_num [rowGap,Next431RowsValues52.gap_124,Next431Gap52.S]
  have hm := (PlainMiddleCertificate.inputs_151_155).1
  have hc := (PlainMiddleCertificate.inputs_151_155).2
  exact Next431Scaled52.row_window_bound_coeffs hlo hhi w hw hs (a:=151) (b:=155)
    (by omega) (by omega) 124 (by omega) hg ((262852077649009:ℝ)/10000000000000000) 5435814
    ((112942643483112377:ℝ)/6250000000000000000) 2058030783212 1042933851635504 hm hc
    (by norm_num [rowGap,Next431RowsValues52.gap_124,Next431Gap52.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues52.row_124,Next431RowsValues52.gap_124,Next431Gap52.S])
    (by norm_num [rowMass,Next431RowsValues52.row_124])

theorem bound_155_159_119 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1129/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 52 155 159 ≤ ((1837220113892447611:ℝ)/100000000000000000000)+1775452643603/w+905086073507066/w^2 := by
  have hg : 0 ≤ rowGap 119 := by norm_num [rowGap,Next431RowsValues52.gap_119,Next431Gap52.S]
  have hm := (PlainMiddleCertificate.inputs_155_159).1
  have hc := (PlainMiddleCertificate.inputs_155_159).2
  exact Next431Scaled52.row_window_bound_coeffs hlo hhi w hw hs (a:=155) (b:=159)
    (by omega) (by omega) 119 (by omega) hg ((255908912953889:ℝ)/10000000000000000) 8724413
    ((1837220113892447611:ℝ)/100000000000000000000) 1775452643603 905086073507066 hm hc
    (by norm_num [rowGap,Next431RowsValues52.gap_119,Next431Gap52.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues52.row_119,Next431RowsValues52.gap_119,Next431Gap52.S])
    (by norm_num [rowMass,Next431RowsValues52.row_119])

theorem bound_155_159_121 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1129/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 52 155 159 ≤ ((1805013478661086547:ℝ)/100000000000000000000)+2294914448405/w+1159307481290168/w^2 := by
  have hg : 0 ≤ rowGap 121 := by norm_num [rowGap,Next431RowsValues52.gap_121,Next431Gap52.S]
  have hm := (PlainMiddleCertificate.inputs_155_159).1
  have hc := (PlainMiddleCertificate.inputs_155_159).2
  exact Next431Scaled52.row_window_bound_coeffs hlo hhi w hw hs (a:=155) (b:=159)
    (by omega) (by omega) 121 (by omega) hg ((255908912953889:ℝ)/10000000000000000) 8724413
    ((1805013478661086547:ℝ)/100000000000000000000) 2294914448405 1159307481290168 hm hc
    (by norm_num [rowGap,Next431RowsValues52.gap_121,Next431Gap52.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues52.row_121,Next431RowsValues52.gap_121,Next431Gap52.S])
    (by norm_num [rowMass,Next431RowsValues52.row_121])

theorem bound_159_162_114 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1129/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 52 159 162 ≤ ((1403785522811473743:ℝ)/100000000000000000000)+1174634592745/w+603989930326701/w^2 := by
  have hg : 0 ≤ rowGap 114 := by norm_num [rowGap,Next431RowsValues52.gap_114,Next431Gap52.S]
  have hm := (PlainMiddleCertificate.inputs_159_162).1
  have hc := (PlainMiddleCertificate.inputs_159_162).2
  exact Next431Scaled52.row_window_bound_coeffs hlo hhi w hw hs (a:=159) (b:=162)
    (by omega) (by omega) 114 (by omega) hg ((93890710865819:ℝ)/5000000000000000) 9838693
    ((1403785522811473743:ℝ)/100000000000000000000) 1174634592745 603989930326701 hm hc
    (by norm_num [rowGap,Next431RowsValues52.gap_114,Next431Gap52.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues52.row_114,Next431RowsValues52.gap_114,Next431Gap52.S])
    (by norm_num [rowMass,Next431RowsValues52.row_114])

theorem bound_159_162_117 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1129/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 52 159 162 ≤ ((681800560229201537:ℝ)/50000000000000000000)+1736550482316/w+880874940298315/w^2 := by
  have hg : 0 ≤ rowGap 117 := by norm_num [rowGap,Next431RowsValues52.gap_117,Next431Gap52.S]
  have hm := (PlainMiddleCertificate.inputs_159_162).1
  have hc := (PlainMiddleCertificate.inputs_159_162).2
  exact Next431Scaled52.row_window_bound_coeffs hlo hhi w hw hs (a:=159) (b:=162)
    (by omega) (by omega) 117 (by omega) hg ((93890710865819:ℝ)/5000000000000000) 9838693
    ((681800560229201537:ℝ)/50000000000000000000) 1736550482316 880874940298315 hm hc
    (by norm_num [rowGap,Next431RowsValues52.gap_117,Next431Gap52.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues52.row_117,Next431RowsValues52.gap_117,Next431Gap52.S])
    (by norm_num [rowMass,Next431RowsValues52.row_117])

theorem bound_162_165_111 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1129/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 52 162 165 ≤ ((351596692436710869:ℝ)/25000000000000000000)+1296014587684/w+665638791818618/w^2 := by
  have hg : 0 ≤ rowGap 111 := by norm_num [rowGap,Next431RowsValues52.gap_111,Next431Gap52.S]
  have hm := (PlainMiddleCertificate.inputs_162_165).1
  have hc := (PlainMiddleCertificate.inputs_162_165).2
  exact Next431Scaled52.row_window_bound_coeffs hlo hhi w hw hs (a:=162) (b:=165)
    (by omega) (by omega) 111 (by omega) hg ((36843532081699:ℝ)/2000000000000000) 14042725
    ((351596692436710869:ℝ)/25000000000000000000) 1296014587684 665638791818618 hm hc
    (by norm_num [rowGap,Next431RowsValues52.gap_111,Next431Gap52.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues52.row_111,Next431RowsValues52.gap_111,Next431Gap52.S])
    (by norm_num [rowMass,Next431RowsValues52.row_111])
end
end Section4.Next431Rows52
