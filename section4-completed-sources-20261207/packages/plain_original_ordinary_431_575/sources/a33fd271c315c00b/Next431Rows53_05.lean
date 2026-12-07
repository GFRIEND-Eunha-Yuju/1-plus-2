import Section4.Next431RowsValues53
import Section4.Next431Rows53_04
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
namespace Section4.Next431Rows53
open scoped BigOperators Classical
open PlainMiddleWindows PlainPsiWindowRational
open PlainFoldTableCertificate
open OrdinaryLowerParametric OrdinaryLowerNumerical
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section
open Next431MiddleSource53 Next431MiddleNumeric53

theorem bound_138_143_139 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (575/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 53 138 143 ≤ ((2257669762744404549:ℝ)/100000000000000000000)+3123773723518/w+1688647125484922/w^2 := by
  have hg : 0 ≤ rowGap 139 := by norm_num [rowGap,Next431RowsValues53.gap_139,Next431Gap53.S]
  have hm := (PlainMiddleCertificate.inputs_138_143).1
  have hc := (PlainMiddleCertificate.inputs_138_143).2
  exact Next431Scaled53.row_window_bound_coeffs hlo hhi w hw hs (a:=138) (b:=143)
    (by omega) (by omega) 139 (by omega) hg ((22431689871643:ℝ)/625000000000000) 1570594
    ((2257669762744404549:ℝ)/100000000000000000000) 3123773723518 1688647125484922 hm hc
    (by norm_num [rowGap,Next431RowsValues53.gap_139,Next431Gap53.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues53.row_139,Next431RowsValues53.gap_139,Next431Gap53.S])
    (by norm_num [rowMass,Next431RowsValues53.row_139])

theorem bound_138_143_142 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (575/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 53 138 143 ≤ ((443119637289968569:ℝ)/20000000000000000000)+4322610891854/w+2308313929668218/w^2 := by
  have hg : 0 ≤ rowGap 142 := by norm_num [rowGap,Next431RowsValues53.gap_142,Next431Gap53.S]
  have hm := (PlainMiddleCertificate.inputs_138_143).1
  have hc := (PlainMiddleCertificate.inputs_138_143).2
  exact Next431Scaled53.row_window_bound_coeffs hlo hhi w hw hs (a:=138) (b:=143)
    (by omega) (by omega) 142 (by omega) hg ((22431689871643:ℝ)/625000000000000) 1570594
    ((443119637289968569:ℝ)/20000000000000000000) 4322610891854 2308313929668218 hm hc
    (by norm_num [rowGap,Next431RowsValues53.gap_142,Next431Gap53.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues53.row_142,Next431RowsValues53.gap_142,Next431Gap53.S])
    (by norm_num [rowMass,Next431RowsValues53.row_142])

theorem bound_143_147_135 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (575/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 53 143 147 ≤ ((1807136754222953247:ℝ)/100000000000000000000)+2493517460183/w+1349141165677248/w^2 := by
  have hg : 0 ≤ rowGap 135 := by norm_num [rowGap,Next431RowsValues53.gap_135,Next431Gap53.S]
  have hm := (PlainMiddleCertificate.inputs_143_147).1
  have hc := (PlainMiddleCertificate.inputs_143_147).2
  exact Next431Scaled53.row_window_bound_coeffs hlo hhi w hw hs (a:=143) (b:=147)
    (by omega) (by omega) 135 (by omega) hg ((55613359783487:ℝ)/2000000000000000) 2115765
    ((1807136754222953247:ℝ)/100000000000000000000) 2493517460183 1349141165677248 hm hc
    (by norm_num [rowGap,Next431RowsValues53.gap_135,Next431Gap53.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues53.row_135,Next431RowsValues53.gap_135,Next431Gap53.S])
    (by norm_num [rowMass,Next431RowsValues53.row_135])

theorem bound_143_147_138 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (575/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 53 143 147 ≤ ((884700126191955423:ℝ)/50000000000000000000)+3535815760343/w+1889232501156357/w^2 := by
  have hg : 0 ≤ rowGap 138 := by norm_num [rowGap,Next431RowsValues53.gap_138,Next431Gap53.S]
  have hm := (PlainMiddleCertificate.inputs_143_147).1
  have hc := (PlainMiddleCertificate.inputs_143_147).2
  exact Next431Scaled53.row_window_bound_coeffs hlo hhi w hw hs (a:=143) (b:=147)
    (by omega) (by omega) 138 (by omega) hg ((55613359783487:ℝ)/2000000000000000) 2115765
    ((884700126191955423:ℝ)/50000000000000000000) 3535815760343 1889232501156357 hm hc
    (by norm_num [rowGap,Next431RowsValues53.gap_138,Next431Gap53.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues53.row_138,Next431RowsValues53.gap_138,Next431Gap53.S])
    (by norm_num [rowMass,Next431RowsValues53.row_138])

theorem bound_147_151_131 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (575/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 53 147 151 ≤ ((90177541923467947:ℝ)/5000000000000000000)+2629734458771/w+1423446018036512/w^2 := by
  have hg : 0 ≤ rowGap 131 := by norm_num [rowGap,Next431RowsValues53.gap_131,Next431Gap53.S]
  have hm := (PlainMiddleCertificate.inputs_147_151).1
  have hc := (PlainMiddleCertificate.inputs_147_151).2
  exact Next431Scaled53.row_window_bound_coeffs hlo hhi w hw hs (a:=147) (b:=151)
    (by omega) (by omega) 131 (by omega) hg ((270222551900827:ℝ)/10000000000000000) 3389729
    ((90177541923467947:ℝ)/5000000000000000000) 2629734458771 1423446018036512 hm hc
    (by norm_num [rowGap,Next431RowsValues53.gap_131,Next431Gap53.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues53.row_131,Next431RowsValues53.gap_131,Next431Gap53.S])
    (by norm_num [rowMass,Next431RowsValues53.row_131])

theorem bound_147_151_133 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (575/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 53 147 151 ≤ ((1770987607478363071:ℝ)/100000000000000000000)+3522136720783/w+1889698985531971/w^2 := by
  have hg : 0 ≤ rowGap 133 := by norm_num [rowGap,Next431RowsValues53.gap_133,Next431Gap53.S]
  have hm := (PlainMiddleCertificate.inputs_147_151).1
  have hc := (PlainMiddleCertificate.inputs_147_151).2
  exact Next431Scaled53.row_window_bound_coeffs hlo hhi w hw hs (a:=147) (b:=151)
    (by omega) (by omega) 133 (by omega) hg ((270222551900827:ℝ)/10000000000000000) 3389729
    ((1770987607478363071:ℝ)/100000000000000000000) 3522136720783 1889698985531971 hm hc
    (by norm_num [rowGap,Next431RowsValues53.gap_133,Next431Gap53.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues53.row_133,Next431RowsValues53.gap_133,Next431Gap53.S])
    (by norm_num [rowMass,Next431RowsValues53.row_133])

theorem bound_151_155_127 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (575/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 53 151 155 ≤ ((1802352683477147253:ℝ)/100000000000000000000)+2814995747592/w+1524511678929193/w^2 := by
  have hg : 0 ≤ rowGap 127 := by norm_num [rowGap,Next431RowsValues53.gap_127,Next431Gap53.S]
  have hm := (PlainMiddleCertificate.inputs_151_155).1
  have hc := (PlainMiddleCertificate.inputs_151_155).2
  exact Next431Scaled53.row_window_bound_coeffs hlo hhi w hw hs (a:=151) (b:=155)
    (by omega) (by omega) 127 (by omega) hg ((262852077649009:ℝ)/10000000000000000) 5435814
    ((1802352683477147253:ℝ)/100000000000000000000) 2814995747592 1524511678929193 hm hc
    (by norm_num [rowGap,Next431RowsValues53.gap_127,Next431Gap53.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues53.row_127,Next431RowsValues53.gap_127,Next431Gap53.S])
    (by norm_num [rowMass,Next431RowsValues53.row_127])

theorem bound_151_155_130 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (575/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 53 151 155 ≤ ((1761590526646909747:ℝ)/100000000000000000000)+4019516945527/w+2148435999685550/w^2 := by
  have hg : 0 ≤ rowGap 130 := by norm_num [rowGap,Next431RowsValues53.gap_130,Next431Gap53.S]
  have hm := (PlainMiddleCertificate.inputs_151_155).1
  have hc := (PlainMiddleCertificate.inputs_151_155).2
  exact Next431Scaled53.row_window_bound_coeffs hlo hhi w hw hs (a:=151) (b:=155)
    (by omega) (by omega) 130 (by omega) hg ((262852077649009:ℝ)/10000000000000000) 5435814
    ((1761590526646909747:ℝ)/100000000000000000000) 4019516945527 2148435999685550 hm hc
    (by norm_num [rowGap,Next431RowsValues53.gap_130,Next431Gap53.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues53.row_130,Next431RowsValues53.gap_130,Next431Gap53.S])
    (by norm_num [rowMass,Next431RowsValues53.row_130])

theorem bound_155_159_123 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (575/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 53 155 159 ≤ ((364166698196208273:ℝ)/20000000000000000000)+2636284946616/w+1430153840061688/w^2 := by
  have hg : 0 ≤ rowGap 123 := by norm_num [rowGap,Next431RowsValues53.gap_123,Next431Gap53.S]
  have hm := (PlainMiddleCertificate.inputs_155_159).1
  have hc := (PlainMiddleCertificate.inputs_155_159).2
  exact Next431Scaled53.row_window_bound_coeffs hlo hhi w hw hs (a:=155) (b:=159)
    (by omega) (by omega) 123 (by omega) hg ((255908912953889:ℝ)/10000000000000000) 8724413
    ((364166698196208273:ℝ)/20000000000000000000) 2636284946616 1430153840061688 hm hc
    (by norm_num [rowGap,Next431RowsValues53.gap_123,Next431Gap53.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues53.row_123,Next431RowsValues53.gap_123,Next431Gap53.S])
    (by norm_num [rowMass,Next431RowsValues53.row_123])

theorem bound_155_159_126 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (575/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 53 155 159 ≤ ((88692124293342601:ℝ)/5000000000000000000)+3881695758890/w+2077931001390202/w^2 := by
  have hg : 0 ≤ rowGap 126 := by norm_num [rowGap,Next431RowsValues53.gap_126,Next431Gap53.S]
  have hm := (PlainMiddleCertificate.inputs_155_159).1
  have hc := (PlainMiddleCertificate.inputs_155_159).2
  exact Next431Scaled53.row_window_bound_coeffs hlo hhi w hw hs (a:=155) (b:=159)
    (by omega) (by omega) 126 (by omega) hg ((255908912953889:ℝ)/10000000000000000) 8724413
    ((88692124293342601:ℝ)/5000000000000000000) 3881695758890 2077931001390202 hm hc
    (by norm_num [rowGap,Next431RowsValues53.gap_126,Next431Gap53.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues53.row_126,Next431RowsValues53.gap_126,Next431Gap53.S])
    (by norm_num [rowMass,Next431RowsValues53.row_126])

theorem bound_159_162_120 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (575/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 53 159 162 ≤ ((1365531361010546429:ℝ)/100000000000000000000)+2191741572768/w+1189507032816030/w^2 := by
  have hg : 0 ≤ rowGap 120 := by norm_num [rowGap,Next431RowsValues53.gap_120,Next431Gap53.S]
  have hm := (PlainMiddleCertificate.inputs_159_162).1
  have hc := (PlainMiddleCertificate.inputs_159_162).2
  exact Next431Scaled53.row_window_bound_coeffs hlo hhi w hw hs (a:=159) (b:=162)
    (by omega) (by omega) 120 (by omega) hg ((93890710865819:ℝ)/5000000000000000) 9838693
    ((1365531361010546429:ℝ)/100000000000000000000) 2191741572768 1189507032816030 hm hc
    (by norm_num [rowGap,Next431RowsValues53.gap_120,Next431Gap53.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues53.row_120,Next431RowsValues53.gap_120,Next431Gap53.S])
    (by norm_num [rowMass,Next431RowsValues53.row_120])

theorem bound_159_162_123 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (575/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 53 159 162 ≤ ((1336095322848760241:ℝ)/100000000000000000000)+3009593499287/w+1612812756014421/w^2 := by
  have hg : 0 ≤ rowGap 123 := by norm_num [rowGap,Next431RowsValues53.gap_123,Next431Gap53.S]
  have hm := (PlainMiddleCertificate.inputs_159_162).1
  have hc := (PlainMiddleCertificate.inputs_159_162).2
  exact Next431Scaled53.row_window_bound_coeffs hlo hhi w hw hs (a:=159) (b:=162)
    (by omega) (by omega) 123 (by omega) hg ((93890710865819:ℝ)/5000000000000000) 9838693
    ((1336095322848760241:ℝ)/100000000000000000000) 3009593499287 1612812756014421 hm hc
    (by norm_num [rowGap,Next431RowsValues53.gap_123,Next431Gap53.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues53.row_123,Next431RowsValues53.gap_123,Next431Gap53.S])
    (by norm_num [rowMass,Next431RowsValues53.row_123])

theorem bound_162_165_117 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (575/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 53 162 165 ≤ ((1360655139776987699:ℝ)/100000000000000000000)+2552233718389/w+1383841740108774/w^2 := by
  have hg : 0 ≤ rowGap 117 := by norm_num [rowGap,Next431RowsValues53.gap_117,Next431Gap53.S]
  have hm := (PlainMiddleCertificate.inputs_162_165).1
  have hc := (PlainMiddleCertificate.inputs_162_165).2
  exact Next431Scaled53.row_window_bound_coeffs hlo hhi w hw hs (a:=162) (b:=165)
    (by omega) (by omega) 117 (by omega) hg ((36843532081699:ℝ)/2000000000000000) 14042725
    ((1360655139776987699:ℝ)/100000000000000000000) 2552233718389 1383841740108774 hm hc
    (by norm_num [rowGap,Next431RowsValues53.gap_117,Next431Gap53.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues53.row_117,Next431RowsValues53.gap_117,Next431Gap53.S])
    (by norm_num [rowMass,Next431RowsValues53.row_117])

theorem bound_162_165_120 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (575/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 53 162 165 ≤ ((1339615975957903089:ℝ)/100000000000000000000)+3166789257544/w+1697778368265123/w^2 := by
  have hg : 0 ≤ rowGap 120 := by norm_num [rowGap,Next431RowsValues53.gap_120,Next431Gap53.S]
  have hm := (PlainMiddleCertificate.inputs_162_165).1
  have hc := (PlainMiddleCertificate.inputs_162_165).2
  exact Next431Scaled53.row_window_bound_coeffs hlo hhi w hw hs (a:=162) (b:=165)
    (by omega) (by omega) 120 (by omega) hg ((36843532081699:ℝ)/2000000000000000) 14042725
    ((1339615975957903089:ℝ)/100000000000000000000) 3166789257544 1697778368265123 hm hc
    (by norm_num [rowGap,Next431RowsValues53.gap_120,Next431Gap53.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues53.row_120,Next431RowsValues53.gap_120,Next431Gap53.S])
    (by norm_num [rowMass,Next431RowsValues53.row_120])

theorem bound_165_166_114 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (575/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 53 165 166 ≤ ((23188493332641241:ℝ)/5000000000000000000)+728845496059/w+398872066937228/w^2 := by
  have hg : 0 ≤ rowGap 114 := by norm_num [rowGap,Next431RowsValues53.gap_114,Next431Gap53.S]
  have hm := PlainMiddle166Inputs.inputs_165_166.1
  have hc := PlainMiddle166Inputs.inputs_165_166.2
  exact Next431Scaled53.row_window_bound_coeffs hlo hhi w hw hs (a:=165) (b:=166)
    (by omega) (by omega) 114 (by omega) hg ((2439683106777:ℝ)/400000000000000) 5903082
    ((23188493332641241:ℝ)/5000000000000000000) 728845496059 398872066937228 hm hc
    (by norm_num [rowGap,Next431RowsValues53.gap_114,Next431Gap53.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues53.row_114,Next431RowsValues53.gap_114,Next431Gap53.S])
    (by norm_num [rowMass,Next431RowsValues53.row_114])
end
end Section4.Next431Rows53
