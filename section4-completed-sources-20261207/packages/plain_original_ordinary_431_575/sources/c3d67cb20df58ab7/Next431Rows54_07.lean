import Section4.Next431RowsValues54
import Section4.Next431Rows54_06
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
namespace Section4.Next431Rows54
open scoped BigOperators Classical
open PlainMiddleWindows PlainPsiWindowRational
open PlainFoldTableCertificate
open OrdinaryLowerParametric OrdinaryLowerNumerical
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section
open Next431MiddleSource54 Next431MiddleNumeric54

theorem bound_143_147_143 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 143 147 ≤ ((1739881162917470357:ℝ)/100000000000000000000)+6492575893735/w+3697031626025821/w^2 := by
  have hg : 0 ≤ rowGap 143 := by norm_num [rowGap,Next431RowsValues54.gap_143,Next431Gap54.S]
  have hm := (PlainMiddleCertificate.inputs_143_147).1
  have hc := (PlainMiddleCertificate.inputs_143_147).2
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=143) (b:=147)
    (by omega) (by omega) 143 (by omega) hg ((55613359783487:ℝ)/2000000000000000) 2115765
    ((1739881162917470357:ℝ)/100000000000000000000) 6492575893735 3697031626025821 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_143,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_143,Next431RowsValues54.gap_143,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_143])

theorem bound_147_151_136 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 147 151 ≤ ((882396204925656037:ℝ)/50000000000000000000)+5067397894947/w+2920364887187227/w^2 := by
  have hg : 0 ≤ rowGap 136 := by norm_num [rowGap,Next431RowsValues54.gap_136,Next431Gap54.S]
  have hm := (PlainMiddleCertificate.inputs_147_151).1
  have hc := (PlainMiddleCertificate.inputs_147_151).2
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=147) (b:=151)
    (by omega) (by omega) 136 (by omega) hg ((270222551900827:ℝ)/10000000000000000) 3389729
    ((882396204925656037:ℝ)/50000000000000000000) 5067397894947 2920364887187227 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_136,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_136,Next431RowsValues54.gap_136,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_136])

theorem bound_147_151_137 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 147 151 ≤ ((878522780739145433:ℝ)/50000000000000000000)+5460430836867/w+3134389635826871/w^2 := by
  have hg : 0 ≤ rowGap 137 := by norm_num [rowGap,Next431RowsValues54.gap_137,Next431Gap54.S]
  have hm := (PlainMiddleCertificate.inputs_147_151).1
  have hc := (PlainMiddleCertificate.inputs_147_151).2
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=147) (b:=151)
    (by omega) (by omega) 137 (by omega) hg ((270222551900827:ℝ)/10000000000000000) 3389729
    ((878522780739145433:ℝ)/50000000000000000000) 5460430836867 3134389635826871 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_137,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_137,Next431RowsValues54.gap_137,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_137])

theorem bound_147_151_139 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 147 151 ≤ ((432489295634980371:ℝ)/25000000000000000000)+7085211207762/w+4033775317891811/w^2 := by
  have hg : 0 ≤ rowGap 139 := by norm_num [rowGap,Next431RowsValues54.gap_139,Next431Gap54.S]
  have hm := (PlainMiddleCertificate.inputs_147_151).1
  have hc := (PlainMiddleCertificate.inputs_147_151).2
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=147) (b:=151)
    (by omega) (by omega) 139 (by omega) hg ((270222551900827:ℝ)/10000000000000000) 3389729
    ((432489295634980371:ℝ)/25000000000000000000) 7085211207762 4033775317891811 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_139,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_139,Next431RowsValues54.gap_139,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_139])

theorem bound_151_155_133 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 151 155 ≤ ((876614637109795227:ℝ)/50000000000000000000)+5841019953883/w+3354013864240409/w^2 := by
  have hg : 0 ≤ rowGap 133 := by norm_num [rowGap,Next431RowsValues54.gap_133,Next431Gap54.S]
  have hm := (PlainMiddleCertificate.inputs_151_155).1
  have hc := (PlainMiddleCertificate.inputs_151_155).2
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=151) (b:=155)
    (by omega) (by omega) 133 (by omega) hg ((262852077649009:ℝ)/10000000000000000) 5435814
    ((876614637109795227:ℝ)/50000000000000000000) 5841019953883 3354013864240409 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_133,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_133,Next431RowsValues54.gap_133,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_133])

theorem bound_151_155_135 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 151 155 ≤ ((173854948931389261:ℝ)/10000000000000000000)+6732764462440/w+3836427038211108/w^2 := by
  have hg : 0 ≤ rowGap 135 := by norm_num [rowGap,Next431RowsValues54.gap_135,Next431Gap54.S]
  have hm := (PlainMiddleCertificate.inputs_151_155).1
  have hc := (PlainMiddleCertificate.inputs_151_155).2
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=151) (b:=155)
    (by omega) (by omega) 135 (by omega) hg ((262852077649009:ℝ)/10000000000000000) 5435814
    ((173854948931389261:ℝ)/10000000000000000000) 6732764462440 3836427038211108 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_135,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_135,Next431RowsValues54.gap_135,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_135])

theorem bound_155_159_128 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 155 159 ≤ ((355623872988870227:ℝ)/20000000000000000000)+5001225533631/w+2886807996361562/w^2 := by
  have hg : 0 ≤ rowGap 128 := by norm_num [rowGap,Next431RowsValues54.gap_128,Next431Gap54.S]
  have hm := (PlainMiddleCertificate.inputs_155_159).1
  have hc := (PlainMiddleCertificate.inputs_155_159).2
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=155) (b:=159)
    (by omega) (by omega) 128 (by omega) hg ((255908912953889:ℝ)/10000000000000000) 8724413
    ((355623872988870227:ℝ)/20000000000000000000) 5001225533631 2886807996361562 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_128,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_128,Next431RowsValues54.gap_128,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_128])

theorem bound_155_159_130 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 155 159 ≤ ((1745465632128861273:ℝ)/100000000000000000000)+6671168500242/w+3816518722991022/w^2 := by
  have hg : 0 ≤ rowGap 130 := by norm_num [rowGap,Next431RowsValues54.gap_130,Next431Gap54.S]
  have hm := (PlainMiddleCertificate.inputs_155_159).1
  have hc := (PlainMiddleCertificate.inputs_155_159).2
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=155) (b:=159)
    (by omega) (by omega) 130 (by omega) hg ((255908912953889:ℝ)/10000000000000000) 8724413
    ((1745465632128861273:ℝ)/100000000000000000000) 6671168500242 3816518722991022 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_130,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_130,Next431RowsValues54.gap_130,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_130])

theorem bound_155_159_131 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 155 159 ≤ ((108643751417306017:ℝ)/6250000000000000000)+7113315999858/w+4054949398203274/w^2 := by
  have hg : 0 ≤ rowGap 131 := by norm_num [rowGap,Next431RowsValues54.gap_131,Next431Gap54.S]
  have hm := (PlainMiddleCertificate.inputs_155_159).1
  have hc := (PlainMiddleCertificate.inputs_155_159).2
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=155) (b:=159)
    (by omega) (by omega) 131 (by omega) hg ((255908912953889:ℝ)/10000000000000000) 8724413
    ((108643751417306017:ℝ)/6250000000000000000) 7113315999858 4054949398203274 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_131,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_131,Next431RowsValues54.gap_131,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_131])

theorem bound_159_162_126 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 159 162 ≤ ((1324686437551107069:ℝ)/100000000000000000000)+4508732937579/w+2593625846793311/w^2 := by
  have hg : 0 ≤ rowGap 126 := by norm_num [rowGap,Next431RowsValues54.gap_126,Next431Gap54.S]
  have hm := (PlainMiddleCertificate.inputs_159_162).1
  have hc := (PlainMiddleCertificate.inputs_159_162).2
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=159) (b:=162)
    (by omega) (by omega) 126 (by omega) hg ((93890710865819:ℝ)/5000000000000000) 9838693
    ((1324686437551107069:ℝ)/100000000000000000000) 4508732937579 2593625846793311 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_126,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_126,Next431RowsValues54.gap_126,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_126])

theorem bound_159_162_128 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 159 162 ≤ ((326188113676575011:ℝ)/25000000000000000000)+5707923119490/w+3255510442495847/w^2 := by
  have hg : 0 ≤ rowGap 128 := by norm_num [rowGap,Next431RowsValues54.gap_128,Next431Gap54.S]
  have hm := (PlainMiddleCertificate.inputs_159_162).1
  have hc := (PlainMiddleCertificate.inputs_159_162).2
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=159) (b:=162)
    (by omega) (by omega) 128 (by omega) hg ((93890710865819:ℝ)/5000000000000000) 9838693
    ((326188113676575011:ℝ)/25000000000000000000) 5707923119490 3255510442495847 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_128,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_128,Next431RowsValues54.gap_128,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_128])

theorem bound_162_165_122 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 162 165 ≤ ((133936395732283573:ℝ)/10000000000000000000)+4171955455412/w+2411113858488307/w^2 := by
  have hg : 0 ≤ rowGap 122 := by norm_num [rowGap,Next431RowsValues54.gap_122,Next431Gap54.S]
  have hm := (PlainMiddleCertificate.inputs_162_165).1
  have hc := (PlainMiddleCertificate.inputs_162_165).2
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=162) (b:=165)
    (by omega) (by omega) 122 (by omega) hg ((36843532081699:ℝ)/2000000000000000) 14042725
    ((133936395732283573:ℝ)/10000000000000000000) 4171955455412 2411113858488307 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_122,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_122,Next431RowsValues54.gap_122,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_122])

theorem bound_162_165_123 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 162 165 ≤ ((333492276411721291:ℝ)/25000000000000000000)+4424443065071/w+2547855745158258/w^2 := by
  have hg : 0 ≤ rowGap 123 := by norm_num [rowGap,Next431RowsValues54.gap_123,Next431Gap54.S]
  have hm := (PlainMiddleCertificate.inputs_162_165).1
  have hc := (PlainMiddleCertificate.inputs_162_165).2
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=162) (b:=165)
    (by omega) (by omega) 123 (by omega) hg ((36843532081699:ℝ)/2000000000000000) 14042725
    ((333492276411721291:ℝ)/25000000000000000000) 4424443065071 2547855745158258 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_123,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_123,Next431RowsValues54.gap_123,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_123])

theorem bound_162_165_124 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 162 165 ≤ ((655514785203595601:ℝ)/50000000000000000000)+5730920786437/w+3282254582276861/w^2 := by
  have hg : 0 ≤ rowGap 124 := by norm_num [rowGap,Next431RowsValues54.gap_124,Next431Gap54.S]
  have hm := (PlainMiddleCertificate.inputs_162_165).1
  have hc := (PlainMiddleCertificate.inputs_162_165).2
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=162) (b:=165)
    (by omega) (by omega) 124 (by omega) hg ((36843532081699:ℝ)/2000000000000000) 14042725
    ((655514785203595601:ℝ)/50000000000000000000) 5730920786437 3282254582276861 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_124,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_124,Next431RowsValues54.gap_124,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_124])

theorem bound_165_166_120 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 165 166 ≤ ((56423660623954257:ℝ)/12500000000000000000)+1360162844901/w+789927961450201/w^2 := by
  have hg : 0 ≤ rowGap 120 := by norm_num [rowGap,Next431RowsValues54.gap_120,Next431Gap54.S]
  have hm := PlainMiddle166Inputs.inputs_165_166.1
  have hc := PlainMiddle166Inputs.inputs_165_166.2
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=165) (b:=166)
    (by omega) (by omega) 120 (by omega) hg ((2439683106777:ℝ)/400000000000000) 5903082
    ((56423660623954257:ℝ)/12500000000000000000) 1360162844901 789927961450201 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_120,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_120,Next431RowsValues54.gap_120,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_120])
end
end Section4.Next431Rows54
