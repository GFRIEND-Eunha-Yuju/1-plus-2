import Section4.Next431RowsValues49
import Section4.Next431Rows49_02
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
namespace Section4.Next431Rows49
open scoped BigOperators Classical
open PlainMiddleWindows PlainPsiWindowRational
open PlainFoldTableCertificate
open OrdinaryLowerParametric OrdinaryLowerNumerical
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section
open Next431MiddleSource49 Next431MiddleNumeric49

theorem bound_112_120_145 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (133/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 49 112 120 ≤ ((493241965402749619:ℝ)/12500000000000000000)+489558635706/w+204565294925120/w^2 := by
  have hg : 0 ≤ rowGap 145 := by norm_num [rowGap,Next431RowsValues49.gap_145,Next431Gap49.S]
  have hm := (PlainMiddleCertificate.inputs_112_120).1
  have hc := (PlainMiddleCertificate.inputs_112_120).2
  exact Next431Scaled49.row_window_bound_coeffs hlo hhi w hw hs (a:=112) (b:=120)
    (by omega) (by omega) 145 (by omega) hg ((351915912901333:ℝ)/5000000000000000) 149379
    ((493241965402749619:ℝ)/12500000000000000000) 489558635706 204565294925120 hm hc
    (by norm_num [rowGap,Next431RowsValues49.gap_145,Next431Gap49.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues49.row_145,Next431RowsValues49.gap_145,Next431Gap49.S])
    (by norm_num [rowMass,Next431RowsValues49.row_145])

theorem bound_120_127_137 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (133/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 49 120 127 ≤ ((681306617854944237:ℝ)/20000000000000000000)+408323808281/w+171445886074930/w^2 := by
  have hg : 0 ≤ rowGap 137 := by norm_num [rowGap,Next431RowsValues49.gap_137,Next431Gap49.S]
  have hm := (PlainMiddleCertificate.inputs_120_127).1
  have hc := (PlainMiddleCertificate.inputs_120_127).2
  exact Next431Scaled49.row_window_bound_coeffs hlo hhi w hw hs (a:=120) (b:=127)
    (by omega) (by omega) 137 (by omega) hg ((575637399200687:ℝ)/10000000000000000) 307832
    ((681306617854944237:ℝ)/20000000000000000000) 408323808281 171445886074930 hm hc
    (by norm_num [rowGap,Next431RowsValues49.gap_137,Next431Gap49.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues49.row_137,Next431RowsValues49.gap_137,Next431Gap49.S])
    (by norm_num [rowMass,Next431RowsValues49.row_137])

theorem bound_127_133_131 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (133/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 49 127 133 ≤ ((1444595344653421069:ℝ)/50000000000000000000)+370549312650/w+155758452867994/w^2 := by
  have hg : 0 ≤ rowGap 131 := by norm_num [rowGap,Next431RowsValues49.gap_131,Next431Gap49.S]
  have hm := (PlainMiddleCertificate.inputs_127_133).1
  have hc := (PlainMiddleCertificate.inputs_127_133).2
  exact Next431Scaled49.row_window_bound_coeffs hlo hhi w hw hs (a:=127) (b:=133)
    (by omega) (by omega) 131 (by omega) hg ((467328672487579:ℝ)/10000000000000000) 556395
    ((1444595344653421069:ℝ)/50000000000000000000) 370549312650 155758452867994 hm hc
    (by norm_num [rowGap,Next431RowsValues49.gap_131,Next431Gap49.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues49.row_131,Next431RowsValues49.gap_131,Next431Gap49.S])
    (by norm_num [rowMass,Next431RowsValues49.row_131])

theorem bound_133_138_126 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (133/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 49 133 138 ≤ ((1197463135846009061:ℝ)/50000000000000000000)+329629660873/w+138723171097929/w^2 := by
  have hg : 0 ≤ rowGap 126 := by norm_num [rowGap,Next431RowsValues49.gap_126,Next431Gap49.S]
  have hm := (PlainMiddleCertificate.inputs_133_138).1
  have hc := (PlainMiddleCertificate.inputs_133_138).2
  exact Next431Scaled49.row_window_bound_coeffs hlo hhi w hw hs (a:=133) (b:=138)
    (by omega) (by omega) 126 (by omega) hg ((186499224799729:ℝ)/5000000000000000) 873714
    ((1197463135846009061:ℝ)/50000000000000000000) 329629660873 138723171097929 hm hc
    (by norm_num [rowGap,Next431RowsValues49.gap_126,Next431Gap49.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues49.row_126,Next431RowsValues49.gap_126,Next431Gap49.S])
    (by norm_num [rowMass,Next431RowsValues49.row_126])

theorem bound_138_143_121 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (133/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 49 138 143 ≤ ((2385191110764275601:ℝ)/100000000000000000000)+363648421232/w+153128232586755/w^2 := by
  have hg : 0 ≤ rowGap 121 := by norm_num [rowGap,Next431RowsValues49.gap_121,Next431Gap49.S]
  have hm := (PlainMiddleCertificate.inputs_138_143).1
  have hc := (PlainMiddleCertificate.inputs_138_143).2
  exact Next431Scaled49.row_window_bound_coeffs hlo hhi w hw hs (a:=138) (b:=143)
    (by omega) (by omega) 121 (by omega) hg ((22431689871643:ℝ)/625000000000000) 1570594
    ((2385191110764275601:ℝ)/100000000000000000000) 363648421232 153128232586755 hm hc
    (by norm_num [rowGap,Next431RowsValues49.gap_121,Next431Gap49.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues49.row_121,Next431RowsValues49.gap_121,Next431Gap49.S])
    (by norm_num [rowMass,Next431RowsValues49.row_121])

theorem bound_143_147_116 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (133/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 49 143 147 ≤ ((954687543759092509:ℝ)/50000000000000000000)+314952686681/w+133059188976569/w^2 := by
  have hg : 0 ≤ rowGap 116 := by norm_num [rowGap,Next431RowsValues49.gap_116,Next431Gap49.S]
  have hm := (PlainMiddleCertificate.inputs_143_147).1
  have hc := (PlainMiddleCertificate.inputs_143_147).2
  exact Next431Scaled49.row_window_bound_coeffs hlo hhi w hw hs (a:=143) (b:=147)
    (by omega) (by omega) 116 (by omega) hg ((55613359783487:ℝ)/2000000000000000) 2115765
    ((954687543759092509:ℝ)/50000000000000000000) 314952686681 133059188976569 hm hc
    (by norm_num [rowGap,Next431RowsValues49.gap_116,Next431Gap49.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues49.row_116,Next431RowsValues49.gap_116,Next431Gap49.S])
    (by norm_num [rowMass,Next431RowsValues49.row_116])

theorem bound_147_151_111 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (133/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 49 147 151 ≤ ((971906394277741377:ℝ)/50000000000000000000)+277533446614/w+117880289428290/w^2 := by
  have hg : 0 ≤ rowGap 111 := by norm_num [rowGap,Next431RowsValues49.gap_111,Next431Gap49.S]
  have hm := (PlainMiddleCertificate.inputs_147_151).1
  have hc := (PlainMiddleCertificate.inputs_147_151).2
  exact Next431Scaled49.row_window_bound_coeffs hlo hhi w hw hs (a:=147) (b:=151)
    (by omega) (by omega) 111 (by omega) hg ((270222551900827:ℝ)/10000000000000000) 3389729
    ((971906394277741377:ℝ)/50000000000000000000) 277533446614 117880289428290 hm hc
    (by norm_num [rowGap,Next431RowsValues49.gap_111,Next431Gap49.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues49.row_111,Next431RowsValues49.gap_111,Next431Gap49.S])
    (by norm_num [rowMass,Next431RowsValues49.row_111])

theorem bound_151_155_108 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (133/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 49 151 155 ≤ ((1933439214619467901:ℝ)/100000000000000000000)+342523670954/w+144660493247093/w^2 := by
  have hg : 0 ≤ rowGap 108 := by norm_num [rowGap,Next431RowsValues49.gap_108,Next431Gap49.S]
  have hm := (PlainMiddleCertificate.inputs_151_155).1
  have hc := (PlainMiddleCertificate.inputs_151_155).2
  exact Next431Scaled49.row_window_bound_coeffs hlo hhi w hw hs (a:=151) (b:=155)
    (by omega) (by omega) 108 (by omega) hg ((262852077649009:ℝ)/10000000000000000) 5435814
    ((1933439214619467901:ℝ)/100000000000000000000) 342523670954 144660493247093 hm hc
    (by norm_num [rowGap,Next431RowsValues49.gap_108,Next431Gap49.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues49.row_108,Next431RowsValues49.gap_108,Next431Gap49.S])
    (by norm_num [rowMass,Next431RowsValues49.row_108])

theorem bound_155_159_102 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (133/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 49 155 159 ≤ ((1980234539268072463:ℝ)/100000000000000000000)+299943999471/w+127825312476139/w^2 := by
  have hg : 0 ≤ rowGap 102 := by norm_num [rowGap,Next431RowsValues49.gap_102,Next431Gap49.S]
  have hm := (PlainMiddleCertificate.inputs_155_159).1
  have hc := (PlainMiddleCertificate.inputs_155_159).2
  exact Next431Scaled49.row_window_bound_coeffs hlo hhi w hw hs (a:=155) (b:=159)
    (by omega) (by omega) 102 (by omega) hg ((255908912953889:ℝ)/10000000000000000) 8724413
    ((1980234539268072463:ℝ)/100000000000000000000) 299943999471 127825312476139 hm hc
    (by norm_num [rowGap,Next431RowsValues49.gap_102,Next431Gap49.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues49.row_102,Next431RowsValues49.gap_102,Next431Gap49.S])
    (by norm_num [rowMass,Next431RowsValues49.row_102])

theorem bound_159_162_99 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (133/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 49 159 162 ≤ ((1496862269534123443:ℝ)/100000000000000000000)+239747903034/w+102368993511603/w^2 := by
  have hg : 0 ≤ rowGap 99 := by norm_num [rowGap,Next431RowsValues49.gap_99,Next431Gap49.S]
  have hm := (PlainMiddleCertificate.inputs_159_162).1
  have hc := (PlainMiddleCertificate.inputs_159_162).2
  exact Next431Scaled49.row_window_bound_coeffs hlo hhi w hw hs (a:=159) (b:=162)
    (by omega) (by omega) 99 (by omega) hg ((93890710865819:ℝ)/5000000000000000) 9838693
    ((1496862269534123443:ℝ)/100000000000000000000) 239747903034 102368993511603 hm hc
    (by norm_num [rowGap,Next431RowsValues49.gap_99,Next431Gap49.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues49.row_99,Next431RowsValues49.gap_99,Next431Gap49.S])
    (by norm_num [rowMass,Next431RowsValues49.row_99])

theorem bound_162_165_96 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (133/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 49 162 165 ≤ ((375243745279047343:ℝ)/25000000000000000000)+269174583756/w+114961466829375/w^2 := by
  have hg : 0 ≤ rowGap 96 := by norm_num [rowGap,Next431RowsValues49.gap_96,Next431Gap49.S]
  have hm := (PlainMiddleCertificate.inputs_162_165).1
  have hc := (PlainMiddleCertificate.inputs_162_165).2
  exact Next431Scaled49.row_window_bound_coeffs hlo hhi w hw hs (a:=162) (b:=165)
    (by omega) (by omega) 96 (by omega) hg ((36843532081699:ℝ)/2000000000000000) 14042725
    ((375243745279047343:ℝ)/25000000000000000000) 269174583756 114961466829375 hm hc
    (by norm_num [rowGap,Next431RowsValues49.gap_96,Next431Gap49.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues49.row_96,Next431RowsValues49.gap_96,Next431Gap49.S])
    (by norm_num [rowMass,Next431RowsValues49.row_96])

theorem bound_165_166_93 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (133/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 49 165 166 ≤ ((257219920491592613:ℝ)/50000000000000000000)+75924197460/w+32818673170291/w^2 := by
  have hg : 0 ≤ rowGap 93 := by norm_num [rowGap,Next431RowsValues49.gap_93,Next431Gap49.S]
  have hm := PlainMiddle166Inputs.inputs_165_166.1
  have hc := PlainMiddle166Inputs.inputs_165_166.2
  exact Next431Scaled49.row_window_bound_coeffs hlo hhi w hw hs (a:=165) (b:=166)
    (by omega) (by omega) 93 (by omega) hg ((2439683106777:ℝ)/400000000000000) 5903082
    ((257219920491592613:ℝ)/50000000000000000000) 75924197460 32818673170291 hm hc
    (by norm_num [rowGap,Next431RowsValues49.gap_93,Next431Gap49.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues49.row_93,Next431RowsValues49.gap_93,Next431Gap49.S])
    (by norm_num [rowMass,Next431RowsValues49.row_93])

theorem bound_166_167_93 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (133/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 49 166 167 ≤ ((102223062559743499:ℝ)/20000000000000000000)+85864523576/w+36948509182807/w^2 := by
  have hg : 0 ≤ rowGap 93 := by norm_num [rowGap,Next431RowsValues49.gap_93,Next431Gap49.S]
  have hm := PlainMiddle167Inputs.inputs_166_167.1
  have hc := PlainMiddle167Inputs.inputs_166_167.2
  exact Next431Scaled49.row_window_bound_coeffs hlo hhi w hw hs (a:=166) (b:=167)
    (by omega) (by omega) 93 (by omega) hg ((12119584205093:ℝ)/2000000000000000) 6645914
    ((102223062559743499:ℝ)/20000000000000000000) 85864523576 36948509182807 hm hc
    (by norm_num [rowGap,Next431RowsValues49.gap_93,Next431Gap49.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues49.row_93,Next431RowsValues49.gap_93,Next431Gap49.S])
    (by norm_num [rowMass,Next431RowsValues49.row_93])

theorem bound_167_168_93 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (133/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 49 167 168 ≤ ((253920847558051723:ℝ)/50000000000000000000)+97109799529/w+41600384460916/w^2 := by
  have hg : 0 ≤ rowGap 93 := by norm_num [rowGap,Next431RowsValues49.gap_93,Next431Gap49.S]
  have hm := PlainTop45Tails.inputs_167_168.1
  have hc := PlainTop45Tails.inputs_167_168.2
  exact Next431Scaled49.row_window_bound_coeffs hlo hhi w hw hs (a:=167) (b:=168)
    (by omega) (by omega) 93 (by omega) hg ((1505245008488089:ℝ)/250000000000000000) 7482645
    ((253920847558051723:ℝ)/50000000000000000000) 97109799529 41600384460916 hm hc
    (by norm_num [rowGap,Next431RowsValues49.gap_93,Next431Gap49.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues49.row_93,Next431RowsValues49.gap_93,Next431Gap49.S])
    (by norm_num [rowMass,Next431RowsValues49.row_93])

theorem bound_168_169_90 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (133/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 49 168 169 ≤ ((51731182192878839:ℝ)/10000000000000000000)+82935702171/w+35903746590424/w^2 := by
  have hg : 0 ≤ rowGap 90 := by norm_num [rowGap,Next431RowsValues49.gap_90,Next431Gap49.S]
  have hm := PlainTop45Tails.inputs_168_169.1
  have hc := PlainTop45Tails.inputs_168_169.2
  exact Next431Scaled49.row_window_bound_coeffs hlo hhi w hw hs (a:=168) (b:=169)
    (by omega) (by omega) 90 (by omega) hg ((5982754426340441:ℝ)/1000000000000000000) 8425189
    ((51731182192878839:ℝ)/10000000000000000000) 82935702171 35903746590424 hm hc
    (by norm_num [rowGap,Next431RowsValues49.gap_90,Next431Gap49.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues49.row_90,Next431RowsValues49.gap_90,Next431Gap49.S])
    (by norm_num [rowMass,Next431RowsValues49.row_90])
end
end Section4.Next431Rows49
