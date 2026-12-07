import Section4.Next431RowsValues55
import Section4.Next431Rows55_04
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
namespace Section4.Next431Rows55
open scoped BigOperators Classical
open PlainMiddleWindows PlainPsiWindowRational
open PlainFoldTableCertificate
open OrdinaryLowerParametric OrdinaryLowerNumerical
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section
open Next431MiddleSource55 Next431MiddleNumeric55

theorem bound_147_151_141 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (149/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 55 147 151 ≤ ((873295198611023557:ℝ)/50000000000000000000)+8346041788793/w+5117754065198790/w^2 := by
  have hg : 0 ≤ rowGap 141 := by norm_num [rowGap,Next431RowsValues55.gap_141,Next431Gap55.S]
  have hm := (PlainMiddleCertificate.inputs_147_151).1
  have hc := (PlainMiddleCertificate.inputs_147_151).2
  exact Next431Scaled55.row_window_bound_coeffs hlo hhi w hw hs (a:=147) (b:=151)
    (by omega) (by omega) 141 (by omega) hg ((270222551900827:ℝ)/10000000000000000) 3389729
    ((873295198611023557:ℝ)/50000000000000000000) 8346041788793 5117754065198790 hm hc
    (by norm_num [rowGap,Next431RowsValues55.gap_141,Next431Gap55.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues55.row_141,Next431RowsValues55.gap_141,Next431Gap55.S])
    (by norm_num [rowMass,Next431RowsValues55.row_141])

theorem bound_147_151_142 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (149/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 55 147 151 ≤ ((864110391542089521:ℝ)/50000000000000000000)+9975490903659/w+6089970347401696/w^2 := by
  have hg : 0 ≤ rowGap 142 := by norm_num [rowGap,Next431RowsValues55.gap_142,Next431Gap55.S]
  have hm := (PlainMiddleCertificate.inputs_147_151).1
  have hc := (PlainMiddleCertificate.inputs_147_151).2
  exact Next431Scaled55.row_window_bound_coeffs hlo hhi w hw hs (a:=147) (b:=151)
    (by omega) (by omega) 142 (by omega) hg ((270222551900827:ℝ)/10000000000000000) 3389729
    ((864110391542089521:ℝ)/50000000000000000000) 9975490903659 6089970347401696 hm hc
    (by norm_num [rowGap,Next431RowsValues55.gap_142,Next431Gap55.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues55.row_142,Next431RowsValues55.gap_142,Next431Gap55.S])
    (by norm_num [rowMass,Next431RowsValues55.row_142])

theorem bound_151_155_137 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (149/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 55 151 155 ≤ ((1739816751014508783:ℝ)/100000000000000000000)+9055066183692/w+5551379734231672/w^2 := by
  have hg : 0 ≤ rowGap 137 := by norm_num [rowGap,Next431RowsValues55.gap_137,Next431Gap55.S]
  have hm := (PlainMiddleCertificate.inputs_151_155).1
  have hc := (PlainMiddleCertificate.inputs_151_155).2
  exact Next431Scaled55.row_window_bound_coeffs hlo hhi w hw hs (a:=151) (b:=155)
    (by omega) (by omega) 137 (by omega) hg ((262852077649009:ℝ)/10000000000000000) 5435814
    ((1739816751014508783:ℝ)/100000000000000000000) 9055066183692 5551379734231672 hm hc
    (by norm_num [rowGap,Next431RowsValues55.gap_137,Next431Gap55.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues55.row_137,Next431RowsValues55.gap_137,Next431Gap55.S])
    (by norm_num [rowMass,Next431RowsValues55.row_137])

theorem bound_151_155_139 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (149/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 55 151 155 ≤ ((1712996994272974967:ℝ)/100000000000000000000)+11747941511364/w+7144294572759377/w^2 := by
  have hg : 0 ≤ rowGap 139 := by norm_num [rowGap,Next431RowsValues55.gap_139,Next431Gap55.S]
  have hm := (PlainMiddleCertificate.inputs_151_155).1
  have hc := (PlainMiddleCertificate.inputs_151_155).2
  exact Next431Scaled55.row_window_bound_coeffs hlo hhi w hw hs (a:=151) (b:=155)
    (by omega) (by omega) 139 (by omega) hg ((262852077649009:ℝ)/10000000000000000) 5435814
    ((1712996994272974967:ℝ)/100000000000000000000) 11747941511364 7144294572759377 hm hc
    (by norm_num [rowGap,Next431RowsValues55.gap_139,Next431Gap55.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues55.row_139,Next431RowsValues55.gap_139,Next431Gap55.S])
    (by norm_num [rowMass,Next431RowsValues55.row_139])

theorem bound_155_159_133 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (149/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 55 155 159 ≤ ((1737569356280004751:ℝ)/100000000000000000000)+9694546901212/w+5945460612238503/w^2 := by
  have hg : 0 ≤ rowGap 133 := by norm_num [rowGap,Next431RowsValues55.gap_133,Next431Gap55.S]
  have hm := (PlainMiddleCertificate.inputs_155_159).1
  have hc := (PlainMiddleCertificate.inputs_155_159).2
  exact Next431Scaled55.row_window_bound_coeffs hlo hhi w hw hs (a:=155) (b:=159)
    (by omega) (by omega) 133 (by omega) hg ((255908912953889:ℝ)/10000000000000000) 8724413
    ((1737569356280004751:ℝ)/100000000000000000000) 9694546901212 5945460612238503 hm hc
    (by norm_num [rowGap,Next431RowsValues55.gap_133,Next431Gap55.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues55.row_133,Next431RowsValues55.gap_133,Next431Gap55.S])
    (by norm_num [rowMass,Next431RowsValues55.row_133])

theorem bound_155_159_135 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (149/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 55 155 159 ≤ ((1723022281035780997:ℝ)/100000000000000000000)+11173261743833/w+6800601686537936/w^2 := by
  have hg : 0 ≤ rowGap 135 := by norm_num [rowGap,Next431RowsValues55.gap_135,Next431Gap55.S]
  have hm := (PlainMiddleCertificate.inputs_155_159).1
  have hc := (PlainMiddleCertificate.inputs_155_159).2
  exact Next431Scaled55.row_window_bound_coeffs hlo hhi w hw hs (a:=155) (b:=159)
    (by omega) (by omega) 135 (by omega) hg ((255908912953889:ℝ)/10000000000000000) 8724413
    ((1723022281035780997:ℝ)/100000000000000000000) 11173261743833 6800601686537936 hm hc
    (by norm_num [rowGap,Next431RowsValues55.gap_135,Next431Gap55.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues55.row_135,Next431RowsValues55.gap_135,Next431Gap55.S])
    (by norm_num [rowMass,Next431RowsValues55.row_135])

theorem bound_159_162_130 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (149/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 55 159 162 ≤ ((130378776891934539:ℝ)/10000000000000000000)+7748897403477/w+4753554246239655/w^2 := by
  have hg : 0 ≤ rowGap 130 := by norm_num [rowGap,Next431RowsValues55.gap_130,Next431Gap55.S]
  have hm := (PlainMiddleCertificate.inputs_159_162).1
  have hc := (PlainMiddleCertificate.inputs_159_162).2
  exact Next431Scaled55.row_window_bound_coeffs hlo hhi w hw hs (a:=159) (b:=162)
    (by omega) (by omega) 130 (by omega) hg ((93890710865819:ℝ)/5000000000000000) 9838693
    ((130378776891934539:ℝ)/10000000000000000000) 7748897403477 4753554246239655 hm hc
    (by norm_num [rowGap,Next431RowsValues55.gap_130,Next431Gap55.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues55.row_130,Next431RowsValues55.gap_130,Next431Gap55.S])
    (by norm_num [rowMass,Next431RowsValues55.row_130])

theorem bound_159_162_131 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (149/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 55 159 162 ≤ ((324608984636206683:ℝ)/25000000000000000000)+8262127096856/w+5050522688747999/w^2 := by
  have hg : 0 ≤ rowGap 131 := by norm_num [rowGap,Next431RowsValues55.gap_131,Next431Gap55.S]
  have hm := (PlainMiddleCertificate.inputs_159_162).1
  have hc := (PlainMiddleCertificate.inputs_159_162).2
  exact Next431Scaled55.row_window_bound_coeffs hlo hhi w hw hs (a:=159) (b:=162)
    (by omega) (by omega) 131 (by omega) hg ((93890710865819:ℝ)/5000000000000000) 9838693
    ((324608984636206683:ℝ)/25000000000000000000) 8262127096856 5050522688747999 hm hc
    (by norm_num [rowGap,Next431RowsValues55.gap_131,Next431Gap55.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues55.row_131,Next431RowsValues55.gap_131,Next431Gap55.S])
    (by norm_num [rowMass,Next431RowsValues55.row_131])

theorem bound_162_165_127 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (149/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 55 162 165 ≤ ((654317110131564491:ℝ)/50000000000000000000)+7841048511211/w+4814409005459387/w^2 := by
  have hg : 0 ≤ rowGap 127 := by norm_num [rowGap,Next431RowsValues55.gap_127,Next431Gap55.S]
  have hm := (PlainMiddleCertificate.inputs_162_165).1
  have hc := (PlainMiddleCertificate.inputs_162_165).2
  exact Next431Scaled55.row_window_bound_coeffs hlo hhi w hw hs (a:=162) (b:=165)
    (by omega) (by omega) 127 (by omega) hg ((36843532081699:ℝ)/2000000000000000) 14042725
    ((654317110131564491:ℝ)/50000000000000000000) 7841048511211 4814409005459387 hm hc
    (by norm_num [rowGap,Next431RowsValues55.gap_127,Next431Gap55.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues55.row_127,Next431RowsValues55.gap_127,Next431Gap55.S])
    (by norm_num [rowMass,Next431RowsValues55.row_127])

theorem bound_162_165_128 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (149/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 55 162 165 ≤ ((1302969649871692463:ℝ)/100000000000000000000)+8390986487026/w+5131967145119899/w^2 := by
  have hg : 0 ≤ rowGap 128 := by norm_num [rowGap,Next431RowsValues55.gap_128,Next431Gap55.S]
  have hm := (PlainMiddleCertificate.inputs_162_165).1
  have hc := (PlainMiddleCertificate.inputs_162_165).2
  exact Next431Scaled55.row_window_bound_coeffs hlo hhi w hw hs (a:=162) (b:=165)
    (by omega) (by omega) 128 (by omega) hg ((36843532081699:ℝ)/2000000000000000) 14042725
    ((1302969649871692463:ℝ)/100000000000000000000) 8390986487026 5131967145119899 hm hc
    (by norm_num [rowGap,Next431RowsValues55.gap_128,Next431Gap55.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues55.row_128,Next431RowsValues55.gap_128,Next431Gap55.S])
    (by norm_num [rowMass,Next431RowsValues55.row_128])

theorem bound_165_166_124 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (149/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 55 165 166 ≤ ((110464090403788557:ℝ)/25000000000000000000)+2461844136642/w+1523884550938418/w^2 := by
  have hg : 0 ≤ rowGap 124 := by norm_num [rowGap,Next431RowsValues55.gap_124,Next431Gap55.S]
  have hm := PlainMiddle166Inputs.inputs_165_166.1
  have hc := PlainMiddle166Inputs.inputs_165_166.2
  exact Next431Scaled55.row_window_bound_coeffs hlo hhi w hw hs (a:=165) (b:=166)
    (by omega) (by omega) 124 (by omega) hg ((2439683106777:ℝ)/400000000000000) 5903082
    ((110464090403788557:ℝ)/25000000000000000000) 2461844136642 1523884550938418 hm hc
    (by norm_num [rowGap,Next431RowsValues55.gap_124,Next431Gap55.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues55.row_124,Next431RowsValues55.gap_124,Next431Gap55.S])
    (by norm_num [rowMass,Next431RowsValues55.row_124])

theorem bound_165_166_127 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (149/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 55 165 166 ≤ ((433271814581548893:ℝ)/100000000000000000000)+3309083616384/w+2023813123219689/w^2 := by
  have hg : 0 ≤ rowGap 127 := by norm_num [rowGap,Next431RowsValues55.gap_127,Next431Gap55.S]
  have hm := PlainMiddle166Inputs.inputs_165_166.1
  have hc := PlainMiddle166Inputs.inputs_165_166.2
  exact Next431Scaled55.row_window_bound_coeffs hlo hhi w hw hs (a:=165) (b:=166)
    (by omega) (by omega) 127 (by omega) hg ((2439683106777:ℝ)/400000000000000) 5903082
    ((433271814581548893:ℝ)/100000000000000000000) 3309083616384 2023813123219689 hm hc
    (by norm_num [rowGap,Next431RowsValues55.gap_127,Next431Gap55.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues55.row_127,Next431RowsValues55.gap_127,Next431Gap55.S])
    (by norm_num [rowMass,Next431RowsValues55.row_127])

theorem bound_166_167_124 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (149/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 55 166 167 ≤ ((439000898622885789:ℝ)/100000000000000000000)+2782635740645/w+1715647126613750/w^2 := by
  have hg : 0 ≤ rowGap 124 := by norm_num [rowGap,Next431RowsValues55.gap_124,Next431Gap55.S]
  have hm := PlainMiddle167Inputs.inputs_166_167.1
  have hc := PlainMiddle167Inputs.inputs_166_167.2
  exact Next431Scaled55.row_window_bound_coeffs hlo hhi w hw hs (a:=166) (b:=167)
    (by omega) (by omega) 124 (by omega) hg ((12119584205093:ℝ)/2000000000000000) 6645914
    ((439000898622885789:ℝ)/100000000000000000000) 2782635740645 1715647126613750 hm hc
    (by norm_num [rowGap,Next431RowsValues55.gap_124,Next431Gap55.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues55.row_124,Next431RowsValues55.gap_124,Next431Gap55.S])
    (by norm_num [rowMass,Next431RowsValues55.row_124])

theorem bound_166_167_126 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (149/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 55 166 167 ≤ ((87031213666561377:ℝ)/20000000000000000000)+3161966441764/w+1934979637984568/w^2 := by
  have hg : 0 ≤ rowGap 126 := by norm_num [rowGap,Next431RowsValues55.gap_126,Next431Gap55.S]
  have hm := PlainMiddle167Inputs.inputs_166_167.1
  have hc := PlainMiddle167Inputs.inputs_166_167.2
  exact Next431Scaled55.row_window_bound_coeffs hlo hhi w hw hs (a:=166) (b:=167)
    (by omega) (by omega) 126 (by omega) hg ((12119584205093:ℝ)/2000000000000000) 6645914
    ((87031213666561377:ℝ)/20000000000000000000) 3161966441764 1934979637984568 hm hc
    (by norm_num [rowGap,Next431RowsValues55.gap_126,Next431Gap55.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues55.row_126,Next431RowsValues55.gap_126,Next431Gap55.S])
    (by norm_num [rowMass,Next431RowsValues55.row_126])

theorem bound_167_168_123 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (149/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 55 167 168 ≤ ((22191026673938523:ℝ)/5000000000000000000)+2428464090552/w+1499451834037599/w^2 := by
  have hg : 0 ≤ rowGap 123 := by norm_num [rowGap,Next431RowsValues55.gap_123,Next431Gap55.S]
  have hm := PlainTop45Tails.inputs_167_168.1
  have hc := PlainTop45Tails.inputs_167_168.2
  exact Next431Scaled55.row_window_bound_coeffs hlo hhi w hw hs (a:=167) (b:=168)
    (by omega) (by omega) 123 (by omega) hg ((1505245008488089:ℝ)/250000000000000000) 7482645
    ((22191026673938523:ℝ)/5000000000000000000) 2428464090552 1499451834037599 hm hc
    (by norm_num [rowGap,Next431RowsValues55.gap_123,Next431Gap55.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues55.row_123,Next431RowsValues55.gap_123,Next431Gap55.S])
    (by norm_num [rowMass,Next431RowsValues55.row_123])
end
end Section4.Next431Rows55
