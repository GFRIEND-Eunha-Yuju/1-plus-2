import Section4.Next318RowsValues
import Section4.Next318Rows03
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
namespace Section4.Next318Rows
open scoped BigOperators Classical
open PlainMiddleWindows PlainPsiWindowRational Next318MiddleWindows Next318MiddleSource
open PlainFoldTableCertificate Next318MiddleNumeric
open OrdinaryLowerParametric OrdinaryLowerNumerical
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section

theorem bound_147_151 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1971/32)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next318MiddleWindows.windowSum N 147 151 ≤ ((21462839196121791:ℝ)/1000000000000000000)+38285585609/w+13767691614515/w^2 := by
  have hg : 0 ≤ rowGap 93 := by norm_num [rowGap,Next318RowsValues.gap_93,Next318Gap.S]
  have hm := (PlainMiddleCertificate.inputs_147_151).1
  have hc := (PlainMiddleCertificate.inputs_147_151).2
  exact Next318Scaled.row_window_bound_coeffs hlo hhi w hw hs (a:=147) (b:=151)
    (by omega) (by omega) 93 (by omega) hg ((270222551900827:ℝ)/10000000000000000) 3389729
    ((21462839196121791:ℝ)/1000000000000000000) 38285585609 13767691614515 hm hc
    (by norm_num [rowGap,Next318RowsValues.gap_93,Next318Gap.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next318RowsValues.row_93,Next318RowsValues.gap_93,Next318Gap.S])
    (by norm_num [rowMass,Next318RowsValues.row_93])

theorem bound_151_155 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1971/32)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next318MiddleWindows.windowSum N 151 155 ≤ ((214027927274833:ℝ)/10000000000000000)+47218237517/w+16919033429430/w^2 := by
  have hg : 0 ≤ rowGap 90 := by norm_num [rowGap,Next318RowsValues.gap_90,Next318Gap.S]
  have hm := (PlainMiddleCertificate.inputs_151_155).1
  have hc := (PlainMiddleCertificate.inputs_151_155).2
  exact Next318Scaled.row_window_bound_coeffs hlo hhi w hw hs (a:=151) (b:=155)
    (by omega) (by omega) 90 (by omega) hg ((262852077649009:ℝ)/10000000000000000) 5435814
    ((214027927274833:ℝ)/10000000000000000) 47218237517 16919033429430 hm hc
    (by norm_num [rowGap,Next318RowsValues.gap_90,Next318Gap.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next318RowsValues.row_90,Next318RowsValues.gap_90,Next318Gap.S])
    (by norm_num [rowMass,Next318RowsValues.row_90])

theorem bound_155_159 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1971/32)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next318MiddleWindows.windowSum N 155 159 ≤ ((21436972549549447:ℝ)/1000000000000000000)+57670649252/w+20607543196460/w^2 := by
  have hg : 0 ≤ rowGap 87 := by norm_num [rowGap,Next318RowsValues.gap_87,Next318Gap.S]
  have hm := (PlainMiddleCertificate.inputs_155_159).1
  have hc := (PlainMiddleCertificate.inputs_155_159).2
  exact Next318Scaled.row_window_bound_coeffs hlo hhi w hw hs (a:=155) (b:=159)
    (by omega) (by omega) 87 (by omega) hg ((255908912953889:ℝ)/10000000000000000) 8724413
    ((21436972549549447:ℝ)/1000000000000000000) 57670649252 20607543196460 hm hc
    (by norm_num [rowGap,Next318RowsValues.gap_87,Next318Gap.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next318RowsValues.row_87,Next318RowsValues.gap_87,Next318Gap.S])
    (by norm_num [rowMass,Next318RowsValues.row_87])

theorem bound_159_162 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1971/32)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next318MiddleWindows.windowSum N 159 162 ≤ ((1050246610862301:ℝ)/62500000000000000)+34923394531/w+12758819706155/w^2 := by
  have hg : 0 ≤ rowGap 81 := by norm_num [rowGap,Next318RowsValues.gap_81,Next318Gap.S]
  have hm := (PlainMiddleCertificate.inputs_159_162).1
  have hc := (PlainMiddleCertificate.inputs_159_162).2
  exact Next318Scaled.row_window_bound_coeffs hlo hhi w hw hs (a:=159) (b:=162)
    (by omega) (by omega) 81 (by omega) hg ((93890710865819:ℝ)/5000000000000000) 9838693
    ((1050246610862301:ℝ)/62500000000000000) 34923394531 12758819706155 hm hc
    (by norm_num [rowGap,Next318RowsValues.gap_81,Next318Gap.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next318RowsValues.row_81,Next318RowsValues.gap_81,Next318Gap.S])
    (by norm_num [rowMass,Next318RowsValues.row_81])

theorem bound_162_165 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1971/32)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next318MiddleWindows.windowSum N 162 165 ≤ ((8242518209559687:ℝ)/500000000000000000)+50573109482/w+18210609524874/w^2 := by
  have hg : 0 ≤ rowGap 81 := by norm_num [rowGap,Next318RowsValues.gap_81,Next318Gap.S]
  have hm := (PlainMiddleCertificate.inputs_162_165).1
  have hc := (PlainMiddleCertificate.inputs_162_165).2
  exact Next318Scaled.row_window_bound_coeffs hlo hhi w hw hs (a:=162) (b:=165)
    (by omega) (by omega) 81 (by omega) hg ((36843532081699:ℝ)/2000000000000000) 14042725
    ((8242518209559687:ℝ)/500000000000000000) 50573109482 18210609524874 hm hc
    (by norm_num [rowGap,Next318RowsValues.gap_81,Next318Gap.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next318RowsValues.row_81,Next318RowsValues.gap_81,Next318Gap.S])
    (by norm_num [rowMass,Next318RowsValues.row_81])

theorem bound_165_166 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1971/32)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next318MiddleWindows.windowSum N 165 166 ≤ ((2847498772243949:ℝ)/500000000000000000)+14698346503/w+5398635758626/w^2 := by
  have hg : 0 ≤ rowGap 77 := by norm_num [rowGap,Next318RowsValues.gap_77,Next318Gap.S]
  have hm := PlainMiddle166Inputs.inputs_165_166.1
  have hc := PlainMiddle166Inputs.inputs_165_166.2
  exact Next318Scaled.row_window_bound_coeffs hlo hhi w hw hs (a:=165) (b:=166)
    (by omega) (by omega) 77 (by omega) hg ((2439683106777:ℝ)/400000000000000) 5903082
    ((2847498772243949:ℝ)/500000000000000000) 14698346503 5398635758626 hm hc
    (by norm_num [rowGap,Next318RowsValues.gap_77,Next318Gap.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next318RowsValues.row_77,Next318RowsValues.gap_77,Next318Gap.S])
    (by norm_num [rowMass,Next318RowsValues.row_77])

theorem bound_166_167 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1971/32)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next318MiddleWindows.windowSum N 166 167 ≤ ((1131638811556977:ℝ)/200000000000000000)+16628223535/w+6077989255299/w^2 := by
  have hg : 0 ≤ rowGap 77 := by norm_num [rowGap,Next318RowsValues.gap_77,Next318Gap.S]
  have hm := PlainMiddle167Inputs.inputs_166_167.1
  have hc := PlainMiddle167Inputs.inputs_166_167.2
  exact Next318Scaled.row_window_bound_coeffs hlo hhi w hw hs (a:=166) (b:=167)
    (by omega) (by omega) 77 (by omega) hg ((12119584205093:ℝ)/2000000000000000) 6645914
    ((1131638811556977:ℝ)/200000000000000000) 16628223535 6077989255299 hm hc
    (by norm_num [rowGap,Next318RowsValues.gap_77,Next318Gap.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next318RowsValues.row_77,Next318RowsValues.gap_77,Next318Gap.S])
    (by norm_num [rowMass,Next318RowsValues.row_77])

theorem bound_167_168 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1971/32)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next318MiddleWindows.windowSum N 167 168 ≤ ((5621954165033871:ℝ)/1000000000000000000)+18812115243/w+6843217638871/w^2 := by
  have hg : 0 ≤ rowGap 77 := by norm_num [rowGap,Next318RowsValues.gap_77,Next318Gap.S]
  have hm := PlainTop45Tails.inputs_167_168.1
  have hc := PlainTop45Tails.inputs_167_168.2
  exact Next318Scaled.row_window_bound_coeffs hlo hhi w hw hs (a:=167) (b:=168)
    (by omega) (by omega) 77 (by omega) hg ((1505245008488089:ℝ)/250000000000000000) 7482645
    ((5621954165033871:ℝ)/1000000000000000000) 18812115243 6843217638871 hm hc
    (by norm_num [rowGap,Next318RowsValues.gap_77,Next318Gap.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next318RowsValues.row_77,Next318RowsValues.gap_77,Next318Gap.S])
    (by norm_num [rowMass,Next318RowsValues.row_77])

theorem bound_168_169 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1971/32)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next318MiddleWindows.windowSum N 168 169 ≤ ((184244927297013:ℝ)/31250000000000000)+13838218003/w+5174016752975/w^2 := by
  have hg : 0 ≤ rowGap 72 := by norm_num [rowGap,Next318RowsValues.gap_72,Next318Gap.S]
  have hm := PlainTop45Tails.inputs_168_169.1
  have hc := PlainTop45Tails.inputs_168_169.2
  exact Next318Scaled.row_window_bound_coeffs hlo hhi w hw hs (a:=168) (b:=169)
    (by omega) (by omega) 72 (by omega) hg ((5982754426340441:ℝ)/1000000000000000000) 8425189
    ((184244927297013:ℝ)/31250000000000000) 13838218003 5174016752975 hm hc
    (by norm_num [rowGap,Next318RowsValues.gap_72,Next318Gap.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next318RowsValues.row_72,Next318RowsValues.gap_72,Next318Gap.S])
    (by norm_num [rowMass,Next318RowsValues.row_72])

theorem bound_169_170 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1971/32)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next318MiddleWindows.windowSum N 169 170 ≤ ((5858729189475057:ℝ)/1000000000000000000)+15658121752/w+5826071327659/w^2 := by
  have hg : 0 ≤ rowGap 72 := by norm_num [rowGap,Next318RowsValues.gap_72,Next318Gap.S]
  have hm := PlainTop45Tails.inputs_169_170.1
  have hc := PlainTop45Tails.inputs_169_170.2
  exact Next318Scaled.row_window_bound_coeffs hlo hhi w hw hs (a:=169) (b:=170)
    (by omega) (by omega) 72 (by omega) hg ((1486274721766031:ℝ)/250000000000000000) 9486972
    ((5858729189475057:ℝ)/1000000000000000000) 15658121752 5826071327659 hm hc
    (by norm_num [rowGap,Next318RowsValues.gap_72,Next318Gap.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next318RowsValues.row_72,Next318RowsValues.gap_72,Next318Gap.S])
    (by norm_num [rowMass,Next318RowsValues.row_72])

theorem bound_170_171 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1971/32)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next318MiddleWindows.windowSum N 170 171 ≤ ((1222356972646979:ℝ)/200000000000000000)+11086389020/w+4278590981397/w^2 := by
  have hg : 0 ≤ rowGap 69 := by norm_num [rowGap,Next318RowsValues.gap_69,Next318Gap.S]
  have hm := Extension278Tail171.inputs_170_171.1
  have hc := Extension278Tail171.inputs_170_171.2
  exact Next318Scaled.row_window_bound_coeffs hlo hhi w hw hs (a:=170) (b:=171)
    (by omega) (by omega) 69 (by omega) hg ((184624933783681:ℝ)/31250000000000000) 10683130
    ((1222356972646979:ℝ)/200000000000000000) 11086389020 4278590981397 hm hc
    (by norm_num [rowGap,Next318RowsValues.gap_69,Next318Gap.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next318RowsValues.row_69,Next318RowsValues.gap_69,Next318Gap.S])
    (by norm_num [rowMass,Next318RowsValues.row_69])
end
end Section4.Next318Rows
