import Section4.Next321RowsValues
import Section4.Next321Rows03
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
namespace Section4.Next321Rows
open scoped BigOperators Classical
open PlainMiddleWindows PlainPsiWindowRational Next318MiddleWindows Next318MiddleSource
open PlainFoldTableCertificate Next318MiddleNumeric
open OrdinaryLowerParametric OrdinaryLowerNumerical
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section

theorem bound_159_162 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 63) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next318MiddleWindows.windowSum N 159 162 ≤ ((4052950922947327:ℝ)/250000000000000000)+49066070771/w+18190488970909/w^2 := by
  have hg : 0 ≤ rowGap 84 := by norm_num [rowGap,Next321RowsValues.gap_84,Next318Gap.S]
  have hm := (PlainMiddleCertificate.inputs_159_162).1
  have hc := (PlainMiddleCertificate.inputs_159_162).2
  exact Next321Scaled.row_window_bound_coeffs hlo hhi w hw hs (a:=159) (b:=162)
    (by omega) (by omega) 84 (by omega) hg ((93890710865819:ℝ)/5000000000000000) 9838693
    ((4052950922947327:ℝ)/250000000000000000) 49066070771 18190488970909 hm hc
    (by norm_num [rowGap,Next321RowsValues.gap_84,Next318Gap.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next321RowsValues.row_84,Next321RowsValues.gap_84,Next318Gap.S])
    (by norm_num [rowMass,Next321RowsValues.row_84])

theorem bound_162_165 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 63) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next318MiddleWindows.windowSum N 162 165 ≤ ((8242518209559687:ℝ)/500000000000000000)+50573109482/w+18861854045110/w^2 := by
  have hg : 0 ≤ rowGap 81 := by norm_num [rowGap,Next321RowsValues.gap_81,Next318Gap.S]
  have hm := (PlainMiddleCertificate.inputs_162_165).1
  have hc := (PlainMiddleCertificate.inputs_162_165).2
  exact Next321Scaled.row_window_bound_coeffs hlo hhi w hw hs (a:=162) (b:=165)
    (by omega) (by omega) 81 (by omega) hg ((36843532081699:ℝ)/2000000000000000) 14042725
    ((8242518209559687:ℝ)/500000000000000000) 50573109482 18861854045110 hm hc
    (by norm_num [rowGap,Next321RowsValues.gap_81,Next318Gap.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next321RowsValues.row_81,Next321RowsValues.gap_81,Next318Gap.S])
    (by norm_num [rowMass,Next321RowsValues.row_81])

theorem bound_165_166 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 63) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next318MiddleWindows.windowSum N 165 166 ≤ ((1364495428164529:ℝ)/250000000000000000)+21361090130/w+7928879266689/w^2 := by
  have hg : 0 ≤ rowGap 81 := by norm_num [rowGap,Next321RowsValues.gap_81,Next318Gap.S]
  have hm := PlainMiddle166Inputs.inputs_165_166.1
  have hc := PlainMiddle166Inputs.inputs_165_166.2
  exact Next321Scaled.row_window_bound_coeffs hlo hhi w hw hs (a:=165) (b:=166)
    (by omega) (by omega) 81 (by omega) hg ((2439683106777:ℝ)/400000000000000) 5903082
    ((1364495428164529:ℝ)/250000000000000000) 21361090130 7928879266689 hm hc
    (by norm_num [rowGap,Next321RowsValues.gap_81,Next318Gap.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next321RowsValues.row_81,Next321RowsValues.gap_81,Next318Gap.S])
    (by norm_num [rowMass,Next321RowsValues.row_81])

theorem bound_166_167 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 63) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next318MiddleWindows.windowSum N 166 167 ≤ ((1131638811556977:ℝ)/200000000000000000)+16628223535/w+6294748376725/w^2 := by
  have hg : 0 ≤ rowGap 77 := by norm_num [rowGap,Next321RowsValues.gap_77,Next318Gap.S]
  have hm := PlainMiddle167Inputs.inputs_166_167.1
  have hc := PlainMiddle167Inputs.inputs_166_167.2
  exact Next321Scaled.row_window_bound_coeffs hlo hhi w hw hs (a:=166) (b:=167)
    (by omega) (by omega) 77 (by omega) hg ((12119584205093:ℝ)/2000000000000000) 6645914
    ((1131638811556977:ℝ)/200000000000000000) 16628223535 6294748376725 hm hc
    (by norm_num [rowGap,Next321RowsValues.gap_77,Next318Gap.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next321RowsValues.row_77,Next321RowsValues.gap_77,Next318Gap.S])
    (by norm_num [rowMass,Next321RowsValues.row_77])

theorem bound_167_168 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 63) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next318MiddleWindows.windowSum N 167 168 ≤ ((5621954165033871:ℝ)/1000000000000000000)+18812115243/w+7087267073778/w^2 := by
  have hg : 0 ≤ rowGap 77 := by norm_num [rowGap,Next321RowsValues.gap_77,Next318Gap.S]
  have hm := PlainTop45Tails.inputs_167_168.1
  have hc := PlainTop45Tails.inputs_167_168.2
  exact Next321Scaled.row_window_bound_coeffs hlo hhi w hw hs (a:=167) (b:=168)
    (by omega) (by omega) 77 (by omega) hg ((1505245008488089:ℝ)/250000000000000000) 7482645
    ((5621954165033871:ℝ)/1000000000000000000) 18812115243 7087267073778 hm hc
    (by norm_num [rowGap,Next321RowsValues.gap_77,Next318Gap.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next321RowsValues.row_77,Next321RowsValues.gap_77,Next318Gap.S])
    (by norm_num [rowMass,Next321RowsValues.row_77])

theorem bound_168_169 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 63) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next318MiddleWindows.windowSum N 168 169 ≤ ((55862618669839:ℝ)/10000000000000000)+21283520722/w+7980007683119/w^2 := by
  have hg : 0 ≤ rowGap 77 := by norm_num [rowGap,Next321RowsValues.gap_77,Next318Gap.S]
  have hm := PlainTop45Tails.inputs_168_169.1
  have hc := PlainTop45Tails.inputs_168_169.2
  exact Next321Scaled.row_window_bound_coeffs hlo hhi w hw hs (a:=168) (b:=169)
    (by omega) (by omega) 77 (by omega) hg ((5982754426340441:ℝ)/1000000000000000000) 8425189
    ((55862618669839:ℝ)/10000000000000000) 21283520722 7980007683119 hm hc
    (by norm_num [rowGap,Next321RowsValues.gap_77,Next318Gap.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next321RowsValues.row_77,Next321RowsValues.gap_77,Next318Gap.S])
    (by norm_num [rowMass,Next321RowsValues.row_77])

theorem bound_169_170 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 63) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next318MiddleWindows.windowSum N 169 170 ≤ ((1387775464342823:ℝ)/250000000000000000)+24080352477/w+8985686783945/w^2 := by
  have hg : 0 ≤ rowGap 77 := by norm_num [rowGap,Next321RowsValues.gap_77,Next318Gap.S]
  have hm := PlainTop45Tails.inputs_169_170.1
  have hc := PlainTop45Tails.inputs_169_170.2
  exact Next321Scaled.row_window_bound_coeffs hlo hhi w hw hs (a:=169) (b:=170)
    (by omega) (by omega) 77 (by omega) hg ((1486274721766031:ℝ)/250000000000000000) 9486972
    ((1387775464342823:ℝ)/250000000000000000) 24080352477 8985686783945 hm hc
    (by norm_num [rowGap,Next321RowsValues.gap_77,Next318Gap.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next321RowsValues.row_77,Next321RowsValues.gap_77,Next318Gap.S])
    (by norm_num [rowMass,Next321RowsValues.row_77])

theorem bound_170_171 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 63) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next318MiddleWindows.windowSum N 170 171 ≤ ((5822167182541249:ℝ)/1000000000000000000)+17717884832/w+6793543096573/w^2 := by
  have hg : 0 ≤ rowGap 72 := by norm_num [rowGap,Next321RowsValues.gap_72,Next318Gap.S]
  have hm := Extension278Tail171.inputs_170_171.1
  have hc := Extension278Tail171.inputs_170_171.2
  exact Next321Scaled.row_window_bound_coeffs hlo hhi w hw hs (a:=170) (b:=171)
    (by omega) (by omega) 72 (by omega) hg ((184624933783681:ℝ)/31250000000000000) 10683130
    ((5822167182541249:ℝ)/1000000000000000000) 17717884832 6793543096573 hm hc
    (by norm_num [rowGap,Next321RowsValues.gap_72,Next318Gap.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next321RowsValues.row_72,Next321RowsValues.gap_72,Next318Gap.S])
    (by norm_num [rowMass,Next321RowsValues.row_72])

theorem bound_171_172 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 63) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next318MiddleWindows.windowSum N 171 172 ≤ ((5786136598424449:ℝ)/1000000000000000000)+20049169761/w+7650497144943/w^2 := by
  have hg : 0 ≤ rowGap 72 := by norm_num [rowGap,Next321RowsValues.gap_72,Next318Gap.S]
  have hm := (Next321Tails.inputs_171_172).1
  have hc := (Next321Tails.inputs_171_172).2
  exact Next321Scaled.row_window_bound_coeffs hlo hhi w hw hs (a:=171) (b:=172)
    (by omega) (by omega) 72 (by omega) hg ((2935718066085963:ℝ)/500000000000000000) 12030726
    ((5786136598424449:ℝ)/1000000000000000000) 20049169761 7650497144943 hm hc
    (by norm_num [rowGap,Next321RowsValues.gap_72,Next318Gap.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next321RowsValues.row_72,Next321RowsValues.gap_72,Next318Gap.S])
    (by norm_num [rowMass,Next321RowsValues.row_72])

theorem bound_172_173 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 63) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next318MiddleWindows.windowSum N 172 173 ≤ ((2875311936290457:ℝ)/500000000000000000)+22687819096/w+8615983130474/w^2 := by
  have hg : 0 ≤ rowGap 72 := by norm_num [rowGap,Next321RowsValues.gap_72,Next318Gap.S]
  have hm := (Next321Tails.inputs_172_173).1
  have hc := (Next321Tails.inputs_172_173).2
  exact Next321Scaled.row_window_bound_coeffs hlo hhi w hw hs (a:=172) (b:=173)
    (by omega) (by omega) 72 (by omega) hg ((1458849968958389:ℝ)/250000000000000000) 13548993
    ((2875311936290457:ℝ)/500000000000000000) 22687819096 8615983130474 hm hc
    (by norm_num [rowGap,Next321RowsValues.gap_72,Next318Gap.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next321RowsValues.row_72,Next321RowsValues.gap_72,Next318Gap.S])
    (by norm_num [rowMass,Next321RowsValues.row_72])

theorem bound_173_174 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 63) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next318MiddleWindows.windowSum N 173 174 ≤ ((5999933183877913:ℝ)/1000000000000000000)+16069532612/w+6326793896936/w^2 := by
  have hg : 0 ≤ rowGap 69 := by norm_num [rowGap,Next321RowsValues.gap_69,Next318Gap.S]
  have hm := (Next321Tails.inputs_173_174).1
  have hc := (Next321Tails.inputs_173_174).2
  exact Next321Scaled.row_window_bound_coeffs hlo hhi w hw hs (a:=173) (b:=174)
    (by omega) (by omega) 69 (by omega) hg ((2899937852049741:ℝ)/500000000000000000) 15259613
    ((5999933183877913:ℝ)/1000000000000000000) 16069532612 6326793896936 hm hc
    (by norm_num [rowGap,Next321RowsValues.gap_69,Next318Gap.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next321RowsValues.row_69,Next321RowsValues.gap_69,Next318Gap.S])
    (by norm_num [rowMass,Next321RowsValues.row_69])

theorem bound_174_175 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 63) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next318MiddleWindows.windowSum N 174 175 ≤ ((5963698912310657:ℝ)/1000000000000000000)+18187073117/w+7125923058758/w^2 := by
  have hg : 0 ≤ rowGap 69 := by norm_num [rowGap,Next321RowsValues.gap_69,Next318Gap.S]
  have hm := (Next321Tails.inputs_174_175).1
  have hc := (Next321Tails.inputs_174_175).2
  exact Next321Scaled.row_window_bound_coeffs hlo hhi w hw hs (a:=174) (b:=175)
    (by omega) (by omega) 69 (by omega) hg ((5764849602161653:ℝ)/1000000000000000000) 17187035
    ((5963698912310657:ℝ)/1000000000000000000) 18187073117 7125923058758 hm hc
    (by norm_num [rowGap,Next321RowsValues.gap_69,Next318Gap.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next321RowsValues.row_69,Next321RowsValues.gap_69,Next318Gap.S])
    (by norm_num [rowMass,Next321RowsValues.row_69])
end
end Section4.Next321Rows
