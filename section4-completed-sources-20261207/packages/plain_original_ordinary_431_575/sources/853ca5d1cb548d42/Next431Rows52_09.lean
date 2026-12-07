import Section4.Next431RowsValues52
import Section4.Next431Rows52_08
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

theorem bound_188_189_87 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1129/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 52 188 189 ≤ ((502254671893611101:ℝ)/100000000000000000000)+777312236972/w+403052893350636/w^2 := by
  have hg : 0 ≤ rowGap 87 := by norm_num [rowGap,Next431RowsValues52.gap_87,Next431Gap52.S]
  have hm := (Next431Tails.inputs_188_189).1
  have hc := (Next431Tails.inputs_188_189).2
  exact Next431Scaled52.row_window_bound_coeffs hlo hhi w hw hs (a:=188) (b:=189)
    (by omega) (by omega) 87 (by omega) hg ((1064087681989361:ℝ)/200000000000000000) 91278183
    ((502254671893611101:ℝ)/100000000000000000000) 777312236972 403052893350636 hm hc
    (by norm_num [rowGap,Next431RowsValues52.gap_87,Next431Gap52.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues52.row_87,Next431RowsValues52.gap_87,Next431Gap52.S])
    (by norm_num [rowMass,Next431RowsValues52.row_87])

theorem bound_189_190_84 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1129/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 52 189 190 ≤ ((514820101530525121:ℝ)/100000000000000000000)+655244085855/w+343572324717280/w^2 := by
  have hg : 0 ≤ rowGap 84 := by norm_num [rowGap,Next431RowsValues52.gap_84,Next431Gap52.S]
  have hm := (Next431Tails.inputs_189_190).1
  have hc := (Next431Tails.inputs_189_190).2
  exact Next431Scaled52.row_window_bound_coeffs hlo hhi w hw hs (a:=189) (b:=190)
    (by omega) (by omega) 84 (by omega) hg ((5291587577261847:ℝ)/1000000000000000000) 102870369
    ((514820101530525121:ℝ)/100000000000000000000) 655244085855 343572324717280 hm hc
    (by norm_num [rowGap,Next431RowsValues52.gap_84,Next431Gap52.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues52.row_84,Next431RowsValues52.gap_84,Next431Gap52.S])
    (by norm_num [rowMass,Next431RowsValues52.row_84])

theorem bound_189_190_87 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1129/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 52 189 190 ≤ ((499531124624094653:ℝ)/100000000000000000000)+879702245745/w+454239978303441/w^2 := by
  have hg : 0 ≤ rowGap 87 := by norm_num [rowGap,Next431RowsValues52.gap_87,Next431Gap52.S]
  have hm := (Next431Tails.inputs_189_190).1
  have hc := (Next431Tails.inputs_189_190).2
  exact Next431Scaled52.row_window_bound_coeffs hlo hhi w hw hs (a:=189) (b:=190)
    (by omega) (by omega) 87 (by omega) hg ((5291587577261847:ℝ)/1000000000000000000) 102870369
    ((499531124624094653:ℝ)/100000000000000000000) 879702245745 454239978303441 hm hc
    (by norm_num [rowGap,Next431RowsValues52.gap_87,Next431Gap52.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues52.row_87,Next431RowsValues52.gap_87,Next431Gap52.S])
    (by norm_num [rowMass,Next431RowsValues52.row_87])

theorem bound_190_191_84 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1129/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 52 190 191 ≤ ((128011596446510917:ℝ)/25000000000000000000)+741602349681/w+387218935660627/w^2 := by
  have hg : 0 ≤ rowGap 84 := by norm_num [rowGap,Next431RowsValues52.gap_84,Next431Gap52.S]
  have hm := (Next431Tails.inputs_190_191).1
  have hc := (Next431Tails.inputs_190_191).2
  exact Next431Scaled52.row_window_bound_coeffs hlo hhi w hw hs (a:=190) (b:=191)
    (by omega) (by omega) 84 (by omega) hg ((5263077890610687:ℝ)/1000000000000000000) 115938776
    ((128011596446510917:ℝ)/25000000000000000000) 741602349681 387218935660627 hm hc
    (by norm_num [rowGap,Next431RowsValues52.gap_84,Next431Gap52.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues52.row_84,Next431RowsValues52.gap_84,Next431Gap52.S])
    (by norm_num [rowMass,Next431RowsValues52.row_84])

theorem bound_191_192_84 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1129/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 52 191 192 ≤ ((509305157768382557:ℝ)/100000000000000000000)+839356094404/w+436425219563898/w^2 := by
  have hg : 0 ≤ rowGap 84 := by norm_num [rowGap,Next431RowsValues52.gap_84,Next431Gap52.S]
  have hm := (Next431Tails.inputs_191_192).1
  have hc := (Next431Tails.inputs_191_192).2
  exact Next431Scaled52.row_window_bound_coeffs hlo hhi w hw hs (a:=191) (b:=192)
    (by omega) (by omega) 84 (by omega) hg ((1308725532409481:ℝ)/250000000000000000) 130671827
    ((509305157768382557:ℝ)/100000000000000000000) 839356094404 436425219563898 hm hc
    (by norm_num [rowGap,Next431RowsValues52.gap_84,Next431Gap52.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues52.row_84,Next431RowsValues52.gap_84,Next431Gap52.S])
    (by norm_num [rowMass,Next431RowsValues52.row_84])

theorem bound_192_193_84 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1129/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 52 192 193 ≤ ((101319148051804769:ℝ)/20000000000000000000)+950010401886/w+491900952822781/w^2 := by
  have hg : 0 ≤ rowGap 84 := by norm_num [rowGap,Next431RowsValues52.gap_84,Next431Gap52.S]
  have hm := (Next431Tails.inputs_192_193).1
  have hc := (Next431Tails.inputs_192_193).2
  exact Next431Scaled52.row_window_bound_coeffs hlo hhi w hw hs (a:=192) (b:=193)
    (by omega) (by omega) 84 (by omega) hg ((5207053333540967:ℝ)/1000000000000000000) 147282039
    ((101319148051804769:ℝ)/20000000000000000000) 950010401886 491900952822781 hm hc
    (by norm_num [rowGap,Next431RowsValues52.gap_84,Next431Gap52.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues52.row_84,Next431RowsValues52.gap_84,Next431Gap52.S])
    (by norm_num [rowMass,Next431RowsValues52.row_84])
end
end Section4.Next431Rows52
