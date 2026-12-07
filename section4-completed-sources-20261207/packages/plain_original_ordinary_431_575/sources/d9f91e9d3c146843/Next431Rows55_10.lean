import Section4.Next431RowsValues55
import Section4.Next431Rows55_09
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

theorem bound_200_201_87 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (149/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 55 200 201 ≤ ((124217179065677761:ℝ)/25000000000000000000)+3618638138141/w+2284969934591035/w^2 := by
  have hg : 0 ≤ rowGap 87 := by norm_num [rowGap,Next431RowsValues55.gap_87,Next431Gap55.S]
  have hm := (Next431Tails.inputs_200_201).1
  have hc := (Next431Tails.inputs_200_201).2
  exact Next431Scaled55.row_window_bound_coeffs hlo hhi w hw hs (a:=200) (b:=201)
    (by omega) (by omega) 87 (by omega) hg ((1248817752881163:ℝ)/250000000000000000) 384050485
    ((124217179065677761:ℝ)/25000000000000000000) 3618638138141 2284969934591035 hm hc
    (by norm_num [rowGap,Next431RowsValues55.gap_87,Next431Gap55.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues55.row_87,Next431RowsValues55.gap_87,Next431Gap55.S])
    (by norm_num [rowMass,Next431RowsValues55.row_87])

theorem bound_200_201_90 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (149/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 55 200 201 ≤ ((120746026256158809:ℝ)/25000000000000000000)+4835684640535/w+3007801446843944/w^2 := by
  have hg : 0 ≤ rowGap 90 := by norm_num [rowGap,Next431RowsValues55.gap_90,Next431Gap55.S]
  have hm := (Next431Tails.inputs_200_201).1
  have hc := (Next431Tails.inputs_200_201).2
  exact Next431Scaled55.row_window_bound_coeffs hlo hhi w hw hs (a:=200) (b:=201)
    (by omega) (by omega) 90 (by omega) hg ((1248817752881163:ℝ)/250000000000000000) 384050485
    ((120746026256158809:ℝ)/25000000000000000000) 4835684640535 3007801446843944 hm hc
    (by norm_num [rowGap,Next431RowsValues55.gap_90,Next431Gap55.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues55.row_90,Next431RowsValues55.gap_90,Next431Gap55.S])
    (by norm_num [rowMass,Next431RowsValues55.row_90])

theorem bound_201_202_90 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (149/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 55 201 202 ≤ ((480549075597615073:ℝ)/100000000000000000000)+5473392552935/w+3391077171499107/w^2 := by
  have hg : 0 ≤ rowGap 90 := by norm_num [rowGap,Next431RowsValues55.gap_90,Next431Gap55.S]
  have hm := (Next431Tails.inputs_201_202).1
  have hc := (Next431Tails.inputs_201_202).2
  exact Next431Scaled55.row_window_bound_coeffs hlo hhi w hw hs (a:=201) (b:=202)
    (by omega) (by omega) 90 (by omega) hg ((621260834977503:ℝ)/125000000000000000) 432988964
    ((480549075597615073:ℝ)/100000000000000000000) 5473392552935 3391077171499107 hm hc
    (by norm_num [rowGap,Next431RowsValues55.gap_90,Next431Gap55.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues55.row_90,Next431RowsValues55.gap_90,Next431Gap55.S])
    (by norm_num [rowMass,Next431RowsValues55.row_90])

theorem bound_202_203_87 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (149/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 55 202 203 ≤ ((122971339410440881:ℝ)/25000000000000000000)+4636473134158/w+2904489965689090/w^2 := by
  have hg : 0 ≤ rowGap 87 := by norm_num [rowGap,Next431RowsValues55.gap_87,Next431Gap55.S]
  have hm := (Next431Tails.inputs_202_203).1
  have hc := (Next431Tails.inputs_202_203).2
  exact Next431Scaled55.row_window_bound_coeffs hlo hhi w hw hs (a:=202) (b:=203)
    (by omega) (by omega) 87 (by omega) hg ((1236292700465663:ℝ)/250000000000000000) 488177443
    ((122971339410440881:ℝ)/25000000000000000000) 4636473134158 2904489965689090 hm hc
    (by norm_num [rowGap,Next431RowsValues55.gap_87,Next431Gap55.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues55.row_87,Next431RowsValues55.gap_87,Next431Gap55.S])
    (by norm_num [rowMass,Next431RowsValues55.row_87])
end
end Section4.Next431Rows55
