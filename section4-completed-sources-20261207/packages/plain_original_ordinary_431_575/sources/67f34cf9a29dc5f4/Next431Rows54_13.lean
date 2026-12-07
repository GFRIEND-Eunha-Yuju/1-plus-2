import Section4.Next431RowsValues54
import Section4.Next431Rows54_12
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

theorem bound_198_199_87 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 198 199 ≤ ((493123308596391393:ℝ)/100000000000000000000)+2774873278952/w+1626897047916562/w^2 := by
  have hg : 0 ≤ rowGap 87 := by norm_num [rowGap,Next431RowsValues54.gap_87,Next431Gap54.S]
  have hm := (Next431Tails.inputs_198_199).1
  have hc := (Next431Tails.inputs_198_199).2
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=198) (b:=199)
    (by omega) (by omega) 87 (by omega) hg ((504646553664661:ℝ)/100000000000000000) 302168491
    ((493123308596391393:ℝ)/100000000000000000000) 2774873278952 1626897047916562 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_87,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_87,Next431RowsValues54.gap_87,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_87])

theorem bound_199_200_87 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 199 200 ≤ ((19624336461633489:ℝ)/4000000000000000000)+3140872262713/w+1834101067929589/w^2 := by
  have hg : 0 ≤ rowGap 87 := by norm_num [rowGap,Next431RowsValues54.gap_87,Next431Gap54.S]
  have hm := (Next431Tails.inputs_199_200).1
  have hc := (Next431Tails.inputs_199_200).2
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=199) (b:=200)
    (by omega) (by omega) 87 (by omega) hg ((1004145777605569:ℝ)/200000000000000000) 340653118
    ((19624336461633489:ℝ)/4000000000000000000) 3140872262713 1834101067929589 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_87,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_87,Next431RowsValues54.gap_87,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_87])
end
end Section4.Next431Rows54
