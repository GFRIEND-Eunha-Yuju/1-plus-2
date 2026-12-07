import Section4.Next431RowsValues50
import Section4.Next431Rows50_04
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
namespace Section4.Next431Rows50
open scoped BigOperators Classical
open PlainMiddleWindows PlainPsiWindowRational
open PlainFoldTableCertificate
open OrdinaryLowerParametric OrdinaryLowerNumerical
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section
open Next431MiddleSource50 Next431MiddleNumeric50

theorem bound_185_186_81 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (543/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 50 185 186 ≤ ((523727073985413471:ℝ)/100000000000000000000)+273441486470/w+125029310936121/w^2 := by
  have hg : 0 ≤ rowGap 81 := by norm_num [rowGap,Next431RowsValues50.gap_81,Next431Gap50.S]
  have hm := (Next431Tails.inputs_185_186).1
  have hc := (Next431Tails.inputs_185_186).2
  exact Next431Scaled50.row_window_bound_coeffs hlo hhi w hw hs (a:=185) (b:=186)
    (by omega) (by omega) 81 (by omega) hg ((5409113235993019:ℝ)/1000000000000000000) 63780880
    ((523727073985413471:ℝ)/100000000000000000000) 273441486470 125029310936121 hm hc
    (by norm_num [rowGap,Next431RowsValues50.gap_81,Next431Gap50.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues50.row_81,Next431RowsValues50.gap_81,Next431Gap50.S])
    (by norm_num [rowMass,Next431RowsValues50.row_81])

theorem bound_186_187_77 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (543/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 50 186 187 ≤ ((543439265878136163:ℝ)/100000000000000000000)+213276904673/w+99497615834708/w^2 := by
  have hg : 0 ≤ rowGap 77 := by norm_num [rowGap,Next431RowsValues50.gap_77,Next431Gap50.S]
  have hm := (Next431Tails.inputs_186_187).1
  have hc := (Next431Tails.inputs_186_187).2
  exact Next431Scaled50.row_window_bound_coeffs hlo hhi w hw hs (a:=186) (b:=187)
    (by omega) (by omega) 77 (by omega) hg ((1344798364953619:ℝ)/250000000000000000) 71873169
    ((543439265878136163:ℝ)/100000000000000000000) 213276904673 99497615834708 hm hc
    (by norm_num [rowGap,Next431RowsValues50.gap_77,Next431Gap50.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues50.row_77,Next431RowsValues50.gap_77,Next431Gap50.S])
    (by norm_num [rowMass,Next431RowsValues50.row_77])

theorem bound_187_188_77 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (543/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 50 187 188 ≤ ((16889167943785101:ℝ)/3125000000000000000)+241403587358/w+112125640587177/w^2 := by
  have hg : 0 ≤ rowGap 77 := by norm_num [rowGap,Next431RowsValues50.gap_77,Next431Gap50.S]
  have hm := (Next431Tails.inputs_187_188).1
  have hc := (Next431Tails.inputs_187_188).2
  exact Next431Scaled50.row_window_bound_coeffs hlo hhi w hw hs (a:=187) (b:=188)
    (by omega) (by omega) 77 (by omega) hg ((534963783145047:ℝ)/100000000000000000) 80995158
    ((16889167943785101:ℝ)/3125000000000000000) 241403587358 112125640587177 hm hc
    (by norm_num [rowGap,Next431RowsValues50.gap_77,Next431Gap50.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues50.row_77,Next431RowsValues50.gap_77,Next431Gap50.S])
    (by norm_num [rowMass,Next431RowsValues50.row_77])
end
end Section4.Next431Rows50
