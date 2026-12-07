import Section4.Next431RowsValues54
import Section4.Next431Rows54_10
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

theorem bound_184_185_102 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 184 185 ≤ ((115598707415536673:ℝ)/25000000000000000000)+2385172846936/w+1377572933974259/w^2 := by
  have hg : 0 ≤ rowGap 102 := by norm_num [rowGap,Next431RowsValues54.gap_102,Next431Gap54.S]
  have hm := (Next431Tails.inputs_184_185).1
  have hc := (Next431Tails.inputs_184_185).2
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=184) (b:=185)
    (by omega) (by omega) 102 (by omega) hg ((1359851374721289:ℝ)/250000000000000000) 56601832
    ((115598707415536673:ℝ)/25000000000000000000) 2385172846936 1377572933974259 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_102,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_102,Next431RowsValues54.gap_102,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_102])

theorem bound_185_186_99 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 185 186 ≤ ((236836801480980203:ℝ)/50000000000000000000)+1889893828896/w+1102607281653887/w^2 := by
  have hg : 0 ≤ rowGap 99 := by norm_num [rowGap,Next431RowsValues54.gap_99,Next431Gap54.S]
  have hm := (Next431Tails.inputs_185_186).1
  have hc := (Next431Tails.inputs_185_186).2
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=185) (b:=186)
    (by omega) (by omega) 99 (by omega) hg ((5409113235993019:ℝ)/1000000000000000000) 63780880
    ((236836801480980203:ℝ)/50000000000000000000) 1889893828896 1102607281653887 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_99,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_99,Next431RowsValues54.gap_99,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_99])

theorem bound_185_186_102 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 185 186 ≤ ((22990986734606221:ℝ)/5000000000000000000)+2698462738684/w+1552296293043309/w^2 := by
  have hg : 0 ≤ rowGap 102 := by norm_num [rowGap,Next431RowsValues54.gap_102,Next431Gap54.S]
  have hm := (Next431Tails.inputs_185_186).1
  have hc := (Next431Tails.inputs_185_186).2
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=185) (b:=186)
    (by omega) (by omega) 102 (by omega) hg ((5409113235993019:ℝ)/1000000000000000000) 63780880
    ((22990986734606221:ℝ)/5000000000000000000) 2698462738684 1552296293043309 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_102,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_102,Next431RowsValues54.gap_102,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_102])

theorem bound_186_187_98 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 186 187 ≤ ((23646277442351759:ℝ)/5000000000000000000)+2041759257410/w+1190818533574321/w^2 := by
  have hg : 0 ≤ rowGap 98 := by norm_num [rowGap,Next431RowsValues54.gap_98,Next431Gap54.S]
  have hm := (Next431Tails.inputs_186_187).1
  have hc := (Next431Tails.inputs_186_187).2
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=186) (b:=187)
    (by omega) (by omega) 98 (by omega) hg ((1344798364953619:ℝ)/250000000000000000) 71873169
    ((23646277442351759:ℝ)/5000000000000000000) 2041759257410 1190818533574321 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_98,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_98,Next431RowsValues54.gap_98,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_98])

theorem bound_186_187_99 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 186 187 ≤ ((471053541675758819:ℝ)/100000000000000000000)+2138285411619/w+1242502133789004/w^2 := by
  have hg : 0 ≤ rowGap 99 := by norm_num [rowGap,Next431RowsValues54.gap_99,Next431Gap54.S]
  have hm := (Next431Tails.inputs_186_187).1
  have hc := (Next431Tails.inputs_186_187).2
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=186) (b:=187)
    (by omega) (by omega) 99 (by omega) hg ((1344798364953619:ℝ)/250000000000000000) 71873169
    ((471053541675758819:ℝ)/100000000000000000000) 2138285411619 1242502133789004 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_99,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_99,Next431RowsValues54.gap_99,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_99])

theorem bound_186_187_101 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 186 187 ≤ ((229553007941521519:ℝ)/50000000000000000000)+2924188033939/w+1681048185314772/w^2 := by
  have hg : 0 ≤ rowGap 101 := by norm_num [rowGap,Next431RowsValues54.gap_101,Next431Gap54.S]
  have hm := (Next431Tails.inputs_186_187).1
  have hc := (Next431Tails.inputs_186_187).2
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=186) (b:=187)
    (by omega) (by omega) 101 (by omega) hg ((1344798364953619:ℝ)/250000000000000000) 71873169
    ((229553007941521519:ℝ)/50000000000000000000) 2924188033939 1681048185314772 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_101,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_101,Next431RowsValues54.gap_101,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_101])

theorem bound_187_188_96 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 187 188 ≤ ((95766991053077121:ℝ)/20000000000000000000)+1880109623851/w+1101916987436368/w^2 := by
  have hg : 0 ≤ rowGap 96 := by norm_num [rowGap,Next431RowsValues54.gap_96,Next431Gap54.S]
  have hm := (Next431Tails.inputs_187_188).1
  have hc := (Next431Tails.inputs_187_188).2
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=187) (b:=188)
    (by omega) (by omega) 96 (by omega) hg ((534963783145047:ℝ)/100000000000000000) 80995158
    ((95766991053077121:ℝ)/20000000000000000000) 1880109623851 1101916987436368 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_96,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_96,Next431RowsValues54.gap_96,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_96])

theorem bound_187_188_98 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 187 188 ≤ ((235163545099457491:ℝ)/50000000000000000000)+2310190942679/w+1341954676802695/w^2 := by
  have hg : 0 ≤ rowGap 98 := by norm_num [rowGap,Next431RowsValues54.gap_98,Next431Gap54.S]
  have hm := (Next431Tails.inputs_187_188).1
  have hc := (Next431Tails.inputs_187_188).2
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=187) (b:=188)
    (by omega) (by omega) 98 (by omega) hg ((534963783145047:ℝ)/100000000000000000) 80995158
    ((235163545099457491:ℝ)/50000000000000000000) 2310190942679 1341954676802695 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_98,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_98,Next431RowsValues54.gap_98,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_98])

theorem bound_187_188_99 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 187 188 ≤ ((93693073729840591:ℝ)/20000000000000000000)+2419373257184/w+1400197849096893/w^2 := by
  have hg : 0 ≤ rowGap 99 := by norm_num [rowGap,Next431RowsValues54.gap_99,Next431Gap54.S]
  have hm := (Next431Tails.inputs_187_188).1
  have hc := (Next431Tails.inputs_187_188).2
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=187) (b:=188)
    (by omega) (by omega) 99 (by omega) hg ((534963783145047:ℝ)/100000000000000000) 80995158
    ((93693073729840591:ℝ)/20000000000000000000) 2419373257184 1400197849096893 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_99,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_99,Next431RowsValues54.gap_99,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_99])

theorem bound_188_189_96 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 188 189 ≤ ((1488191799313107:ℝ)/312500000000000000)+2127399438274/w+1241814732061211/w^2 := by
  have hg : 0 ≤ rowGap 96 := by norm_num [rowGap,Next431RowsValues54.gap_96,Next431Gap54.S]
  have hm := (Next431Tails.inputs_188_189).1
  have hc := (Next431Tails.inputs_188_189).2
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=188) (b:=189)
    (by omega) (by omega) 96 (by omega) hg ((1064087681989361:ℝ)/200000000000000000) 91278183
    ((1488191799313107:ℝ)/312500000000000000) 2127399438274 1241814732061211 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_96,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_96,Next431RowsValues54.gap_96,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_96])

theorem bound_188_189_98 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 188 189 ≤ ((233879974193912019:ℝ)/50000000000000000000)+2613965520463/w+1512327250067248/w^2 := by
  have hg : 0 ≤ rowGap 98 := by norm_num [rowGap,Next431RowsValues54.gap_98,Next431Gap54.S]
  have hm := (Next431Tails.inputs_188_189).1
  have hc := (Next431Tails.inputs_188_189).2
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=188) (b:=189)
    (by omega) (by omega) 98 (by omega) hg ((1064087681989361:ℝ)/200000000000000000) 91278183
    ((233879974193912019:ℝ)/50000000000000000000) 2613965520463 1512327250067248 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_98,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_98,Next431RowsValues54.gap_98,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_98])

theorem bound_189_190_93 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 189 190 ≤ ((490297122096010241:ℝ)/100000000000000000000)+1610311828109/w+950867313337807/w^2 := by
  have hg : 0 ≤ rowGap 93 := by norm_num [rowGap,Next431RowsValues54.gap_93,Next431Gap54.S]
  have hm := (Next431Tails.inputs_189_190).1
  have hc := (Next431Tails.inputs_189_190).2
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=189) (b:=190)
    (by omega) (by omega) 93 (by omega) hg ((5291587577261847:ℝ)/1000000000000000000) 102870369
    ((490297122096010241:ℝ)/100000000000000000000) 1610311828109 950867313337807 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_93,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_93,Next431RowsValues54.gap_93,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_93])

theorem bound_189_190_96 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 189 190 ≤ ((236819498877557431:ℝ)/50000000000000000000)+2407261126877/w+1399523254278330/w^2 := by
  have hg : 0 ≤ rowGap 96 := by norm_num [rowGap,Next431RowsValues54.gap_96,Next431Gap54.S]
  have hm := (Next431Tails.inputs_189_190).1
  have hc := (Next431Tails.inputs_189_190).2
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=189) (b:=190)
    (by omega) (by omega) 96 (by omega) hg ((5291587577261847:ℝ)/1000000000000000000) 102870369
    ((236819498877557431:ℝ)/50000000000000000000) 2407261126877 1399523254278330 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_96,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_96,Next431RowsValues54.gap_96,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_96])

theorem bound_189_190_98 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 189 190 ≤ ((465223453654151023:ℝ)/100000000000000000000)+2957741661956/w+1704390437561329/w^2 := by
  have hg : 0 ≤ rowGap 98 := by norm_num [rowGap,Next431RowsValues54.gap_98,Next431Gap54.S]
  have hm := (Next431Tails.inputs_189_190).1
  have hc := (Next431Tails.inputs_189_190).2
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=189) (b:=190)
    (by omega) (by omega) 98 (by omega) hg ((5291587577261847:ℝ)/1000000000000000000) 102870369
    ((465223453654151023:ℝ)/100000000000000000000) 2957741661956 1704390437561329 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_98,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_98,Next431RowsValues54.gap_98,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_98])

theorem bound_190_191_93 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 190 191 ≤ ((243827764867952491:ℝ)/50000000000000000000)+1822279284389/w+1071663235180908/w^2 := by
  have hg : 0 ≤ rowGap 93 := by norm_num [rowGap,Next431RowsValues54.gap_93,Next431Gap54.S]
  have hm := (Next431Tails.inputs_190_191).1
  have hc := (Next431Tails.inputs_190_191).2
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=190) (b:=191)
    (by omega) (by omega) 93 (by omega) hg ((5263077890610687:ℝ)/1000000000000000000) 115938776
    ((243827764867952491:ℝ)/50000000000000000000) 1822279284389 1071663235180908 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_93,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_93,Next431RowsValues54.gap_93,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_93])
end
end Section4.Next431Rows54
