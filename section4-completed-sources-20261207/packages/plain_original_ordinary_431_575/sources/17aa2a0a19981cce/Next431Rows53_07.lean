import Section4.Next431RowsValues53
import Section4.Next431Rows53_06
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
namespace Section4.Next431Rows53
open scoped BigOperators Classical
open PlainMiddleWindows PlainPsiWindowRational
open PlainFoldTableCertificate
open OrdinaryLowerParametric OrdinaryLowerNumerical
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section
open Next431MiddleSource53 Next431MiddleNumeric53

theorem bound_173_174_105 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (575/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 53 173 174 ≤ ((475566173369642671:ℝ)/100000000000000000000)+755754115966/w+415053322511405/w^2 := by
  have hg : 0 ≤ rowGap 105 := by norm_num [rowGap,Next431RowsValues53.gap_105,Next431Gap53.S]
  have hm := (Next321Tails.inputs_173_174).1
  have hc := (Next321Tails.inputs_173_174).2
  exact Next431Scaled53.row_window_bound_coeffs hlo hhi w hw hs (a:=173) (b:=174)
    (by omega) (by omega) 105 (by omega) hg ((2899937852049741:ℝ)/500000000000000000) 15259613
    ((475566173369642671:ℝ)/100000000000000000000) 755754115966 415053322511405 hm hc
    (by norm_num [rowGap,Next431RowsValues53.gap_105,Next431Gap53.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues53.row_105,Next431RowsValues53.gap_105,Next431Gap53.S])
    (by norm_num [rowMass,Next431RowsValues53.row_105])

theorem bound_173_174_108 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (575/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 53 173 174 ≤ ((4605261518746841:ℝ)/1000000000000000000)+1124983921183/w+609299728852709/w^2 := by
  have hg : 0 ≤ rowGap 108 := by norm_num [rowGap,Next431RowsValues53.gap_108,Next431Gap53.S]
  have hm := (Next321Tails.inputs_173_174).1
  have hc := (Next321Tails.inputs_173_174).2
  exact Next431Scaled53.row_window_bound_coeffs hlo hhi w hw hs (a:=173) (b:=174)
    (by omega) (by omega) 108 (by omega) hg ((2899937852049741:ℝ)/500000000000000000) 15259613
    ((4605261518746841:ℝ)/1000000000000000000) 1124983921183 609299728852709 hm hc
    (by norm_num [rowGap,Next431RowsValues53.gap_108,Next431Gap53.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues53.row_108,Next431RowsValues53.gap_108,Next431Gap53.S])
    (by norm_num [rowMass,Next431RowsValues53.row_108])

theorem bound_174_175_105 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (575/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 53 174 175 ≤ ((472694175741339247:ℝ)/100000000000000000000)+854741931982/w+467478171357937/w^2 := by
  have hg : 0 ≤ rowGap 105 := by norm_num [rowGap,Next431RowsValues53.gap_105,Next431Gap53.S]
  have hm := (Next321Tails.inputs_174_175).1
  have hc := (Next321Tails.inputs_174_175).2
  exact Next431Scaled53.row_window_bound_coeffs hlo hhi w hw hs (a:=174) (b:=175)
    (by omega) (by omega) 105 (by omega) hg ((5764849602161653:ℝ)/1000000000000000000) 17187035
    ((472694175741339247:ℝ)/100000000000000000000) 854741931982 467478171357937 hm hc
    (by norm_num [rowGap,Next431RowsValues53.gap_105,Next431Gap53.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues53.row_105,Next431RowsValues53.gap_105,Next431Gap53.S])
    (by norm_num [rowMass,Next431RowsValues53.row_105])

theorem bound_174_175_108 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (575/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 53 174 175 ≤ ((457744982628385003:ℝ)/100000000000000000000)+1272264411892/w+686259590284630/w^2 := by
  have hg : 0 ≤ rowGap 108 := by norm_num [rowGap,Next431RowsValues53.gap_108,Next431Gap53.S]
  have hm := (Next321Tails.inputs_174_175).1
  have hc := (Next321Tails.inputs_174_175).2
  exact Next431Scaled53.row_window_bound_coeffs hlo hhi w hw hs (a:=174) (b:=175)
    (by omega) (by omega) 108 (by omega) hg ((5764849602161653:ℝ)/1000000000000000000) 17187035
    ((457744982628385003:ℝ)/100000000000000000000) 1272264411892 686259590284630 hm hc
    (by norm_num [rowGap,Next431RowsValues53.gap_108,Next431Gap53.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues53.row_108,Next431RowsValues53.gap_108,Next431Gap53.S])
    (by norm_num [rowMass,Next431RowsValues53.row_108])

theorem bound_175_176_105 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (575/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 53 175 176 ≤ ((587327462133127:ℝ)/125000000000000000)+966724110048/w+526549536075844/w^2 := by
  have hg : 0 ≤ rowGap 105 := by norm_num [rowGap,Next431RowsValues53.gap_105,Next431Gap53.S]
  have hm := (Next361Tails.inputs_175_176).1
  have hc := (Next361Tails.inputs_175_176).2
  exact Next431Scaled53.row_window_bound_coeffs hlo hhi w hw hs (a:=175) (b:=176)
    (by omega) (by omega) 105 (by omega) hg ((2865154393837531:ℝ)/500000000000000000) 19358819
    ((587327462133127:ℝ)/125000000000000000) 966724110048 526549536075844 hm hc
    (by norm_num [rowGap,Next431RowsValues53.gap_105,Next431Gap53.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues53.row_105,Next431RowsValues53.gap_105,Next431Gap53.S])
    (by norm_num [rowMass,Next431RowsValues53.row_105])

theorem bound_175_176_108 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (575/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 53 175 176 ≤ ((45500234654622143:ℝ)/10000000000000000000)+1438870422265/w+772976560258027/w^2 := by
  have hg : 0 ≤ rowGap 108 := by norm_num [rowGap,Next431RowsValues53.gap_108,Next431Gap53.S]
  have hm := (Next361Tails.inputs_175_176).1
  have hc := (Next361Tails.inputs_175_176).2
  exact Next431Scaled53.row_window_bound_coeffs hlo hhi w hw hs (a:=175) (b:=176)
    (by omega) (by omega) 108 (by omega) hg ((2865154393837531:ℝ)/500000000000000000) 19358819
    ((45500234654622143:ℝ)/10000000000000000000) 1438870422265 772976560258027 hm hc
    (by norm_num [rowGap,Next431RowsValues53.gap_108,Next431Gap53.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues53.row_108,Next431RowsValues53.gap_108,Next431Gap53.S])
    (by norm_num [rowMass,Next431RowsValues53.row_108])

theorem bound_176_177_102 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (575/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 53 176 177 ≤ ((475802365192281543:ℝ)/100000000000000000000)+874039729366/w+479451533669046/w^2 := by
  have hg : 0 ≤ rowGap 102 := by norm_num [rowGap,Next431RowsValues53.gap_102,Next431Gap53.S]
  have hm := (Next361Tails.inputs_176_177).1
  have hc := (Next361Tails.inputs_176_177).2
  exact Next431Scaled53.row_window_bound_coeffs hlo hhi w hw hs (a:=176) (b:=177)
    (by omega) (by omega) 102 (by omega) hg ((5696241389031961:ℝ)/1000000000000000000) 21806036
    ((475802365192281543:ℝ)/100000000000000000000) 874039729366 479451533669046 hm hc
    (by norm_num [rowGap,Next431RowsValues53.gap_102,Next431Gap53.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues53.row_102,Next431RowsValues53.gap_102,Next431Gap53.S])
    (by norm_num [rowMass,Next431RowsValues53.row_102])

theorem bound_176_177_105 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (575/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 53 176 177 ≤ ((93413716368334187:ℝ)/20000000000000000000)+1093409172663/w+593112531268212/w^2 := by
  have hg : 0 ≤ rowGap 105 := by norm_num [rowGap,Next431RowsValues53.gap_105,Next431Gap53.S]
  have hm := (Next361Tails.inputs_176_177).1
  have hc := (Next361Tails.inputs_176_177).2
  exact Next431Scaled53.row_window_bound_coeffs hlo hhi w hw hs (a:=176) (b:=177)
    (by omega) (by omega) 105 (by omega) hg ((5696241389031961:ℝ)/1000000000000000000) 21806036
    ((93413716368334187:ℝ)/20000000000000000000) 1093409172663 593112531268212 hm hc
    (by norm_num [rowGap,Next431RowsValues53.gap_105,Next431Gap53.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues53.row_105,Next431RowsValues53.gap_105,Next431Gap53.S])
    (by norm_num [rowMass,Next431RowsValues53.row_105])

theorem bound_177_178_102 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (575/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 53 177 178 ≤ ((94599057502258601:ℝ)/20000000000000000000)+988649890336/w+540085012545013/w^2 := by
  have hg : 0 ≤ rowGap 102 := by norm_num [rowGap,Next431RowsValues53.gap_102,Next431Gap53.S]
  have hm := (Next361Tails.inputs_177_178).1
  have hc := (Next361Tails.inputs_177_178).2
  exact Next431Scaled53.row_window_bound_coeffs hlo hhi w hw hs (a:=177) (b:=178)
    (by omega) (by omega) 102 (by omega) hg ((353914714732723:ℝ)/62500000000000000) 24563720
    ((94599057502258601:ℝ)/20000000000000000000) 988649890336 540085012545013 hm hc
    (by norm_num [rowGap,Next431RowsValues53.gap_102,Next431Gap53.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues53.row_102,Next431RowsValues53.gap_102,Next431Gap53.S])
    (by norm_num [rowMass,Next431RowsValues53.row_102])

theorem bound_177_178_105 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (575/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 53 177 178 ≤ ((46431303061390669:ℝ)/10000000000000000000)+1236730693568/w+668120063021248/w^2 := by
  have hg : 0 ≤ rowGap 105 := by norm_num [rowGap,Next431RowsValues53.gap_105,Next431Gap53.S]
  have hm := (Next361Tails.inputs_177_178).1
  have hc := (Next361Tails.inputs_177_178).2
  exact Next431Scaled53.row_window_bound_coeffs hlo hhi w hw hs (a:=177) (b:=178)
    (by omega) (by omega) 105 (by omega) hg ((353914714732723:ℝ)/62500000000000000) 24563720
    ((46431303061390669:ℝ)/10000000000000000000) 1236730693568 668120063021248 hm hc
    (by norm_num [rowGap,Next431RowsValues53.gap_105,Next431Gap53.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues53.row_105,Next431RowsValues53.gap_105,Next431Gap53.S])
    (by norm_num [rowMass,Next431RowsValues53.row_105])

theorem bound_178_179_101 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (575/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 53 178 179 ≤ ((472107466265490947:ℝ)/100000000000000000000)+1071032867910/w+584690622773025/w^2 := by
  have hg : 0 ≤ rowGap 101 := by norm_num [rowGap,Next431RowsValues53.gap_101,Next431Gap53.S]
  have hm := (Next361Tails.inputs_178_179).1
  have hc := (Next361Tails.inputs_178_179).2
  exact Next431Scaled53.row_window_bound_coeffs hlo hhi w hw hs (a:=178) (b:=179)
    (by omega) (by omega) 101 (by omega) hg ((225179171142121:ℝ)/40000000000000000) 27671374
    ((472107466265490947:ℝ)/100000000000000000000) 1071032867910 584690622773025 hm hc
    (by norm_num [rowGap,Next431RowsValues53.gap_101,Next431Gap53.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues53.row_101,Next431RowsValues53.gap_101,Next431Gap53.S])
    (by norm_num [rowMass,Next431RowsValues53.row_101])

theorem bound_178_179_105 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (575/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 53 178 179 ≤ ((461594360836536731:ℝ)/100000000000000000000)+1398876946832/w+752646591833994/w^2 := by
  have hg : 0 ≤ rowGap 105 := by norm_num [rowGap,Next431RowsValues53.gap_105,Next431Gap53.S]
  have hm := (Next361Tails.inputs_178_179).1
  have hc := (Next361Tails.inputs_178_179).2
  exact Next431Scaled53.row_window_bound_coeffs hlo hhi w hw hs (a:=178) (b:=179)
    (by omega) (by omega) 105 (by omega) hg ((225179171142121:ℝ)/40000000000000000) 27671374
    ((461594360836536731:ℝ)/100000000000000000000) 1398876946832 752646591833994 hm hc
    (by norm_num [rowGap,Next431RowsValues53.gap_105,Next431Gap53.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues53.row_105,Next431RowsValues53.gap_105,Next431Gap53.S])
    (by norm_num [rowMass,Next431RowsValues53.row_105])

theorem bound_179_180_99 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (575/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 53 179 180 ≤ ((60197400816138113:ℝ)/12500000000000000000)+885693073277/w+486834976791896/w^2 := by
  have hg : 0 ≤ rowGap 99 := by norm_num [rowGap,Next431RowsValues53.gap_99,Next431Gap53.S]
  have hm := (Next361Tails.inputs_179_180).1
  have hc := (Next361Tails.inputs_179_180).2
  exact Next431Scaled53.row_window_bound_coeffs hlo hhi w hw hs (a:=179) (b:=180)
    (by omega) (by omega) 99 (by omega) hg ((1119352475700941:ℝ)/200000000000000000) 31173533
    ((60197400816138113:ℝ)/12500000000000000000) 885693073277 486834976791896 hm hc
    (by norm_num [rowGap,Next431RowsValues53.gap_99,Next431Gap53.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues53.row_99,Next431RowsValues53.gap_99,Next431Gap53.S])
    (by norm_num [rowMass,Next431RowsValues53.row_99])

theorem bound_179_180_102 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (575/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 53 179 180 ≤ ((116873241284998867:ℝ)/25000000000000000000)+1265028182649/w+685415643940632/w^2 := by
  have hg : 0 ≤ rowGap 102 := by norm_num [rowGap,Next431RowsValues53.gap_102,Next431Gap53.S]
  have hm := (Next361Tails.inputs_179_180).1
  have hc := (Next361Tails.inputs_179_180).2
  exact Next431Scaled53.row_window_bound_coeffs hlo hhi w hw hs (a:=179) (b:=180)
    (by omega) (by omega) 102 (by omega) hg ((1119352475700941:ℝ)/200000000000000000) 31173533
    ((116873241284998867:ℝ)/25000000000000000000) 1265028182649 685415643940632 hm hc
    (by norm_num [rowGap,Next431RowsValues53.gap_102,Next431Gap53.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues53.row_102,Next431RowsValues53.gap_102,Next431Gap53.S])
    (by norm_num [rowMass,Next431RowsValues53.row_102])

theorem bound_180_181_99 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (575/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 53 180 181 ≤ ((95760182076888271:ℝ)/20000000000000000000)+1001964503506/w+548473215466200/w^2 := by
  have hg : 0 ≤ rowGap 99 := by norm_num [rowGap,Next431RowsValues53.gap_99,Next431Gap53.S]
  have hm := (Next361Tails.inputs_180_181).1
  have hc := (Next361Tails.inputs_180_181).2
  exact Next431Scaled53.row_window_bound_coeffs hlo hhi w hw hs (a:=180) (b:=181)
    (by omega) (by omega) 99 (by omega) hg ((5564473892772799:ℝ)/1000000000000000000) 35120418
    ((95760182076888271:ℝ)/20000000000000000000) 1001964503506 548473215466200 hm hc
    (by norm_num [rowGap,Next431RowsValues53.gap_99,Next431Gap53.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues53.row_99,Next431RowsValues53.gap_99,Next431Gap53.S])
    (by norm_num [rowMass,Next431RowsValues53.row_99])
end
end Section4.Next431Rows53
