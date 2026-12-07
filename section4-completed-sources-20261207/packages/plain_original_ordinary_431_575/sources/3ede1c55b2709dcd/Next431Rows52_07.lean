import Section4.Next431RowsValues52
import Section4.Next431Rows52_06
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

theorem bound_172_173_105 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1129/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 52 172 173 ≤ ((470418807878366961:ℝ)/100000000000000000000)+657046919164/w+334799213350471/w^2 := by
  have hg : 0 ≤ rowGap 105 := by norm_num [rowGap,Next431RowsValues52.gap_105,Next431Gap52.S]
  have hm := (Next321Tails.inputs_172_173).1
  have hc := (Next321Tails.inputs_172_173).2
  exact Next431Scaled52.row_window_bound_coeffs hlo hhi w hw hs (a:=172) (b:=173)
    (by omega) (by omega) 105 (by omega) hg ((1458849968958389:ℝ)/250000000000000000) 13548993
    ((470418807878366961:ℝ)/100000000000000000000) 657046919164 334799213350471 hm hc
    (by norm_num [rowGap,Next431RowsValues52.gap_105,Next431Gap52.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues52.row_105,Next431RowsValues52.gap_105,Next431Gap52.S])
    (by norm_num [rowMass,Next431RowsValues52.row_105])

theorem bound_173_174_99 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1129/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 52 173 174 ≤ ((490651330999281211:ℝ)/100000000000000000000)+415686839398/w+216486550562280/w^2 := by
  have hg : 0 ≤ rowGap 99 := by norm_num [rowGap,Next431RowsValues52.gap_99,Next431Gap52.S]
  have hm := (Next321Tails.inputs_173_174).1
  have hc := (Next321Tails.inputs_173_174).2
  exact Next431Scaled52.row_window_bound_coeffs hlo hhi w hw hs (a:=173) (b:=174)
    (by omega) (by omega) 99 (by omega) hg ((2899937852049741:ℝ)/500000000000000000) 15259613
    ((490651330999281211:ℝ)/100000000000000000000) 415686839398 216486550562280 hm hc
    (by norm_num [rowGap,Next431RowsValues52.gap_99,Next431Gap52.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues52.row_99,Next431RowsValues52.gap_99,Next431Gap52.S])
    (by norm_num [rowMass,Next431RowsValues52.row_99])

theorem bound_173_174_102 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1129/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 52 173 174 ≤ ((476298624471897629:ℝ)/100000000000000000000)+593920268409/w+304803836795975/w^2 := by
  have hg : 0 ≤ rowGap 102 := by norm_num [rowGap,Next431RowsValues52.gap_102,Next431Gap52.S]
  have hm := (Next321Tails.inputs_173_174).1
  have hc := (Next321Tails.inputs_173_174).2
  exact Next431Scaled52.row_window_bound_coeffs hlo hhi w hw hs (a:=173) (b:=174)
    (by omega) (by omega) 102 (by omega) hg ((2899937852049741:ℝ)/500000000000000000) 15259613
    ((476298624471897629:ℝ)/100000000000000000000) 593920268409 304803836795975 hm hc
    (by norm_num [rowGap,Next431RowsValues52.gap_102,Next431Gap52.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues52.row_102,Next431RowsValues52.gap_102,Next431Gap52.S])
    (by norm_num [rowMass,Next431RowsValues52.row_102])

theorem bound_174_175_99 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1129/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 52 174 175 ≤ ((121922058101694433:ℝ)/25000000000000000000)+470180725789/w+243830687026150/w^2 := by
  have hg : 0 ≤ rowGap 99 := by norm_num [rowGap,Next431RowsValues52.gap_99,Next431Gap52.S]
  have hm := (Next321Tails.inputs_174_175).1
  have hc := (Next321Tails.inputs_174_175).2
  exact Next431Scaled52.row_window_bound_coeffs hlo hhi w hw hs (a:=174) (b:=175)
    (by omega) (by omega) 99 (by omega) hg ((5764849602161653:ℝ)/1000000000000000000) 17187035
    ((121922058101694433:ℝ)/25000000000000000000) 470180725789 243830687026150 hm hc
    (by norm_num [rowGap,Next431RowsValues52.gap_99,Next431Gap52.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues52.row_99,Next431RowsValues52.gap_99,Next431Gap52.S])
    (by norm_num [rowMass,Next431RowsValues52.row_99])

theorem bound_174_175_102 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1129/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 52 174 175 ≤ ((236711101744488749:ℝ)/50000000000000000000)+671741272937/w+343303215562984/w^2 := by
  have hg : 0 ≤ rowGap 102 := by norm_num [rowGap,Next431RowsValues52.gap_102,Next431Gap52.S]
  have hm := (Next321Tails.inputs_174_175).1
  have hc := (Next321Tails.inputs_174_175).2
  exact Next431Scaled52.row_window_bound_coeffs hlo hhi w hw hs (a:=174) (b:=175)
    (by omega) (by omega) 102 (by omega) hg ((5764849602161653:ℝ)/1000000000000000000) 17187035
    ((236711101744488749:ℝ)/50000000000000000000) 671741272937 343303215562984 hm hc
    (by norm_num [rowGap,Next431RowsValues52.gap_102,Next431Gap52.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues52.row_102,Next431RowsValues52.gap_102,Next431Gap52.S])
    (by norm_num [rowMass,Next431RowsValues52.row_102])

theorem bound_175_176_98 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1129/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 52 175 176 ≤ ((486692995909593013:ℝ)/100000000000000000000)+507743001009/w+263214219200231/w^2 := by
  have hg : 0 ≤ rowGap 98 := by norm_num [rowGap,Next431RowsValues52.gap_98,Next431Gap52.S]
  have hm := (Next361Tails.inputs_175_176).1
  have hc := (Next361Tails.inputs_175_176).2
  exact Next431Scaled52.row_window_bound_coeffs hlo hhi w hw hs (a:=175) (b:=176)
    (by omega) (by omega) 98 (by omega) hg ((2865154393837531:ℝ)/500000000000000000) 19358819
    ((486692995909593013:ℝ)/100000000000000000000) 507743001009 263214219200231 hm hc
    (by norm_num [rowGap,Next431RowsValues52.gap_98,Next431Gap52.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues52.row_98,Next431RowsValues52.gap_98,Next431Gap52.S])
    (by norm_num [rowMass,Next431RowsValues52.row_98])

theorem bound_175_176_101 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1129/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 52 175 176 ≤ ((472468910035930523:ℝ)/100000000000000000000)+727625611641/w+371604931292100/w^2 := by
  have hg : 0 ≤ rowGap 101 := by norm_num [rowGap,Next431RowsValues52.gap_101,Next431Gap52.S]
  have hm := (Next361Tails.inputs_175_176).1
  have hc := (Next361Tails.inputs_175_176).2
  exact Next431Scaled52.row_window_bound_coeffs hlo hhi w hw hs (a:=175) (b:=176)
    (by omega) (by omega) 101 (by omega) hg ((2865154393837531:ℝ)/500000000000000000) 19358819
    ((472468910035930523:ℝ)/100000000000000000000) 727625611641 371604931292100 hm hc
    (by norm_num [rowGap,Next431RowsValues52.gap_101,Next431Gap52.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues52.row_101,Next431RowsValues52.gap_101,Next431Gap52.S])
    (by norm_num [rowMass,Next431RowsValues52.row_101])

theorem bound_176_177_96 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1129/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 52 176 177 ≤ ((98510500257954407:ℝ)/20000000000000000000)+467249575817/w+243439022090648/w^2 := by
  have hg : 0 ≤ rowGap 96 := by norm_num [rowGap,Next431RowsValues52.gap_96,Next431Gap52.S]
  have hm := (Next361Tails.inputs_176_177).1
  have hc := (Next361Tails.inputs_176_177).2
  exact Next431Scaled52.row_window_bound_coeffs hlo hhi w hw hs (a:=176) (b:=177)
    (by omega) (by omega) 96 (by omega) hg ((5696241389031961:ℝ)/1000000000000000000) 21806036
    ((98510500257954407:ℝ)/20000000000000000000) 467249575817 243439022090648 hm hc
    (by norm_num [rowGap,Next431RowsValues52.gap_96,Next431Gap52.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues52.row_96,Next431RowsValues52.gap_96,Next431Gap52.S])
    (by norm_num [rowMass,Next431RowsValues52.row_96])

theorem bound_176_177_99 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1129/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 52 176 177 ≤ ((60235524039899909:ℝ)/12500000000000000000)+601588526827/w+309359976237726/w^2 := by
  have hg : 0 ≤ rowGap 99 := by norm_num [rowGap,Next431RowsValues52.gap_99,Next431Gap52.S]
  have hm := (Next361Tails.inputs_176_177).1
  have hc := (Next361Tails.inputs_176_177).2
  exact Next431Scaled52.row_window_bound_coeffs hlo hhi w hw hs (a:=176) (b:=177)
    (by omega) (by omega) 99 (by omega) hg ((5696241389031961:ℝ)/1000000000000000000) 21806036
    ((60235524039899909:ℝ)/12500000000000000000) 601588526827 309359976237726 hm hc
    (by norm_num [rowGap,Next431RowsValues52.gap_99,Next431Gap52.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues52.row_99,Next431RowsValues52.gap_99,Next431Gap52.S])
    (by norm_num [rowMass,Next431RowsValues52.row_99])

theorem bound_177_178_96 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1129/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 52 177 178 ≤ ((489646603307262329:ℝ)/100000000000000000000)+528574477353/w+274225355571663/w^2 := by
  have hg : 0 ≤ rowGap 96 := by norm_num [rowGap,Next431RowsValues52.gap_96,Next431Gap52.S]
  have hm := (Next361Tails.inputs_177_178).1
  have hc := (Next361Tails.inputs_177_178).2
  exact Next431Scaled52.row_window_bound_coeffs hlo hhi w hw hs (a:=177) (b:=178)
    (by omega) (by omega) 96 (by omega) hg ((353914714732723:ℝ)/62500000000000000) 24563720
    ((489646603307262329:ℝ)/100000000000000000000) 528574477353 274225355571663 hm hc
    (by norm_num [rowGap,Next431RowsValues52.gap_96,Next431Gap52.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues52.row_96,Next431RowsValues52.gap_96,Next431Gap52.S])
    (by norm_num [rowMass,Next431RowsValues52.row_96])

theorem bound_177_178_99 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1129/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 52 177 178 ≤ ((479041233855691499:ℝ)/100000000000000000000)+680510675849/w+348482953779869/w^2 := by
  have hg : 0 ≤ rowGap 99 := by norm_num [rowGap,Next431RowsValues52.gap_99,Next431Gap52.S]
  have hm := (Next361Tails.inputs_177_178).1
  have hc := (Next361Tails.inputs_177_178).2
  exact Next431Scaled52.row_window_bound_coeffs hlo hhi w hw hs (a:=177) (b:=178)
    (by omega) (by omega) 99 (by omega) hg ((353914714732723:ℝ)/62500000000000000) 24563720
    ((479041233855691499:ℝ)/100000000000000000000) 680510675849 348482953779869 hm hc
    (by norm_num [rowGap,Next431RowsValues52.gap_99,Next431Gap52.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues52.row_99,Next431RowsValues52.gap_99,Next431Gap52.S])
    (by norm_num [rowMass,Next431RowsValues52.row_99])

theorem bound_178_179_95 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1129/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 52 178 179 ≤ ((488563302730333361:ℝ)/100000000000000000000)+575746412653/w+298383639444463/w^2 := by
  have hg : 0 ≤ rowGap 95 := by norm_num [rowGap,Next431RowsValues52.gap_95,Next431Gap52.S]
  have hm := (Next361Tails.inputs_178_179).1
  have hc := (Next361Tails.inputs_178_179).2
  exact Next431Scaled52.row_window_bound_coeffs hlo hhi w hw hs (a:=178) (b:=179)
    (by omega) (by omega) 95 (by omega) hg ((225179171142121:ℝ)/40000000000000000) 27671374
    ((488563302730333361:ℝ)/100000000000000000000) 575746412653 298383639444463 hm hc
    (by norm_num [rowGap,Next431RowsValues52.gap_95,Next431Gap52.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues52.row_95,Next431RowsValues52.gap_95,Next431Gap52.S])
    (by norm_num [rowMass,Next431RowsValues52.row_95])

theorem bound_178_179_98 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1129/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 52 178 179 ≤ ((239064615626199687:ℝ)/50000000000000000000)+734970363438/w+376236747789603/w^2 := by
  have hg : 0 ≤ rowGap 98 := by norm_num [rowGap,Next431RowsValues52.gap_98,Next431Gap52.S]
  have hm := (Next361Tails.inputs_178_179).1
  have hc := (Next361Tails.inputs_178_179).2
  exact Next431Scaled52.row_window_bound_coeffs hlo hhi w hw hs (a:=178) (b:=179)
    (by omega) (by omega) 98 (by omega) hg ((225179171142121:ℝ)/40000000000000000) 27671374
    ((239064615626199687:ℝ)/50000000000000000000) 734970363438 376236747789603 hm hc
    (by norm_num [rowGap,Next431RowsValues52.gap_98,Next431Gap52.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues52.row_98,Next431RowsValues52.gap_98,Next431Gap52.S])
    (by norm_num [rowMass,Next431RowsValues52.row_98])

theorem bound_179_180_93 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1129/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 52 179 180 ≤ ((31310875574468331:ℝ)/6250000000000000000)+452276059834/w+236409704642653/w^2 := by
  have hg : 0 ≤ rowGap 93 := by norm_num [rowGap,Next431RowsValues52.gap_93,Next431Gap52.S]
  have hm := (Next361Tails.inputs_179_180).1
  have hc := (Next361Tails.inputs_179_180).2
  exact Next431Scaled52.row_window_bound_coeffs hlo hhi w hw hs (a:=179) (b:=180)
    (by omega) (by omega) 93 (by omega) hg ((1119352475700941:ℝ)/200000000000000000) 31173533
    ((31310875574468331:ℝ)/6250000000000000000) 452276059834 236409704642653 hm hc
    (by norm_num [rowGap,Next431RowsValues52.gap_93,Next431Gap52.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues52.row_93,Next431RowsValues52.gap_93,Next431Gap52.S])
    (by norm_num [rowMass,Next431RowsValues52.row_93])

theorem bound_179_180_96 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1129/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 52 179 180 ≤ ((483950577299089733:ℝ)/100000000000000000000)+676479399645/w+348016227645892/w^2 := by
  have hg : 0 ≤ rowGap 96 := by norm_num [rowGap,Next431RowsValues52.gap_96,Next431Gap52.S]
  have hm := (Next361Tails.inputs_179_180).1
  have hc := (Next361Tails.inputs_179_180).2
  exact Next431Scaled52.row_window_bound_coeffs hlo hhi w hw hs (a:=179) (b:=180)
    (by omega) (by omega) 96 (by omega) hg ((1119352475700941:ℝ)/200000000000000000) 31173533
    ((483950577299089733:ℝ)/100000000000000000000) 676479399645 348016227645892 hm hc
    (by norm_num [rowGap,Next431RowsValues52.gap_96,Next431Gap52.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues52.row_96,Next431RowsValues52.gap_96,Next431Gap52.S])
    (by norm_num [rowMass,Next431RowsValues52.row_96])
end
end Section4.Next431Rows52
