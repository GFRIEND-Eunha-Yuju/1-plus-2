import Section4.Next431RowsValues54
import Section4.Next431Rows54_09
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

theorem bound_178_179_105 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 178 179 ≤ ((117442289581810299:ℝ)/25000000000000000000)+1423528769438/w+833102705779184/w^2 := by
  have hg : 0 ≤ rowGap 105 := by norm_num [rowGap,Next431RowsValues54.gap_105,Next431Gap54.S]
  have hm := (Next361Tails.inputs_178_179).1
  have hc := (Next361Tails.inputs_178_179).2
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=178) (b:=179)
    (by omega) (by omega) 105 (by omega) hg ((225179171142121:ℝ)/40000000000000000) 27671374
    ((117442289581810299:ℝ)/25000000000000000000) 1423528769438 833102705779184 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_105,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_105,Next431RowsValues54.gap_105,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_105])

theorem bound_178_179_108 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 178 179 ≤ ((454913745742577479:ℝ)/100000000000000000000)+2118443120184/w+1222964812653471/w^2 := by
  have hg : 0 ≤ rowGap 108 := by norm_num [rowGap,Next431RowsValues54.gap_108,Next431Gap54.S]
  have hm := (Next361Tails.inputs_178_179).1
  have hc := (Next361Tails.inputs_178_179).2
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=178) (b:=179)
    (by omega) (by omega) 108 (by omega) hg ((225179171142121:ℝ)/40000000000000000) 27671374
    ((454913745742577479:ℝ)/100000000000000000000) 2118443120184 1222964812653471 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_108,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_108,Next431RowsValues54.gap_108,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_108])

theorem bound_179_180_105 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 179 180 ≤ ((233519498146506859:ℝ)/50000000000000000000)+1610208707132/w+938542288901038/w^2 := by
  have hg : 0 ≤ rowGap 105 := by norm_num [rowGap,Next431RowsValues54.gap_105,Next431Gap54.S]
  have hm := (Next361Tails.inputs_179_180).1
  have hc := (Next361Tails.inputs_179_180).2
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=179) (b:=180)
    (by omega) (by omega) 105 (by omega) hg ((1119352475700941:ℝ)/200000000000000000) 31173533
    ((233519498146506859:ℝ)/50000000000000000000) 1610208707132 938542288901038 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_105,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_105,Next431RowsValues54.gap_105,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_105])

theorem bound_179_180_108 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 179 180 ≤ ((452269919055663673:ℝ)/100000000000000000000)+2396129239162/w+1377746328935159/w^2 := by
  have hg : 0 ≤ rowGap 108 := by norm_num [rowGap,Next431RowsValues54.gap_108,Next431Gap54.S]
  have hm := (Next361Tails.inputs_179_180).1
  have hc := (Next361Tails.inputs_179_180).2
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=179) (b:=180)
    (by omega) (by omega) 108 (by omega) hg ((1119352475700941:ℝ)/200000000000000000) 31173533
    ((452269919055663673:ℝ)/100000000000000000000) 2396129239162 1377746328935159 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_108,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_108,Next431RowsValues54.gap_108,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_108])

theorem bound_180_181_105 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 180 181 ≤ ((116086146151233377:ℝ)/25000000000000000000)+1821416784616/w+1057371248131587/w^2 := by
  have hg : 0 ≤ rowGap 105 := by norm_num [rowGap,Next431RowsValues54.gap_105,Next431Gap54.S]
  have hm := (Next361Tails.inputs_180_181).1
  have hc := (Next361Tails.inputs_180_181).2
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=180) (b:=181)
    (by omega) (by omega) 105 (by omega) hg ((5564473892772799:ℝ)/1000000000000000000) 35120418
    ((116086146151233377:ℝ)/25000000000000000000) 1821416784616 1057371248131587 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_105,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_105,Next431RowsValues54.gap_105,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_105])

theorem bound_180_181_108 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 180 181 ≤ ((224830356094560777:ℝ)/50000000000000000000)+2710285810045/w+1552182967845456/w^2 := by
  have hg : 0 ≤ rowGap 108 := by norm_num [rowGap,Next431RowsValues54.gap_108,Next431Gap54.S]
  have hm := (Next361Tails.inputs_180_181).1
  have hc := (Next361Tails.inputs_180_181).2
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=180) (b:=181)
    (by omega) (by omega) 108 (by omega) hg ((5564473892772799:ℝ)/1000000000000000000) 35120418
    ((224830356094560777:ℝ)/50000000000000000000) 2710285810045 1552182967845456 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_108,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_108,Next431RowsValues54.gap_108,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_108])

theorem bound_181_182_102 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 181 182 ≤ ((470317435883134413:ℝ)/100000000000000000000)+1647361777670/w+963020283415633/w^2 := by
  have hg : 0 ≤ rowGap 102 := by norm_num [rowGap,Next431RowsValues54.gap_102,Next431Gap54.S]
  have hm := (Next431Tails.inputs_181_182).1
  have hc := (Next431Tails.inputs_181_182).2
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=181) (b:=182)
    (by omega) (by omega) 102 (by omega) hg ((5532603487010217:ℝ)/1000000000000000000) 39568658
    ((470317435883134413:ℝ)/100000000000000000000) 1647361777670 963020283415633 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_102,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_102,Next431RowsValues54.gap_102,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_102])

theorem bound_181_182_105 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 181 182 ≤ ((92337012176344527:ℝ)/20000000000000000000)+2060380543959/w+1191294514101509/w^2 := by
  have hg : 0 ≤ rowGap 105 := by norm_num [rowGap,Next431RowsValues54.gap_105,Next431Gap54.S]
  have hm := (Next431Tails.inputs_181_182).1
  have hc := (Next431Tails.inputs_181_182).2
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=181) (b:=182)
    (by omega) (by omega) 105 (by omega) hg ((5532603487010217:ℝ)/1000000000000000000) 39568658
    ((92337012176344527:ℝ)/20000000000000000000) 2060380543959 1191294514101509 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_105,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_105,Next431RowsValues54.gap_105,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_105])

theorem bound_182_183_102 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 182 183 ≤ ((29227682408952979:ℝ)/6250000000000000000)+1863613546424/w+1085037314870401/w^2 := by
  have hg : 0 ≤ rowGap 102 := by norm_num [rowGap,Next431RowsValues54.gap_102,Next431Gap54.S]
  have hm := (Next431Tails.inputs_182_183).1
  have hc := (Next431Tails.inputs_182_183).2
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=182) (b:=183)
    (by omega) (by omega) 102 (by omega) hg ((5501141663926959:ℝ)/1000000000000000000) 44582104
    ((29227682408952979:ℝ)/6250000000000000000) 1863613546424 1085037314870401 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_102,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_102,Next431RowsValues54.gap_102,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_102])

theorem bound_182_183_104 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 182 183 ≤ ((230321000763771373:ℝ)/50000000000000000000)+2240774573987/w+1294177948096644/w^2 := by
  have hg : 0 ≤ rowGap 104 := by norm_num [rowGap,Next431RowsValues54.gap_104,Next431Gap54.S]
  have hm := (Next431Tails.inputs_182_183).1
  have hc := (Next431Tails.inputs_182_183).2
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=182) (b:=183)
    (by omega) (by omega) 104 (by omega) hg ((5501141663926959:ℝ)/1000000000000000000) 44582104
    ((230321000763771373:ℝ)/50000000000000000000) 2240774573987 1294177948096644 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_104,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_104,Next431RowsValues54.gap_104,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_104])

theorem bound_182_183_105 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 182 183 ≤ ((459059632592898449:ℝ)/100000000000000000000)+2330752429944/w+1342234450364805/w^2 := by
  have hg : 0 ≤ rowGap 105 := by norm_num [rowGap,Next431RowsValues54.gap_105,Next431Gap54.S]
  have hm := (Next431Tails.inputs_182_183).1
  have hc := (Next431Tails.inputs_182_183).2
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=182) (b:=183)
    (by omega) (by omega) 105 (by omega) hg ((5501141663926959:ℝ)/1000000000000000000) 44582104
    ((459059632592898449:ℝ)/100000000000000000000) 2330752429944 1342234450364805 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_105,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_105,Next431RowsValues54.gap_105,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_105])

theorem bound_183_184_101 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 183 184 ≤ ((466862937119489117:ℝ)/100000000000000000000)+2019291514223/w+1174898708076290/w^2 := by
  have hg : 0 ≤ rowGap 101 := by norm_num [rowGap,Next431RowsValues54.gap_101,Next431Gap54.S]
  have hm := (Next431Tails.inputs_183_184).1
  have hc := (Next431Tails.inputs_183_184).2
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=183) (b:=184)
    (by omega) (by omega) 101 (by omega) hg ((5470078742385063:ℝ)/1000000000000000000) 50232762
    ((466862937119489117:ℝ)/100000000000000000000) 2019291514223 1174898708076290 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_101,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_101,Next431RowsValues54.gap_101,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_101])

theorem bound_183_184_102 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 183 184 ≤ ((465002311161040639:ℝ)/100000000000000000000)+2108302410446/w+1222562784363069/w^2 := by
  have hg : 0 ≤ rowGap 102 := by norm_num [rowGap,Next431RowsValues54.gap_102,Next431Gap54.S]
  have hm := (Next431Tails.inputs_183_184).1
  have hc := (Next431Tails.inputs_183_184).2
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=183) (b:=184)
    (by omega) (by omega) 102 (by omega) hg ((5470078742385063:ℝ)/1000000000000000000) 50232762
    ((465002311161040639:ℝ)/100000000000000000000) 2108302410446 1222562784363069 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_102,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_102,Next431RowsValues54.gap_102,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_102])

theorem bound_183_184_105 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 183 184 ≤ ((228233745933110719:ℝ)/50000000000000000000)+2636666308439/w+1512358943251670/w^2 := by
  have hg : 0 ≤ rowGap 105 := by norm_num [rowGap,Next431RowsValues54.gap_105,Next431Gap54.S]
  have hm := (Next431Tails.inputs_183_184).1
  have hc := (Next431Tails.inputs_183_184).2
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=183) (b:=184)
    (by omega) (by omega) 105 (by omega) hg ((5470078742385063:ℝ)/1000000000000000000) 50232762
    ((228233745933110719:ℝ)/50000000000000000000) 2636666308439 1512358943251670 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_105,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_105,Next431RowsValues54.gap_105,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_105])

theorem bound_184_185_99 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 184 185 ≤ ((238163141370715869:ℝ)/50000000000000000000)+1670391658285/w+978500016276821/w^2 := by
  have hg : 0 ≤ rowGap 99 := by norm_num [rowGap,Next431RowsValues54.gap_99,Next431Gap54.S]
  have hm := (Next431Tails.inputs_184_185).1
  have hc := (Next431Tails.inputs_184_185).2
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=184) (b:=185)
    (by omega) (by omega) 99 (by omega) hg ((1359851374721289:ℝ)/250000000000000000) 56601832
    ((238163141370715869:ℝ)/50000000000000000000) 1670391658285 978500016276821 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_99,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_99,Next431RowsValues54.gap_99,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_99])
end
end Section4.Next431Rows54
