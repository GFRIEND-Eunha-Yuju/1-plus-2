import Section4.Next431RowsValues53
import Section4.Next431Rows53_07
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

theorem bound_180_181_102 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (575/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 53 180 181 ≤ ((18591837377748069:ℝ)/4000000000000000000)+1431020412450/w+772196206279672/w^2 := by
  have hg : 0 ≤ rowGap 102 := by norm_num [rowGap,Next431RowsValues53.gap_102,Next431Gap53.S]
  have hm := (Next361Tails.inputs_180_181).1
  have hc := (Next361Tails.inputs_180_181).2
  exact Next431Scaled53.row_window_bound_coeffs hlo hhi w hw hs (a:=180) (b:=181)
    (by omega) (by omega) 102 (by omega) hg ((5564473892772799:ℝ)/1000000000000000000) 35120418
    ((18591837377748069:ℝ)/4000000000000000000) 1431020412450 772196206279672 hm hc
    (by norm_num [rowGap,Next431RowsValues53.gap_102,Next431Gap53.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues53.row_102,Next431RowsValues53.gap_102,Next431Gap53.S])
    (by norm_num [rowMass,Next431RowsValues53.row_102])

theorem bound_181_182_98 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (575/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 53 181 182 ≤ ((477950640797414831:ℝ)/100000000000000000000)+1082279480764/w+592233190135145/w^2 := by
  have hg : 0 ≤ rowGap 98 := by norm_num [rowGap,Next431RowsValues53.gap_98,Next431Gap53.S]
  have hm := (Next431Tails.inputs_181_182).1
  have hc := (Next431Tails.inputs_181_182).2
  exact Next431Scaled53.row_window_bound_coeffs hlo hhi w hw hs (a:=181) (b:=182)
    (by omega) (by omega) 98 (by omega) hg ((5532603487010217:ℝ)/1000000000000000000) 39568658
    ((477950640797414831:ℝ)/100000000000000000000) 1082279480764 592233190135145 hm hc
    (by norm_num [rowGap,Next431RowsValues53.gap_98,Next431Gap53.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues53.row_98,Next431RowsValues53.gap_98,Next431Gap53.S])
    (by norm_num [rowMass,Next431RowsValues53.row_98])

theorem bound_181_182_99 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (575/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 53 181 182 ≤ ((47605858836307917:ℝ)/10000000000000000000)+1133527408460/w+617941081593687/w^2 := by
  have hg : 0 ≤ rowGap 99 := by norm_num [rowGap,Next431RowsValues53.gap_99,Next431Gap53.S]
  have hm := (Next431Tails.inputs_181_182).1
  have hc := (Next431Tails.inputs_181_182).2
  exact Next431Scaled53.row_window_bound_coeffs hlo hhi w hw hs (a:=181) (b:=182)
    (by omega) (by omega) 99 (by omega) hg ((5532603487010217:ℝ)/1000000000000000000) 39568658
    ((47605858836307917:ℝ)/10000000000000000000) 1133527408460 617941081593687 hm hc
    (by norm_num [rowGap,Next431RowsValues53.gap_99,Next431Gap53.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues53.row_99,Next431RowsValues53.gap_99,Next431Gap53.S])
    (by norm_num [rowMass,Next431RowsValues53.row_99])

theorem bound_182_183_96 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (575/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 53 182 183 ≤ ((483830020994015613:ℝ)/100000000000000000000)+996322415130/w+547896486797810/w^2 := by
  have hg : 0 ≤ rowGap 96 := by norm_num [rowGap,Next431RowsValues53.gap_96,Next431Gap53.S]
  have hm := (Next431Tails.inputs_182_183).1
  have hc := (Next431Tails.inputs_182_183).2
  exact Next431Scaled53.row_window_bound_coeffs hlo hhi w hw hs (a:=182) (b:=183)
    (by omega) (by omega) 96 (by omega) hg ((5501141663926959:ℝ)/1000000000000000000) 44582104
    ((483830020994015613:ℝ)/100000000000000000000) 996322415130 547896486797810 hm hc
    (by norm_num [rowGap,Next431RowsValues53.gap_96,Next431Gap53.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues53.row_96,Next431RowsValues53.gap_96,Next431Gap53.S])
    (by norm_num [rowMass,Next431RowsValues53.row_96])

theorem bound_182_183_99 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (575/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 53 182 183 ≤ ((118337855815219763:ℝ)/25000000000000000000)+1282395479957/w+696235731964481/w^2 := by
  have hg : 0 ≤ rowGap 99 := by norm_num [rowGap,Next431RowsValues53.gap_99,Next431Gap53.S]
  have hm := (Next431Tails.inputs_182_183).1
  have hc := (Next431Tails.inputs_182_183).2
  exact Next431Scaled53.row_window_bound_coeffs hlo hhi w hw hs (a:=182) (b:=183)
    (by omega) (by omega) 99 (by omega) hg ((5501141663926959:ℝ)/1000000000000000000) 44582104
    ((118337855815219763:ℝ)/25000000000000000000) 1282395479957 696235731964481 hm hc
    (by norm_num [rowGap,Next431RowsValues53.gap_99,Next431Gap53.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues53.row_99,Next431RowsValues53.gap_99,Next431Gap53.S])
    (by norm_num [rowMass,Next431RowsValues53.row_99])

theorem bound_183_184_96 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (575/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 53 183 184 ≤ ((481098011004106989:ℝ)/100000000000000000000)+1127251056080/w+617340846496400/w^2 := by
  have hg : 0 ≤ rowGap 96 := by norm_num [rowGap,Next431RowsValues53.gap_96,Next431Gap53.S]
  have hm := (Next431Tails.inputs_183_184).1
  have hc := (Next431Tails.inputs_183_184).2
  exact Next431Scaled53.row_window_bound_coeffs hlo hhi w hw hs (a:=183) (b:=184)
    (by omega) (by omega) 96 (by omega) hg ((5470078742385063:ℝ)/1000000000000000000) 50232762
    ((481098011004106989:ℝ)/100000000000000000000) 1127251056080 617340846496400 hm hc
    (by norm_num [rowGap,Next431RowsValues53.gap_96,Next431Gap53.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues53.row_96,Next431RowsValues53.gap_96,Next431Gap53.S])
    (by norm_num [rowMass,Next431RowsValues53.row_96])

theorem bound_183_184_98 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (575/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 53 183 184 ≤ ((118137313033256863:ℝ)/25000000000000000000)+1385294325939/w+751845283420011/w^2 := by
  have hg : 0 ≤ rowGap 98 := by norm_num [rowGap,Next431RowsValues53.gap_98,Next431Gap53.S]
  have hm := (Next431Tails.inputs_183_184).1
  have hc := (Next431Tails.inputs_183_184).2
  exact Next431Scaled53.row_window_bound_coeffs hlo hhi w hw hs (a:=183) (b:=184)
    (by omega) (by omega) 98 (by omega) hg ((5470078742385063:ℝ)/1000000000000000000) 50232762
    ((118137313033256863:ℝ)/25000000000000000000) 1385294325939 751845283420011 hm hc
    (by norm_num [rowGap,Next431RowsValues53.gap_98,Next431Gap53.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues53.row_98,Next431RowsValues53.gap_98,Next431Gap53.S])
    (by norm_num [rowMass,Next431RowsValues53.row_98])

theorem bound_184_185_93 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (575/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 53 184 185 ≤ ((495227201062720737:ℝ)/100000000000000000000)+852945553825/w+472574191708408/w^2 := by
  have hg : 0 ≤ rowGap 93 := by norm_num [rowGap,Next431RowsValues53.gap_93,Next431Gap53.S]
  have hm := (Next431Tails.inputs_184_185).1
  have hc := (Next431Tails.inputs_184_185).2
  exact Next431Scaled53.row_window_bound_coeffs hlo hhi w hw hs (a:=184) (b:=185)
    (by omega) (by omega) 93 (by omega) hg ((1359851374721289:ℝ)/250000000000000000) 56601832
    ((495227201062720737:ℝ)/100000000000000000000) 852945553825 472574191708408 hm hc
    (by norm_num [rowGap,Next431RowsValues53.gap_93,Next431Gap53.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues53.row_93,Next431RowsValues53.gap_93,Next431Gap53.S])
    (by norm_num [rowMass,Next431RowsValues53.row_93])

theorem bound_184_185_98 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (575/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 53 184 185 ≤ ((469899451470367273:ℝ)/100000000000000000000)+1567321193851/w+847172616590977/w^2 := by
  have hg : 0 ≤ rowGap 98 := by norm_num [rowGap,Next431RowsValues53.gap_98,Next431Gap53.S]
  have hm := (Next431Tails.inputs_184_185).1
  have hc := (Next431Tails.inputs_184_185).2
  exact Next431Scaled53.row_window_bound_coeffs hlo hhi w hw hs (a:=184) (b:=185)
    (by omega) (by omega) 98 (by omega) hg ((1359851374721289:ℝ)/250000000000000000) 56601832
    ((469899451470367273:ℝ)/100000000000000000000) 1567321193851 847172616590977 hm hc
    (by norm_num [rowGap,Next431RowsValues53.gap_98,Next431Gap53.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues53.row_98,Next431RowsValues53.gap_98,Next431Gap53.S])
    (by norm_num [rowMass,Next431RowsValues53.row_98])

theorem bound_185_186_93 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (575/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 53 185 186 ≤ ((492469261326658809:ℝ)/100000000000000000000)+965127175667/w+532512760584338/w^2 := by
  have hg : 0 ≤ rowGap 93 := by norm_num [rowGap,Next431RowsValues53.gap_93,Next431Gap53.S]
  have hm := (Next431Tails.inputs_185_186).1
  have hc := (Next431Tails.inputs_185_186).2
  exact Next431Scaled53.row_window_bound_coeffs hlo hhi w hw hs (a:=185) (b:=186)
    (by omega) (by omega) 93 (by omega) hg ((5409113235993019:ℝ)/1000000000000000000) 63780880
    ((492469261326658809:ℝ)/100000000000000000000) 965127175667 532512760584338 hm hc
    (by norm_num [rowGap,Next431RowsValues53.gap_93,Next431Gap53.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues53.row_93,Next431RowsValues53.gap_93,Next431Gap53.S])
    (by norm_num [rowMass,Next431RowsValues53.row_93])

theorem bound_185_186_96 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (575/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 53 185 186 ≤ ((475736043609048631:ℝ)/100000000000000000000)+1443080366099/w+783841876930544/w^2 := by
  have hg : 0 ≤ rowGap 96 := by norm_num [rowGap,Next431RowsValues53.gap_96,Next431Gap53.S]
  have hm := (Next431Tails.inputs_185_186).1
  have hc := (Next431Tails.inputs_185_186).2
  exact Next431Scaled53.row_window_bound_coeffs hlo hhi w hw hs (a:=185) (b:=186)
    (by omega) (by omega) 96 (by omega) hg ((5409113235993019:ℝ)/1000000000000000000) 63780880
    ((475736043609048631:ℝ)/100000000000000000000) 1443080366099 783841876930544 hm hc
    (by norm_num [rowGap,Next431RowsValues53.gap_96,Next431Gap53.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues53.row_96,Next431RowsValues53.gap_96,Next431Gap53.S])
    (by norm_num [rowMass,Next431RowsValues53.row_96])

theorem bound_186_187_93 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (575/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 53 186 187 ≤ ((97949046881127191:ℝ)/20000000000000000000)+1092085374958/w+600076067249851/w^2 := by
  have hg : 0 ≤ rowGap 93 := by norm_num [rowGap,Next431RowsValues53.gap_93,Next431Gap53.S]
  have hm := (Next431Tails.inputs_186_187).1
  have hc := (Next431Tails.inputs_186_187).2
  exact Next431Scaled53.row_window_bound_coeffs hlo hhi w hw hs (a:=186) (b:=187)
    (by omega) (by omega) 93 (by omega) hg ((1344798364953619:ℝ)/250000000000000000) 71873169
    ((97949046881127191:ℝ)/20000000000000000000) 1092085374958 600076067249851 hm hc
    (by norm_num [rowGap,Next431RowsValues53.gap_93,Next431Gap53.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues53.row_93,Next431RowsValues53.gap_93,Next431Gap53.S])
    (by norm_num [rowMass,Next431RowsValues53.row_93])

theorem bound_186_187_95 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (575/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 53 186 187 ≤ ((237419019012019853:ℝ)/50000000000000000000)+1572308470664/w+853175224777857/w^2 := by
  have hg : 0 ≤ rowGap 95 := by norm_num [rowGap,Next431RowsValues53.gap_95,Next431Gap53.S]
  have hm := (Next431Tails.inputs_186_187).1
  have hc := (Next431Tails.inputs_186_187).2
  exact Next431Scaled53.row_window_bound_coeffs hlo hhi w hw hs (a:=186) (b:=187)
    (by omega) (by omega) 95 (by omega) hg ((1344798364953619:ℝ)/250000000000000000) 71873169
    ((237419019012019853:ℝ)/50000000000000000000) 1572308470664 853175224777857 hm hc
    (by norm_num [rowGap,Next431RowsValues53.gap_95,Next431Gap53.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues53.row_95,Next431RowsValues53.gap_95,Next431Gap53.S])
    (by norm_num [rowMass,Next431RowsValues53.row_95])

theorem bound_187_188_90 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (575/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 53 187 188 ≤ ((124825520535161201:ℝ)/25000000000000000000)+934099340689/w+518523640530006/w^2 := by
  have hg : 0 ≤ rowGap 90 := by norm_num [rowGap,Next431RowsValues53.gap_90,Next431Gap53.S]
  have hm := (Next431Tails.inputs_187_188).1
  have hc := (Next431Tails.inputs_187_188).2
  exact Next431Scaled53.row_window_bound_coeffs hlo hhi w hw hs (a:=187) (b:=188)
    (by omega) (by omega) 90 (by omega) hg ((534963783145047:ℝ)/100000000000000000) 80995158
    ((124825520535161201:ℝ)/25000000000000000000) 934099340689 518523640530006 hm hc
    (by norm_num [rowGap,Next431RowsValues53.gap_90,Next431Gap53.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues53.row_90,Next431RowsValues53.gap_90,Next431Gap53.S])
    (by norm_num [rowMass,Next431RowsValues53.row_90])

theorem bound_187_188_93 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (575/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 53 187 188 ≤ ((30440897568119449:ℝ)/6250000000000000000)+1235768779666/w+676236439204737/w^2 := by
  have hg : 0 ≤ rowGap 93 := by norm_num [rowGap,Next431RowsValues53.gap_93,Next431Gap53.S]
  have hm := (Next431Tails.inputs_187_188).1
  have hc := (Next431Tails.inputs_187_188).2
  exact Next431Scaled53.row_window_bound_coeffs hlo hhi w hw hs (a:=187) (b:=188)
    (by omega) (by omega) 93 (by omega) hg ((534963783145047:ℝ)/100000000000000000) 80995158
    ((30440897568119449:ℝ)/6250000000000000000) 1235768779666 676236439204737 hm hc
    (by norm_num [rowGap,Next431RowsValues53.gap_93,Next431Gap53.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues53.row_93,Next431RowsValues53.gap_93,Next431Gap53.S])
    (by norm_num [rowMass,Next431RowsValues53.row_93])
end
end Section4.Next431Rows53
