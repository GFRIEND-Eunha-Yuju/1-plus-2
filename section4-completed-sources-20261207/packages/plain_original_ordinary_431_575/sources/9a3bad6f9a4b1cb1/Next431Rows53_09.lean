import Section4.Next431RowsValues53
import Section4.Next431Rows53_08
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

theorem bound_188_189_90 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (575/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 53 188 189 ≤ ((496576788875300653:ℝ)/100000000000000000000)+1057069095514/w+584354632040153/w^2 := by
  have hg : 0 ≤ rowGap 90 := by norm_num [rowGap,Next431RowsValues53.gap_90,Next431Gap53.S]
  have hm := (Next431Tails.inputs_188_189).1
  have hc := (Next431Tails.inputs_188_189).2
  exact Next431Scaled53.row_window_bound_coeffs hlo hhi w hw hs (a:=188) (b:=189)
    (by omega) (by omega) 90 (by omega) hg ((1064087681989361:ℝ)/200000000000000000) 91278183
    ((496576788875300653:ℝ)/100000000000000000000) 1057069095514 584354632040153 hm hc
    (by norm_num [rowGap,Next431RowsValues53.gap_90,Next431Gap53.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues53.row_90,Next431RowsValues53.gap_90,Next431Gap53.S])
    (by norm_num [rowMass,Next431RowsValues53.row_90])

theorem bound_188_189_93 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (575/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 53 188 189 ≤ ((19375836736015173:ℝ)/4000000000000000000)+1398383140774/w+762090413466425/w^2 := by
  have hg : 0 ≤ rowGap 93 := by norm_num [rowGap,Next431RowsValues53.gap_93,Next431Gap53.S]
  have hm := (Next431Tails.inputs_188_189).1
  have hc := (Next431Tails.inputs_188_189).2
  exact Next431Scaled53.row_window_bound_coeffs hlo hhi w hw hs (a:=188) (b:=189)
    (by omega) (by omega) 93 (by omega) hg ((1064087681989361:ℝ)/200000000000000000) 91278183
    ((19375836736015173:ℝ)/4000000000000000000) 1398383140774 762090413466425 hm hc
    (by norm_num [rowGap,Next431RowsValues53.gap_93,Next431Gap53.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues53.row_93,Next431RowsValues53.gap_93,Next431Gap53.S])
    (by norm_num [rowMass,Next431RowsValues53.row_93])

theorem bound_189_190_90 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (575/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 53 189 190 ≤ ((30867751920788047:ℝ)/6250000000000000000)+1196249086358/w+658566753293388/w^2 := by
  have hg : 0 ≤ rowGap 90 := by norm_num [rowGap,Next431RowsValues53.gap_90,Next431Gap53.S]
  have hm := (Next431Tails.inputs_189_190).1
  have hc := (Next431Tails.inputs_189_190).2
  exact Next431Scaled53.row_window_bound_coeffs hlo hhi w hw hs (a:=189) (b:=190)
    (by omega) (by omega) 90 (by omega) hg ((5291587577261847:ℝ)/1000000000000000000) 102870369
    ((30867751920788047:ℝ)/6250000000000000000) 1196249086358 658566753293388 hm hc
    (by norm_num [rowGap,Next431RowsValues53.gap_90,Next431Gap53.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues53.row_90,Next431RowsValues53.gap_90,Next431Gap53.S])
    (by norm_num [rowMass,Next431RowsValues53.row_90])

theorem bound_189_190_93 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (575/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 53 189 190 ≤ ((481769212757303261:ℝ)/100000000000000000000)+1582425407841/w+858874700043642/w^2 := by
  have hg : 0 ≤ rowGap 93 := by norm_num [rowGap,Next431RowsValues53.gap_93,Next431Gap53.S]
  have hm := (Next431Tails.inputs_189_190).1
  have hc := (Next431Tails.inputs_189_190).2
  exact Next431Scaled53.row_window_bound_coeffs hlo hhi w hw hs (a:=189) (b:=190)
    (by omega) (by omega) 93 (by omega) hg ((5291587577261847:ℝ)/1000000000000000000) 102870369
    ((481769212757303261:ℝ)/100000000000000000000) 1582425407841 858874700043642 hm hc
    (by norm_num [rowGap,Next431RowsValues53.gap_93,Next431Gap53.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues53.row_93,Next431RowsValues53.gap_93,Next431Gap53.S])
    (by norm_num [rowMass,Next431RowsValues53.row_93])

theorem bound_190_191_90 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (575/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 53 190 191 ≤ ((491223113049094847:ℝ)/100000000000000000000)+1353778387242/w+742229507226998/w^2 := by
  have hg : 0 ≤ rowGap 90 := by norm_num [rowGap,Next431RowsValues53.gap_90,Next431Gap53.S]
  have hm := (Next431Tails.inputs_190_191).1
  have hc := (Next431Tails.inputs_190_191).2
  exact Next431Scaled53.row_window_bound_coeffs hlo hhi w hw hs (a:=190) (b:=191)
    (by omega) (by omega) 90 (by omega) hg ((5263077890610687:ℝ)/1000000000000000000) 115938776
    ((491223113049094847:ℝ)/100000000000000000000) 1353778387242 742229507226998 hm hc
    (by norm_num [rowGap,Next431RowsValues53.gap_90,Next431Gap53.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues53.row_90,Next431RowsValues53.gap_90,Next431Gap53.S])
    (by norm_num [rowMass,Next431RowsValues53.row_90])

theorem bound_191_192_87 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (575/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 53 191 192 ≤ ((251320681271465909:ℝ)/50000000000000000000)+1145992071202/w+635356138012286/w^2 := by
  have hg : 0 ≤ rowGap 87 := by norm_num [rowGap,Next431RowsValues53.gap_87,Next431Gap53.S]
  have hm := (Next431Tails.inputs_191_192).1
  have hc := (Next431Tails.inputs_191_192).2
  exact Next431Scaled53.row_window_bound_coeffs hlo hhi w hw hs (a:=191) (b:=192)
    (by omega) (by omega) 87 (by omega) hg ((1308725532409481:ℝ)/250000000000000000) 130671827
    ((251320681271465909:ℝ)/50000000000000000000) 1145992071202 635356138012286 hm hc
    (by norm_num [rowGap,Next431RowsValues53.gap_87,Next431Gap53.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues53.row_87,Next431RowsValues53.gap_87,Next431Gap53.S])
    (by norm_num [rowMass,Next431RowsValues53.row_87])

theorem bound_191_192_90 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (575/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 53 191 192 ≤ ((244296680960739087:ℝ)/50000000000000000000)+1532078595586/w+836549160762759/w^2 := by
  have hg : 0 ≤ rowGap 90 := by norm_num [rowGap,Next431RowsValues53.gap_90,Next431Gap53.S]
  have hm := (Next431Tails.inputs_191_192).1
  have hc := (Next431Tails.inputs_191_192).2
  exact Next431Scaled53.row_window_bound_coeffs hlo hhi w hw hs (a:=191) (b:=192)
    (by omega) (by omega) 90 (by omega) hg ((1308725532409481:ℝ)/250000000000000000) 130671827
    ((244296680960739087:ℝ)/50000000000000000000) 1532078595586 836549160762759 hm hc
    (by norm_num [rowGap,Next431RowsValues53.gap_90,Next431Gap53.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues53.row_90,Next431RowsValues53.gap_90,Next431Gap53.S])
    (by norm_num [rowMass,Next431RowsValues53.row_90])

theorem bound_192_193_87 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (575/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 53 192 193 ≤ ((62495924412482117:ℝ)/12500000000000000000)+1297011425544/w+716118765964869/w^2 := by
  have hg : 0 ≤ rowGap 87 := by norm_num [rowGap,Next431RowsValues53.gap_87,Next431Gap53.S]
  have hm := (Next431Tails.inputs_192_193).1
  have hc := (Next431Tails.inputs_192_193).2
  exact Next431Scaled53.row_window_bound_coeffs hlo hhi w hw hs (a:=192) (b:=193)
    (by omega) (by omega) 87 (by omega) hg ((5207053333540967:ℝ)/1000000000000000000) 147282039
    ((62495924412482117:ℝ)/12500000000000000000) 1297011425544 716118765964869 hm hc
    (by norm_num [rowGap,Next431RowsValues53.gap_87,Next431Gap53.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues53.row_87,Next431RowsValues53.gap_87,Next431Gap53.S])
    (by norm_num [rowMass,Next431RowsValues53.row_87])

theorem bound_192_193_90 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (575/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 53 192 193 ≤ ((485994127671530681:ℝ)/100000000000000000000)+1733891106220/w+942886228420744/w^2 := by
  have hg : 0 ≤ rowGap 90 := by norm_num [rowGap,Next431RowsValues53.gap_90,Next431Gap53.S]
  have hm := (Next431Tails.inputs_192_193).1
  have hc := (Next431Tails.inputs_192_193).2
  exact Next431Scaled53.row_window_bound_coeffs hlo hhi w hw hs (a:=192) (b:=193)
    (by omega) (by omega) 90 (by omega) hg ((5207053333540967:ℝ)/1000000000000000000) 147282039
    ((485994127671530681:ℝ)/100000000000000000000) 1733891106220 942886228420744 hm hc
    (by norm_num [rowGap,Next431RowsValues53.gap_90,Next431Gap53.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues53.row_90,Next431RowsValues53.gap_90,Next431Gap53.S])
    (by norm_num [rowMass,Next431RowsValues53.row_90])

theorem bound_193_194_84 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (575/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 53 193 194 ≤ ((256272279692907821:ℝ)/50000000000000000000)+1093604703292/w+610606853887780/w^2 := by
  have hg : 0 ≤ rowGap 84 := by norm_num [rowGap,Next431RowsValues53.gap_84,Next431Gap53.S]
  have hm := (Next431Tails.inputs_193_194).1
  have hc := (Next431Tails.inputs_193_194).2
  exact Next431Scaled53.row_window_bound_coeffs hlo hhi w hw hs (a:=193) (b:=194)
    (by omega) (by omega) 84 (by omega) hg ((5179524806694617:ℝ)/1000000000000000000) 166009115
    ((256272279692907821:ℝ)/50000000000000000000) 1093604703292 610606853887780 hm hc
    (by norm_num [rowGap,Next431RowsValues53.gap_84,Next431Gap53.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues53.row_84,Next431RowsValues53.gap_84,Next431Gap53.S])
    (by norm_num [rowMass,Next431RowsValues53.row_84])

theorem bound_193_194_87 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (575/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 53 193 194 ≤ ((497324179457384999:ℝ)/100000000000000000000)+1467955631030/w+807174068066236/w^2 := by
  have hg : 0 ≤ rowGap 87 := by norm_num [rowGap,Next431RowsValues53.gap_87,Next431Gap53.S]
  have hm := (Next431Tails.inputs_193_194).1
  have hc := (Next431Tails.inputs_193_194).2
  exact Next431Scaled53.row_window_bound_coeffs hlo hhi w hw hs (a:=193) (b:=194)
    (by omega) (by omega) 87 (by omega) hg ((5179524806694617:ℝ)/1000000000000000000) 166009115
    ((497324179457384999:ℝ)/100000000000000000000) 1467955631030 807174068066236 hm hc
    (by norm_num [rowGap,Next431RowsValues53.gap_87,Next431Gap53.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues53.row_87,Next431RowsValues53.gap_87,Next431Gap53.S])
    (by norm_num [rowMass,Next431RowsValues53.row_87])

theorem bound_194_195_87 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (575/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 53 194 195 ≤ ((24735554587992153:ℝ)/5000000000000000000)+1661455863706/w+909836639877052/w^2 := by
  have hg : 0 ≤ rowGap 87 := by norm_num [rowGap,Next431RowsValues53.gap_87,Next431Gap53.S]
  have hm := (Next431Tails.inputs_194_195).1
  have hc := (Next431Tails.inputs_194_195).2
  exact Next431Scaled53.row_window_bound_coeffs hlo hhi w hw hs (a:=194) (b:=195)
    (by omega) (by omega) 87 (by omega) hg ((644038757253067:ℝ)/125000000000000000) 187123424
    ((24735554587992153:ℝ)/5000000000000000000) 1661455863706 909836639877052 hm hc
    (by norm_num [rowGap,Next431RowsValues53.gap_87,Next431Gap53.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues53.row_87,Next431RowsValues53.gap_87,Next431Gap53.S])
    (by norm_num [rowMass,Next431RowsValues53.row_87])

theorem bound_195_196_87 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (575/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 53 195 196 ≤ ((123031881277358671:ℝ)/25000000000000000000)+1880491035068/w+1025589310026119/w^2 := by
  have hg : 0 ≤ rowGap 87 := by norm_num [rowGap,Next431RowsValues53.gap_87,Next431Gap53.S]
  have hm := (Next431Tails.inputs_195_196).1
  have hc := (Next431Tails.inputs_195_196).2
  exact Next431Scaled53.row_window_bound_coeffs hlo hhi w hw hs (a:=195) (b:=196)
    (by omega) (by omega) 87 (by omega) hg ((5125402764737209:ℝ)/1000000000000000000) 210929935
    ((123031881277358671:ℝ)/25000000000000000000) 1880491035068 1025589310026119 hm hc
    (by norm_num [rowGap,Next431RowsValues53.gap_87,Next431Gap53.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues53.row_87,Next431RowsValues53.gap_87,Next431Gap53.S])
    (by norm_num [rowMass,Next431RowsValues53.row_87])
end
end Section4.Next431Rows53
