import Section4.Next431RowsValues51
import Section4.Next431Rows51_07
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
namespace Section4.Next431Rows51
open scoped BigOperators Classical
open PlainMiddleWindows PlainPsiWindowRational
open PlainFoldTableCertificate
open OrdinaryLowerParametric OrdinaryLowerNumerical
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section
open Next431MiddleSource51 Next431MiddleNumeric51

theorem bound_181_182_87 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1107/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 51 181 182 ≤ ((50977046537132917:ℝ)/10000000000000000000)+319283280835/w+154453859221945/w^2 := by
  have hg : 0 ≤ rowGap 87 := by norm_num [rowGap,Next431RowsValues51.gap_87,Next431Gap51.S]
  have hm := (Next431Tails.inputs_181_182).1
  have hc := (Next431Tails.inputs_181_182).2
  exact Next431Scaled51.row_window_bound_coeffs hlo hhi w hw hs (a:=181) (b:=182)
    (by omega) (by omega) 87 (by omega) hg ((5532603487010217:ℝ)/1000000000000000000) 39568658
    ((50977046537132917:ℝ)/10000000000000000000) 319283280835 154453859221945 hm hc
    (by norm_num [rowGap,Next431RowsValues51.gap_87,Next431Gap51.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues51.row_87,Next431RowsValues51.gap_87,Next431Gap51.S])
    (by norm_num [rowMass,Next431RowsValues51.row_87])

theorem bound_181_182_90 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1107/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 51 181 182 ≤ ((123880039283151261:ℝ)/25000000000000000000)+427070794028/w+203417712725739/w^2 := by
  have hg : 0 ≤ rowGap 90 := by norm_num [rowGap,Next431RowsValues51.gap_90,Next431Gap51.S]
  have hm := (Next431Tails.inputs_181_182).1
  have hc := (Next431Tails.inputs_181_182).2
  exact Next431Scaled51.row_window_bound_coeffs hlo hhi w hw hs (a:=181) (b:=182)
    (by omega) (by omega) 90 (by omega) hg ((5532603487010217:ℝ)/1000000000000000000) 39568658
    ((123880039283151261:ℝ)/25000000000000000000) 427070794028 203417712725739 hm hc
    (by norm_num [rowGap,Next431RowsValues51.gap_90,Next431Gap51.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues51.row_90,Next431RowsValues51.gap_90,Next431Gap51.S])
    (by norm_num [rowMass,Next431RowsValues51.row_90])

theorem bound_182_183_87 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1107/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 51 182 183 ≤ ((506871593577563617:ℝ)/100000000000000000000)+361290975610/w+174023541941557/w^2 := by
  have hg : 0 ≤ rowGap 87 := by norm_num [rowGap,Next431RowsValues51.gap_87,Next431Gap51.S]
  have hm := (Next431Tails.inputs_182_183).1
  have hc := (Next431Tails.inputs_182_183).2
  exact Next431Scaled51.row_window_bound_coeffs hlo hhi w hw hs (a:=182) (b:=183)
    (by omega) (by omega) 87 (by omega) hg ((5501141663926959:ℝ)/1000000000000000000) 44582104
    ((506871593577563617:ℝ)/100000000000000000000) 361290975610 174023541941557 hm hc
    (by norm_num [rowGap,Next431RowsValues51.gap_87,Next431Gap51.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues51.row_87,Next431RowsValues51.gap_87,Next431Gap51.S])
    (by norm_num [rowMass,Next431RowsValues51.row_87])

theorem bound_182_183_90 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1107/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 51 182 183 ≤ ((492702321450995599:ℝ)/100000000000000000000)+483234040751/w+229191235754850/w^2 := by
  have hg : 0 ≤ rowGap 90 := by norm_num [rowGap,Next431RowsValues51.gap_90,Next431Gap51.S]
  have hm := (Next431Tails.inputs_182_183).1
  have hc := (Next431Tails.inputs_182_183).2
  exact Next431Scaled51.row_window_bound_coeffs hlo hhi w hw hs (a:=182) (b:=183)
    (by omega) (by omega) 90 (by omega) hg ((5501141663926959:ℝ)/1000000000000000000) 44582104
    ((492702321450995599:ℝ)/100000000000000000000) 483234040751 229191235754850 hm hc
    (by norm_num [rowGap,Next431RowsValues51.gap_90,Next431Gap51.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues51.row_90,Next431RowsValues51.gap_90,Next431Gap51.S])
    (by norm_num [rowMass,Next431RowsValues51.row_90])

theorem bound_183_184_87 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1107/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 51 183 184 ≤ ((100801895262164451:ℝ)/20000000000000000000)+408834254310/w+196080543097455/w^2 := by
  have hg : 0 ≤ rowGap 87 := by norm_num [rowGap,Next431RowsValues51.gap_87,Next431Gap51.S]
  have hm := (Next431Tails.inputs_183_184).1
  have hc := (Next431Tails.inputs_183_184).2
  exact Next431Scaled51.row_window_bound_coeffs hlo hhi w hw hs (a:=183) (b:=184)
    (by omega) (by omega) 87 (by omega) hg ((5470078742385063:ℝ)/1000000000000000000) 50232762
    ((100801895262164451:ℝ)/20000000000000000000) 408834254310 196080543097455 hm hc
    (by norm_num [rowGap,Next431RowsValues51.gap_87,Next431Gap51.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues51.row_87,Next431RowsValues51.gap_87,Next431Gap51.S])
    (by norm_num [rowMass,Next431RowsValues51.row_87])

theorem bound_184_185_84 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1107/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 51 184 185 ≤ ((516525044512369693:ℝ)/100000000000000000000)+344516413203/w+167077282279733/w^2 := by
  have hg : 0 ≤ rowGap 84 := by norm_num [rowGap,Next431RowsValues51.gap_84,Next431Gap51.S]
  have hm := (Next431Tails.inputs_184_185).1
  have hc := (Next431Tails.inputs_184_185).2
  exact Next431Scaled51.row_window_bound_coeffs hlo hhi w hw hs (a:=184) (b:=185)
    (by omega) (by omega) 84 (by omega) hg ((1359851374721289:ℝ)/250000000000000000) 56601832
    ((516525044512369693:ℝ)/100000000000000000000) 344516413203 167077282279733 hm hc
    (by norm_num [rowGap,Next431RowsValues51.gap_84,Next431Gap51.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues51.row_84,Next431RowsValues51.gap_84,Next431Gap51.S])
    (by norm_num [rowMass,Next431RowsValues51.row_84])

theorem bound_184_185_87 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1107/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 51 184 185 ≤ ((50118326372390769:ℝ)/10000000000000000000)+462643439101/w+220941821970110/w^2 := by
  have hg : 0 ≤ rowGap 87 := by norm_num [rowGap,Next431RowsValues51.gap_87,Next431Gap51.S]
  have hm := (Next431Tails.inputs_184_185).1
  have hc := (Next431Tails.inputs_184_185).2
  exact Next431Scaled51.row_window_bound_coeffs hlo hhi w hw hs (a:=184) (b:=185)
    (by omega) (by omega) 87 (by omega) hg ((1359851374721289:ℝ)/250000000000000000) 56601832
    ((50118326372390769:ℝ)/10000000000000000000) 462643439101 220941821970110 hm hc
    (by norm_num [rowGap,Next431RowsValues51.gap_87,Next431Gap51.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues51.row_87,Next431RowsValues51.gap_87,Next431Gap51.S])
    (by norm_num [rowMass,Next431RowsValues51.row_87])

theorem bound_185_186_84 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1107/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 51 185 186 ≤ ((10272969924990443:ℝ)/2000000000000000000)+389887109799/w+188268395478962/w^2 := by
  have hg : 0 ≤ rowGap 84 := by norm_num [rowGap,Next431RowsValues51.gap_84,Next431Gap51.S]
  have hm := (Next431Tails.inputs_185_186).1
  have hc := (Next431Tails.inputs_185_186).2
  exact Next431Scaled51.row_window_bound_coeffs hlo hhi w hw hs (a:=185) (b:=186)
    (by omega) (by omega) 84 (by omega) hg ((5409113235993019:ℝ)/1000000000000000000) 63780880
    ((10272969924990443:ℝ)/2000000000000000000) 389887109799 188268395478962 hm hc
    (by norm_num [rowGap,Next431RowsValues51.gap_84,Next431Gap51.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues51.row_84,Next431RowsValues51.gap_84,Next431Gap51.S])
    (by norm_num [rowMass,Next431RowsValues51.row_84])

theorem bound_186_187_81 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1107/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 51 186 187 ≤ ((5294565381980851:ℝ)/1000000000000000000)+314583021769/w+154306158224696/w^2 := by
  have hg : 0 ≤ rowGap 81 := by norm_num [rowGap,Next431RowsValues51.gap_81,Next431Gap51.S]
  have hm := (Next431Tails.inputs_186_187).1
  have hc := (Next431Tails.inputs_186_187).2
  exact Next431Scaled51.row_window_bound_coeffs hlo hhi w hw hs (a:=186) (b:=187)
    (by omega) (by omega) 81 (by omega) hg ((1344798364953619:ℝ)/250000000000000000) 71873169
    ((5294565381980851:ℝ)/1000000000000000000) 314583021769 154306158224696 hm hc
    (by norm_num [rowGap,Next431RowsValues51.gap_81,Next431Gap51.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues51.row_81,Next431RowsValues51.gap_81,Next431Gap51.S])
    (by norm_num [rowMass,Next431RowsValues51.row_81])

theorem bound_186_187_84 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1107/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 51 186 187 ≤ ((510807319263252321:ℝ)/100000000000000000000)+441241240254/w+212155213374576/w^2 := by
  have hg : 0 ≤ rowGap 84 := by norm_num [rowGap,Next431RowsValues51.gap_84,Next431Gap51.S]
  have hm := (Next431Tails.inputs_186_187).1
  have hc := (Next431Tails.inputs_186_187).2
  exact Next431Scaled51.row_window_bound_coeffs hlo hhi w hw hs (a:=186) (b:=187)
    (by omega) (by omega) 84 (by omega) hg ((1344798364953619:ℝ)/250000000000000000) 71873169
    ((510807319263252321:ℝ)/100000000000000000000) 441241240254 212155213374576 hm hc
    (by norm_num [rowGap,Next431RowsValues51.gap_84,Next431Gap51.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues51.row_84,Next431RowsValues51.gap_84,Next431Gap51.S])
    (by norm_num [rowMass,Next431RowsValues51.row_84])

theorem bound_187_188_81 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1107/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 51 187 188 ≤ ((32909217106765901:ℝ)/6250000000000000000)+356046128524/w+173890366038851/w^2 := by
  have hg : 0 ≤ rowGap 81 := by norm_num [rowGap,Next431RowsValues51.gap_81,Next431Gap51.S]
  have hm := (Next431Tails.inputs_187_188).1
  have hc := (Next431Tails.inputs_187_188).2
  exact Next431Scaled51.row_window_bound_coeffs hlo hhi w hw hs (a:=187) (b:=188)
    (by omega) (by omega) 81 (by omega) hg ((534963783145047:ℝ)/100000000000000000) 80995158
    ((32909217106765901:ℝ)/6250000000000000000) 356046128524 173890366038851 hm hc
    (by norm_num [rowGap,Next431RowsValues51.gap_81,Next431Gap51.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues51.row_81,Next431RowsValues51.gap_81,Next431Gap51.S])
    (by norm_num [rowMass,Next431RowsValues51.row_81])

theorem bound_187_188_84 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1107/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 51 187 188 ≤ ((10160014433861761:ℝ)/2000000000000000000)+499368739699/w+239081499631629/w^2 := by
  have hg : 0 ≤ rowGap 84 := by norm_num [rowGap,Next431RowsValues51.gap_84,Next431Gap51.S]
  have hm := (Next431Tails.inputs_187_188).1
  have hc := (Next431Tails.inputs_187_188).2
  exact Next431Scaled51.row_window_bound_coeffs hlo hhi w hw hs (a:=187) (b:=188)
    (by omega) (by omega) 84 (by omega) hg ((534963783145047:ℝ)/100000000000000000) 80995158
    ((10160014433861761:ℝ)/2000000000000000000) 499368739699 239081499631629 hm hc
    (by norm_num [rowGap,Next431RowsValues51.gap_84,Next431Gap51.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues51.row_84,Next431RowsValues51.gap_84,Next431Gap51.S])
    (by norm_num [rowMass,Next431RowsValues51.row_84])

theorem bound_188_189_81 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1107/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 51 188 189 ≤ ((523673469502566229:ℝ)/100000000000000000000)+402981241111/w+195967228722873/w^2 := by
  have hg : 0 ≤ rowGap 81 := by norm_num [rowGap,Next431RowsValues51.gap_81,Next431Gap51.S]
  have hm := (Next431Tails.inputs_188_189).1
  have hc := (Next431Tails.inputs_188_189).2
  exact Next431Scaled51.row_window_bound_coeffs hlo hhi w hw hs (a:=188) (b:=189)
    (by omega) (by omega) 81 (by omega) hg ((1064087681989361:ℝ)/200000000000000000) 91278183
    ((523673469502566229:ℝ)/100000000000000000000) 402981241111 195967228722873 hm hc
    (by norm_num [rowGap,Next431RowsValues51.gap_81,Next431Gap51.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues51.row_81,Next431RowsValues51.gap_81,Next431Gap51.S])
    (by norm_num [rowMass,Next431RowsValues51.row_81])
end
end Section4.Next431Rows51
