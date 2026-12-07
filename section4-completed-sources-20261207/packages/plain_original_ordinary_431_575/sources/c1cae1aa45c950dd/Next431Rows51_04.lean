import Section4.Next431RowsValues51
import Section4.Next431Rows51_03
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

theorem bound_73_74_200 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1107/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 51 73 74 ≤ ((705107832541855001:ℝ)/100000000000000000000)+48473325728/w+22829020188826/w^2 := by
  have hg : 0 ≤ rowGap 200 := by norm_num [rowGap,Next431RowsValues51.gap_200,Next431Gap51.S]
  have hm : windowMass 73 74 ≤ (8698314766273113900159821:ℝ)/625000000000000000000000000 := by
    rw [show 73 = 74-1 by omega, mass_eq_oddBin 74 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_74 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 73 74 ≤ 136 := by
    rw [show 73 = 74-1 by omega, count_eq_oddBin 74 (by omega) (by omega), PlainFiniteMass76.count_74 165 (by omega)]
    norm_num
  exact Next431Scaled51.row_window_bound_coeffs hlo hhi w hw hs (a:=73) (b:=74)
    (by omega) (by omega) 200 (by omega) hg ((8698314766273113900159821:ℝ)/625000000000000000000000000) 136
    ((705107832541855001:ℝ)/100000000000000000000) 48473325728 22829020188826 hm hc
    (by norm_num [rowGap,Next431RowsValues51.gap_200,Next431Gap51.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues51.row_200,Next431RowsValues51.gap_200,Next431Gap51.S])
    (by norm_num [rowMass,Next431RowsValues51.row_200])

theorem bound_74_75_197 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1107/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 51 74 75 ≤ ((637133728470058829:ℝ)/100000000000000000000)+38781920024/w+18416806319366/w^2 := by
  have hg : 0 ≤ rowGap 197 := by norm_num [rowGap,Next431RowsValues51.gap_197,Next431Gap51.S]
  have hm : windowMass 74 75 ≤ (62753023808805889765694089:ℝ)/5000000000000000000000000000 := by
    rw [show 74 = 75-1 by omega, mass_eq_oddBin 75 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_75 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 74 75 ≤ 139 := by
    rw [show 74 = 75-1 by omega, count_eq_oddBin 75 (by omega) (by omega), PlainFiniteMass76.count_75 165 (by omega)]
    norm_num
  exact Next431Scaled51.row_window_bound_coeffs hlo hhi w hw hs (a:=74) (b:=75)
    (by omega) (by omega) 197 (by omega) hg ((62753023808805889765694089:ℝ)/5000000000000000000000000000) 139
    ((637133728470058829:ℝ)/100000000000000000000) 38781920024 18416806319366 hm hc
    (by norm_num [rowGap,Next431RowsValues51.gap_197,Next431Gap51.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues51.row_197,Next431RowsValues51.gap_197,Next431Gap51.S])
    (by norm_num [rowMass,Next431RowsValues51.row_197])

theorem bound_74_75_199 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1107/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 51 74 75 ≤ ((636271527116018959:ℝ)/100000000000000000000)+45781584932/w+21559603983468/w^2 := by
  have hg : 0 ≤ rowGap 199 := by norm_num [rowGap,Next431RowsValues51.gap_199,Next431Gap51.S]
  have hm : windowMass 74 75 ≤ (62753023808805889765694089:ℝ)/5000000000000000000000000000 := by
    rw [show 74 = 75-1 by omega, mass_eq_oddBin 75 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_75 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 74 75 ≤ 139 := by
    rw [show 74 = 75-1 by omega, count_eq_oddBin 75 (by omega) (by omega), PlainFiniteMass76.count_75 165 (by omega)]
    norm_num
  exact Next431Scaled51.row_window_bound_coeffs hlo hhi w hw hs (a:=74) (b:=75)
    (by omega) (by omega) 199 (by omega) hg ((62753023808805889765694089:ℝ)/5000000000000000000000000000) 139
    ((636271527116018959:ℝ)/100000000000000000000) 45781584932 21559603983468 hm hc
    (by norm_num [rowGap,Next431RowsValues51.gap_199,Next431Gap51.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues51.row_199,Next431RowsValues51.gap_199,Next431Gap51.S])
    (by norm_num [rowMass,Next431RowsValues51.row_199])

theorem bound_75_76_195 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1107/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 51 75 76 ≤ ((697069857827398217:ℝ)/100000000000000000000)+40846676963/w+19477004738966/w^2 := by
  have hg : 0 ≤ rowGap 195 := by norm_num [rowGap,Next431RowsValues51.gap_195,Next431Gap51.S]
  have hm : windowMass 75 76 ≤ (137111909577597479647673393:ℝ)/10000000000000000000000000000 := by
    rw [show 75 = 76-1 by omega, mass_eq_oddBin 76 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_76 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 75 76 ≤ 172 := by
    rw [show 75 = 76-1 by omega, count_eq_oddBin 76 (by omega) (by omega), PlainFiniteMass76.count_76 165 (by omega)]
    norm_num
  exact Next431Scaled51.row_window_bound_coeffs hlo hhi w hw hs (a:=75) (b:=76)
    (by omega) (by omega) 195 (by omega) hg ((137111909577597479647673393:ℝ)/10000000000000000000000000000) 172
    ((697069857827398217:ℝ)/100000000000000000000) 40846676963 19477004738966 hm hc
    (by norm_num [rowGap,Next431RowsValues51.gap_195,Next431Gap51.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues51.row_195,Next431RowsValues51.gap_195,Next431Gap51.S])
    (by norm_num [rowMass,Next431RowsValues51.row_195])

theorem bound_75_76_198 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1107/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 51 75 76 ≤ ((695569671286247673:ℝ)/100000000000000000000)+52377058229/w+24663296409979/w^2 := by
  have hg : 0 ≤ rowGap 198 := by norm_num [rowGap,Next431RowsValues51.gap_198,Next431Gap51.S]
  have hm : windowMass 75 76 ≤ (137111909577597479647673393:ℝ)/10000000000000000000000000000 := by
    rw [show 75 = 76-1 by omega, mass_eq_oddBin 76 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_76 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 75 76 ≤ 172 := by
    rw [show 75 = 76-1 by omega, count_eq_oddBin 76 (by omega) (by omega), PlainFiniteMass76.count_76 165 (by omega)]
    norm_num
  exact Next431Scaled51.row_window_bound_coeffs hlo hhi w hw hs (a:=75) (b:=76)
    (by omega) (by omega) 198 (by omega) hg ((137111909577597479647673393:ℝ)/10000000000000000000000000000) 172
    ((695569671286247673:ℝ)/100000000000000000000) 52377058229 24663296409979 hm hc
    (by norm_num [rowGap,Next431RowsValues51.gap_198,Next431Gap51.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues51.row_198,Next431RowsValues51.gap_198,Next431Gap51.S])
    (by norm_num [rowMass,Next431RowsValues51.row_198])

theorem bound_76_91_185 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1107/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 51 76 91 ≤ ((9844260660469786421:ℝ)/100000000000000000000)+874468558343/w+407851922214858/w^2 := by
  have hg : 0 ≤ rowGap 185 := by norm_num [rowGap,Next431RowsValues51.gap_185,Next431Gap51.S]
  have hm := (PlainMiddleCertificate.inputs_76_91).1
  have hc := (PlainMiddleCertificate.inputs_76_91).2
  exact Next431Scaled51.row_window_bound_coeffs hlo hhi w hw hs (a:=76) (b:=91)
    (by omega) (by omega) 185 (by omega) hg ((383670146024837:ℝ)/2000000000000000) 7970
    ((9844260660469786421:ℝ)/100000000000000000000) 874468558343 407851922214858 hm hc
    (by norm_num [rowGap,Next431RowsValues51.gap_185,Next431Gap51.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues51.row_185,Next431RowsValues51.gap_185,Next431Gap51.S])
    (by norm_num [rowMass,Next431RowsValues51.row_185])

theorem bound_76_91_187 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1107/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 51 76 91 ≤ ((2455745778815305543:ℝ)/25000000000000000000)+1033703464401/w+478167264016546/w^2 := by
  have hg : 0 ≤ rowGap 187 := by norm_num [rowGap,Next431RowsValues51.gap_187,Next431Gap51.S]
  have hm := (PlainMiddleCertificate.inputs_76_91).1
  have hc := (PlainMiddleCertificate.inputs_76_91).2
  exact Next431Scaled51.row_window_bound_coeffs hlo hhi w hw hs (a:=76) (b:=91)
    (by omega) (by omega) 187 (by omega) hg ((383670146024837:ℝ)/2000000000000000) 7970
    ((2455745778815305543:ℝ)/25000000000000000000) 1033703464401 478167264016546 hm hc
    (by norm_num [rowGap,Next431RowsValues51.gap_187,Next431Gap51.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues51.row_187,Next431RowsValues51.gap_187,Next431Gap51.S])
    (by norm_num [rowMass,Next431RowsValues51.row_187])

theorem bound_91_103_172 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1107/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 51 91 103 ≤ ((841816125574536683:ℝ)/12500000000000000000)+1052643944473/w+492244611409890/w^2 := by
  have hg : 0 ≤ rowGap 172 := by norm_num [rowGap,Next431RowsValues51.gap_172,Next431Gap51.S]
  have hm := (PlainMiddleCertificate.inputs_91_103).1
  have hc := (PlainMiddleCertificate.inputs_91_103).2
  exact Next431Scaled51.row_window_bound_coeffs hlo hhi w hw hs (a:=91) (b:=103)
    (by omega) (by omega) 172 (by omega) hg ((1287556022383173:ℝ)/10000000000000000) 27164
    ((841816125574536683:ℝ)/12500000000000000000) 1052643944473 492244611409890 hm hc
    (by norm_num [rowGap,Next431RowsValues51.gap_172,Next431Gap51.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues51.row_172,Next431RowsValues51.gap_172,Next431Gap51.S])
    (by norm_num [rowMass,Next431RowsValues51.row_172])

theorem bound_91_103_174 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1107/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 51 91 103 ≤ ((53682935995837109:ℝ)/800000000000000000)+1243419888745/w+576798583427501/w^2 := by
  have hg : 0 ≤ rowGap 174 := by norm_num [rowGap,Next431RowsValues51.gap_174,Next431Gap51.S]
  have hm := (PlainMiddleCertificate.inputs_91_103).1
  have hc := (PlainMiddleCertificate.inputs_91_103).2
  exact Next431Scaled51.row_window_bound_coeffs hlo hhi w hw hs (a:=91) (b:=103)
    (by omega) (by omega) 174 (by omega) hg ((1287556022383173:ℝ)/10000000000000000) 27164
    ((53682935995837109:ℝ)/800000000000000000) 1243419888745 576798583427501 hm hc
    (by norm_num [rowGap,Next431RowsValues51.gap_174,Next431Gap51.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues51.row_174,Next431RowsValues51.gap_174,Next431Gap51.S])
    (by norm_num [rowMass,Next431RowsValues51.row_174])

theorem bound_103_112_161 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1107/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 51 103 112 ≤ ((144409434065357827:ℝ)/3125000000000000000)+1038392527485/w+488447562892779/w^2 := by
  have hg : 0 ≤ rowGap 161 := by norm_num [rowGap,Next431RowsValues51.gap_161,Next431Gap51.S]
  have hm := (PlainMiddleCertificate.inputs_103_112).1
  have hc := (PlainMiddleCertificate.inputs_103_112).2
  exact Next431Scaled51.row_window_bound_coeffs hlo hhi w hw hs (a:=103) (b:=112)
    (by omega) (by omega) 161 (by omega) hg ((43053486995003:ℝ)/500000000000000) 64072
    ((144409434065357827:ℝ)/3125000000000000000) 1038392527485 488447562892779 hm hc
    (by norm_num [rowGap,Next431RowsValues51.gap_161,Next431Gap51.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues51.row_161,Next431RowsValues51.gap_161,Next431Gap51.S])
    (by norm_num [rowMass,Next431RowsValues51.row_161])

theorem bound_103_112_163 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1107/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 51 103 112 ≤ ((4595358776614157211:ℝ)/100000000000000000000)+1225171666858/w+571699941560724/w^2 := by
  have hg : 0 ≤ rowGap 163 := by norm_num [rowGap,Next431RowsValues51.gap_163,Next431Gap51.S]
  have hm := (PlainMiddleCertificate.inputs_103_112).1
  have hc := (PlainMiddleCertificate.inputs_103_112).2
  exact Next431Scaled51.row_window_bound_coeffs hlo hhi w hw hs (a:=103) (b:=112)
    (by omega) (by omega) 163 (by omega) hg ((43053486995003:ℝ)/500000000000000) 64072
    ((4595358776614157211:ℝ)/100000000000000000000) 1225171666858 571699941560724 hm hc
    (by norm_num [rowGap,Next431RowsValues51.gap_163,Next431Gap51.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues51.row_163,Next431RowsValues51.gap_163,Next431Gap51.S])
    (by norm_num [rowMass,Next431RowsValues51.row_163])

theorem bound_112_120_154 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1107/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 51 112 120 ≤ ((3868946359372383763:ℝ)/100000000000000000000)+1398851341718/w+654671209668491/w^2 := by
  have hg : 0 ≤ rowGap 154 := by norm_num [rowGap,Next431RowsValues51.gap_154,Next431Gap51.S]
  have hm := (PlainMiddleCertificate.inputs_112_120).1
  have hc := (PlainMiddleCertificate.inputs_112_120).2
  exact Next431Scaled51.row_window_bound_coeffs hlo hhi w hw hs (a:=112) (b:=120)
    (by omega) (by omega) 154 (by omega) hg ((351915912901333:ℝ)/5000000000000000) 149379
    ((3868946359372383763:ℝ)/100000000000000000000) 1398851341718 654671209668491 hm hc
    (by norm_num [rowGap,Next431RowsValues51.gap_154,Next431Gap51.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues51.row_154,Next431RowsValues51.gap_154,Next431Gap51.S])
    (by norm_num [rowMass,Next431RowsValues51.row_154])

theorem bound_112_120_155 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1107/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 51 112 120 ≤ ((3853938892510653259:ℝ)/100000000000000000000)+1518962547123/w+707956703514113/w^2 := by
  have hg : 0 ≤ rowGap 155 := by norm_num [rowGap,Next431RowsValues51.gap_155,Next431Gap51.S]
  have hm := (PlainMiddleCertificate.inputs_112_120).1
  have hc := (PlainMiddleCertificate.inputs_112_120).2
  exact Next431Scaled51.row_window_bound_coeffs hlo hhi w hw hs (a:=112) (b:=120)
    (by omega) (by omega) 155 (by omega) hg ((351915912901333:ℝ)/5000000000000000) 149379
    ((3853938892510653259:ℝ)/100000000000000000000) 1518962547123 707956703514113 hm hc
    (by norm_num [rowGap,Next431RowsValues51.gap_155,Next431Gap51.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues51.row_155,Next431RowsValues51.gap_155,Next431Gap51.S])
    (by norm_num [rowMass,Next431RowsValues51.row_155])

theorem bound_120_127_146 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1107/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 51 120 127 ≤ ((1664778310542809603:ℝ)/50000000000000000000)+1162182939390/w+546251630745568/w^2 := by
  have hg : 0 ≤ rowGap 146 := by norm_num [rowGap,Next431RowsValues51.gap_146,Next431Gap51.S]
  have hm := (PlainMiddleCertificate.inputs_120_127).1
  have hc := (PlainMiddleCertificate.inputs_120_127).2
  exact Next431Scaled51.row_window_bound_coeffs hlo hhi w hw hs (a:=120) (b:=127)
    (by omega) (by omega) 146 (by omega) hg ((575637399200687:ℝ)/10000000000000000) 307832
    ((1664778310542809603:ℝ)/50000000000000000000) 1162182939390 546251630745568 hm hc
    (by norm_num [rowGap,Next431RowsValues51.gap_146,Next431Gap51.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues51.row_146,Next431RowsValues51.gap_146,Next431Gap51.S])
    (by norm_num [rowMass,Next431RowsValues51.row_146])

theorem bound_120_127_148 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1107/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 51 120 127 ≤ ((3278889899131378493:ℝ)/100000000000000000000)+1527035203160/w+711462042778774/w^2 := by
  have hg : 0 ≤ rowGap 148 := by norm_num [rowGap,Next431RowsValues51.gap_148,Next431Gap51.S]
  have hm := (PlainMiddleCertificate.inputs_120_127).1
  have hc := (PlainMiddleCertificate.inputs_120_127).2
  exact Next431Scaled51.row_window_bound_coeffs hlo hhi w hw hs (a:=120) (b:=127)
    (by omega) (by omega) 148 (by omega) hg ((575637399200687:ℝ)/10000000000000000) 307832
    ((3278889899131378493:ℝ)/100000000000000000000) 1527035203160 711462042778774 hm hc
    (by norm_num [rowGap,Next431RowsValues51.gap_148,Next431Gap51.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues51.row_148,Next431RowsValues51.gap_148,Next431Gap51.S])
    (by norm_num [rowMass,Next431RowsValues51.row_148])
end
end Section4.Next431Rows51
