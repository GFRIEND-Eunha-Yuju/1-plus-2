import Section4.Next318RowsValues
import Section4.Next318Rows01
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
namespace Section4.Next318Rows
open scoped BigOperators Classical
open PlainMiddleWindows PlainPsiWindowRational Next318MiddleWindows Next318MiddleSource
open PlainFoldTableCertificate Next318MiddleNumeric
open OrdinaryLowerParametric OrdinaryLowerNumerical
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section

theorem bound_59_60 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1971/32)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next318MiddleWindows.windowSum N 59 60 ≤ ((8667279578291989:ℝ)/1000000000000000000)+1298129949/w+465815299884/w^2 := by
  have hg : 0 ≤ rowGap 185 := by norm_num [rowGap,Next318RowsValues.gap_185,Next318Gap.S]
  have hm : windowMass 59 60 ≤ (171639285695571983062391749:ℝ)/10000000000000000000000000000 := by
    rw [show 59 = 60-1 by omega, mass_eq_oddBin 60 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_60 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 59 60 ≤ 29 := by
    rw [show 59 = 60-1 by omega, count_eq_oddBin 60 (by omega) (by omega), PlainFiniteMass76.count_60 165 (by omega)]
    norm_num
  exact Next318Scaled.row_window_bound_coeffs hlo hhi w hw hs (a:=59) (b:=60)
    (by omega) (by omega) 185 (by omega) hg ((171639285695571983062391749:ℝ)/10000000000000000000000000000) 29
    ((8667279578291989:ℝ)/1000000000000000000) 1298129949 465815299884 hm hc
    (by norm_num [rowGap,Next318RowsValues.gap_185,Next318Gap.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next318RowsValues.row_185,Next318RowsValues.gap_185,Next318Gap.S])
    (by norm_num [rowMass,Next318RowsValues.row_185])

theorem bound_60_61 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1971/32)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next318MiddleWindows.windowSum N 60 61 ≤ ((7858104986733331:ℝ)/1000000000000000000)+1249598438/w+448326317229/w^2 := by
  have hg : 0 ≤ rowGap 184 := by norm_num [rowGap,Next318RowsValues.gap_184,Next318Gap.S]
  have hm : windowMass 60 61 ≤ (155531579689236542258202633:ℝ)/10000000000000000000000000000 := by
    rw [show 60 = 61-1 by omega, mass_eq_oddBin 61 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_61 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 60 61 ≤ 30 := by
    rw [show 60 = 61-1 by omega, count_eq_oddBin 61 (by omega) (by omega), PlainFiniteMass76.count_61 165 (by omega)]
    norm_num
  exact Next318Scaled.row_window_bound_coeffs hlo hhi w hw hs (a:=60) (b:=61)
    (by omega) (by omega) 184 (by omega) hg ((155531579689236542258202633:ℝ)/10000000000000000000000000000) 30
    ((7858104986733331:ℝ)/1000000000000000000) 1249598438 448326317229 hm hc
    (by norm_num [rowGap,Next318RowsValues.gap_184,Next318Gap.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next318RowsValues.row_184,Next318RowsValues.gap_184,Next318Gap.S])
    (by norm_num [rowMass,Next318RowsValues.row_184])

theorem bound_61_62 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1971/32)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next318MiddleWindows.windowSum N 61 62 ≤ ((811820199871209:ℝ)/100000000000000000)+1353069591/w+485404923911/w^2 := by
  have hg : 0 ≤ rowGap 183 := by norm_num [rowGap,Next318RowsValues.gap_183,Next318Gap.S]
  have hm : windowMass 61 62 ≤ (160587312613226932504539301:ℝ)/10000000000000000000000000000 := by
    rw [show 61 = 62-1 by omega, mass_eq_oddBin 62 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_62 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 61 62 ≤ 35 := by
    rw [show 61 = 62-1 by omega, count_eq_oddBin 62 (by omega) (by omega), PlainFiniteMass76.count_62 165 (by omega)]
    norm_num
  exact Next318Scaled.row_window_bound_coeffs hlo hhi w hw hs (a:=61) (b:=62)
    (by omega) (by omega) 183 (by omega) hg ((160587312613226932504539301:ℝ)/10000000000000000000000000000) 35
    ((811820199871209:ℝ)/100000000000000000) 1353069591 485404923911 hm hc
    (by norm_num [rowGap,Next318RowsValues.gap_183,Next318Gap.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next318RowsValues.row_183,Next318RowsValues.gap_183,Next318Gap.S])
    (by norm_num [rowMass,Next318RowsValues.row_183])

theorem bound_62_63 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1971/32)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next318MiddleWindows.windowSum N 62 63 ≤ ((7613001959383237:ℝ)/1000000000000000000)+1330757262/w+477327809082/w^2 := by
  have hg : 0 ≤ rowGap 182 := by norm_num [rowGap,Next318RowsValues.gap_182,Next318Gap.S]
  have hm : windowMass 62 63 ≤ (30101233046237629161948601:ℝ)/2000000000000000000000000000 := by
    rw [show 62 = 63-1 by omega, mass_eq_oddBin 63 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_63 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 62 63 ≤ 37 := by
    rw [show 62 = 63-1 by omega, count_eq_oddBin 63 (by omega) (by omega), PlainFiniteMass76.count_63 165 (by omega)]
    norm_num
  exact Next318Scaled.row_window_bound_coeffs hlo hhi w hw hs (a:=62) (b:=63)
    (by omega) (by omega) 182 (by omega) hg ((30101233046237629161948601:ℝ)/2000000000000000000000000000) 37
    ((7613001959383237:ℝ)/1000000000000000000) 1330757262 477327809082 hm hc
    (by norm_num [rowGap,Next318RowsValues.gap_182,Next318Gap.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next318RowsValues.row_182,Next318RowsValues.gap_182,Next318Gap.S])
    (by norm_num [rowMass,Next318RowsValues.row_182])

theorem bound_63_64 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1971/32)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next318MiddleWindows.windowSum N 63 64 ≤ ((2177505621509369:ℝ)/250000000000000000)+1605736385/w+575873280402/w^2 := by
  have hg : 0 ≤ rowGap 181 := by norm_num [rowGap,Next318RowsValues.gap_181,Next318Gap.S]
  have hm : windowMass 63 64 ≤ (172088334417330193220954131:ℝ)/10000000000000000000000000000 := by
    rw [show 63 = 64-1 by omega, mass_eq_oddBin 64 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_64 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 63 64 ≤ 48 := by
    rw [show 63 = 64-1 by omega, count_eq_oddBin 64 (by omega) (by omega), PlainFiniteMass76.count_64 165 (by omega)]
    norm_num
  exact Next318Scaled.row_window_bound_coeffs hlo hhi w hw hs (a:=63) (b:=64)
    (by omega) (by omega) 181 (by omega) hg ((172088334417330193220954131:ℝ)/10000000000000000000000000000) 48
    ((2177505621509369:ℝ)/250000000000000000) 1605736385 575873280402 hm hc
    (by norm_num [rowGap,Next318RowsValues.gap_181,Next318Gap.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next318RowsValues.row_181,Next318RowsValues.gap_181,Next318Gap.S])
    (by norm_num [rowMass,Next318RowsValues.row_181])

theorem bound_64_65 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1971/32)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next318MiddleWindows.windowSum N 64 65 ≤ ((3731767572967073:ℝ)/500000000000000000)+1458197963/w+522920198189/w^2 := by
  have hg : 0 ≤ rowGap 180 := by norm_num [rowGap,Next318RowsValues.gap_180,Next318Gap.S]
  have hm : windowMass 64 65 ≤ (7368198641330887469702879:ℝ)/500000000000000000000000000 := by
    rw [show 64 = 65-1 by omega, mass_eq_oddBin 65 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_65 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 64 65 ≤ 47 := by
    rw [show 64 = 65-1 by omega, count_eq_oddBin 65 (by omega) (by omega), PlainFiniteMass76.count_65 165 (by omega)]
    norm_num
  exact Next318Scaled.row_window_bound_coeffs hlo hhi w hw hs (a:=64) (b:=65)
    (by omega) (by omega) 180 (by omega) hg ((7368198641330887469702879:ℝ)/500000000000000000000000000) 47
    ((3731767572967073:ℝ)/500000000000000000) 1458197963 522920198189 hm hc
    (by norm_num [rowGap,Next318RowsValues.gap_180,Next318Gap.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next318RowsValues.row_180,Next318RowsValues.gap_180,Next318Gap.S])
    (by norm_num [rowMass,Next318RowsValues.row_180])

theorem bound_65_66 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1971/32)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next318MiddleWindows.windowSum N 65 66 ≤ ((967519292372457:ℝ)/125000000000000000)+1585149193/w+568380197515/w^2 := by
  have hg : 0 ≤ rowGap 179 := by norm_num [rowGap,Next318RowsValues.gap_179,Next318Gap.S]
  have hm : windowMass 65 66 ≤ (152722632773852496339836053:ℝ)/10000000000000000000000000000 := by
    rw [show 65 = 66-1 by omega, mass_eq_oddBin 66 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_66 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 65 66 ≤ 55 := by
    rw [show 65 = 66-1 by omega, count_eq_oddBin 66 (by omega) (by omega), PlainFiniteMass76.count_66 165 (by omega)]
    norm_num
  exact Next318Scaled.row_window_bound_coeffs hlo hhi w hw hs (a:=65) (b:=66)
    (by omega) (by omega) 179 (by omega) hg ((152722632773852496339836053:ℝ)/10000000000000000000000000000) 55
    ((967519292372457:ℝ)/125000000000000000) 1585149193 568380197515 hm hc
    (by norm_num [rowGap,Next318RowsValues.gap_179,Next318Gap.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next318RowsValues.row_179,Next318RowsValues.gap_179,Next318Gap.S])
    (by norm_num [rowMass,Next318RowsValues.row_179])

theorem bound_66_67 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1971/32)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next318MiddleWindows.windowSum N 66 67 ≤ ((7597132134286749:ℝ)/1000000000000000000)+1630825927/w+584704220594/w^2 := by
  have hg : 0 ≤ rowGap 178 := by norm_num [rowGap,Next318RowsValues.gap_178,Next318Gap.S]
  have hm : windowMass 66 67 ≤ (74896557780695110846895299:ℝ)/5000000000000000000000000000 := by
    rw [show 66 = 67-1 by omega, mass_eq_oddBin 67 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_67 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 66 67 ≤ 61 := by
    rw [show 66 = 67-1 by omega, count_eq_oddBin 67 (by omega) (by omega), PlainFiniteMass76.count_67 165 (by omega)]
    norm_num
  exact Next318Scaled.row_window_bound_coeffs hlo hhi w hw hs (a:=66) (b:=67)
    (by omega) (by omega) 178 (by omega) hg ((74896557780695110846895299:ℝ)/5000000000000000000000000000) 61
    ((7597132134286749:ℝ)/1000000000000000000) 1630825927 584704220594 hm hc
    (by norm_num [rowGap,Next318RowsValues.gap_178,Next318Gap.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next318RowsValues.row_178,Next318RowsValues.gap_178,Next318Gap.S])
    (by norm_num [rowMass,Next318RowsValues.row_178])

theorem bound_67_68 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1971/32)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next318MiddleWindows.windowSum N 67 68 ≤ ((7044025773228811:ℝ)/1000000000000000000)+1587826213/w+569223639650/w^2 := by
  have hg : 0 ≤ rowGap 177 := by norm_num [rowGap,Next318RowsValues.gap_177,Next318Gap.S]
  have hm : windowMass 67 68 ≤ (69392188151827727560821219:ℝ)/5000000000000000000000000000 := by
    rw [show 67 = 68-1 by omega, mass_eq_oddBin 68 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_68 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 67 68 ≤ 64 := by
    rw [show 67 = 68-1 by omega, count_eq_oddBin 68 (by omega) (by omega), PlainFiniteMass76.count_68 165 (by omega)]
    norm_num
  exact Next318Scaled.row_window_bound_coeffs hlo hhi w hw hs (a:=67) (b:=68)
    (by omega) (by omega) 177 (by omega) hg ((69392188151827727560821219:ℝ)/5000000000000000000000000000) 64
    ((7044025773228811:ℝ)/1000000000000000000) 1587826213 569223639650 hm hc
    (by norm_num [rowGap,Next318RowsValues.gap_177,Next318Gap.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next318RowsValues.row_177,Next318RowsValues.gap_177,Next318Gap.S])
    (by norm_num [rowMass,Next318RowsValues.row_177])

theorem bound_68_69 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1971/32)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next318MiddleWindows.windowSum N 68 69 ≤ ((7673723096172667:ℝ)/1000000000000000000)+1823926314/w+653741452019/w^2 := by
  have hg : 0 ≤ rowGap 176 := by norm_num [rowGap,Next318RowsValues.gap_176,Next318Gap.S]
  have hm : windowMass 68 69 ≤ (18884586099853830782423301:ℝ)/1250000000000000000000000000 := by
    rw [show 68 = 69-1 by omega, mass_eq_oddBin 69 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_69 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 68 69 ≤ 79 := by
    rw [show 68 = 69-1 by omega, count_eq_oddBin 69 (by omega) (by omega), PlainFiniteMass76.count_69 165 (by omega)]
    norm_num
  exact Next318Scaled.row_window_bound_coeffs hlo hhi w hw hs (a:=68) (b:=69)
    (by omega) (by omega) 176 (by omega) hg ((18884586099853830782423301:ℝ)/1250000000000000000000000000) 79
    ((7673723096172667:ℝ)/1000000000000000000) 1823926314 653741452019 hm hc
    (by norm_num [rowGap,Next318RowsValues.gap_176,Next318Gap.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next318RowsValues.row_176,Next318RowsValues.gap_176,Next318Gap.S])
    (by norm_num [rowMass,Next318RowsValues.row_176])

theorem bound_69_70 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1971/32)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next318MiddleWindows.windowSum N 69 70 ≤ ((455545503598847:ℝ)/62500000000000000)+1680145190/w+604988640090/w^2 := by
  have hg : 0 ≤ rowGap 174 := by norm_num [rowGap,Next318RowsValues.gap_174,Next318Gap.S]
  have hm : windowMass 69 70 ≤ (14325799204016254381708071:ℝ)/1000000000000000000000000000 := by
    rw [show 69 = 70-1 by omega, mass_eq_oddBin 70 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_70 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 69 70 ≤ 85 := by
    rw [show 69 = 70-1 by omega, count_eq_oddBin 70 (by omega) (by omega), PlainFiniteMass76.count_70 165 (by omega)]
    norm_num
  exact Next318Scaled.row_window_bound_coeffs hlo hhi w hw hs (a:=69) (b:=70)
    (by omega) (by omega) 174 (by omega) hg ((14325799204016254381708071:ℝ)/1000000000000000000000000000) 85
    ((455545503598847:ℝ)/62500000000000000) 1680145190 604988640090 hm hc
    (by norm_num [rowGap,Next318RowsValues.gap_174,Next318Gap.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next318RowsValues.row_174,Next318RowsValues.gap_174,Next318Gap.S])
    (by norm_num [rowMass,Next318RowsValues.row_174])

theorem bound_70_71 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1971/32)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next318MiddleWindows.windowSum N 70 71 ≤ ((3562521769480121:ℝ)/500000000000000000)+1867111955/w+669046260805/w^2 := by
  have hg : 0 ≤ rowGap 174 := by norm_num [rowGap,Next318RowsValues.gap_174,Next318Gap.S]
  have hm : windowMass 70 71 ≤ (875255104977173603420677:ℝ)/62500000000000000000000000 := by
    rw [show 70 = 71-1 by omega, mass_eq_oddBin 71 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_71 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 70 71 ≤ 94 := by
    rw [show 70 = 71-1 by omega, count_eq_oddBin 71 (by omega) (by omega), PlainFiniteMass76.count_71 165 (by omega)]
    norm_num
  exact Next318Scaled.row_window_bound_coeffs hlo hhi w hw hs (a:=70) (b:=71)
    (by omega) (by omega) 174 (by omega) hg ((875255104977173603420677:ℝ)/62500000000000000000000000) 94
    ((3562521769480121:ℝ)/500000000000000000) 1867111955 669046260805 hm hc
    (by norm_num [rowGap,Next318RowsValues.gap_174,Next318Gap.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next318RowsValues.row_174,Next318RowsValues.gap_174,Next318Gap.S])
    (by norm_num [rowMass,Next318RowsValues.row_174])

theorem bound_71_72 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1971/32)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next318MiddleWindows.windowSum N 71 72 ≤ ((3513345365000241:ℝ)/500000000000000000)+1786752462/w+643181192563/w^2 := by
  have hg : 0 ≤ rowGap 172 := by norm_num [rowGap,Next318RowsValues.gap_172,Next318Gap.S]
  have hm : windowMass 71 72 ≤ (27571337410785399302720961:ℝ)/2000000000000000000000000000 := by
    rw [show 71 = 72-1 by omega, mass_eq_oddBin 72 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_72 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 71 72 ≤ 105 := by
    rw [show 71 = 72-1 by omega, count_eq_oddBin 72 (by omega) (by omega), PlainFiniteMass76.count_72 165 (by omega)]
    norm_num
  exact Next318Scaled.row_window_bound_coeffs hlo hhi w hw hs (a:=71) (b:=72)
    (by omega) (by omega) 172 (by omega) hg ((27571337410785399302720961:ℝ)/2000000000000000000000000000) 105
    ((3513345365000241:ℝ)/500000000000000000) 1786752462 643181192563 hm hc
    (by norm_num [rowGap,Next318RowsValues.gap_172,Next318Gap.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next318RowsValues.row_172,Next318RowsValues.gap_172,Next318Gap.S])
    (by norm_num [rowMass,Next318RowsValues.row_172])
end
end Section4.Next318Rows
