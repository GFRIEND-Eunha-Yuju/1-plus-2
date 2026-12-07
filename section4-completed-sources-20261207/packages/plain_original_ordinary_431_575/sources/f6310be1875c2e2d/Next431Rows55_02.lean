import Section4.Next431RowsValues55
import Section4.Next431Rows55_01
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
namespace Section4.Next431Rows55
open scoped BigOperators Classical
open PlainMiddleWindows PlainPsiWindowRational
open PlainFoldTableCertificate
open OrdinaryLowerParametric OrdinaryLowerNumerical
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section
open Next431MiddleSource55 Next431MiddleNumeric55

theorem bound_62_63_231 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (149/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 55 62 63 ≤ ((94747286913366531:ℝ)/12500000000000000000)+340173822026/w+207819851429783/w^2 := by
  have hg : 0 ≤ rowGap 231 := by norm_num [rowGap,Next431RowsValues55.gap_231,Next431Gap55.S]
  have hm : windowMass 62 63 ≤ (30101233046237629161948601:ℝ)/2000000000000000000000000000 := by
    rw [show 62 = 63-1 by omega, mass_eq_oddBin 63 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_63 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 62 63 ≤ 37 := by
    rw [show 62 = 63-1 by omega, count_eq_oddBin 63 (by omega) (by omega), PlainFiniteMass76.count_63 165 (by omega)]
    norm_num
  exact Next431Scaled55.row_window_bound_coeffs hlo hhi w hw hs (a:=62) (b:=63)
    (by omega) (by omega) 231 (by omega) hg ((30101233046237629161948601:ℝ)/2000000000000000000000000000) 37
    ((94747286913366531:ℝ)/12500000000000000000) 340173822026 207819851429783 hm hc
    (by norm_num [rowGap,Next431RowsValues55.gap_231,Next431Gap55.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues55.row_231,Next431RowsValues55.gap_231,Next431Gap55.S])
    (by norm_num [rowMass,Next431RowsValues55.row_231])

theorem bound_63_64_228 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (149/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 55 63 64 ≤ ((867633022638826543:ℝ)/100000000000000000000)+338566944368/w+208510227360502/w^2 := by
  have hg : 0 ≤ rowGap 228 := by norm_num [rowGap,Next431RowsValues55.gap_228,Next431Gap55.S]
  have hm : windowMass 63 64 ≤ (172088334417330193220954131:ℝ)/10000000000000000000000000000 := by
    rw [show 63 = 64-1 by omega, mass_eq_oddBin 64 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_64 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 63 64 ≤ 48 := by
    rw [show 63 = 64-1 by omega, count_eq_oddBin 64 (by omega) (by omega), PlainFiniteMass76.count_64 165 (by omega)]
    norm_num
  exact Next431Scaled55.row_window_bound_coeffs hlo hhi w hw hs (a:=63) (b:=64)
    (by omega) (by omega) 228 (by omega) hg ((172088334417330193220954131:ℝ)/10000000000000000000000000000) 48
    ((867633022638826543:ℝ)/100000000000000000000) 338566944368 208510227360502 hm hc
    (by norm_num [rowGap,Next431RowsValues55.gap_228,Next431Gap55.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues55.row_228,Next431RowsValues55.gap_228,Next431Gap55.S])
    (by norm_num [rowMass,Next431RowsValues55.row_228])

theorem bound_63_64_230 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (149/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 55 63 64 ≤ ((173395612333281239:ℝ)/20000000000000000000)+405044463980/w+247464972090009/w^2 := by
  have hg : 0 ≤ rowGap 230 := by norm_num [rowGap,Next431RowsValues55.gap_230,Next431Gap55.S]
  have hm : windowMass 63 64 ≤ (172088334417330193220954131:ℝ)/10000000000000000000000000000 := by
    rw [show 63 = 64-1 by omega, mass_eq_oddBin 64 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_64 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 63 64 ≤ 48 := by
    rw [show 63 = 64-1 by omega, count_eq_oddBin 64 (by omega) (by omega), PlainFiniteMass76.count_64 165 (by omega)]
    norm_num
  exact Next431Scaled55.row_window_bound_coeffs hlo hhi w hw hs (a:=63) (b:=64)
    (by omega) (by omega) 230 (by omega) hg ((172088334417330193220954131:ℝ)/10000000000000000000000000000) 48
    ((173395612333281239:ℝ)/20000000000000000000) 405044463980 247464972090009 hm hc
    (by norm_num [rowGap,Next431RowsValues55.gap_230,Next431Gap55.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues55.row_230,Next431RowsValues55.gap_230,Next431Gap55.S])
    (by norm_num [rowMass,Next431RowsValues55.row_230])

theorem bound_64_65_227 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (149/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 55 64 65 ≤ ((185819089132644153:ℝ)/25000000000000000000)+304287835761/w+187411724519057/w^2 := by
  have hg : 0 ≤ rowGap 227 := by norm_num [rowGap,Next431RowsValues55.gap_227,Next431Gap55.S]
  have hm : windowMass 64 65 ≤ (7368198641330887469702879:ℝ)/500000000000000000000000000 := by
    rw [show 64 = 65-1 by omega, mass_eq_oddBin 65 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_65 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 64 65 ≤ 47 := by
    rw [show 64 = 65-1 by omega, count_eq_oddBin 65 (by omega) (by omega), PlainFiniteMass76.count_65 165 (by omega)]
    norm_num
  exact Next431Scaled55.row_window_bound_coeffs hlo hhi w hw hs (a:=64) (b:=65)
    (by omega) (by omega) 227 (by omega) hg ((7368198641330887469702879:ℝ)/500000000000000000000000000) 47
    ((185819089132644153:ℝ)/25000000000000000000) 304287835761 187411724519057 hm hc
    (by norm_num [rowGap,Next431RowsValues55.gap_227,Next431Gap55.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues55.row_227,Next431RowsValues55.gap_227,Next431Gap55.S])
    (by norm_num [rowMass,Next431RowsValues55.row_227])

theorem bound_64_65_229 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (149/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 55 64 65 ≤ ((148538389434892823:ℝ)/20000000000000000000)+364004066249/w+222404878138469/w^2 := by
  have hg : 0 ≤ rowGap 229 := by norm_num [rowGap,Next431RowsValues55.gap_229,Next431Gap55.S]
  have hm : windowMass 64 65 ≤ (7368198641330887469702879:ℝ)/500000000000000000000000000 := by
    rw [show 64 = 65-1 by omega, mass_eq_oddBin 65 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_65 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 64 65 ≤ 47 := by
    rw [show 64 = 65-1 by omega, count_eq_oddBin 65 (by omega) (by omega), PlainFiniteMass76.count_65 165 (by omega)]
    norm_num
  exact Next431Scaled55.row_window_bound_coeffs hlo hhi w hw hs (a:=64) (b:=65)
    (by omega) (by omega) 229 (by omega) hg ((7368198641330887469702879:ℝ)/500000000000000000000000000) 47
    ((148538389434892823:ℝ)/20000000000000000000) 364004066249 222404878138469 hm hc
    (by norm_num [rowGap,Next431RowsValues55.gap_229,Next431Gap55.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues55.row_229,Next431RowsValues55.gap_229,Next431Gap55.S])
    (by norm_num [rowMass,Next431RowsValues55.row_229])

theorem bound_65_66_226 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (149/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 55 65 66 ≤ ((77062398429635947:ℝ)/10000000000000000000)+327054617185/w+201446485936759/w^2 := by
  have hg : 0 ≤ rowGap 226 := by norm_num [rowGap,Next431RowsValues55.gap_226,Next431Gap55.S]
  have hm : windowMass 65 66 ≤ (152722632773852496339836053:ℝ)/10000000000000000000000000000 := by
    rw [show 65 = 66-1 by omega, mass_eq_oddBin 66 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_66 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 65 66 ≤ 55 := by
    rw [show 65 = 66-1 by omega, count_eq_oddBin 66 (by omega) (by omega), PlainFiniteMass76.count_66 165 (by omega)]
    norm_num
  exact Next431Scaled55.row_window_bound_coeffs hlo hhi w hw hs (a:=65) (b:=66)
    (by omega) (by omega) 226 (by omega) hg ((152722632773852496339836053:ℝ)/10000000000000000000000000000) 55
    ((77062398429635947:ℝ)/10000000000000000000) 327054617185 201446485936759 hm hc
    (by norm_num [rowGap,Next431RowsValues55.gap_226,Next431Gap55.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues55.row_226,Next431RowsValues55.gap_226,Next431Gap55.S])
    (by norm_num [rowMass,Next431RowsValues55.row_226])

theorem bound_65_66_228 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (149/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 55 65 66 ≤ ((4812470291332869:ℝ)/625000000000000000)+391005441196/w+238917968850575/w^2 := by
  have hg : 0 ≤ rowGap 228 := by norm_num [rowGap,Next431RowsValues55.gap_228,Next431Gap55.S]
  have hm : windowMass 65 66 ≤ (152722632773852496339836053:ℝ)/10000000000000000000000000000 := by
    rw [show 65 = 66-1 by omega, mass_eq_oddBin 66 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_66 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 65 66 ≤ 55 := by
    rw [show 65 = 66-1 by omega, count_eq_oddBin 66 (by omega) (by omega), PlainFiniteMass76.count_66 165 (by omega)]
    norm_num
  exact Next431Scaled55.row_window_bound_coeffs hlo hhi w hw hs (a:=65) (b:=66)
    (by omega) (by omega) 228 (by omega) hg ((152722632773852496339836053:ℝ)/10000000000000000000000000000) 55
    ((4812470291332869:ℝ)/625000000000000000) 391005441196 238917968850575 hm hc
    (by norm_num [rowGap,Next431RowsValues55.gap_228,Next431Gap55.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues55.row_228,Next431RowsValues55.gap_228,Next431Gap55.S])
    (by norm_num [rowMass,Next431RowsValues55.row_228])

theorem bound_66_67_225 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (149/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 55 66 67 ≤ ((151233103149402283:ℝ)/20000000000000000000)+333472898248/w+205409464275185/w^2 := by
  have hg : 0 ≤ rowGap 225 := by norm_num [rowGap,Next431RowsValues55.gap_225,Next431Gap55.S]
  have hm : windowMass 66 67 ≤ (74896557780695110846895299:ℝ)/5000000000000000000000000000 := by
    rw [show 66 = 67-1 by omega, mass_eq_oddBin 67 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_67 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 66 67 ≤ 61 := by
    rw [show 66 = 67-1 by omega, count_eq_oddBin 67 (by omega) (by omega), PlainFiniteMass76.count_67 165 (by omega)]
    norm_num
  exact Next431Scaled55.row_window_bound_coeffs hlo hhi w hw hs (a:=66) (b:=67)
    (by omega) (by omega) 225 (by omega) hg ((74896557780695110846895299:ℝ)/5000000000000000000000000000) 61
    ((151233103149402283:ℝ)/20000000000000000000) 333472898248 205409464275185 hm hc
    (by norm_num [rowGap,Next431RowsValues55.gap_225,Next431Gap55.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues55.row_225,Next431RowsValues55.gap_225,Next431Gap55.S])
    (by norm_num [rowMass,Next431RowsValues55.row_225])

theorem bound_66_67_227 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (149/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 55 66 67 ≤ ((755528498806346471:ℝ)/100000000000000000000)+398046301913/w+243236493524733/w^2 := by
  have hg : 0 ≤ rowGap 227 := by norm_num [rowGap,Next431RowsValues55.gap_227,Next431Gap55.S]
  have hm : windowMass 66 67 ≤ (74896557780695110846895299:ℝ)/5000000000000000000000000000 := by
    rw [show 66 = 67-1 by omega, mass_eq_oddBin 67 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_67 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 66 67 ≤ 61 := by
    rw [show 66 = 67-1 by omega, count_eq_oddBin 67 (by omega) (by omega), PlainFiniteMass76.count_67 165 (by omega)]
    norm_num
  exact Next431Scaled55.row_window_bound_coeffs hlo hhi w hw hs (a:=66) (b:=67)
    (by omega) (by omega) 227 (by omega) hg ((74896557780695110846895299:ℝ)/5000000000000000000000000000) 61
    ((755528498806346471:ℝ)/100000000000000000000) 398046301913 243236493524733 hm hc
    (by norm_num [rowGap,Next431RowsValues55.gap_227,Next431Gap55.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues55.row_227,Next431RowsValues55.gap_227,Next431Gap55.S])
    (by norm_num [rowMass,Next431RowsValues55.row_227])

theorem bound_67_68_224 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (149/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 55 67 68 ≤ ((5475828021440517:ℝ)/781250000000000000)+321553553889/w+198078036093621/w^2 := by
  have hg : 0 ≤ rowGap 224 := by norm_num [rowGap,Next431RowsValues55.gap_224,Next431Gap55.S]
  have hm : windowMass 67 68 ≤ (69392188151827727560821219:ℝ)/5000000000000000000000000000 := by
    rw [show 67 = 68-1 by omega, mass_eq_oddBin 68 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_68 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 67 68 ≤ 64 := by
    rw [show 67 = 68-1 by omega, count_eq_oddBin 68 (by omega) (by omega), PlainFiniteMass76.count_68 165 (by omega)]
    norm_num
  exact Next431Scaled55.row_window_bound_coeffs hlo hhi w hw hs (a:=67) (b:=68)
    (by omega) (by omega) 224 (by omega) hg ((69392188151827727560821219:ℝ)/5000000000000000000000000000) 64
    ((5475828021440517:ℝ)/781250000000000000) 321553553889 198078036093621 hm hc
    (by norm_num [rowGap,Next431RowsValues55.gap_224,Next431Gap55.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues55.row_224,Next431RowsValues55.gap_224,Next431Gap55.S])
    (by norm_num [rowMass,Next431RowsValues55.row_224])

theorem bound_67_68_226 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (149/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 55 67 68 ≤ ((700292858253548487:ℝ)/100000000000000000000)+383578986843/w+234410456362774/w^2 := by
  have hg : 0 ≤ rowGap 226 := by norm_num [rowGap,Next431RowsValues55.gap_226,Next431Gap55.S]
  have hm : windowMass 67 68 ≤ (69392188151827727560821219:ℝ)/5000000000000000000000000000 := by
    rw [show 67 = 68-1 by omega, mass_eq_oddBin 68 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_68 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 67 68 ≤ 64 := by
    rw [show 67 = 68-1 by omega, count_eq_oddBin 68 (by omega) (by omega), PlainFiniteMass76.count_68 165 (by omega)]
    norm_num
  exact Next431Scaled55.row_window_bound_coeffs hlo hhi w hw hs (a:=67) (b:=68)
    (by omega) (by omega) 226 (by omega) hg ((69392188151827727560821219:ℝ)/5000000000000000000000000000) 64
    ((700292858253548487:ℝ)/100000000000000000000) 383578986843 234410456362774 hm hc
    (by norm_num [rowGap,Next431RowsValues55.gap_226,Next431Gap55.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues55.row_226,Next431RowsValues55.gap_226,Next431Gap55.S])
    (by norm_num [rowMass,Next431RowsValues55.row_226])

theorem bound_68_69_223 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (149/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 55 68 69 ≤ ((190835213117643543:ℝ)/25000000000000000000)+364821913179/w+224742939070303/w^2 := by
  have hg : 0 ≤ rowGap 223 := by norm_num [rowGap,Next431RowsValues55.gap_223,Next431Gap55.S]
  have hm : windowMass 68 69 ≤ (18884586099853830782423301:ℝ)/1250000000000000000000000000 := by
    rw [show 68 = 69-1 by omega, mass_eq_oddBin 69 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_69 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 68 69 ≤ 79 := by
    rw [show 68 = 69-1 by omega, count_eq_oddBin 69 (by omega) (by omega), PlainFiniteMass76.count_69 165 (by omega)]
    norm_num
  exact Next431Scaled55.row_window_bound_coeffs hlo hhi w hw hs (a:=68) (b:=69)
    (by omega) (by omega) 223 (by omega) hg ((18884586099853830782423301:ℝ)/1250000000000000000000000000) 79
    ((190835213117643543:ℝ)/25000000000000000000) 364821913179 224742939070303 hm hc
    (by norm_num [rowGap,Next431RowsValues55.gap_223,Next431Gap55.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues55.row_223,Next431RowsValues55.gap_223,Next431Gap55.S])
    (by norm_num [rowMass,Next431RowsValues55.row_223])

theorem bound_68_69_225 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (149/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 55 68 69 ≤ ((762645078011609737:ℝ)/100000000000000000000)+435286501381/w+266022093077698/w^2 := by
  have hg : 0 ≤ rowGap 225 := by norm_num [rowGap,Next431RowsValues55.gap_225,Next431Gap55.S]
  have hm : windowMass 68 69 ≤ (18884586099853830782423301:ℝ)/1250000000000000000000000000 := by
    rw [show 68 = 69-1 by omega, mass_eq_oddBin 69 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_69 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 68 69 ≤ 79 := by
    rw [show 68 = 69-1 by omega, count_eq_oddBin 69 (by omega) (by omega), PlainFiniteMass76.count_69 165 (by omega)]
    norm_num
  exact Next431Scaled55.row_window_bound_coeffs hlo hhi w hw hs (a:=68) (b:=69)
    (by omega) (by omega) 225 (by omega) hg ((18884586099853830782423301:ℝ)/1250000000000000000000000000) 79
    ((762645078011609737:ℝ)/100000000000000000000) 435286501381 266022093077698 hm hc
    (by norm_num [rowGap,Next431RowsValues55.gap_225,Next431Gap55.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues55.row_225,Next431RowsValues55.gap_225,Next431Gap55.S])
    (by norm_num [rowMass,Next431RowsValues55.row_225])

theorem bound_69_70_222 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (149/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 55 69 70 ≤ ((72418467892015339:ℝ)/10000000000000000000)+360945838242/w+222364306768268/w^2 := by
  have hg : 0 ≤ rowGap 222 := by norm_num [rowGap,Next431RowsValues55.gap_222,Next431Gap55.S]
  have hm : windowMass 69 70 ≤ (14325799204016254381708071:ℝ)/1000000000000000000000000000 := by
    rw [show 69 = 70-1 by omega, mass_eq_oddBin 70 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_70 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 69 70 ≤ 85 := by
    rw [show 69 = 70-1 by omega, count_eq_oddBin 70 (by omega) (by omega), PlainFiniteMass76.count_70 165 (by omega)]
    norm_num
  exact Next431Scaled55.row_window_bound_coeffs hlo hhi w hw hs (a:=69) (b:=70)
    (by omega) (by omega) 222 (by omega) hg ((14325799204016254381708071:ℝ)/1000000000000000000000000000) 85
    ((72418467892015339:ℝ)/10000000000000000000) 360945838242 222364306768268 hm hc
    (by norm_num [rowGap,Next431RowsValues55.gap_222,Next431Gap55.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues55.row_222,Next431RowsValues55.gap_222,Next431Gap55.S])
    (by norm_num [rowMass,Next431RowsValues55.row_222])

theorem bound_69_70_224 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (149/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 55 69 70 ≤ ((723499193095302539:ℝ)/100000000000000000000)+430437247793/w+263072391686841/w^2 := by
  have hg : 0 ≤ rowGap 224 := by norm_num [rowGap,Next431RowsValues55.gap_224,Next431Gap55.S]
  have hm : windowMass 69 70 ≤ (14325799204016254381708071:ℝ)/1000000000000000000000000000 := by
    rw [show 69 = 70-1 by omega, mass_eq_oddBin 70 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_70 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 69 70 ≤ 85 := by
    rw [show 69 = 70-1 by omega, count_eq_oddBin 70 (by omega) (by omega), PlainFiniteMass76.count_70 165 (by omega)]
    norm_num
  exact Next431Scaled55.row_window_bound_coeffs hlo hhi w hw hs (a:=69) (b:=70)
    (by omega) (by omega) 224 (by omega) hg ((14325799204016254381708071:ℝ)/1000000000000000000000000000) 85
    ((723499193095302539:ℝ)/100000000000000000000) 430437247793 263072391686841 hm hc
    (by norm_num [rowGap,Next431RowsValues55.gap_224,Next431Gap55.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues55.row_224,Next431RowsValues55.gap_224,Next431Gap55.S])
    (by norm_num [rowMass,Next431RowsValues55.row_224])
end
end Section4.Next431Rows55
