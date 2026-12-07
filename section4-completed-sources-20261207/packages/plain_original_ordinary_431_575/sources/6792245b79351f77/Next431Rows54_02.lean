import Section4.Next431RowsValues54
import Section4.Next431Rows54_01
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

theorem bound_59_60_227 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 59 60 ≤ ((864289841800479109:ℝ)/100000000000000000000)+158175981349/w+91605780759363/w^2 := by
  have hg : 0 ≤ rowGap 227 := by norm_num [rowGap,Next431RowsValues54.gap_227,Next431Gap54.S]
  have hm : windowMass 59 60 ≤ (171639285695571983062391749:ℝ)/10000000000000000000000000000 := by
    rw [show 59 = 60-1 by omega, mass_eq_oddBin 60 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_60 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 59 60 ≤ 29 := by
    rw [show 59 = 60-1 by omega, count_eq_oddBin 60 (by omega) (by omega), PlainFiniteMass76.count_60 165 (by omega)]
    norm_num
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=59) (b:=60)
    (by omega) (by omega) 227 (by omega) hg ((171639285695571983062391749:ℝ)/10000000000000000000000000000) 29
    ((864289841800479109:ℝ)/100000000000000000000) 158175981349 91605780759363 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_227,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_227,Next431RowsValues54.gap_227,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_227])

theorem bound_59_60_228 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 59 60 ≤ ((863995860546374083:ℝ)/100000000000000000000)+172837132268/w+99688464181155/w^2 := by
  have hg : 0 ≤ rowGap 228 := by norm_num [rowGap,Next431RowsValues54.gap_228,Next431Gap54.S]
  have hm : windowMass 59 60 ≤ (171639285695571983062391749:ℝ)/10000000000000000000000000000 := by
    rw [show 59 = 60-1 by omega, mass_eq_oddBin 60 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_60 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 59 60 ≤ 29 := by
    rw [show 59 = 60-1 by omega, count_eq_oddBin 60 (by omega) (by omega), PlainFiniteMass76.count_60 165 (by omega)]
    norm_num
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=59) (b:=60)
    (by omega) (by omega) 228 (by omega) hg ((171639285695571983062391749:ℝ)/10000000000000000000000000000) 29
    ((863995860546374083:ℝ)/100000000000000000000) 172837132268 99688464181155 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_228,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_228,Next431RowsValues54.gap_228,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_228])

theorem bound_59_60_230 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 59 60 ≤ ((215861671138376089:ℝ)/25000000000000000000)+206209482465/w+117977236094331/w^2 := by
  have hg : 0 ≤ rowGap 230 := by norm_num [rowGap,Next431RowsValues54.gap_230,Next431Gap54.S]
  have hm : windowMass 59 60 ≤ (171639285695571983062391749:ℝ)/10000000000000000000000000000 := by
    rw [show 59 = 60-1 by omega, mass_eq_oddBin 60 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_60 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 59 60 ≤ 29 := by
    rw [show 59 = 60-1 by omega, count_eq_oddBin 60 (by omega) (by omega), PlainFiniteMass76.count_60 165 (by omega)]
    norm_num
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=59) (b:=60)
    (by omega) (by omega) 230 (by omega) hg ((171639285695571983062391749:ℝ)/10000000000000000000000000000) 29
    ((215861671138376089:ℝ)/25000000000000000000) 206209482465 117977236094331 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_230,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_230,Next431RowsValues54.gap_230,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_230])

theorem bound_60_61_226 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 60 61 ≤ ((783458083464081889:ℝ)/100000000000000000000)+150325175657/w+87065280039804/w^2 := by
  have hg : 0 ≤ rowGap 226 := by norm_num [rowGap,Next431RowsValues54.gap_226,Next431Gap54.S]
  have hm : windowMass 60 61 ≤ (155531579689236542258202633:ℝ)/10000000000000000000000000000 := by
    rw [show 60 = 61-1 by omega, mass_eq_oddBin 61 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_61 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 60 61 ≤ 30 := by
    rw [show 60 = 61-1 by omega, count_eq_oddBin 61 (by omega) (by omega), PlainFiniteMass76.count_61 165 (by omega)]
    norm_num
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=60) (b:=61)
    (by omega) (by omega) 226 (by omega) hg ((155531579689236542258202633:ℝ)/10000000000000000000000000000) 30
    ((783458083464081889:ℝ)/100000000000000000000) 150325175657 87065280039804 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_226,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_226,Next431RowsValues54.gap_226,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_226])

theorem bound_60_61_227 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 60 61 ≤ ((195794866920808901:ℝ)/25000000000000000000)+164289715685/w+94764600785548/w^2 := by
  have hg : 0 ≤ rowGap 227 := by norm_num [rowGap,Next431RowsValues54.gap_227,Next431Gap54.S]
  have hm : windowMass 60 61 ≤ (155531579689236542258202633:ℝ)/10000000000000000000000000000 := by
    rw [show 60 = 61-1 by omega, mass_eq_oddBin 61 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_61 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 60 61 ≤ 30 := by
    rw [show 60 = 61-1 by omega, count_eq_oddBin 61 (by omega) (by omega), PlainFiniteMass76.count_61 165 (by omega)]
    norm_num
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=60) (b:=61)
    (by omega) (by omega) 227 (by omega) hg ((155531579689236542258202633:ℝ)/10000000000000000000000000000) 30
    ((195794866920808901:ℝ)/25000000000000000000) 164289715685 94764600785548 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_227,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_227,Next431RowsValues54.gap_227,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_227])

theorem bound_60_61_229 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 60 61 ≤ ((97832377117661353:ℝ)/12500000000000000000)+196071259352/w+112182692816004/w^2 := by
  have hg : 0 ≤ rowGap 229 := by norm_num [rowGap,Next431RowsValues54.gap_229,Next431Gap54.S]
  have hm : windowMass 60 61 ≤ (155531579689236542258202633:ℝ)/10000000000000000000000000000 := by
    rw [show 60 = 61-1 by omega, mass_eq_oddBin 61 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_61 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 60 61 ≤ 30 := by
    rw [show 60 = 61-1 by omega, count_eq_oddBin 61 (by omega) (by omega), PlainFiniteMass76.count_61 165 (by omega)]
    norm_num
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=60) (b:=61)
    (by omega) (by omega) 229 (by omega) hg ((155531579689236542258202633:ℝ)/10000000000000000000000000000) 30
    ((97832377117661353:ℝ)/12500000000000000000) 196071259352 112182692816004 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_229,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_229,Next431RowsValues54.gap_229,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_229])

theorem bound_61_62_225 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 61 62 ≤ ((809223129377875497:ℝ)/100000000000000000000)+161215006692/w+93378731393933/w^2 := by
  have hg : 0 ≤ rowGap 225 := by norm_num [rowGap,Next431RowsValues54.gap_225,Next431Gap54.S]
  have hm : windowMass 61 62 ≤ (160587312613226932504539301:ℝ)/10000000000000000000000000000 := by
    rw [show 61 = 62-1 by omega, mass_eq_oddBin 62 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_62 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 61 62 ≤ 35 := by
    rw [show 61 = 62-1 by omega, count_eq_oddBin 62 (by omega) (by omega), PlainFiniteMass76.count_62 165 (by omega)]
    norm_num
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=61) (b:=62)
    (by omega) (by omega) 225 (by omega) hg ((160587312613226932504539301:ℝ)/10000000000000000000000000000) 35
    ((809223129377875497:ℝ)/100000000000000000000) 161215006692 93378731393933 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_225,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_225,Next431RowsValues54.gap_225,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_225])

theorem bound_61_62_226 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 61 62 ≤ ((808925289770672789:ℝ)/100000000000000000000)+176086157877/w+101576160046438/w^2 := by
  have hg : 0 ≤ rowGap 226 := by norm_num [rowGap,Next431RowsValues54.gap_226,Next431Gap54.S]
  have hm : windowMass 61 62 ≤ (160587312613226932504539301:ℝ)/10000000000000000000000000000 := by
    rw [show 61 = 62-1 by omega, mass_eq_oddBin 62 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_62 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 61 62 ≤ 35 := by
    rw [show 61 = 62-1 by omega, count_eq_oddBin 62 (by omega) (by omega), PlainFiniteMass76.count_62 165 (by omega)]
    norm_num
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=61) (b:=62)
    (by omega) (by omega) 226 (by omega) hg ((160587312613226932504539301:ℝ)/10000000000000000000000000000) 35
    ((808925289770672789:ℝ)/100000000000000000000) 176086157877 101576160046438 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_226,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_226,Next431RowsValues54.gap_226,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_226])

theorem bound_61_62_228 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 61 62 ≤ ((808362565666829967:ℝ)/100000000000000000000)+210270869749/w+120313663666911/w^2 := by
  have hg : 0 ≤ rowGap 228 := by norm_num [rowGap,Next431RowsValues54.gap_228,Next431Gap54.S]
  have hm : windowMass 61 62 ≤ (160587312613226932504539301:ℝ)/10000000000000000000000000000 := by
    rw [show 61 = 62-1 by omega, mass_eq_oddBin 62 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_62 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 61 62 ≤ 35 := by
    rw [show 61 = 62-1 by omega, count_eq_oddBin 62 (by omega) (by omega), PlainFiniteMass76.count_62 165 (by omega)]
    norm_num
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=61) (b:=62)
    (by omega) (by omega) 228 (by omega) hg ((160587312613226932504539301:ℝ)/10000000000000000000000000000) 35
    ((808362565666829967:ℝ)/100000000000000000000) 210270869749 120313663666911 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_228,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_228,Next431RowsValues54.gap_228,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_228])

theorem bound_62_63_224 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 62 63 ≤ ((47419451970520551:ℝ)/6250000000000000000)+156795976030/w+90824211420375/w^2 := by
  have hg : 0 ≤ rowGap 224 := by norm_num [rowGap,Next431RowsValues54.gap_224,Next431Gap54.S]
  have hm : windowMass 62 63 ≤ (30101233046237629161948601:ℝ)/2000000000000000000000000000 := by
    rw [show 62 = 63-1 by omega, mass_eq_oddBin 63 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_63 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 62 63 ≤ 37 := by
    rw [show 62 = 63-1 by omega, count_eq_oddBin 63 (by omega) (by omega), PlainFiniteMass76.count_63 165 (by omega)]
    norm_num
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=62) (b:=63)
    (by omega) (by omega) 224 (by omega) hg ((30101233046237629161948601:ℝ)/2000000000000000000000000000) 37
    ((47419451970520551:ℝ)/6250000000000000000) 156795976030 90824211420375 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_224,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_224,Next431RowsValues54.gap_224,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_224])

theorem bound_62_63_225 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 62 63 ≤ ((1516845484703803:ℝ)/200000000000000000)+171114168195/w+98714658902158/w^2 := by
  have hg : 0 ≤ rowGap 225 := by norm_num [rowGap,Next431RowsValues54.gap_225,Next431Gap54.S]
  have hm : windowMass 62 63 ≤ (30101233046237629161948601:ℝ)/2000000000000000000000000000 := by
    rw [show 62 = 63-1 by omega, mass_eq_oddBin 63 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_63 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 62 63 ≤ 37 := by
    rw [show 62 = 63-1 by omega, count_eq_oddBin 63 (by omega) (by omega), PlainFiniteMass76.count_63 165 (by omega)]
    norm_num
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=62) (b:=63)
    (by omega) (by omega) 225 (by omega) hg ((30101233046237629161948601:ℝ)/2000000000000000000000000000) 37
    ((1516845484703803:ℝ)/200000000000000000) 171114168195 98714658902158 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_225,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_225,Next431RowsValues54.gap_225,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_225])

theorem bound_62_63_227 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 62 63 ≤ ((757873986777004227:ℝ)/100000000000000000000)+204250478386/w+116876340968842/w^2 := by
  have hg : 0 ≤ rowGap 227 := by norm_num [rowGap,Next431RowsValues54.gap_227,Next431Gap54.S]
  have hm : windowMass 62 63 ≤ (30101233046237629161948601:ℝ)/2000000000000000000000000000 := by
    rw [show 62 = 63-1 by omega, mass_eq_oddBin 63 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_63 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 62 63 ≤ 37 := by
    rw [show 62 = 63-1 by omega, count_eq_oddBin 63 (by omega) (by omega), PlainFiniteMass76.count_63 165 (by omega)]
    norm_num
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=62) (b:=63)
    (by omega) (by omega) 227 (by omega) hg ((30101233046237629161948601:ℝ)/2000000000000000000000000000) 37
    ((757873986777004227:ℝ)/100000000000000000000) 204250478386 116876340968842 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_227,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_227,Next431RowsValues54.gap_227,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_227])

theorem bound_63_64_223 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 63 64 ≤ ((867851983567300381:ℝ)/100000000000000000000)+187175101178/w+108426862172971/w^2 := by
  have hg : 0 ≤ rowGap 223 := by norm_num [rowGap,Next431RowsValues54.gap_223,Next431Gap54.S]
  have hm : windowMass 63 64 ≤ (172088334417330193220954131:ℝ)/10000000000000000000000000000 := by
    rw [show 63 = 64-1 by omega, mass_eq_oddBin 64 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_64 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 63 64 ≤ 48 := by
    rw [show 63 = 64-1 by omega, count_eq_oddBin 64 (by omega) (by omega), PlainFiniteMass76.count_64 165 (by omega)]
    norm_num
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=63) (b:=64)
    (by omega) (by omega) 223 (by omega) hg ((172088334417330193220954131:ℝ)/10000000000000000000000000000) 48
    ((867851983567300381:ℝ)/100000000000000000000) 187175101178 108426862172971 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_223,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_223,Next431RowsValues54.gap_223,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_223])

theorem bound_63_64_224 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 63 64 ≤ ((867508330551601273:ℝ)/100000000000000000000)+204230851716/w+117826004004810/w^2 := by
  have hg : 0 ≤ rowGap 224 := by norm_num [rowGap,Next431RowsValues54.gap_224,Next431Gap54.S]
  have hm : windowMass 63 64 ≤ (172088334417330193220954131:ℝ)/10000000000000000000000000000 := by
    rw [show 63 = 64-1 by omega, mass_eq_oddBin 64 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_64 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 63 64 ≤ 48 := by
    rw [show 63 = 64-1 by omega, count_eq_oddBin 64 (by omega) (by omega), PlainFiniteMass76.count_64 165 (by omega)]
    norm_num
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=63) (b:=64)
    (by omega) (by omega) 224 (by omega) hg ((172088334417330193220954131:ℝ)/10000000000000000000000000000) 48
    ((867508330551601273:ℝ)/100000000000000000000) 204230851716 117826004004810 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_224,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_224,Next431RowsValues54.gap_224,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_224])

theorem bound_63_64_226 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 63 64 ≤ ((84654228749087:ℝ)/9765625000000000)+243428201737/w+139304448063686/w^2 := by
  have hg : 0 ≤ rowGap 226 := by norm_num [rowGap,Next431RowsValues54.gap_226,Next431Gap54.S]
  have hm : windowMass 63 64 ≤ (172088334417330193220954131:ℝ)/10000000000000000000000000000 := by
    rw [show 63 = 64-1 by omega, mass_eq_oddBin 64 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_64 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 63 64 ≤ 48 := by
    rw [show 63 = 64-1 by omega, count_eq_oddBin 64 (by omega) (by omega), PlainFiniteMass76.count_64 165 (by omega)]
    norm_num
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=63) (b:=64)
    (by omega) (by omega) 226 (by omega) hg ((172088334417330193220954131:ℝ)/10000000000000000000000000000) 48
    ((84654228749087:ℝ)/9765625000000000) 243428201737 139304448063686 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_226,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_226,Next431RowsValues54.gap_226,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_226])
end
end Section4.Next431Rows54
