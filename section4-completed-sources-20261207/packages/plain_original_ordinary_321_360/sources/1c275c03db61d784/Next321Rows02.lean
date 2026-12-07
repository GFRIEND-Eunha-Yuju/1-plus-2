import Section4.Next321RowsValues
import Section4.Next321Rows01
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
namespace Section4.Next321Rows
open scoped BigOperators Classical
open PlainMiddleWindows PlainPsiWindowRational Next318MiddleWindows Next318MiddleSource
open PlainFoldTableCertificate Next318MiddleNumeric
open OrdinaryLowerParametric OrdinaryLowerNumerical
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section

theorem bound_60_61 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 63) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next318MiddleWindows.windowSum N 60 61 ≤ ((1962481783384923:ℝ)/250000000000000000)+1455362193/w+535924501824/w^2 := by
  have hg : 0 ≤ rowGap 186 := by norm_num [rowGap,Next321RowsValues.gap_186,Next318Gap.S]
  have hm : windowMass 60 61 ≤ (155531579689236542258202633:ℝ)/10000000000000000000000000000 := by
    rw [show 60 = 61-1 by omega, mass_eq_oddBin 61 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_61 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 60 61 ≤ 30 := by
    rw [show 60 = 61-1 by omega, count_eq_oddBin 61 (by omega) (by omega), PlainFiniteMass76.count_61 165 (by omega)]
    norm_num
  exact Next321Scaled.row_window_bound_coeffs hlo hhi w hw hs (a:=60) (b:=61)
    (by omega) (by omega) 186 (by omega) hg ((155531579689236542258202633:ℝ)/10000000000000000000000000000) 30
    ((1962481783384923:ℝ)/250000000000000000) 1455362193 535924501824 hm hc
    (by norm_num [rowGap,Next321RowsValues.gap_186,Next318Gap.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next321RowsValues.row_186,Next321RowsValues.gap_186,Next318Gap.S])
    (by norm_num [rowMass,Next321RowsValues.row_186])

theorem bound_61_62 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 63) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next318MiddleWindows.windowSum N 61 62 ≤ ((4054593706519139:ℝ)/500000000000000000)+1581949778/w+582428798787/w^2 := by
  have hg : 0 ≤ rowGap 185 := by norm_num [rowGap,Next321RowsValues.gap_185,Next318Gap.S]
  have hm : windowMass 61 62 ≤ (160587312613226932504539301:ℝ)/10000000000000000000000000000 := by
    rw [show 61 = 62-1 by omega, mass_eq_oddBin 62 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_62 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 61 62 ≤ 35 := by
    rw [show 61 = 62-1 by omega, count_eq_oddBin 62 (by omega) (by omega), PlainFiniteMass76.count_62 165 (by omega)]
    norm_num
  exact Next321Scaled.row_window_bound_coeffs hlo hhi w hw hs (a:=61) (b:=62)
    (by omega) (by omega) 185 (by omega) hg ((160587312613226932504539301:ℝ)/10000000000000000000000000000) 35
    ((4054593706519139:ℝ)/500000000000000000) 1581949778 582428798787 hm hc
    (by norm_num [rowGap,Next321RowsValues.gap_185,Next318Gap.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next321RowsValues.row_185,Next321RowsValues.gap_185,Next318Gap.S])
    (by norm_num [rowMass,Next321RowsValues.row_185])

theorem bound_62_63 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 63) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next318MiddleWindows.windowSum N 62 63 ≤ ((950525007445769:ℝ)/125000000000000000)+1556161715/w+572840542583/w^2 := by
  have hg : 0 ≤ rowGap 184 := by norm_num [rowGap,Next321RowsValues.gap_184,Next318Gap.S]
  have hm : windowMass 62 63 ≤ (30101233046237629161948601:ℝ)/2000000000000000000000000000 := by
    rw [show 62 = 63-1 by omega, mass_eq_oddBin 63 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_63 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 62 63 ≤ 37 := by
    rw [show 62 = 63-1 by omega, count_eq_oddBin 63 (by omega) (by omega), PlainFiniteMass76.count_63 165 (by omega)]
    norm_num
  exact Next321Scaled.row_window_bound_coeffs hlo hhi w hw hs (a:=62) (b:=63)
    (by omega) (by omega) 184 (by omega) hg ((30101233046237629161948601:ℝ)/2000000000000000000000000000) 37
    ((950525007445769:ℝ)/125000000000000000) 1556161715 572840542583 hm hc
    (by norm_num [rowGap,Next321RowsValues.gap_184,Next318Gap.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next321RowsValues.row_184,Next321RowsValues.gap_184,Next318Gap.S])
    (by norm_num [rowMass,Next321RowsValues.row_184])

theorem bound_63_64 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 63) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next318MiddleWindows.windowSum N 63 64 ≤ ((4349807707993039:ℝ)/500000000000000000)+1873685636/w+689662186565/w^2 := by
  have hg : 0 ≤ rowGap 183 := by norm_num [rowGap,Next321RowsValues.gap_183,Next318Gap.S]
  have hm : windowMass 63 64 ≤ (172088334417330193220954131:ℝ)/10000000000000000000000000000 := by
    rw [show 63 = 64-1 by omega, mass_eq_oddBin 64 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_64 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 63 64 ≤ 48 := by
    rw [show 63 = 64-1 by omega, count_eq_oddBin 64 (by omega) (by omega), PlainFiniteMass76.count_64 165 (by omega)]
    norm_num
  exact Next321Scaled.row_window_bound_coeffs hlo hhi w hw hs (a:=63) (b:=64)
    (by omega) (by omega) 183 (by omega) hg ((172088334417330193220954131:ℝ)/10000000000000000000000000000) 48
    ((4349807707993039:ℝ)/500000000000000000) 1873685636 689662186565 hm hc
    (by norm_num [rowGap,Next321RowsValues.gap_183,Next318Gap.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next321RowsValues.row_183,Next321RowsValues.gap_183,Next318Gap.S])
    (by norm_num [rowMass,Next321RowsValues.row_183])

theorem bound_64_65 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 63) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next318MiddleWindows.windowSum N 64 65 ≤ ((1490812302802677:ℝ)/200000000000000000)+1706859374/w+628162367125/w^2 := by
  have hg : 0 ≤ rowGap 182 := by norm_num [rowGap,Next321RowsValues.gap_182,Next318Gap.S]
  have hm : windowMass 64 65 ≤ (7368198641330887469702879:ℝ)/500000000000000000000000000 := by
    rw [show 64 = 65-1 by omega, mass_eq_oddBin 65 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_65 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 64 65 ≤ 47 := by
    rw [show 64 = 65-1 by omega, count_eq_oddBin 65 (by omega) (by omega), PlainFiniteMass76.count_65 165 (by omega)]
    norm_num
  exact Next321Scaled.row_window_bound_coeffs hlo hhi w hw hs (a:=64) (b:=65)
    (by omega) (by omega) 182 (by omega) hg ((7368198641330887469702879:ℝ)/500000000000000000000000000) 47
    ((1490812302802677:ℝ)/200000000000000000) 1706859374 628162367125 hm hc
    (by norm_num [rowGap,Next321RowsValues.gap_182,Next318Gap.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next321RowsValues.row_182,Next321RowsValues.gap_182,Next318Gap.S])
    (by norm_num [rowMass,Next321RowsValues.row_182])

theorem bound_65_66 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 63) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next318MiddleWindows.windowSum N 65 66 ≤ ((7729853218064149:ℝ)/1000000000000000000)+1857795193/w+683608451587/w^2 := by
  have hg : 0 ≤ rowGap 181 := by norm_num [rowGap,Next321RowsValues.gap_181,Next318Gap.S]
  have hm : windowMass 65 66 ≤ (152722632773852496339836053:ℝ)/10000000000000000000000000000 := by
    rw [show 65 = 66-1 by omega, mass_eq_oddBin 66 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_66 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 65 66 ≤ 55 := by
    rw [show 65 = 66-1 by omega, count_eq_oddBin 66 (by omega) (by omega), PlainFiniteMass76.count_66 165 (by omega)]
    norm_num
  exact Next321Scaled.row_window_bound_coeffs hlo hhi w hw hs (a:=65) (b:=66)
    (by omega) (by omega) 181 (by omega) hg ((152722632773852496339836053:ℝ)/10000000000000000000000000000) 55
    ((7729853218064149:ℝ)/1000000000000000000) 1857795193 683608451587 hm hc
    (by norm_num [rowGap,Next321RowsValues.gap_181,Next318Gap.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next321RowsValues.row_181,Next321RowsValues.gap_181,Next318Gap.S])
    (by norm_num [rowMass,Next321RowsValues.row_181])

theorem bound_66_67 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 63) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next318MiddleWindows.windowSum N 66 67 ≤ ((3793281903192127:ℝ)/500000000000000000)+1910954176/w+703115118237/w^2 := by
  have hg : 0 ≤ rowGap 180 := by norm_num [rowGap,Next321RowsValues.gap_180,Next318Gap.S]
  have hm : windowMass 66 67 ≤ (74896557780695110846895299:ℝ)/5000000000000000000000000000 := by
    rw [show 66 = 67-1 by omega, mass_eq_oddBin 67 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_67 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 66 67 ≤ 61 := by
    rw [show 66 = 67-1 by omega, count_eq_oddBin 67 (by omega) (by omega), PlainFiniteMass76.count_67 165 (by omega)]
    norm_num
  exact Next321Scaled.row_window_bound_coeffs hlo hhi w hw hs (a:=66) (b:=67)
    (by omega) (by omega) 180 (by omega) hg ((74896557780695110846895299:ℝ)/5000000000000000000000000000) 61
    ((3793281903192127:ℝ)/500000000000000000) 1910954176 703115118237 hm hc
    (by norm_num [rowGap,Next321RowsValues.gap_180,Next318Gap.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next321RowsValues.row_180,Next321RowsValues.gap_180,Next318Gap.S])
    (by norm_num [rowMass,Next321RowsValues.row_180])

theorem bound_67_68 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 63) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next318MiddleWindows.windowSum N 67 68 ≤ ((3516873933217183:ℝ)/500000000000000000)+1862467717/w+685196702365/w^2 := by
  have hg : 0 ≤ rowGap 179 := by norm_num [rowGap,Next321RowsValues.gap_179,Next318Gap.S]
  have hm : windowMass 67 68 ≤ (69392188151827727560821219:ℝ)/5000000000000000000000000000 := by
    rw [show 67 = 68-1 by omega, mass_eq_oddBin 68 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_68 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 67 68 ≤ 64 := by
    rw [show 67 = 68-1 by omega, count_eq_oddBin 68 (by omega) (by omega), PlainFiniteMass76.count_68 165 (by omega)]
    norm_num
  exact Next321Scaled.row_window_bound_coeffs hlo hhi w hw hs (a:=67) (b:=68)
    (by omega) (by omega) 179 (by omega) hg ((69392188151827727560821219:ℝ)/5000000000000000000000000000) 64
    ((3516873933217183:ℝ)/500000000000000000) 1862467717 685196702365 hm hc
    (by norm_num [rowGap,Next321RowsValues.gap_179,Next318Gap.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next321RowsValues.row_179,Next321RowsValues.gap_179,Next318Gap.S])
    (by norm_num [rowMass,Next321RowsValues.row_179])

theorem bound_68_69 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 63) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next318MiddleWindows.windowSum N 68 69 ≤ ((3831115879103433:ℝ)/500000000000000000)+2132582305/w+784499236259/w^2 := by
  have hg : 0 ≤ rowGap 178 := by norm_num [rowGap,Next321RowsValues.gap_178,Next318Gap.S]
  have hm : windowMass 68 69 ≤ (18884586099853830782423301:ℝ)/1250000000000000000000000000 := by
    rw [show 68 = 69-1 by omega, mass_eq_oddBin 69 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_69 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 68 69 ≤ 79 := by
    rw [show 68 = 69-1 by omega, count_eq_oddBin 69 (by omega) (by omega), PlainFiniteMass76.count_69 165 (by omega)]
    norm_num
  exact Next321Scaled.row_window_bound_coeffs hlo hhi w hw hs (a:=68) (b:=69)
    (by omega) (by omega) 178 (by omega) hg ((18884586099853830782423301:ℝ)/1250000000000000000000000000) 79
    ((3831115879103433:ℝ)/500000000000000000) 2132582305 784499236259 hm hc
    (by norm_num [rowGap,Next321RowsValues.gap_178,Next318Gap.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next321RowsValues.row_178,Next321RowsValues.gap_178,Next318Gap.S])
    (by norm_num [rowMass,Next321RowsValues.row_178])

theorem bound_69_70 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 63) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next318MiddleWindows.windowSum N 69 70 ≤ ((1817771234465197:ℝ)/250000000000000000)+2129327131/w+783214859809/w^2 := by
  have hg : 0 ≤ rowGap 177 := by norm_num [rowGap,Next321RowsValues.gap_177,Next318Gap.S]
  have hm : windowMass 69 70 ≤ (14325799204016254381708071:ℝ)/1000000000000000000000000000 := by
    rw [show 69 = 70-1 by omega, mass_eq_oddBin 70 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_70 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 69 70 ≤ 85 := by
    rw [show 69 = 70-1 by omega, count_eq_oddBin 70 (by omega) (by omega), PlainFiniteMass76.count_70 165 (by omega)]
    norm_num
  exact Next321Scaled.row_window_bound_coeffs hlo hhi w hw hs (a:=69) (b:=70)
    (by omega) (by omega) 177 (by omega) hg ((14325799204016254381708071:ℝ)/1000000000000000000000000000) 85
    ((1817771234465197:ℝ)/250000000000000000) 2129327131 783214859809 hm hc
    (by norm_num [rowGap,Next321RowsValues.gap_177,Next318Gap.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next321RowsValues.row_177,Next321RowsValues.gap_177,Next318Gap.S])
    (by norm_num [rowMass,Next321RowsValues.row_177])

theorem bound_70_71 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 63) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next318MiddleWindows.windowSum N 70 71 ≤ ((1778292962999691:ℝ)/250000000000000000)+2191329762/w+805871549300/w^2 := by
  have hg : 0 ≤ rowGap 176 := by norm_num [rowGap,Next321RowsValues.gap_176,Next318Gap.S]
  have hm : windowMass 70 71 ≤ (875255104977173603420677:ℝ)/62500000000000000000000000 := by
    rw [show 70 = 71-1 by omega, mass_eq_oddBin 71 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_71 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 70 71 ≤ 94 := by
    rw [show 70 = 71-1 by omega, count_eq_oddBin 71 (by omega) (by omega), PlainFiniteMass76.count_71 165 (by omega)]
    norm_num
  exact Next321Scaled.row_window_bound_coeffs hlo hhi w hw hs (a:=70) (b:=71)
    (by omega) (by omega) 176 (by omega) hg ((875255104977173603420677:ℝ)/62500000000000000000000000) 94
    ((1778292962999691:ℝ)/250000000000000000) 2191329762 805871549300 hm hc
    (by norm_num [rowGap,Next321RowsValues.gap_176,Next318Gap.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next321RowsValues.row_176,Next321RowsValues.gap_176,Next318Gap.S])
    (by norm_num [rowMass,Next321RowsValues.row_176])

theorem bound_71_72 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 63) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next318MiddleWindows.windowSum N 71 72 ≤ ((1751979000275187:ℝ)/250000000000000000)+2271862220/w+835364172792/w^2 := by
  have hg : 0 ≤ rowGap 175 := by norm_num [rowGap,Next321RowsValues.gap_175,Next318Gap.S]
  have hm : windowMass 71 72 ≤ (27571337410785399302720961:ℝ)/2000000000000000000000000000 := by
    rw [show 71 = 72-1 by omega, mass_eq_oddBin 72 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_72 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 71 72 ≤ 105 := by
    rw [show 71 = 72-1 by omega, count_eq_oddBin 72 (by omega) (by omega), PlainFiniteMass76.count_72 165 (by omega)]
    norm_num
  exact Next321Scaled.row_window_bound_coeffs hlo hhi w hw hs (a:=71) (b:=72)
    (by omega) (by omega) 175 (by omega) hg ((27571337410785399302720961:ℝ)/2000000000000000000000000000) 105
    ((1751979000275187:ℝ)/250000000000000000) 2271862220 835364172792 hm hc
    (by norm_num [rowGap,Next321RowsValues.gap_175,Next318Gap.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next321RowsValues.row_175,Next321RowsValues.gap_175,Next318Gap.S])
    (by norm_num [rowMass,Next321RowsValues.row_175])

theorem bound_72_73 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 63) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next318MiddleWindows.windowSum N 72 73 ≤ ((280363228028547:ℝ)/40000000000000000)+2386646318/w+877474068948/w^2 := by
  have hg : 0 ≤ rowGap 174 := by norm_num [rowGap,Next321RowsValues.gap_174,Next318Gap.S]
  have hm : windowMass 72 73 ≤ (27552319672216330518885459:ℝ)/2000000000000000000000000000 := by
    rw [show 72 = 73-1 by omega, mass_eq_oddBin 73 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_73 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 72 73 ≤ 119 := by
    rw [show 72 = 73-1 by omega, count_eq_oddBin 73 (by omega) (by omega), PlainFiniteMass76.count_73 165 (by omega)]
    norm_num
  exact Next321Scaled.row_window_bound_coeffs hlo hhi w hw hs (a:=72) (b:=73)
    (by omega) (by omega) 174 (by omega) hg ((27552319672216330518885459:ℝ)/2000000000000000000000000000) 119
    ((280363228028547:ℝ)/40000000000000000) 2386646318 877474068948 hm hc
    (by norm_num [rowGap,Next321RowsValues.gap_174,Next318Gap.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next321RowsValues.row_174,Next321RowsValues.gap_174,Next318Gap.S])
    (by norm_num [rowMass,Next321RowsValues.row_174])

theorem bound_73_74 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 63) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next318MiddleWindows.windowSum N 73 74 ≤ ((1771762874723269:ℝ)/250000000000000000)+2536091696/w+932239851226/w^2 := by
  have hg : 0 ≤ rowGap 173 := by norm_num [rowGap,Next321RowsValues.gap_173,Next318Gap.S]
  have hm : windowMass 73 74 ≤ (8698314766273113900159821:ℝ)/625000000000000000000000000 := by
    rw [show 73 = 74-1 by omega, mass_eq_oddBin 74 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_74 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 73 74 ≤ 136 := by
    rw [show 73 = 74-1 by omega, count_eq_oddBin 74 (by omega) (by omega), PlainFiniteMass76.count_74 165 (by omega)]
    norm_num
  exact Next321Scaled.row_window_bound_coeffs hlo hhi w hw hs (a:=73) (b:=74)
    (by omega) (by omega) 173 (by omega) hg ((8698314766273113900159821:ℝ)/625000000000000000000000000) 136
    ((1771762874723269:ℝ)/250000000000000000) 2536091696 932239851226 hm hc
    (by norm_num [rowGap,Next321RowsValues.gap_173,Next318Gap.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next321RowsValues.row_173,Next321RowsValues.gap_173,Next318Gap.S])
    (by norm_num [rowMass,Next321RowsValues.row_173])
end
end Section4.Next321Rows
