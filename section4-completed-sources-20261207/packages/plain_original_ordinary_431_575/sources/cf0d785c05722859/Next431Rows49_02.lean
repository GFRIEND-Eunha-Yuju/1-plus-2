import Section4.Next431RowsValues49
import Section4.Next431Rows49_01
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
namespace Section4.Next431Rows49
open scoped BigOperators Classical
open PlainMiddleWindows PlainPsiWindowRational
open PlainFoldTableCertificate
open OrdinaryLowerParametric OrdinaryLowerNumerical
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section
open Next431MiddleSource49 Next431MiddleNumeric49

theorem bound_64_65_197 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (133/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 49 64 65 ≤ ((74454294835330343:ℝ)/10000000000000000000)+9380701589/w+4002684152474/w^2 := by
  have hg : 0 ≤ rowGap 197 := by norm_num [rowGap,Next431RowsValues49.gap_197,Next431Gap49.S]
  have hm : windowMass 64 65 ≤ (7368198641330887469702879:ℝ)/500000000000000000000000000 := by
    rw [show 64 = 65-1 by omega, mass_eq_oddBin 65 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_65 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 64 65 ≤ 47 := by
    rw [show 64 = 65-1 by omega, count_eq_oddBin 65 (by omega) (by omega), PlainFiniteMass76.count_65 165 (by omega)]
    norm_num
  exact Next431Scaled49.row_window_bound_coeffs hlo hhi w hw hs (a:=64) (b:=65)
    (by omega) (by omega) 197 (by omega) hg ((7368198641330887469702879:ℝ)/500000000000000000000000000) 47
    ((74454294835330343:ℝ)/10000000000000000000) 9380701589 4002684152474 hm hc
    (by norm_num [rowGap,Next431RowsValues49.gap_197,Next431Gap49.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues49.row_197,Next431RowsValues49.gap_197,Next431Gap49.S])
    (by norm_num [rowMass,Next431RowsValues49.row_197])

theorem bound_65_66_196 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (133/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 49 65 66 ≤ ((386013650026828803:ℝ)/50000000000000000000)+10181011525/w+4343614642659/w^2 := by
  have hg : 0 ≤ rowGap 196 := by norm_num [rowGap,Next431RowsValues49.gap_196,Next431Gap49.S]
  have hm : windowMass 65 66 ≤ (152722632773852496339836053:ℝ)/10000000000000000000000000000 := by
    rw [show 65 = 66-1 by omega, mass_eq_oddBin 66 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_66 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 65 66 ≤ 55 := by
    rw [show 65 = 66-1 by omega, count_eq_oddBin 66 (by omega) (by omega), PlainFiniteMass76.count_66 165 (by omega)]
    norm_num
  exact Next431Scaled49.row_window_bound_coeffs hlo hhi w hw hs (a:=65) (b:=66)
    (by omega) (by omega) 196 (by omega) hg ((152722632773852496339836053:ℝ)/10000000000000000000000000000) 55
    ((386013650026828803:ℝ)/50000000000000000000) 10181011525 4343614642659 hm hc
    (by norm_num [rowGap,Next431RowsValues49.gap_196,Next431Gap49.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues49.row_196,Next431RowsValues49.gap_196,Next431Gap49.S])
    (by norm_num [rowMass,Next431RowsValues49.row_196])

theorem bound_66_67_195 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (133/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 49 66 67 ≤ ((757646642166617177:ℝ)/100000000000000000000)+10452185151/w+4458903636393/w^2 := by
  have hg : 0 ≤ rowGap 195 := by norm_num [rowGap,Next431RowsValues49.gap_195,Next431Gap49.S]
  have hm : windowMass 66 67 ≤ (74896557780695110846895299:ℝ)/5000000000000000000000000000 := by
    rw [show 66 = 67-1 by omega, mass_eq_oddBin 67 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_67 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 66 67 ≤ 61 := by
    rw [show 66 = 67-1 by omega, count_eq_oddBin 67 (by omega) (by omega), PlainFiniteMass76.count_67 165 (by omega)]
    norm_num
  exact Next431Scaled49.row_window_bound_coeffs hlo hhi w hw hs (a:=66) (b:=67)
    (by omega) (by omega) 195 (by omega) hg ((74896557780695110846895299:ℝ)/5000000000000000000000000000) 61
    ((757646642166617177:ℝ)/100000000000000000000) 10452185151 4458903636393 hm hc
    (by norm_num [rowGap,Next431RowsValues49.gap_195,Next431Gap49.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues49.row_195,Next431RowsValues49.gap_195,Next431Gap49.S])
    (by norm_num [rowMass,Next431RowsValues49.row_195])

theorem bound_67_68_194 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (133/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 49 67 68 ≤ ((702377251195721097:ℝ)/100000000000000000000)+10153561488/w+4331113235438/w^2 := by
  have hg : 0 ≤ rowGap 194 := by norm_num [rowGap,Next431RowsValues49.gap_194,Next431Gap49.S]
  have hm : windowMass 67 68 ≤ (69392188151827727560821219:ℝ)/5000000000000000000000000000 := by
    rw [show 67 = 68-1 by omega, mass_eq_oddBin 68 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_68 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 67 68 ≤ 64 := by
    rw [show 67 = 68-1 by omega, count_eq_oddBin 68 (by omega) (by omega), PlainFiniteMass76.count_68 165 (by omega)]
    norm_num
  exact Next431Scaled49.row_window_bound_coeffs hlo hhi w hw hs (a:=67) (b:=68)
    (by omega) (by omega) 194 (by omega) hg ((69392188151827727560821219:ℝ)/5000000000000000000000000000) 64
    ((702377251195721097:ℝ)/100000000000000000000) 10153561488 4331113235438 hm hc
    (by norm_num [rowGap,Next431RowsValues49.gap_194,Next431Gap49.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues49.row_194,Next431RowsValues49.gap_194,Next431Gap49.S])
    (by norm_num [rowMass,Next431RowsValues49.row_194])

theorem bound_68_69_193 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (133/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 49 68 69 ≤ ((191262203962076831:ℝ)/25000000000000000000)+11622896628/w+4957209913769/w^2 := by
  have hg : 0 ≤ rowGap 193 := by norm_num [rowGap,Next431RowsValues49.gap_193,Next431Gap49.S]
  have hm : windowMass 68 69 ≤ (18884586099853830782423301:ℝ)/1250000000000000000000000000 := by
    rw [show 68 = 69-1 by omega, mass_eq_oddBin 69 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_69 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 68 69 ≤ 79 := by
    rw [show 68 = 69-1 by omega, count_eq_oddBin 69 (by omega) (by omega), PlainFiniteMass76.count_69 165 (by omega)]
    norm_num
  exact Next431Scaled49.row_window_bound_coeffs hlo hhi w hw hs (a:=68) (b:=69)
    (by omega) (by omega) 193 (by omega) hg ((18884586099853830782423301:ℝ)/1250000000000000000000000000) 79
    ((191262203962076831:ℝ)/25000000000000000000) 11622896628 4957209913769 hm hc
    (by norm_num [rowGap,Next431RowsValues49.gap_193,Next431Gap49.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues49.row_193,Next431RowsValues49.gap_193,Next431Gap49.S])
    (by norm_num [rowMass,Next431RowsValues49.row_193])

theorem bound_69_70_192 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (133/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 49 69 70 ≤ ((362958586152641469:ℝ)/50000000000000000000)+11584189718/w+4940150062936/w^2 := by
  have hg : 0 ≤ rowGap 192 := by norm_num [rowGap,Next431RowsValues49.gap_192,Next431Gap49.S]
  have hm : windowMass 69 70 ≤ (14325799204016254381708071:ℝ)/1000000000000000000000000000 := by
    rw [show 69 = 70-1 by omega, mass_eq_oddBin 70 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_70 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 69 70 ≤ 85 := by
    rw [show 69 = 70-1 by omega, count_eq_oddBin 70 (by omega) (by omega), PlainFiniteMass76.count_70 165 (by omega)]
    norm_num
  exact Next431Scaled49.row_window_bound_coeffs hlo hhi w hw hs (a:=69) (b:=70)
    (by omega) (by omega) 192 (by omega) hg ((14325799204016254381708071:ℝ)/1000000000000000000000000000) 85
    ((362958586152641469:ℝ)/50000000000000000000) 11584189718 4940150062936 hm hc
    (by norm_num [rowGap,Next431RowsValues49.gap_192,Next431Gap49.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues49.row_192,Next431RowsValues49.gap_192,Next431Gap49.S])
    (by norm_num [rowMass,Next431RowsValues49.row_192])

theorem bound_70_71_191 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (133/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 49 70 71 ≤ ((710083008444831283:ℝ)/100000000000000000000)+11870491002/w+5061660256310/w^2 := by
  have hg : 0 ≤ rowGap 191 := by norm_num [rowGap,Next431RowsValues49.gap_191,Next431Gap49.S]
  have hm : windowMass 70 71 ≤ (875255104977173603420677:ℝ)/62500000000000000000000000 := by
    rw [show 70 = 71-1 by omega, mass_eq_oddBin 71 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_71 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 70 71 ≤ 94 := by
    rw [show 70 = 71-1 by omega, count_eq_oddBin 71 (by omega) (by omega), PlainFiniteMass76.count_71 165 (by omega)]
    norm_num
  exact Next431Scaled49.row_window_bound_coeffs hlo hhi w hw hs (a:=70) (b:=71)
    (by omega) (by omega) 191 (by omega) hg ((875255104977173603420677:ℝ)/62500000000000000000000000) 94
    ((710083008444831283:ℝ)/100000000000000000000) 11870491002 5061660256310 hm hc
    (by norm_num [rowGap,Next431RowsValues49.gap_191,Next431Gap49.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues49.row_191,Next431RowsValues49.gap_191,Next431Gap49.S])
    (by norm_num [rowMass,Next431RowsValues49.row_191])

theorem bound_71_72_190 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (133/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 49 71 72 ≤ ((699496153747329789:ℝ)/100000000000000000000)+12268362297/w+5230867668361/w^2 := by
  have hg : 0 ≤ rowGap 190 := by norm_num [rowGap,Next431RowsValues49.gap_190,Next431Gap49.S]
  have hm : windowMass 71 72 ≤ (27571337410785399302720961:ℝ)/2000000000000000000000000000 := by
    rw [show 71 = 72-1 by omega, mass_eq_oddBin 72 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_72 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 71 72 ≤ 105 := by
    rw [show 71 = 72-1 by omega, count_eq_oddBin 72 (by omega) (by omega), PlainFiniteMass76.count_72 165 (by omega)]
    norm_num
  exact Next431Scaled49.row_window_bound_coeffs hlo hhi w hw hs (a:=71) (b:=72)
    (by omega) (by omega) 190 (by omega) hg ((27571337410785399302720961:ℝ)/2000000000000000000000000000) 105
    ((699496153747329789:ℝ)/100000000000000000000) 12268362297 5230867668361 hm hc
    (by norm_num [rowGap,Next431RowsValues49.gap_190,Next431Gap49.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues49.row_190,Next431RowsValues49.gap_190,Next431Gap49.S])
    (by norm_num [rowMass,Next431RowsValues49.row_190])

theorem bound_72_73_189 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (133/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 49 72 73 ≤ ((87440628757126931:ℝ)/12500000000000000000)+12856620739/w+5481304532872/w^2 := by
  have hg : 0 ≤ rowGap 189 := by norm_num [rowGap,Next431RowsValues49.gap_189,Next431Gap49.S]
  have hm : windowMass 72 73 ≤ (27552319672216330518885459:ℝ)/2000000000000000000000000000 := by
    rw [show 72 = 73-1 by omega, mass_eq_oddBin 73 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_73 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 72 73 ≤ 119 := by
    rw [show 72 = 73-1 by omega, count_eq_oddBin 73 (by omega) (by omega), PlainFiniteMass76.count_73 165 (by omega)]
    norm_num
  exact Next431Scaled49.row_window_bound_coeffs hlo hhi w hw hs (a:=72) (b:=73)
    (by omega) (by omega) 189 (by omega) hg ((27552319672216330518885459:ℝ)/2000000000000000000000000000) 119
    ((87440628757126931:ℝ)/12500000000000000000) 12856620739 5481304532872 hm hc
    (by norm_num [rowGap,Next431RowsValues49.gap_189,Next431Gap49.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues49.row_189,Next431RowsValues49.gap_189,Next431Gap49.S])
    (by norm_num [rowMass,Next431RowsValues49.row_189])

theorem bound_73_74_188 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (133/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 49 73 74 ≤ ((176804723173322431:ℝ)/25000000000000000000)+13610019791/w+5801887908664/w^2 := by
  have hg : 0 ≤ rowGap 188 := by norm_num [rowGap,Next431RowsValues49.gap_188,Next431Gap49.S]
  have hm : windowMass 73 74 ≤ (8698314766273113900159821:ℝ)/625000000000000000000000000 := by
    rw [show 73 = 74-1 by omega, mass_eq_oddBin 74 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_74 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 73 74 ≤ 136 := by
    rw [show 73 = 74-1 by omega, count_eq_oddBin 74 (by omega) (by omega), PlainFiniteMass76.count_74 165 (by omega)]
    norm_num
  exact Next431Scaled49.row_window_bound_coeffs hlo hhi w hw hs (a:=73) (b:=74)
    (by omega) (by omega) 188 (by omega) hg ((8698314766273113900159821:ℝ)/625000000000000000000000000) 136
    ((176804723173322431:ℝ)/25000000000000000000) 13610019791 5801887908664 hm hc
    (by norm_num [rowGap,Next431RowsValues49.gap_188,Next431Gap49.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues49.row_188,Next431RowsValues49.gap_188,Next431Gap49.S])
    (by norm_num [rowMass,Next431RowsValues49.row_188])

theorem bound_74_75_187 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (133/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 49 74 75 ≤ ((127652848695552173:ℝ)/20000000000000000000)+12886216900/w+5492684006554/w^2 := by
  have hg : 0 ≤ rowGap 187 := by norm_num [rowGap,Next431RowsValues49.gap_187,Next431Gap49.S]
  have hm : windowMass 74 75 ≤ (62753023808805889765694089:ℝ)/5000000000000000000000000000 := by
    rw [show 74 = 75-1 by omega, mass_eq_oddBin 75 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_75 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 74 75 ≤ 139 := by
    rw [show 74 = 75-1 by omega, count_eq_oddBin 75 (by omega) (by omega), PlainFiniteMass76.count_75 165 (by omega)]
    norm_num
  exact Next431Scaled49.row_window_bound_coeffs hlo hhi w hw hs (a:=74) (b:=75)
    (by omega) (by omega) 187 (by omega) hg ((62753023808805889765694089:ℝ)/5000000000000000000000000000) 139
    ((127652848695552173:ℝ)/20000000000000000000) 12886216900 5492684006554 hm hc
    (by norm_num [rowGap,Next431RowsValues49.gap_187,Next431Gap49.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues49.row_187,Next431RowsValues49.gap_187,Next431Gap49.S])
    (by norm_num [rowMass,Next431RowsValues49.row_187])

theorem bound_75_76_186 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (133/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 49 75 76 ≤ ((697864629010678059:ℝ)/100000000000000000000)+14735507619/w+6280583106778/w^2 := by
  have hg : 0 ≤ rowGap 186 := by norm_num [rowGap,Next431RowsValues49.gap_186,Next431Gap49.S]
  have hm : windowMass 75 76 ≤ (137111909577597479647673393:ℝ)/10000000000000000000000000000 := by
    rw [show 75 = 76-1 by omega, mass_eq_oddBin 76 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_76 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 75 76 ≤ 172 := by
    rw [show 75 = 76-1 by omega, count_eq_oddBin 76 (by omega) (by omega), PlainFiniteMass76.count_76 165 (by omega)]
    norm_num
  exact Next431Scaled49.row_window_bound_coeffs hlo hhi w hw hs (a:=75) (b:=76)
    (by omega) (by omega) 186 (by omega) hg ((137111909577597479647673393:ℝ)/10000000000000000000000000000) 172
    ((697864629010678059:ℝ)/100000000000000000000) 14735507619 6280583106778 hm hc
    (by norm_num [rowGap,Next431RowsValues49.gap_186,Next431Gap49.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues49.row_186,Next431RowsValues49.gap_186,Next431Gap49.S])
    (by norm_num [rowMass,Next431RowsValues49.row_186])

theorem bound_76_91_175 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (133/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 49 76 91 ≤ ((2469340423967068837:ℝ)/25000000000000000000)+295013717455/w+123385534971322/w^2 := by
  have hg : 0 ≤ rowGap 175 := by norm_num [rowGap,Next431RowsValues49.gap_175,Next431Gap49.S]
  have hm := (PlainMiddleCertificate.inputs_76_91).1
  have hc := (PlainMiddleCertificate.inputs_76_91).2
  exact Next431Scaled49.row_window_bound_coeffs hlo hhi w hw hs (a:=76) (b:=91)
    (by omega) (by omega) 175 (by omega) hg ((383670146024837:ℝ)/2000000000000000) 7970
    ((2469340423967068837:ℝ)/25000000000000000000) 295013717455 123385534971322 hm hc
    (by norm_num [rowGap,Next431RowsValues49.gap_175,Next431Gap49.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues49.row_175,Next431RowsValues49.gap_175,Next431Gap49.S])
    (by norm_num [rowMass,Next431RowsValues49.row_175])

theorem bound_91_103_162 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (133/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 49 91 103 ≤ ((3389877536512863527:ℝ)/50000000000000000000)+364590185438/w+152745444045537/w^2 := by
  have hg : 0 ≤ rowGap 162 := by norm_num [rowGap,Next431RowsValues49.gap_162,Next431Gap49.S]
  have hm := (PlainMiddleCertificate.inputs_91_103).1
  have hc := (PlainMiddleCertificate.inputs_91_103).2
  exact Next431Scaled49.row_window_bound_coeffs hlo hhi w hw hs (a:=91) (b:=103)
    (by omega) (by omega) 162 (by omega) hg ((1287556022383173:ℝ)/10000000000000000) 27164
    ((3389877536512863527:ℝ)/50000000000000000000) 364590185438 152745444045537 hm hc
    (by norm_num [rowGap,Next431RowsValues49.gap_162,Next431Gap49.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues49.row_162,Next431RowsValues49.gap_162,Next431Gap49.S])
    (by norm_num [rowMass,Next431RowsValues49.row_162])

theorem bound_103_112_152 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (133/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 49 103 112 ≤ ((2331744926128304689:ℝ)/50000000000000000000)+394532266033/w+165709880592774/w^2 := by
  have hg : 0 ≤ rowGap 152 := by norm_num [rowGap,Next431RowsValues49.gap_152,Next431Gap49.S]
  have hm := (PlainMiddleCertificate.inputs_103_112).1
  have hc := (PlainMiddleCertificate.inputs_103_112).2
  exact Next431Scaled49.row_window_bound_coeffs hlo hhi w hw hs (a:=103) (b:=112)
    (by omega) (by omega) 152 (by omega) hg ((43053486995003:ℝ)/500000000000000) 64072
    ((2331744926128304689:ℝ)/50000000000000000000) 394532266033 165709880592774 hm hc
    (by norm_num [rowGap,Next431RowsValues49.gap_152,Next431Gap49.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues49.row_152,Next431RowsValues49.gap_152,Next431Gap49.S])
    (by norm_num [rowMass,Next431RowsValues49.row_152])
end
end Section4.Next431Rows49
