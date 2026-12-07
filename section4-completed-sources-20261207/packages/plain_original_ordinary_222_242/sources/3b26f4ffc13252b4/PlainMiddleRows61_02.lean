import Section4.PlainMiddleRows61_01
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
namespace Section4.PlainMiddleScaledRows61
open scoped BigOperators Classical
open PlainMiddleWindows PlainMiddleNumeric PlainMiddleSource PlainMiddleCertificate
open PlainPsiWindowRational PlainFoldTableCertificate
noncomputable section

/-- Frozen finite row k=179, same exact prime window. -/
theorem bound_56_57 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 61)
    (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    windowSum N 56 57 ≤ ((8628664188234963:ℝ)/1000000000000000000)+382333066/w+(11/10)*126368384111/w^2 := by
  have hg : 0 ≤ rowGap 179 := by norm_num [rowGap,gap_179,PlainPrimeBins44.sourceScale]
  have hm : windowMass 56 57 ≤ (34228404601797476574575129:ℝ)/2000000000000000000000000000 := by
    rw [show 56 = 57-1 by omega, mass_eq_oddBin 57 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_57 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 56 57 ≤ 20 := by
    rw [show 56 = 57-1 by omega, count_eq_oddBin 57 (by omega) (by omega), PlainFiniteMass76.count_57 165 (by omega)]
    norm_num
  exact PlainMiddleScaled61.row_window_bound_coeffs hlo hhi w hw hs (a:=56) (b:=57)
    (by omega) (by omega) 179 (by omega) hg ((34228404601797476574575129:ℝ)/2000000000000000000000000000) 20
    ((8628664188234963:ℝ)/1000000000000000000) 382333066 126368384111 hm hc
    (by norm_num [rowGap,gap_179,PlainPrimeBins44.sourceScale])
    (by norm_num [rowGap,rowMass,rowMoment,row_179,gap_179,PlainPrimeBins44.sourceScale])
    (by norm_num [rowMass,row_179])

/-- Frozen finite row k=178, same exact prime window. -/
theorem bound_57_58 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 61)
    (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    windowSum N 57 58 ≤ ((7301852446246657:ℝ)/1000000000000000000)+336916573/w+(11/10)*111355237091/w^2 := by
  have hg : 0 ≤ rowGap 178 := by norm_num [rowGap,gap_178,PlainPrimeBins44.sourceScale]
  have hm : windowMass 57 58 ≤ (144751861343379682670987177:ℝ)/10000000000000000000000000000 := by
    rw [show 57 = 58-1 by omega, mass_eq_oddBin 58 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_58 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 57 58 ≤ 19 := by
    rw [show 57 = 58-1 by omega, count_eq_oddBin 58 (by omega) (by omega), PlainFiniteMass76.count_58 165 (by omega)]
    norm_num
  exact PlainMiddleScaled61.row_window_bound_coeffs hlo hhi w hw hs (a:=57) (b:=58)
    (by omega) (by omega) 178 (by omega) hg ((144751861343379682670987177:ℝ)/10000000000000000000000000000) 19
    ((7301852446246657:ℝ)/1000000000000000000) 336916573 111355237091 hm hc
    (by norm_num [rowGap,gap_178,PlainPrimeBins44.sourceScale])
    (by norm_num [rowGap,rowMass,rowMoment,row_178,gap_178,PlainPrimeBins44.sourceScale])
    (by norm_num [rowMass,row_178])

/-- Frozen finite row k=177, same exact prime window. -/
theorem bound_58_59 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 61)
    (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    windowSum N 58 59 ≤ ((2368676539571147:ℝ)/250000000000000000)+461773401/w+(11/10)*152610156871/w^2 := by
  have hg : 0 ≤ rowGap 177 := by norm_num [rowGap,gap_177,PlainPrimeBins44.sourceScale]
  have hm : windowMass 58 59 ≤ (11733080524904919278789959:ℝ)/625000000000000000000000000 := by
    rw [show 58 = 59-1 by omega, mass_eq_oddBin 59 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_59 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 58 59 ≤ 28 := by
    rw [show 58 = 59-1 by omega, count_eq_oddBin 59 (by omega) (by omega), PlainFiniteMass76.count_59 165 (by omega)]
    norm_num
  exact PlainMiddleScaled61.row_window_bound_coeffs hlo hhi w hw hs (a:=58) (b:=59)
    (by omega) (by omega) 177 (by omega) hg ((11733080524904919278789959:ℝ)/625000000000000000000000000) 28
    ((2368676539571147:ℝ)/250000000000000000) 461773401 152610156871 hm hc
    (by norm_num [rowGap,gap_177,PlainPrimeBins44.sourceScale])
    (by norm_num [rowGap,rowMass,rowMoment,row_177,gap_177,PlainPrimeBins44.sourceScale])
    (by norm_num [rowMass,row_177])

/-- Frozen finite row k=176, same exact prime window. -/
theorem bound_59_60 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 61)
    (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    windowSum N 59 60 ≤ ((8667037959653491:ℝ)/1000000000000000000)+448037528/w+(11/10)*148024976576/w^2 := by
  have hg : 0 ≤ rowGap 176 := by norm_num [rowGap,gap_176,PlainPrimeBins44.sourceScale]
  have hm : windowMass 59 60 ≤ (171639285695571983062391749:ℝ)/10000000000000000000000000000 := by
    rw [show 59 = 60-1 by omega, mass_eq_oddBin 60 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_60 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 59 60 ≤ 29 := by
    rw [show 59 = 60-1 by omega, count_eq_oddBin 60 (by omega) (by omega), PlainFiniteMass76.count_60 165 (by omega)]
    norm_num
  exact PlainMiddleScaled61.row_window_bound_coeffs hlo hhi w hw hs (a:=59) (b:=60)
    (by omega) (by omega) 176 (by omega) hg ((171639285695571983062391749:ℝ)/10000000000000000000000000000) 29
    ((8667037959653491:ℝ)/1000000000000000000) 448037528 148024976576 hm hc
    (by norm_num [rowGap,gap_176,PlainPrimeBins44.sourceScale])
    (by norm_num [rowGap,rowMass,rowMoment,row_176,gap_176,PlainPrimeBins44.sourceScale])
    (by norm_num [rowMass,row_176])

/-- Frozen finite row k=175, same exact prime window. -/
theorem bound_60_61 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 61)
    (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    windowSum N 60 61 ≤ ((3929098415410907:ℝ)/500000000000000000)+430592145/w+(11/10)*142248520181/w^2 := by
  have hg : 0 ≤ rowGap 175 := by norm_num [rowGap,gap_175,PlainPrimeBins44.sourceScale]
  have hm : windowMass 60 61 ≤ (155531579689236542258202633:ℝ)/10000000000000000000000000000 := by
    rw [show 60 = 61-1 by omega, mass_eq_oddBin 61 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_61 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 60 61 ≤ 30 := by
    rw [show 60 = 61-1 by omega, count_eq_oddBin 61 (by omega) (by omega), PlainFiniteMass76.count_61 165 (by omega)]
    norm_num
  exact PlainMiddleScaled61.row_window_bound_coeffs hlo hhi w hw hs (a:=60) (b:=61)
    (by omega) (by omega) 175 (by omega) hg ((155531579689236542258202633:ℝ)/10000000000000000000000000000) 30
    ((3929098415410907:ℝ)/500000000000000000) 430592145 142248520181 hm hc
    (by norm_num [rowGap,gap_175,PlainPrimeBins44.sourceScale])
    (by norm_num [rowGap,rowMass,rowMoment,row_175,gap_175,PlainPrimeBins44.sourceScale])
    (by norm_num [rowMass,row_175])

/-- Frozen finite row k=174, same exact prime window. -/
theorem bound_61_62 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 61)
    (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    windowSum N 61 62 ≤ ((8118448809464551:ℝ)/1000000000000000000)+467490621/w+(11/10)*154421356378/w^2 := by
  have hg : 0 ≤ rowGap 174 := by norm_num [rowGap,gap_174,PlainPrimeBins44.sourceScale]
  have hm : windowMass 61 62 ≤ (160587312613226932504539301:ℝ)/10000000000000000000000000000 := by
    rw [show 61 = 62-1 by omega, mass_eq_oddBin 62 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_62 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 61 62 ≤ 35 := by
    rw [show 61 = 62-1 by omega, count_eq_oddBin 62 (by omega) (by omega), PlainFiniteMass76.count_62 165 (by omega)]
    norm_num
  exact PlainMiddleScaled61.row_window_bound_coeffs hlo hhi w hw hs (a:=61) (b:=62)
    (by omega) (by omega) 174 (by omega) hg ((160587312613226932504539301:ℝ)/10000000000000000000000000000) 35
    ((8118448809464551:ℝ)/1000000000000000000) 467490621 154421356378 hm hc
    (by norm_num [rowGap,gap_174,PlainPrimeBins44.sourceScale])
    (by norm_num [rowGap,rowMass,rowMoment,row_174,gap_174,PlainPrimeBins44.sourceScale])
    (by norm_num [rowMass,row_174])

/-- Frozen finite row k=173, same exact prime window. -/
theorem bound_62_63 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 61)
    (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    windowSum N 62 63 ≤ ((761328277301481:ℝ)/100000000000000000)+462477905/w+(11/10)*152716968684/w^2 := by
  have hg : 0 ≤ rowGap 173 := by norm_num [rowGap,gap_173,PlainPrimeBins44.sourceScale]
  have hm : windowMass 62 63 ≤ (30101233046237629161948601:ℝ)/2000000000000000000000000000 := by
    rw [show 62 = 63-1 by omega, mass_eq_oddBin 63 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_63 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 62 63 ≤ 37 := by
    rw [show 62 = 63-1 by omega, count_eq_oddBin 63 (by omega) (by omega), PlainFiniteMass76.count_63 165 (by omega)]
    norm_num
  exact PlainMiddleScaled61.row_window_bound_coeffs hlo hhi w hw hs (a:=62) (b:=63)
    (by omega) (by omega) 173 (by omega) hg ((30101233046237629161948601:ℝ)/2000000000000000000000000000) 37
    ((761328277301481:ℝ)/100000000000000000) 462477905 152716968684 hm hc
    (by norm_num [rowGap,gap_173,PlainPrimeBins44.sourceScale])
    (by norm_num [rowGap,rowMass,rowMoment,row_173,gap_173,PlainPrimeBins44.sourceScale])
    (by norm_num [rowMass,row_173])

/-- Frozen finite row k=172, same exact prime window. -/
theorem bound_63_64 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 61)
    (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    windowSum N 63 64 ≤ ((8710927543138233:ℝ)/1000000000000000000)+555889069/w+(11/10)*183554239796/w^2 := by
  have hg : 0 ≤ rowGap 172 := by norm_num [rowGap,gap_172,PlainPrimeBins44.sourceScale]
  have hm : windowMass 63 64 ≤ (172088334417330193220954131:ℝ)/10000000000000000000000000000 := by
    rw [show 63 = 64-1 by omega, mass_eq_oddBin 64 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_64 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 63 64 ≤ 48 := by
    rw [show 63 = 64-1 by omega, count_eq_oddBin 64 (by omega) (by omega), PlainFiniteMass76.count_64 165 (by omega)]
    norm_num
  exact PlainMiddleScaled61.row_window_bound_coeffs hlo hhi w hw hs (a:=63) (b:=64)
    (by omega) (by omega) 172 (by omega) hg ((172088334417330193220954131:ℝ)/10000000000000000000000000000) 48
    ((8710927543138233:ℝ)/1000000000000000000) 555889069 183554239796 hm hc
    (by norm_num [rowGap,gap_172,PlainPrimeBins44.sourceScale])
    (by norm_num [rowGap,rowMass,rowMoment,row_172,gap_172,PlainPrimeBins44.sourceScale])
    (by norm_num [rowMass,row_172])

/-- Frozen finite row k=171, same exact prime window. -/
theorem bound_64_65 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 61)
    (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    windowSum N 64 65 ≤ ((3732270118484287:ℝ)/500000000000000000)+506134119/w+(11/10)*167105347490/w^2 := by
  have hg : 0 ≤ rowGap 171 := by norm_num [rowGap,gap_171,PlainPrimeBins44.sourceScale]
  have hm : windowMass 64 65 ≤ (7368198641330887469702879:ℝ)/500000000000000000000000000 := by
    rw [show 64 = 65-1 by omega, mass_eq_oddBin 65 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_65 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 64 65 ≤ 47 := by
    rw [show 64 = 65-1 by omega, count_eq_oddBin 65 (by omega) (by omega), PlainFiniteMass76.count_65 165 (by omega)]
    norm_num
  exact PlainMiddleScaled61.row_window_bound_coeffs hlo hhi w hw hs (a:=64) (b:=65)
    (by omega) (by omega) 171 (by omega) hg ((7368198641330887469702879:ℝ)/500000000000000000000000000) 47
    ((3732270118484287:ℝ)/500000000000000000) 506134119 167105347490 hm hc
    (by norm_num [rowGap,gap_171,PlainPrimeBins44.sourceScale])
    (by norm_num [rowGap,rowMass,rowMoment,row_171,gap_171,PlainPrimeBins44.sourceScale])
    (by norm_num [rowMass,row_171])

/-- Frozen finite row k=170, same exact prime window. -/
theorem bound_65_66 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 61)
    (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    windowSum N 65 66 ≤ ((7741403264611729:ℝ)/1000000000000000000)+552571888/w+(11/10)*182387771390/w^2 := by
  have hg : 0 ≤ rowGap 170 := by norm_num [rowGap,gap_170,PlainPrimeBins44.sourceScale]
  have hm : windowMass 65 66 ≤ (152722632773852496339836053:ℝ)/10000000000000000000000000000 := by
    rw [show 65 = 66-1 by omega, mass_eq_oddBin 66 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_66 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 65 66 ≤ 55 := by
    rw [show 65 = 66-1 by omega, count_eq_oddBin 66 (by omega) (by omega), PlainFiniteMass76.count_66 165 (by omega)]
    norm_num
  exact PlainMiddleScaled61.row_window_bound_coeffs hlo hhi w hw hs (a:=65) (b:=66)
    (by omega) (by omega) 170 (by omega) hg ((152722632773852496339836053:ℝ)/10000000000000000000000000000) 55
    ((7741403264611729:ℝ)/1000000000000000000) 552571888 182387771390 hm hc
    (by norm_num [rowGap,gap_170,PlainPrimeBins44.sourceScale])
    (by norm_num [rowGap,rowMass,rowMoment,row_170,gap_170,PlainPrimeBins44.sourceScale])
    (by norm_num [rowMass,row_170])

/-- Frozen finite row k=169, same exact prime window. -/
theorem bound_66_67 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 61)
    (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    windowSum N 66 67 ≤ ((1899725117106817:ℝ)/250000000000000000)+567159540/w+(11/10)*187199541897/w^2 := by
  have hg : 0 ≤ rowGap 169 := by norm_num [rowGap,gap_169,PlainPrimeBins44.sourceScale]
  have hm : windowMass 66 67 ≤ (74896557780695110846895299:ℝ)/5000000000000000000000000000 := by
    rw [show 66 = 67-1 by omega, mass_eq_oddBin 67 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_67 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 66 67 ≤ 61 := by
    rw [show 66 = 67-1 by omega, count_eq_oddBin 67 (by omega) (by omega), PlainFiniteMass76.count_67 165 (by omega)]
    norm_num
  exact PlainMiddleScaled61.row_window_bound_coeffs hlo hhi w hw hs (a:=66) (b:=67)
    (by omega) (by omega) 169 (by omega) hg ((74896557780695110846895299:ℝ)/5000000000000000000000000000) 61
    ((1899725117106817:ℝ)/250000000000000000) 567159540 187199541897 hm hc
    (by norm_num [rowGap,gap_169,PlainPrimeBins44.sourceScale])
    (by norm_num [rowGap,rowMass,rowMoment,row_169,gap_169,PlainPrimeBins44.sourceScale])
    (by norm_num [rowMass,row_169])

/-- Frozen finite row k=168, same exact prime window. -/
theorem bound_67_68 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 61)
    (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    windowSum N 67 68 ≤ ((3523037153341237:ℝ)/500000000000000000)+552632806/w+(11/10)*182386674479/w^2 := by
  have hg : 0 ≤ rowGap 168 := by norm_num [rowGap,gap_168,PlainPrimeBins44.sourceScale]
  have hm : windowMass 67 68 ≤ (69392188151827727560821219:ℝ)/5000000000000000000000000000 := by
    rw [show 67 = 68-1 by omega, mass_eq_oddBin 68 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_68 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 67 68 ≤ 64 := by
    rw [show 67 = 68-1 by omega, count_eq_oddBin 68 (by omega) (by omega), PlainFiniteMass76.count_68 165 (by omega)]
    norm_num
  exact PlainMiddleScaled61.row_window_bound_coeffs hlo hhi w hw hs (a:=67) (b:=68)
    (by omega) (by omega) 168 (by omega) hg ((69392188151827727560821219:ℝ)/5000000000000000000000000000) 64
    ((3523037153341237:ℝ)/500000000000000000) 552632806 182386674479 hm hc
    (by norm_num [rowGap,gap_168,PlainPrimeBins44.sourceScale])
    (by norm_num [rowGap,rowMass,rowMoment,row_168,gap_168,PlainPrimeBins44.sourceScale])
    (by norm_num [rowMass,row_168])

end
end Section4.PlainMiddleScaledRows61
