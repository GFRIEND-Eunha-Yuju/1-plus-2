import Section4.PlainMiddleRows45_01
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
namespace Section4.PlainMiddleRows45
open scoped BigOperators Classical
open PlainMiddleWindows PlainMiddleSource45 PlainMiddleNumeric45 PlainMiddleCertificate
open PlainPsiWindowRational PlainFoldTableCertificate PlainRows45Values
noncomputable section
theorem bound_57_58 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 61) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    PlainMiddleWindows45.windowSum N 57 58 ≤ (1460930139930319/200000000000000000:ℝ)+559671052/w+194723148596/w^2 := by
  have hg : 0 ≤ rowGap 182 := by norm_num [rowGap,PlainRows45Values.gap_182,PlainGap45.S]
  have hm : windowMass 57 58 ≤ (144751861343379682670987177:ℝ)/10000000000000000000000000000 := by
    rw [show 57 = 58-1 by omega, mass_eq_oddBin 58 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_58 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 57 58 ≤ 19 := by
    rw [show 57 = 58-1 by omega, count_eq_oddBin 58 (by omega) (by omega), PlainFiniteMass76.count_58 165 (by omega)]
    norm_num
  exact PlainMiddleScaled45.row_window_bound_coeffs hlo hhi w hw hs (a:=57) (b:=58)
    (by omega) (by omega) 182 (by omega) hg (144751861343379682670987177/10000000000000000000000000000:ℝ) 19
    (1460930139930319/200000000000000000:ℝ) 559671052 194723148596 hm hc
    (by norm_num [rowGap,PlainRows45Values.gap_182,PlainGap45.S])
    (by norm_num [rowGap,rowMass,rowMoment,PlainRows45Values.row_182,PlainRows45Values.gap_182,PlainGap45.S])
    (by norm_num [rowMass,PlainRows45Values.row_182])

theorem bound_58_59 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 61) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    PlainMiddleWindows45.windowSum N 58 59 ≤ (1184793943941261/125000000000000000:ℝ)+767513993/w+267002304771/w^2 := by
  have hg : 0 ≤ rowGap 181 := by norm_num [rowGap,PlainRows45Values.gap_181,PlainGap45.S]
  have hm : windowMass 58 59 ≤ (11733080524904919278789959:ℝ)/625000000000000000000000000 := by
    rw [show 58 = 59-1 by omega, mass_eq_oddBin 59 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_59 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 58 59 ≤ 28 := by
    rw [show 58 = 59-1 by omega, count_eq_oddBin 59 (by omega) (by omega), PlainFiniteMass76.count_59 165 (by omega)]
    norm_num
  exact PlainMiddleScaled45.row_window_bound_coeffs hlo hhi w hw hs (a:=58) (b:=59)
    (by omega) (by omega) 181 (by omega) hg (11733080524904919278789959/625000000000000000000000000:ℝ) 28
    (1184793943941261/125000000000000000:ℝ) 767513993 267002304771 hm hc
    (by norm_num [rowGap,PlainRows45Values.gap_181,PlainGap45.S])
    (by norm_num [rowGap,rowMass,rowMoment,PlainRows45Values.row_181,PlainRows45Values.gap_181,PlainGap45.S])
    (by norm_num [rowMass,PlainRows45Values.row_181])

theorem bound_59_60 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 61) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    PlainMiddleWindows45.windowSum N 59 60 ≤ (2167650241889203/250000000000000000:ℝ)+740987215/w+257726168777/w^2 := by
  have hg : 0 ≤ rowGap 180 := by norm_num [rowGap,PlainRows45Values.gap_180,PlainGap45.S]
  have hm : windowMass 59 60 ≤ (171639285695571983062391749:ℝ)/10000000000000000000000000000 := by
    rw [show 59 = 60-1 by omega, mass_eq_oddBin 60 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_60 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 59 60 ≤ 29 := by
    rw [show 59 = 60-1 by omega, count_eq_oddBin 60 (by omega) (by omega), PlainFiniteMass76.count_60 165 (by omega)]
    norm_num
  exact PlainMiddleScaled45.row_window_bound_coeffs hlo hhi w hw hs (a:=59) (b:=60)
    (by omega) (by omega) 180 (by omega) hg (171639285695571983062391749/10000000000000000000000000000:ℝ) 29
    (2167650241889203/250000000000000000:ℝ) 740987215 257726168777 hm hc
    (by norm_num [rowGap,PlainRows45Values.gap_180,PlainGap45.S])
    (by norm_num [rowGap,rowMass,rowMoment,PlainRows45Values.row_180,PlainRows45Values.gap_180,PlainGap45.S])
    (by norm_num [rowMass,PlainRows45Values.row_180])

theorem bound_60_61 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 61) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    PlainMiddleWindows45.windowSum N 60 61 ≤ (786136988167117/100000000000000000:ℝ)+713010558/w+247963267334/w^2 := by
  have hg : 0 ≤ rowGap 179 := by norm_num [rowGap,PlainRows45Values.gap_179,PlainGap45.S]
  have hm : windowMass 60 61 ≤ (155531579689236542258202633:ℝ)/10000000000000000000000000000 := by
    rw [show 60 = 61-1 by omega, mass_eq_oddBin 61 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_61 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 60 61 ≤ 30 := by
    rw [show 60 = 61-1 by omega, count_eq_oddBin 61 (by omega) (by omega), PlainFiniteMass76.count_61 165 (by omega)]
    norm_num
  exact PlainMiddleScaled45.row_window_bound_coeffs hlo hhi w hw hs (a:=60) (b:=61)
    (by omega) (by omega) 179 (by omega) hg (155531579689236542258202633/10000000000000000000000000000:ℝ) 30
    (786136988167117/100000000000000000:ℝ) 713010558 247963267334 hm hc
    (by norm_num [rowGap,PlainRows45Values.gap_179,PlainGap45.S])
    (by norm_num [rowGap,rowMass,rowMoment,PlainRows45Values.row_179,PlainRows45Values.gap_179,PlainGap45.S])
    (by norm_num [rowMass,PlainRows45Values.row_179])

theorem bound_61_62 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 61) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    PlainMiddleWindows45.windowSum N 61 62 ≤ (4060970091318711/500000000000000000:ℝ)+770924322/w+268097580127/w^2 := by
  have hg : 0 ≤ rowGap 178 := by norm_num [rowGap,PlainRows45Values.gap_178,PlainGap45.S]
  have hm : windowMass 61 62 ≤ (160587312613226932504539301:ℝ)/10000000000000000000000000000 := by
    rw [show 61 = 62-1 by omega, mass_eq_oddBin 62 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_62 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 61 62 ≤ 35 := by
    rw [show 61 = 62-1 by omega, count_eq_oddBin 62 (by omega) (by omega), PlainFiniteMass76.count_62 165 (by omega)]
    norm_num
  exact PlainMiddleScaled45.row_window_bound_coeffs hlo hhi w hw hs (a:=61) (b:=62)
    (by omega) (by omega) 178 (by omega) hg (160587312613226932504539301/10000000000000000000000000000:ℝ) 35
    (4060970091318711/500000000000000000:ℝ) 770924322 268097580127 hm hc
    (by norm_num [rowGap,PlainRows45Values.gap_178,PlainGap45.S])
    (by norm_num [rowGap,rowMass,rowMoment,PlainRows45Values.row_178,PlainRows45Values.gap_178,PlainGap45.S])
    (by norm_num [rowMass,PlainRows45Values.row_178])

theorem bound_62_63 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 61) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    PlainMiddleWindows45.windowSum N 62 63 ≤ (7616748765396619/1000000000000000000:ℝ)+758997741/w+263904270445/w^2 := by
  have hg : 0 ≤ rowGap 177 := by norm_num [rowGap,PlainRows45Values.gap_177,PlainGap45.S]
  have hm : windowMass 62 63 ≤ (30101233046237629161948601:ℝ)/2000000000000000000000000000 := by
    rw [show 62 = 63-1 by omega, mass_eq_oddBin 63 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_63 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 62 63 ≤ 37 := by
    rw [show 62 = 63-1 by omega, count_eq_oddBin 63 (by omega) (by omega), PlainFiniteMass76.count_63 165 (by omega)]
    norm_num
  exact PlainMiddleScaled45.row_window_bound_coeffs hlo hhi w hw hs (a:=62) (b:=63)
    (by omega) (by omega) 177 (by omega) hg (30101233046237629161948601/2000000000000000000000000000:ℝ) 37
    (7616748765396619/1000000000000000000:ℝ) 758997741 263904270445 hm hc
    (by norm_num [rowGap,PlainRows45Values.gap_177,PlainGap45.S])
    (by norm_num [rowGap,rowMass,rowMoment,PlainRows45Values.row_177,PlainRows45Values.gap_177,PlainGap45.S])
    (by norm_num [rowMass,PlainRows45Values.row_177])

theorem bound_63_64 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 61) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    PlainMiddleWindows45.windowSum N 63 64 ≤ (2178643890432217/250000000000000000:ℝ)+916952293/w+318770479855/w^2 := by
  have hg : 0 ≤ rowGap 176 := by norm_num [rowGap,PlainRows45Values.gap_176,PlainGap45.S]
  have hm : windowMass 63 64 ≤ (172088334417330193220954131:ℝ)/10000000000000000000000000000 := by
    rw [show 63 = 64-1 by omega, mass_eq_oddBin 64 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_64 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 63 64 ≤ 48 := by
    rw [show 63 = 64-1 by omega, count_eq_oddBin 64 (by omega) (by omega), PlainFiniteMass76.count_64 165 (by omega)]
    norm_num
  exact PlainMiddleScaled45.row_window_bound_coeffs hlo hhi w hw hs (a:=63) (b:=64)
    (by omega) (by omega) 176 (by omega) hg (172088334417330193220954131/10000000000000000000000000000:ℝ) 48
    (2178643890432217/250000000000000000:ℝ) 916952293 318770479855 hm hc
    (by norm_num [rowGap,PlainRows45Values.gap_176,PlainGap45.S])
    (by norm_num [rowGap,rowMass,rowMoment,PlainRows45Values.row_176,PlainRows45Values.gap_176,PlainGap45.S])
    (by norm_num [rowMass,PlainRows45Values.row_176])

theorem bound_64_65 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 61) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    PlainMiddleWindows45.windowSum N 64 65 ≤ (1868251938691641/250000000000000000:ℝ)+771973412/w+269634237199/w^2 := by
  have hg : 0 ≤ rowGap 174 := by norm_num [rowGap,PlainRows45Values.gap_174,PlainGap45.S]
  have hm : windowMass 64 65 ≤ (7368198641330887469702879:ℝ)/500000000000000000000000000 := by
    rw [show 64 = 65-1 by omega, mass_eq_oddBin 65 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_65 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 64 65 ≤ 47 := by
    rw [show 64 = 65-1 by omega, count_eq_oddBin 65 (by omega) (by omega), PlainFiniteMass76.count_65 165 (by omega)]
    norm_num
  exact PlainMiddleScaled45.row_window_bound_coeffs hlo hhi w hw hs (a:=64) (b:=65)
    (by omega) (by omega) 174 (by omega) hg (7368198641330887469702879/500000000000000000000000000:ℝ) 47
    (1868251938691641/250000000000000000:ℝ) 771973412 269634237199 hm hc
    (by norm_num [rowGap,PlainRows45Values.gap_174,PlainGap45.S])
    (by norm_num [rowGap,rowMass,rowMoment,PlainRows45Values.row_174,PlainRows45Values.gap_174,PlainGap45.S])
    (by norm_num [rowMass,PlainRows45Values.row_174])

theorem bound_65_66 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 61) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    PlainMiddleWindows45.windowSum N 65 66 ≤ (1937625835134941/250000000000000000:ℝ)+840392594/w+293476982286/w^2 := by
  have hg : 0 ≤ rowGap 173 := by norm_num [rowGap,PlainRows45Values.gap_173,PlainGap45.S]
  have hm : windowMass 65 66 ≤ (152722632773852496339836053:ℝ)/10000000000000000000000000000 := by
    rw [show 65 = 66-1 by omega, mass_eq_oddBin 66 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_66 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 65 66 ≤ 55 := by
    rw [show 65 = 66-1 by omega, count_eq_oddBin 66 (by omega) (by omega), PlainFiniteMass76.count_66 165 (by omega)]
    norm_num
  exact PlainMiddleScaled45.row_window_bound_coeffs hlo hhi w hw hs (a:=65) (b:=66)
    (by omega) (by omega) 173 (by omega) hg (152722632773852496339836053/10000000000000000000000000000:ℝ) 55
    (1937625835134941/250000000000000000:ℝ) 840392594 293476982286 hm hc
    (by norm_num [rowGap,PlainRows45Values.gap_173,PlainGap45.S])
    (by norm_num [rowGap,rowMass,rowMoment,PlainRows45Values.row_173,PlainRows45Values.gap_173,PlainGap45.S])
    (by norm_num [rowMass,PlainRows45Values.row_173])

theorem bound_66_67 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 61) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    PlainMiddleWindows45.windowSum N 66 67 ≤ (1901996286802989/250000000000000000:ℝ)+863991497/w+301687735586/w^2 := by
  have hg : 0 ≤ rowGap 172 := by norm_num [rowGap,PlainRows45Values.gap_172,PlainGap45.S]
  have hm : windowMass 66 67 ≤ (74896557780695110846895299:ℝ)/5000000000000000000000000000 := by
    rw [show 66 = 67-1 by omega, mass_eq_oddBin 67 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_67 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 66 67 ≤ 61 := by
    rw [show 66 = 67-1 by omega, count_eq_oddBin 67 (by omega) (by omega), PlainFiniteMass76.count_67 165 (by omega)]
    norm_num
  exact PlainMiddleScaled45.row_window_bound_coeffs hlo hhi w hw hs (a:=66) (b:=67)
    (by omega) (by omega) 172 (by omega) hg (74896557780695110846895299/5000000000000000000000000000:ℝ) 61
    (1901996286802989/250000000000000000:ℝ) 863991497 301687735586 hm hc
    (by norm_num [rowGap,PlainRows45Values.gap_172,PlainGap45.S])
    (by norm_num [rowGap,rowMass,rowMoment,PlainRows45Values.row_172,PlainRows45Values.gap_172,PlainGap45.S])
    (by norm_num [rowMass,PlainRows45Values.row_172])

theorem bound_67_68 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 61) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    PlainMiddleWindows45.windowSum N 67 68 ≤ (3527348147610733/500000000000000000:ℝ)+842143853/w+294013735452/w^2 := by
  have hg : 0 ≤ rowGap 171 := by norm_num [rowGap,PlainRows45Values.gap_171,PlainGap45.S]
  have hm : windowMass 67 68 ≤ (69392188151827727560821219:ℝ)/5000000000000000000000000000 := by
    rw [show 67 = 68-1 by omega, mass_eq_oddBin 68 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_68 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 67 68 ≤ 64 := by
    rw [show 67 = 68-1 by omega, count_eq_oddBin 68 (by omega) (by omega), PlainFiniteMass76.count_68 165 (by omega)]
    norm_num
  exact PlainMiddleScaled45.row_window_bound_coeffs hlo hhi w hw hs (a:=67) (b:=68)
    (by omega) (by omega) 171 (by omega) hg (69392188151827727560821219/5000000000000000000000000000:ℝ) 64
    (3527348147610733/500000000000000000:ℝ) 842143853 294013735452 hm hc
    (by norm_num [rowGap,PlainRows45Values.gap_171,PlainGap45.S])
    (by norm_num [rowGap,rowMass,rowMoment,PlainRows45Values.row_171,PlainRows45Values.gap_171,PlainGap45.S])
    (by norm_num [rowMass,PlainRows45Values.row_171])

theorem bound_68_69 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 61) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    PlainMiddleWindows45.windowSum N 68 69 ≤ (3843124072553153/500000000000000000:ℝ)+964305921/w+336621695207/w^2 := by
  have hg : 0 ≤ rowGap 170 := by norm_num [rowGap,PlainRows45Values.gap_170,PlainGap45.S]
  have hm : windowMass 68 69 ≤ (18884586099853830782423301:ℝ)/1250000000000000000000000000 := by
    rw [show 68 = 69-1 by omega, mass_eq_oddBin 69 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_69 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 68 69 ≤ 79 := by
    rw [show 68 = 69-1 by omega, count_eq_oddBin 69 (by omega) (by omega), PlainFiniteMass76.count_69 165 (by omega)]
    norm_num
  exact PlainMiddleScaled45.row_window_bound_coeffs hlo hhi w hw hs (a:=68) (b:=69)
    (by omega) (by omega) 170 (by omega) hg (18884586099853830782423301/1250000000000000000000000000:ℝ) 79
    (3843124072553153/500000000000000000:ℝ) 964305921 336621695207 hm hc
    (by norm_num [rowGap,PlainRows45Values.gap_170,PlainGap45.S])
    (by norm_num [rowGap,rowMass,rowMoment,PlainRows45Values.row_170,PlainRows45Values.gap_170,PlainGap45.S])
    (by norm_num [rowMass,PlainRows45Values.row_170])

end
end Section4.PlainMiddleRows45
