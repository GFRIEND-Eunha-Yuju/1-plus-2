import Section4.PlainMiddleScaled61
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
namespace Section4.PlainMiddleScaledRows61
open scoped BigOperators Classical
open PlainMiddleWindows PlainMiddleNumeric PlainMiddleSource PlainMiddleCertificate
open PlainPsiWindowRational PlainFoldTableCertificate
noncomputable section

/-- Frozen finite row k=192, same exact prime window. -/
theorem bound_44_45 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 61)
    (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    windowSum N 44 45 ≤ ((1429302273976949:ℝ)/125000000000000000)+278565699/w+(11/10)*91838690743/w^2 := by
  have hg : 0 ≤ rowGap 192 := by norm_num [rowGap,gap_192,PlainPrimeBins44.sourceScale]
  have hm : windowMass 44 45 ≤ (45562558572425331395168569:ℝ)/2000000000000000000000000000 := by
    rw [show 44 = 45-1 by omega, mass_eq_oddBin 45 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_45 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 44 45 ≤ 6 := by
    rw [show 44 = 45-1 by omega, count_eq_oddBin 45 (by omega) (by omega), PlainFiniteMass76.count_45 165 (by omega)]
    norm_num
  exact PlainMiddleScaled61.row_window_bound_coeffs hlo hhi w hw hs (a:=44) (b:=45)
    (by omega) (by omega) 192 (by omega) hg ((45562558572425331395168569:ℝ)/2000000000000000000000000000) 6
    ((1429302273976949:ℝ)/125000000000000000) 278565699 91838690743 hm hc
    (by norm_num [rowGap,gap_192,PlainPrimeBins44.sourceScale])
    (by norm_num [rowGap,rowMass,rowMoment,row_192,gap_192,PlainPrimeBins44.sourceScale])
    (by norm_num [rowMass,row_192])

/-- Frozen finite row k=191, same exact prime window. -/
theorem bound_45_46 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 61)
    (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    windowSum N 45 46 ≤ ((10161823437713653:ℝ)/1000000000000000000)+261907357/w+(11/10)*86318524234/w^2 := by
  have hg : 0 ≤ rowGap 191 := by norm_num [rowGap,gap_191,PlainPrimeBins44.sourceScale]
  have hm : windowMass 45 46 ≤ (202410939094055472958177791:ℝ)/10000000000000000000000000000 := by
    rw [show 45 = 46-1 by omega, mass_eq_oddBin 46 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_46 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 45 46 ≤ 6 := by
    rw [show 45 = 46-1 by omega, count_eq_oddBin 46 (by omega) (by omega), PlainFiniteMass76.count_46 165 (by omega)]
    norm_num
  exact PlainMiddleScaled61.row_window_bound_coeffs hlo hhi w hw hs (a:=45) (b:=46)
    (by omega) (by omega) 191 (by omega) hg ((202410939094055472958177791:ℝ)/10000000000000000000000000000) 6
    ((10161823437713653:ℝ)/1000000000000000000) 261907357 86318524234 hm hc
    (by norm_num [rowGap,gap_191,PlainPrimeBins44.sourceScale])
    (by norm_num [rowGap,rowMass,rowMoment,row_191,gap_191,PlainPrimeBins44.sourceScale])
    (by norm_num [rowMass,row_191])

/-- Frozen finite row k=190, same exact prime window. -/
theorem bound_46_47 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 61)
    (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    windowSum N 46 47 ≤ ((4463255599183273:ℝ)/500000000000000000)+244195658/w+(11/10)*80471763820/w^2 := by
  have hg : 0 ≤ rowGap 190 := by norm_num [rowGap,gap_190,PlainPrimeBins44.sourceScale]
  have hm : windowMass 46 47 ≤ (88878480941116713667257011:ℝ)/5000000000000000000000000000 := by
    rw [show 46 = 47-1 by omega, mass_eq_oddBin 47 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_47 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 46 47 ≤ 6 := by
    rw [show 46 = 47-1 by omega, count_eq_oddBin 47 (by omega) (by omega), PlainFiniteMass76.count_47 165 (by omega)]
    norm_num
  exact PlainMiddleScaled61.row_window_bound_coeffs hlo hhi w hw hs (a:=46) (b:=47)
    (by omega) (by omega) 190 (by omega) hg ((88878480941116713667257011:ℝ)/5000000000000000000000000000) 6
    ((4463255599183273:ℝ)/500000000000000000) 244195658 80471763820 hm hc
    (by norm_num [rowGap,gap_190,PlainPrimeBins44.sourceScale])
    (by norm_num [rowGap,rowMass,rowMoment,row_190,gap_190,PlainPrimeBins44.sourceScale])
    (by norm_num [rowMass,row_190])

/-- Frozen finite row k=189, same exact prime window. -/
theorem bound_47_48 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 61)
    (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    windowSum N 47 48 ≤ ((1323583752628531:ℝ)/125000000000000000)+303474818/w+(11/10)*99996554892/w^2 := by
  have hg : 0 ≤ rowGap 189 := by norm_num [rowGap,gap_189,PlainPrimeBins44.sourceScale]
  have hm : windowMass 47 48 ≤ (210795843750591530765821679:ℝ)/10000000000000000000000000000 := by
    rw [show 47 = 48-1 by omega, mass_eq_oddBin 48 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_48 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 47 48 ≤ 8 := by
    rw [show 47 = 48-1 by omega, count_eq_oddBin 48 (by omega) (by omega), PlainFiniteMass76.count_48 165 (by omega)]
    norm_num
  exact PlainMiddleScaled61.row_window_bound_coeffs hlo hhi w hw hs (a:=47) (b:=48)
    (by omega) (by omega) 189 (by omega) hg ((210795843750591530765821679:ℝ)/10000000000000000000000000000) 8
    ((1323583752628531:ℝ)/125000000000000000) 303474818 99996554892 hm hc
    (by norm_num [rowGap,gap_189,PlainPrimeBins44.sourceScale])
    (by norm_num [rowGap,rowMass,rowMoment,row_189,gap_189,PlainPrimeBins44.sourceScale])
    (by norm_num [rowMass,row_189])

/-- Frozen finite row k=188, same exact prime window. -/
theorem bound_48_49 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 61)
    (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    windowSum N 48 49 ≤ ((418754893999413:ℝ)/40000000000000000)+320862197/w+(11/10)*105688557815/w^2 := by
  have hg : 0 ≤ rowGap 188 := by norm_num [rowGap,gap_188,PlainPrimeBins44.sourceScale]
  have hm : windowMass 48 49 ≤ (104176736279544183108351857:ℝ)/5000000000000000000000000000 := by
    rw [show 48 = 49-1 by omega, mass_eq_oddBin 49 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_49 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 48 49 ≤ 9 := by
    rw [show 48 = 49-1 by omega, count_eq_oddBin 49 (by omega) (by omega), PlainFiniteMass76.count_49 165 (by omega)]
    norm_num
  exact PlainMiddleScaled61.row_window_bound_coeffs hlo hhi w hw hs (a:=48) (b:=49)
    (by omega) (by omega) 188 (by omega) hg ((104176736279544183108351857:ℝ)/5000000000000000000000000000) 9
    ((418754893999413:ℝ)/40000000000000000) 320862197 105688557815 hm hc
    (by norm_num [rowGap,gap_188,PlainPrimeBins44.sourceScale])
    (by norm_num [rowGap,rowMass,rowMoment,row_188,gap_188,PlainPrimeBins44.sourceScale])
    (by norm_num [rowMass,row_188])

/-- Frozen finite row k=187, same exact prime window. -/
theorem bound_49_50 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 61)
    (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    windowSum N 49 50 ≤ ((4685233583105911:ℝ)/500000000000000000)+299155616/w+(11/10)*98524152379/w^2 := by
  have hg : 0 ≤ rowGap 187 := by norm_num [rowGap,gap_187,PlainPrimeBins44.sourceScale]
  have hm : windowMass 49 50 ≤ (37286771194506689304718447:ℝ)/2000000000000000000000000000 := by
    rw [show 49 = 50-1 by omega, mass_eq_oddBin 50 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_50 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 49 50 ≤ 9 := by
    rw [show 49 = 50-1 by omega, count_eq_oddBin 50 (by omega) (by omega), PlainFiniteMass76.count_50 165 (by omega)]
    norm_num
  exact PlainMiddleScaled61.row_window_bound_coeffs hlo hhi w hw hs (a:=49) (b:=50)
    (by omega) (by omega) 187 (by omega) hg ((37286771194506689304718447:ℝ)/2000000000000000000000000000) 9
    ((4685233583105911:ℝ)/500000000000000000) 299155616 98524152379 hm hc
    (by norm_num [rowGap,gap_187,PlainPrimeBins44.sourceScale])
    (by norm_num [rowGap,rowMass,rowMoment,row_187,gap_187,PlainPrimeBins44.sourceScale])
    (by norm_num [rowMass,row_187])

/-- Frozen finite row k=186, same exact prime window. -/
theorem bound_50_51 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 61)
    (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    windowSum N 50 51 ≤ ((8221120321346857:ℝ)/1000000000000000000)+278448092/w+(11/10)*91697466434/w^2 := by
  have hg : 0 ≤ rowGap 186 := by norm_num [rowGap,gap_186,PlainPrimeBins44.sourceScale]
  have hm : windowMass 50 51 ≤ (40877801141700859199594019:ℝ)/2500000000000000000000000000 := by
    rw [show 50 = 51-1 by omega, mass_eq_oddBin 51 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_51 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 50 51 ≤ 9 := by
    rw [show 50 = 51-1 by omega, count_eq_oddBin 51 (by omega) (by omega), PlainFiniteMass76.count_51 165 (by omega)]
    norm_num
  exact PlainMiddleScaled61.row_window_bound_coeffs hlo hhi w hw hs (a:=50) (b:=51)
    (by omega) (by omega) 186 (by omega) hg ((40877801141700859199594019:ℝ)/2500000000000000000000000000) 9
    ((8221120321346857:ℝ)/1000000000000000000) 278448092 91697466434 hm hc
    (by norm_num [rowGap,gap_186,PlainPrimeBins44.sourceScale])
    (by norm_num [rowGap,rowMass,rowMoment,row_186,gap_186,PlainPrimeBins44.sourceScale])
    (by norm_num [rowMass,row_186])

/-- Frozen finite row k=185, same exact prime window. -/
theorem bound_51_52 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 61)
    (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    windowSum N 51 52 ≤ ((3028320538331641:ℝ)/250000000000000000)+434748002/w+(11/10)*143130668425/w^2 := by
  have hg : 0 ≤ rowGap 185 := by norm_num [rowGap,gap_185,PlainPrimeBins44.sourceScale]
  have hm : windowMass 51 52 ≤ (15052690708124362371312433:ℝ)/625000000000000000000000000 := by
    rw [show 51 = 52-1 by omega, mass_eq_oddBin 52 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_52 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 51 52 ≤ 15 := by
    rw [show 51 = 52-1 by omega, count_eq_oddBin 52 (by omega) (by omega), PlainFiniteMass76.count_52 165 (by omega)]
    norm_num
  exact PlainMiddleScaled61.row_window_bound_coeffs hlo hhi w hw hs (a:=51) (b:=52)
    (by omega) (by omega) 185 (by omega) hg ((15052690708124362371312433:ℝ)/625000000000000000000000000) 15
    ((3028320538331641:ℝ)/250000000000000000) 434748002 143130668425 hm hc
    (by norm_num [rowGap,gap_185,PlainPrimeBins44.sourceScale])
    (by norm_num [rowGap,rowMass,rowMoment,row_185,gap_185,PlainPrimeBins44.sourceScale])
    (by norm_num [rowMass,row_185])

/-- Frozen finite row k=184, same exact prime window. -/
theorem bound_52_53 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 61)
    (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    windowSum N 52 53 ≤ ((2125309620874741:ℝ)/250000000000000000)+323538860/w+(11/10)*106509326449/w^2 := by
  have hg : 0 ≤ rowGap 184 := by norm_num [rowGap,gap_184,PlainPrimeBins44.sourceScale]
  have hm : windowMass 52 53 ≤ (168962811335824959887451047:ℝ)/10000000000000000000000000000 := by
    rw [show 52 = 53-1 by omega, mass_eq_oddBin 53 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_53 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 52 53 ≤ 12 := by
    rw [show 52 = 53-1 by omega, count_eq_oddBin 53 (by omega) (by omega), PlainFiniteMass76.count_53 165 (by omega)]
    norm_num
  exact PlainMiddleScaled61.row_window_bound_coeffs hlo hhi w hw hs (a:=52) (b:=53)
    (by omega) (by omega) 184 (by omega) hg ((168962811335824959887451047:ℝ)/10000000000000000000000000000) 12
    ((2125309620874741:ℝ)/250000000000000000) 323538860 106509326449 hm hc
    (by norm_num [rowGap,gap_184,PlainPrimeBins44.sourceScale])
    (by norm_num [rowGap,rowMass,rowMoment,row_184,gap_184,PlainPrimeBins44.sourceScale])
    (by norm_num [rowMass,row_184])

/-- Frozen finite row k=183, same exact prime window. -/
theorem bound_53_54 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 61)
    (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    windowSum N 53 54 ≤ ((8787345479133217:ℝ)/1000000000000000000)+351609060/w+(11/10)*115737385176/w^2 := by
  have hg : 0 ≤ rowGap 183 := by norm_num [rowGap,gap_183,PlainPrimeBins44.sourceScale]
  have hm : windowMass 53 54 ≤ (174581653905581023613540729:ℝ)/10000000000000000000000000000 := by
    rw [show 53 = 54-1 by omega, mass_eq_oddBin 54 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_54 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 53 54 ≤ 14 := by
    rw [show 53 = 54-1 by omega, count_eq_oddBin 54 (by omega) (by omega), PlainFiniteMass76.count_54 165 (by omega)]
    norm_num
  exact PlainMiddleScaled61.row_window_bound_coeffs hlo hhi w hw hs (a:=53) (b:=54)
    (by omega) (by omega) 183 (by omega) hg ((174581653905581023613540729:ℝ)/10000000000000000000000000000) 14
    ((8787345479133217:ℝ)/1000000000000000000) 351609060 115737385176 hm hc
    (by norm_num [rowGap,gap_183,PlainPrimeBins44.sourceScale])
    (by norm_num [rowGap,rowMass,rowMoment,row_183,gap_183,PlainPrimeBins44.sourceScale])
    (by norm_num [rowMass,row_183])

/-- Frozen finite row k=182, same exact prime window. -/
theorem bound_54_55 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 61)
    (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    windowSum N 54 55 ≤ ((890165301322641:ℝ)/100000000000000000)+377359525/w+(11/10)*124168564640/w^2 := by
  have hg : 0 ≤ rowGap 182 := by norm_num [rowGap,gap_182,PlainPrimeBins44.sourceScale]
  have hm : windowMass 54 55 ≤ (35357318573591252678367669:ℝ)/2000000000000000000000000000 := by
    rw [show 54 = 55-1 by omega, mass_eq_oddBin 55 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_55 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 54 55 ≤ 16 := by
    rw [show 54 = 55-1 by omega, count_eq_oddBin 55 (by omega) (by omega), PlainFiniteMass76.count_55 165 (by omega)]
    norm_num
  exact PlainMiddleScaled61.row_window_bound_coeffs hlo hhi w hw hs (a:=54) (b:=55)
    (by omega) (by omega) 182 (by omega) hg ((35357318573591252678367669:ℝ)/2000000000000000000000000000) 16
    ((890165301322641:ℝ)/100000000000000000) 377359525 124168564640 hm hc
    (by norm_num [rowGap,gap_182,PlainPrimeBins44.sourceScale])
    (by norm_num [rowGap,rowMass,rowMoment,row_182,gap_182,PlainPrimeBins44.sourceScale])
    (by norm_num [rowMass,row_182])

/-- Frozen finite row k=180, same exact prime window. -/
theorem bound_55_56 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 61)
    (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    windowSum N 55 56 ≤ ((9784925806104057:ℝ)/1000000000000000000)+407884417/w+(11/10)*134856080993/w^2 := by
  have hg : 0 ≤ rowGap 180 := by norm_num [rowGap,gap_180,PlainPrimeBins44.sourceScale]
  have hm : windowMass 55 56 ≤ (194160556433195626833077609:ℝ)/10000000000000000000000000000 := by
    rw [show 55 = 56-1 by omega, mass_eq_oddBin 56 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_56 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 55 56 ≤ 20 := by
    rw [show 55 = 56-1 by omega, count_eq_oddBin 56 (by omega) (by omega), PlainFiniteMass76.count_56 165 (by omega)]
    norm_num
  exact PlainMiddleScaled61.row_window_bound_coeffs hlo hhi w hw hs (a:=55) (b:=56)
    (by omega) (by omega) 180 (by omega) hg ((194160556433195626833077609:ℝ)/10000000000000000000000000000) 20
    ((9784925806104057:ℝ)/1000000000000000000) 407884417 134856080993 hm hc
    (by norm_num [rowGap,gap_180,PlainPrimeBins44.sourceScale])
    (by norm_num [rowGap,rowMass,rowMoment,row_180,gap_180,PlainPrimeBins44.sourceScale])
    (by norm_num [rowMass,row_180])

end
end Section4.PlainMiddleScaledRows61
