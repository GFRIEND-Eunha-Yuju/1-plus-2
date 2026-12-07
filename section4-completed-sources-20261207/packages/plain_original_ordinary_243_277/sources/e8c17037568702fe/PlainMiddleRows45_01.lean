import Section4.PlainRows45Values
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
namespace Section4.PlainMiddleRows45
open scoped BigOperators Classical
open PlainMiddleWindows PlainMiddleSource45 PlainMiddleNumeric45 PlainMiddleCertificate
open PlainPsiWindowRational PlainFoldTableCertificate PlainRows45Values
noncomputable section
theorem bound_45_46 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 61) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    PlainMiddleWindows45.windowSum N 45 46 ≤ (10164611889449827/1000000000000000000:ℝ)+443086796/w+153709235452/w^2 := by
  have hg : 0 ≤ rowGap 195 := by norm_num [rowGap,PlainRows45Values.gap_195,PlainGap45.S]
  have hm : windowMass 45 46 ≤ (202410939094055472958177791:ℝ)/10000000000000000000000000000 := by
    rw [show 45 = 46-1 by omega, mass_eq_oddBin 46 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_46 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 45 46 ≤ 6 := by
    rw [show 45 = 46-1 by omega, count_eq_oddBin 46 (by omega) (by omega), PlainFiniteMass76.count_46 165 (by omega)]
    norm_num
  exact PlainMiddleScaled45.row_window_bound_coeffs hlo hhi w hw hs (a:=45) (b:=46)
    (by omega) (by omega) 195 (by omega) hg (202410939094055472958177791/10000000000000000000000000000:ℝ) 6
    (10164611889449827/1000000000000000000:ℝ) 443086796 153709235452 hm hc
    (by norm_num [rowGap,PlainRows45Values.gap_195,PlainGap45.S])
    (by norm_num [rowGap,rowMass,rowMoment,PlainRows45Values.row_195,PlainRows45Values.gap_195,PlainGap45.S])
    (by norm_num [rowMass,PlainRows45Values.row_195])

theorem bound_46_47 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 61) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    PlainMiddleWindows45.windowSum N 46 47 ≤ (2232896690062413/250000000000000000:ℝ)+382892144/w+133460674966/w^2 := by
  have hg : 0 ≤ rowGap 193 := by norm_num [rowGap,PlainRows45Values.gap_193,PlainGap45.S]
  have hm : windowMass 46 47 ≤ (88878480941116713667257011:ℝ)/5000000000000000000000000000 := by
    rw [show 46 = 47-1 by omega, mass_eq_oddBin 47 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_47 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 46 47 ≤ 6 := by
    rw [show 46 = 47-1 by omega, count_eq_oddBin 47 (by omega) (by omega), PlainFiniteMass76.count_47 165 (by omega)]
    norm_num
  exact PlainMiddleScaled45.row_window_bound_coeffs hlo hhi w hw hs (a:=46) (b:=47)
    (by omega) (by omega) 193 (by omega) hg (88878480941116713667257011/5000000000000000000000000000:ℝ) 6
    (2232896690062413/250000000000000000:ℝ) 382892144 133460674966 hm hc
    (by norm_num [rowGap,PlainRows45Values.gap_193,PlainGap45.S])
    (by norm_num [rowGap,rowMass,rowMoment,PlainRows45Values.row_193,PlainRows45Values.gap_193,PlainGap45.S])
    (by norm_num [rowMass,PlainRows45Values.row_193])

theorem bound_47_48 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 61) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    PlainMiddleWindows45.windowSum N 47 48 ≤ (5295830180777339/500000000000000000:ℝ)+513073785/w+177947566622/w^2 := by
  have hg : 0 ≤ rowGap 193 := by norm_num [rowGap,PlainRows45Values.gap_193,PlainGap45.S]
  have hm : windowMass 47 48 ≤ (210795843750591530765821679:ℝ)/10000000000000000000000000000 := by
    rw [show 47 = 48-1 by omega, mass_eq_oddBin 48 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_48 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 47 48 ≤ 8 := by
    rw [show 47 = 48-1 by omega, count_eq_oddBin 48 (by omega) (by omega), PlainFiniteMass76.count_48 165 (by omega)]
    norm_num
  exact PlainMiddleScaled45.row_window_bound_coeffs hlo hhi w hw hs (a:=47) (b:=48)
    (by omega) (by omega) 193 (by omega) hg (210795843750591530765821679/10000000000000000000000000000:ℝ) 8
    (5295830180777339/500000000000000000:ℝ) 513073785 177947566622 hm hc
    (by norm_num [rowGap,PlainRows45Values.gap_193,PlainGap45.S])
    (by norm_num [rowGap,rowMass,rowMoment,PlainRows45Values.row_193,PlainRows45Values.gap_193,PlainGap45.S])
    (by norm_num [rowMass,PlainRows45Values.row_193])

theorem bound_48_49 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 61) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    PlainMiddleWindows45.windowSum N 48 49 ≤ (1309417265622957/125000000000000000:ℝ)+501039188/w+174572538784/w^2 := by
  have hg : 0 ≤ rowGap 191 := by norm_num [rowGap,PlainRows45Values.gap_191,PlainGap45.S]
  have hm : windowMass 48 49 ≤ (104176736279544183108351857:ℝ)/5000000000000000000000000000 := by
    rw [show 48 = 49-1 by omega, mass_eq_oddBin 49 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_49 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 48 49 ≤ 9 := by
    rw [show 48 = 49-1 by omega, count_eq_oddBin 49 (by omega) (by omega), PlainFiniteMass76.count_49 165 (by omega)]
    norm_num
  exact PlainMiddleScaled45.row_window_bound_coeffs hlo hhi w hw hs (a:=48) (b:=49)
    (by omega) (by omega) 191 (by omega) hg (104176736279544183108351857/5000000000000000000000000000:ℝ) 9
    (1309417265622957/125000000000000000:ℝ) 501039188 174572538784 hm hc
    (by norm_num [rowGap,PlainRows45Values.gap_191,PlainGap45.S])
    (by norm_num [rowGap,rowMass,rowMoment,PlainRows45Values.row_191,PlainRows45Values.gap_191,PlainGap45.S])
    (by norm_num [rowMass,PlainRows45Values.row_191])

theorem bound_49_50 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 61) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    PlainMiddleWindows45.windowSum N 49 50 ≤ (9376489973721779/1000000000000000000:ℝ)+466376783/w+162476012831/w^2 := by
  have hg : 0 ≤ rowGap 190 := by norm_num [rowGap,PlainRows45Values.gap_190,PlainGap45.S]
  have hm : windowMass 49 50 ≤ (37286771194506689304718447:ℝ)/2000000000000000000000000000 := by
    rw [show 49 = 50-1 by omega, mass_eq_oddBin 50 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_50 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 49 50 ≤ 9 := by
    rw [show 49 = 50-1 by omega, count_eq_oddBin 50 (by omega) (by omega), PlainFiniteMass76.count_50 165 (by omega)]
    norm_num
  exact PlainMiddleScaled45.row_window_bound_coeffs hlo hhi w hw hs (a:=49) (b:=50)
    (by omega) (by omega) 190 (by omega) hg (37286771194506689304718447/2000000000000000000000000000:ℝ) 9
    (9376489973721779/1000000000000000000:ℝ) 466376783 162476012831 hm hc
    (by norm_num [rowGap,PlainRows45Values.gap_190,PlainGap45.S])
    (by norm_num [rowGap,rowMass,rowMoment,PlainRows45Values.row_190,PlainRows45Values.gap_190,PlainGap45.S])
    (by norm_num [rowMass,PlainRows45Values.row_190])

theorem bound_50_51 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 61) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    PlainMiddleWindows45.windowSum N 50 51 ≤ (329059162502767/40000000000000000:ℝ)+435418684/w+151658908867/w^2 := by
  have hg : 0 ≤ rowGap 189 := by norm_num [rowGap,PlainRows45Values.gap_189,PlainGap45.S]
  have hm : windowMass 50 51 ≤ (40877801141700859199594019:ℝ)/2500000000000000000000000000 := by
    rw [show 50 = 51-1 by omega, mass_eq_oddBin 51 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_51 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 50 51 ≤ 9 := by
    rw [show 50 = 51-1 by omega, count_eq_oddBin 51 (by omega) (by omega), PlainFiniteMass76.count_51 165 (by omega)]
    norm_num
  exact PlainMiddleScaled45.row_window_bound_coeffs hlo hhi w hw hs (a:=50) (b:=51)
    (by omega) (by omega) 189 (by omega) hg (40877801141700859199594019/2500000000000000000000000000:ℝ) 9
    (329059162502767/40000000000000000:ℝ) 435418684 151658908867 hm hc
    (by norm_num [rowGap,PlainRows45Values.gap_189,PlainGap45.S])
    (by norm_num [rowGap,rowMass,rowMoment,PlainRows45Values.row_189,PlainRows45Values.gap_189,PlainGap45.S])
    (by norm_num [rowMass,PlainRows45Values.row_189])

theorem bound_51_52 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 61) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    PlainMiddleWindows45.windowSum N 51 52 ≤ (12121603754876593/1000000000000000000:ℝ)+677015654/w+235766193019/w^2 := by
  have hg : 0 ≤ rowGap 188 := by norm_num [rowGap,PlainRows45Values.gap_188,PlainGap45.S]
  have hm : windowMass 51 52 ≤ (15052690708124362371312433:ℝ)/625000000000000000000000000 := by
    rw [show 51 = 52-1 by omega, mass_eq_oddBin 52 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_52 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 51 52 ≤ 15 := by
    rw [show 51 = 52-1 by omega, count_eq_oddBin 52 (by omega) (by omega), PlainFiniteMass76.count_52 165 (by omega)]
    norm_num
  exact PlainMiddleScaled45.row_window_bound_coeffs hlo hhi w hw hs (a:=51) (b:=52)
    (by omega) (by omega) 188 (by omega) hg (15052690708124362371312433/625000000000000000000000000:ℝ) 15
    (12121603754876593/1000000000000000000:ℝ) 677015654 235766193019 hm hc
    (by norm_num [rowGap,PlainRows45Values.gap_188,PlainGap45.S])
    (by norm_num [rowGap,rowMass,rowMoment,PlainRows45Values.row_188,PlainRows45Values.gap_188,PlainGap45.S])
    (by norm_num [rowMass,PlainRows45Values.row_188])

theorem bound_52_53 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 61) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    PlainMiddleWindows45.windowSum N 52 53 ≤ (170144940160273/20000000000000000:ℝ)+503871919/w+175448443400/w^2 := by
  have hg : 0 ≤ rowGap 187 := by norm_num [rowGap,PlainRows45Values.gap_187,PlainGap45.S]
  have hm : windowMass 52 53 ≤ (168962811335824959887451047:ℝ)/10000000000000000000000000000 := by
    rw [show 52 = 53-1 by omega, mass_eq_oddBin 53 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_53 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 52 53 ≤ 12 := by
    rw [show 52 = 53-1 by omega, count_eq_oddBin 53 (by omega) (by omega), PlainFiniteMass76.count_53 165 (by omega)]
    norm_num
  exact PlainMiddleScaled45.row_window_bound_coeffs hlo hhi w hw hs (a:=52) (b:=53)
    (by omega) (by omega) 187 (by omega) hg (168962811335824959887451047/10000000000000000000000000000:ℝ) 12
    (170144940160273/20000000000000000:ℝ) 503871919 175448443400 hm hc
    (by norm_num [rowGap,PlainRows45Values.gap_187,PlainGap45.S])
    (by norm_num [rowGap,rowMass,rowMoment,PlainRows45Values.row_187,PlainRows45Values.gap_187,PlainGap45.S])
    (by norm_num [rowMass,PlainRows45Values.row_187])

theorem bound_53_54 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 61) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    PlainMiddleWindows45.windowSum N 53 54 ≤ (4396914739937899/500000000000000000:ℝ)+546789017/w+190372385017/w^2 := by
  have hg : 0 ≤ rowGap 186 := by norm_num [rowGap,PlainRows45Values.gap_186,PlainGap45.S]
  have hm : windowMass 53 54 ≤ (174581653905581023613540729:ℝ)/10000000000000000000000000000 := by
    rw [show 53 = 54-1 by omega, mass_eq_oddBin 54 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_54 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 53 54 ≤ 14 := by
    rw [show 53 = 54-1 by omega, count_eq_oddBin 54 (by omega) (by omega), PlainFiniteMass76.count_54 165 (by omega)]
    norm_num
  exact PlainMiddleScaled45.row_window_bound_coeffs hlo hhi w hw hs (a:=53) (b:=54)
    (by omega) (by omega) 186 (by omega) hg (174581653905581023613540729/10000000000000000000000000000:ℝ) 14
    (4396914739937899/500000000000000000:ℝ) 546789017 190372385017 hm hc
    (by norm_num [rowGap,PlainRows45Values.gap_186,PlainGap45.S])
    (by norm_num [rowGap,rowMass,rowMoment,PlainRows45Values.row_186,PlainRows45Values.gap_186,PlainGap45.S])
    (by norm_num [rowMass,PlainRows45Values.row_186])

theorem bound_54_55 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 61) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    PlainMiddleWindows45.windowSum N 54 55 ≤ (8908688080906543/1000000000000000000:ℝ)+582475156/w+202763721645/w^2 := by
  have hg : 0 ≤ rowGap 185 := by norm_num [rowGap,PlainRows45Values.gap_185,PlainGap45.S]
  have hm : windowMass 54 55 ≤ (35357318573591252678367669:ℝ)/2000000000000000000000000000 := by
    rw [show 54 = 55-1 by omega, mass_eq_oddBin 55 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_55 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 54 55 ≤ 16 := by
    rw [show 54 = 55-1 by omega, count_eq_oddBin 55 (by omega) (by omega), PlainFiniteMass76.count_55 165 (by omega)]
    norm_num
  exact PlainMiddleScaled45.row_window_bound_coeffs hlo hhi w hw hs (a:=54) (b:=55)
    (by omega) (by omega) 185 (by omega) hg (35357318573591252678367669/2000000000000000000000000000:ℝ) 16
    (8908688080906543/1000000000000000000:ℝ) 582475156 202763721645 hm hc
    (by norm_num [rowGap,PlainRows45Values.gap_185,PlainGap45.S])
    (by norm_num [rowGap,rowMass,rowMoment,PlainRows45Values.row_185,PlainRows45Values.gap_185,PlainGap45.S])
    (by norm_num [rowMass,PlainRows45Values.row_185])

theorem bound_55_56 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 61) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    PlainMiddleWindows45.windowSum N 55 56 ≤ (9788629637872463/1000000000000000000:ℝ)+677864691/w+235933157463/w^2 := by
  have hg : 0 ≤ rowGap 184 := by norm_num [rowGap,PlainRows45Values.gap_184,PlainGap45.S]
  have hm : windowMass 55 56 ≤ (194160556433195626833077609:ℝ)/10000000000000000000000000000 := by
    rw [show 55 = 56-1 by omega, mass_eq_oddBin 56 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_56 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 55 56 ≤ 20 := by
    rw [show 55 = 56-1 by omega, count_eq_oddBin 56 (by omega) (by omega), PlainFiniteMass76.count_56 165 (by omega)]
    norm_num
  exact PlainMiddleScaled45.row_window_bound_coeffs hlo hhi w hw hs (a:=55) (b:=56)
    (by omega) (by omega) 184 (by omega) hg (194160556433195626833077609/10000000000000000000000000000:ℝ) 20
    (9788629637872463/1000000000000000000:ℝ) 677864691 235933157463 hm hc
    (by norm_num [rowGap,PlainRows45Values.gap_184,PlainGap45.S])
    (by norm_num [rowGap,rowMass,rowMoment,PlainRows45Values.row_184,PlainRows45Values.gap_184,PlainGap45.S])
    (by norm_num [rowMass,PlainRows45Values.row_184])

theorem bound_56_57 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 61) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    PlainMiddleWindows45.windowSum N 56 57 ≤ (4316081320984923/500000000000000000:ℝ)+632232106/w+220007531855/w^2 := by
  have hg : 0 ≤ rowGap 183 := by norm_num [rowGap,PlainRows45Values.gap_183,PlainGap45.S]
  have hm : windowMass 56 57 ≤ (34228404601797476574575129:ℝ)/2000000000000000000000000000 := by
    rw [show 56 = 57-1 by omega, mass_eq_oddBin 57 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_57 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 56 57 ≤ 20 := by
    rw [show 56 = 57-1 by omega, count_eq_oddBin 57 (by omega) (by omega), PlainFiniteMass76.count_57 165 (by omega)]
    norm_num
  exact PlainMiddleScaled45.row_window_bound_coeffs hlo hhi w hw hs (a:=56) (b:=57)
    (by omega) (by omega) 183 (by omega) hg (34228404601797476574575129/2000000000000000000000000000:ℝ) 20
    (4316081320984923/500000000000000000:ℝ) 632232106 220007531855 hm hc
    (by norm_num [rowGap,PlainRows45Values.gap_183,PlainGap45.S])
    (by norm_num [rowGap,rowMass,rowMoment,PlainRows45Values.row_183,PlainRows45Values.gap_183,PlainGap45.S])
    (by norm_num [rowMass,PlainRows45Values.row_183])

end
end Section4.PlainMiddleRows45
