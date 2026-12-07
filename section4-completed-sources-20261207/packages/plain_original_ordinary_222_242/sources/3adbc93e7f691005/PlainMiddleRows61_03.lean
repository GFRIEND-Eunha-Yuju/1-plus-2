import Section4.PlainMiddleRows61_02
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
namespace Section4.PlainMiddleScaledRows61
open scoped BigOperators Classical
open PlainMiddleWindows PlainMiddleNumeric PlainMiddleSource PlainMiddleCertificate
open PlainPsiWindowRational PlainFoldTableCertificate
noncomputable section

/-- Frozen finite row k=167, same exact prime window. -/
theorem bound_68_69 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 61)
    (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    windowSum N 68 69 ≤ ((3838161723042997:ℝ)/500000000000000000)+636705117/w+(11/10)*210067450242/w^2 := by
  have hg : 0 ≤ rowGap 167 := by norm_num [rowGap,gap_167,PlainPrimeBins44.sourceScale]
  have hm : windowMass 68 69 ≤ (18884586099853830782423301:ℝ)/1250000000000000000000000000 := by
    rw [show 68 = 69-1 by omega, mass_eq_oddBin 69 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_69 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 68 69 ≤ 79 := by
    rw [show 68 = 69-1 by omega, count_eq_oddBin 69 (by omega) (by omega), PlainFiniteMass76.count_69 165 (by omega)]
    norm_num
  exact PlainMiddleScaled61.row_window_bound_coeffs hlo hhi w hw hs (a:=68) (b:=69)
    (by omega) (by omega) 167 (by omega) hg ((18884586099853830782423301:ℝ)/1250000000000000000000000000) 79
    ((3838161723042997:ℝ)/500000000000000000) 636705117 210067450242 hm hc
    (by norm_num [rowGap,gap_167,PlainPrimeBins44.sourceScale])
    (by norm_num [rowGap,rowMass,rowMoment,row_167,gap_167,PlainPrimeBins44.sourceScale])
    (by norm_num [rowMass,row_167])

/-- Frozen finite row k=166, same exact prime window. -/
theorem bound_69_70 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 61)
    (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    windowSum N 69 70 ≤ ((728559472339643:ℝ)/100000000000000000)+634438150/w+(11/10)*209310093180/w^2 := by
  have hg : 0 ≤ rowGap 166 := by norm_num [rowGap,gap_166,PlainPrimeBins44.sourceScale]
  have hm : windowMass 69 70 ≤ (14325799204016254381708071:ℝ)/1000000000000000000000000000 := by
    rw [show 69 = 70-1 by omega, mass_eq_oddBin 70 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_70 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 69 70 ≤ 85 := by
    rw [show 69 = 70-1 by omega, count_eq_oddBin 70 (by omega) (by omega), PlainFiniteMass76.count_70 165 (by omega)]
    norm_num
  exact PlainMiddleScaled61.row_window_bound_coeffs hlo hhi w hw hs (a:=69) (b:=70)
    (by omega) (by omega) 166 (by omega) hg ((14325799204016254381708071:ℝ)/1000000000000000000000000000) 85
    ((728559472339643:ℝ)/100000000000000000) 634438150 209310093180 hm hc
    (by norm_num [rowGap,gap_166,PlainPrimeBins44.sourceScale])
    (by norm_num [rowGap,rowMass,rowMoment,row_166,gap_166,PlainPrimeBins44.sourceScale])
    (by norm_num [rowMass,row_166])

/-- Frozen finite row k=165, same exact prime window. -/
theorem bound_70_71 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 61)
    (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    windowSum N 70 71 ≤ ((445534248322461:ℝ)/62500000000000000)+651472877/w+(11/10)*214907654830/w^2 := by
  have hg : 0 ≤ rowGap 165 := by norm_num [rowGap,gap_165,PlainPrimeBins44.sourceScale]
  have hm : windowMass 70 71 ≤ (875255104977173603420677:ℝ)/62500000000000000000000000 := by
    rw [show 70 = 71-1 by omega, mass_eq_oddBin 71 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_71 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 70 71 ≤ 94 := by
    rw [show 70 = 71-1 by omega, count_eq_oddBin 71 (by omega) (by omega), PlainFiniteMass76.count_71 165 (by omega)]
    norm_num
  exact PlainMiddleScaled61.row_window_bound_coeffs hlo hhi w hw hs (a:=70) (b:=71)
    (by omega) (by omega) 165 (by omega) hg ((875255104977173603420677:ℝ)/62500000000000000000000000) 94
    ((445534248322461:ℝ)/62500000000000000) 651472877 214907654830 hm hc
    (by norm_num [rowGap,gap_165,PlainPrimeBins44.sourceScale])
    (by norm_num [rowGap,rowMass,rowMoment,row_165,gap_165,PlainPrimeBins44.sourceScale])
    (by norm_num [rowMass,row_165])

/-- Frozen finite row k=164, same exact prime window. -/
theorem bound_71_72 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 61)
    (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    windowSum N 71 72 ≤ ((702399341331397:ℝ)/100000000000000000)+678039670/w+(11/10)*223605728422/w^2 := by
  have hg : 0 ≤ rowGap 164 := by norm_num [rowGap,gap_164,PlainPrimeBins44.sourceScale]
  have hm : windowMass 71 72 ≤ (27571337410785399302720961:ℝ)/2000000000000000000000000000 := by
    rw [show 71 = 72-1 by omega, mass_eq_oddBin 72 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_72 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 71 72 ≤ 105 := by
    rw [show 71 = 72-1 by omega, count_eq_oddBin 72 (by omega) (by omega), PlainFiniteMass76.count_72 165 (by omega)]
    norm_num
  exact PlainMiddleScaled61.row_window_bound_coeffs hlo hhi w hw hs (a:=71) (b:=72)
    (by omega) (by omega) 164 (by omega) hg ((27571337410785399302720961:ℝ)/2000000000000000000000000000) 105
    ((702399341331397:ℝ)/100000000000000000) 678039670 223605728422 hm hc
    (by norm_num [rowGap,gap_164,PlainPrimeBins44.sourceScale])
    (by norm_num [rowGap,rowMass,rowMoment,row_164,gap_164,PlainPrimeBins44.sourceScale])
    (by norm_num [rowMass,row_164])

/-- Frozen finite row k=163, same exact prime window. -/
theorem bound_72_73 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 61)
    (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    windowSum N 72 73 ≤ ((351319287418581:ℝ)/50000000000000000)+712397299/w+(11/10)*234917261874/w^2 := by
  have hg : 0 ≤ rowGap 163 := by norm_num [rowGap,gap_163,PlainPrimeBins44.sourceScale]
  have hm : windowMass 72 73 ≤ (27552319672216330518885459:ℝ)/2000000000000000000000000000 := by
    rw [show 72 = 73-1 by omega, mass_eq_oddBin 73 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_73 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 72 73 ≤ 119 := by
    rw [show 72 = 73-1 by omega, count_eq_oddBin 73 (by omega) (by omega), PlainFiniteMass76.count_73 165 (by omega)]
    norm_num
  exact PlainMiddleScaled61.row_window_bound_coeffs hlo hhi w hw hs (a:=72) (b:=73)
    (by omega) (by omega) 163 (by omega) hg ((27552319672216330518885459:ℝ)/2000000000000000000000000000) 119
    ((351319287418581:ℝ)/50000000000000000) 712397299 234917261874 hm hc
    (by norm_num [rowGap,gap_163,PlainPrimeBins44.sourceScale])
    (by norm_num [rowGap,rowMass,rowMoment,row_163,gap_163,PlainPrimeBins44.sourceScale])
    (by norm_num [rowMass,row_163])

/-- Frozen finite row k=162, same exact prime window. -/
theorem bound_73_74 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 61)
    (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    windowSum N 73 74 ≤ ((7105949602869893:ℝ)/1000000000000000000)+756507297/w+(11/10)*249418200027/w^2 := by
  have hg : 0 ≤ rowGap 162 := by norm_num [rowGap,gap_162,PlainPrimeBins44.sourceScale]
  have hm : windowMass 73 74 ≤ (8698314766273113900159821:ℝ)/625000000000000000000000000 := by
    rw [show 73 = 74-1 by omega, mass_eq_oddBin 74 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_74 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 73 74 ≤ 136 := by
    rw [show 73 = 74-1 by omega, count_eq_oddBin 74 (by omega) (by omega), PlainFiniteMass76.count_74 165 (by omega)]
    norm_num
  exact PlainMiddleScaled61.row_window_bound_coeffs hlo hhi w hw hs (a:=73) (b:=74)
    (by omega) (by omega) 162 (by omega) hg ((8698314766273113900159821:ℝ)/625000000000000000000000000) 136
    ((7105949602869893:ℝ)/1000000000000000000) 756507297 249418200027 hm hc
    (by norm_num [rowGap,gap_162,PlainPrimeBins44.sourceScale])
    (by norm_num [rowGap,rowMass,rowMoment,row_162,gap_162,PlainPrimeBins44.sourceScale])
    (by norm_num [rowMass,row_162])

/-- Frozen finite row k=161, same exact prime window. -/
theorem bound_74_75 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 61)
    (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    windowSum N 74 75 ≤ ((3207534677254209:ℝ)/500000000000000000)+721709777/w+(11/10)*237845416771/w^2 := by
  have hg : 0 ≤ rowGap 161 := by norm_num [rowGap,gap_161,PlainPrimeBins44.sourceScale]
  have hm : windowMass 74 75 ≤ (62753023808805889765694089:ℝ)/5000000000000000000000000000 := by
    rw [show 74 = 75-1 by omega, mass_eq_oddBin 75 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_75 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 74 75 ≤ 139 := by
    rw [show 74 = 75-1 by omega, count_eq_oddBin 75 (by omega) (by omega), PlainFiniteMass76.count_75 165 (by omega)]
    norm_num
  exact PlainMiddleScaled61.row_window_bound_coeffs hlo hhi w hw hs (a:=74) (b:=75)
    (by omega) (by omega) 161 (by omega) hg ((62753023808805889765694089:ℝ)/5000000000000000000000000000) 139
    ((3207534677254209:ℝ)/500000000000000000) 721709777 237845416771 hm hc
    (by norm_num [rowGap,gap_161,PlainPrimeBins44.sourceScale])
    (by norm_num [rowGap,rowMass,rowMoment,row_161,gap_161,PlainPrimeBins44.sourceScale])
    (by norm_num [rowMass,row_161])

/-- Frozen finite row k=160, same exact prime window. -/
theorem bound_75_76 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 61)
    (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    windowSum N 75 76 ≤ ((3508226636643181:ℝ)/500000000000000000)+830126911/w+(11/10)*273508855048/w^2 := by
  have hg : 0 ≤ rowGap 160 := by norm_num [rowGap,gap_160,PlainPrimeBins44.sourceScale]
  have hm : windowMass 75 76 ≤ (137111909577597479647673393:ℝ)/10000000000000000000000000000 := by
    rw [show 75 = 76-1 by omega, mass_eq_oddBin 76 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_76 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 75 76 ≤ 172 := by
    rw [show 75 = 76-1 by omega, count_eq_oddBin 76 (by omega) (by omega), PlainFiniteMass76.count_76 165 (by omega)]
    norm_num
  exact PlainMiddleScaled61.row_window_bound_coeffs hlo hhi w hw hs (a:=75) (b:=76)
    (by omega) (by omega) 160 (by omega) hg ((137111909577597479647673393:ℝ)/10000000000000000000000000000) 172
    ((3508226636643181:ℝ)/500000000000000000) 830126911 273508855048 hm hc
    (by norm_num [rowGap,gap_160,PlainPrimeBins44.sourceScale])
    (by norm_num [rowGap,rowMass,rowMoment,row_160,gap_160,PlainPrimeBins44.sourceScale])
    (by norm_num [rowMass,row_160])

/-- Frozen finite row k=150, same exact prime window. -/
theorem bound_76_91 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 61)
    (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    windowSum N 76 91 ≤ ((12458872459075309:ℝ)/125000000000000000)+19204280780/w+(11/10)*6149802898667/w^2 := by
  have hg : 0 ≤ rowGap 150 := by norm_num [rowGap,gap_150,PlainPrimeBins44.sourceScale]
  have hm := (inputs_76_91).1
  have hc := (inputs_76_91).2
  exact PlainMiddleScaled61.row_window_bound_coeffs hlo hhi w hw hs (a:=76) (b:=91)
    (by omega) (by omega) 150 (by omega) hg ((383670146024837:ℝ)/2000000000000000) 7970
    ((12458872459075309:ℝ)/125000000000000000) 19204280780 6149802898667 hm hc
    (by norm_num [rowGap,gap_150,PlainPrimeBins44.sourceScale])
    (by norm_num [rowGap,rowMass,rowMoment,row_150,gap_150,PlainPrimeBins44.sourceScale])
    (by norm_num [rowMass,row_150])

/-- Frozen finite row k=137, same exact prime window. -/
theorem bound_91_103 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 61)
    (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    windowSum N 91 103 ≤ ((69335921617153361:ℝ)/1000000000000000000)+25414391264/w+(11/10)*8160632333630/w^2 := by
  have hg : 0 ≤ rowGap 137 := by norm_num [rowGap,gap_137,PlainPrimeBins44.sourceScale]
  have hm := (inputs_91_103).1
  have hc := (inputs_91_103).2
  exact PlainMiddleScaled61.row_window_bound_coeffs hlo hhi w hw hs (a:=91) (b:=103)
    (by omega) (by omega) 137 (by omega) hg ((1287556022383173:ℝ)/10000000000000000) 27164
    ((69335921617153361:ℝ)/1000000000000000000) 25414391264 8160632333630 hm hc
    (by norm_num [rowGap,gap_137,PlainPrimeBins44.sourceScale])
    (by norm_num [rowGap,rowMass,rowMoment,row_137,gap_137,PlainPrimeBins44.sourceScale])
    (by norm_num [rowMass,row_137])

/-- Frozen finite row k=127, same exact prime window. -/
theorem bound_103_112 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 61)
    (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    windowSum N 103 112 ≤ ((12326966886499549:ℝ)/250000000000000000)+22875270866/w+(11/10)*7386775161621/w^2 := by
  have hg : 0 ≤ rowGap 127 := by norm_num [rowGap,gap_127,PlainPrimeBins44.sourceScale]
  have hm := (inputs_103_112).1
  have hc := (inputs_103_112).2
  exact PlainMiddleScaled61.row_window_bound_coeffs hlo hhi w hw hs (a:=103) (b:=112)
    (by omega) (by omega) 127 (by omega) hg ((43053486995003:ℝ)/500000000000000) 64072
    ((12326966886499549:ℝ)/250000000000000000) 22875270866 7386775161621 hm hc
    (by norm_num [rowGap,gap_127,PlainPrimeBins44.sourceScale])
    (by norm_num [rowGap,rowMass,rowMoment,row_127,gap_127,PlainPrimeBins44.sourceScale])
    (by norm_num [rowMass,row_127])

/-- Frozen finite row k=119, same exact prime window. -/
theorem bound_112_120 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 61)
    (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    windowSum N 112 120 ≤ ((10731251298386999:ℝ)/250000000000000000)+21663472120/w+(11/10)*7010897828482/w^2 := by
  have hg : 0 ≤ rowGap 119 := by norm_num [rowGap,gap_119,PlainPrimeBins44.sourceScale]
  have hm := (inputs_112_120).1
  have hc := (inputs_112_120).2
  exact PlainMiddleScaled61.row_window_bound_coeffs hlo hhi w hw hs (a:=112) (b:=120)
    (by omega) (by omega) 119 (by omega) hg ((351915912901333:ℝ)/5000000000000000) 149379
    ((10731251298386999:ℝ)/250000000000000000) 21663472120 7010897828482 hm hc
    (by norm_num [rowGap,gap_119,PlainPrimeBins44.sourceScale])
    (by norm_num [rowGap,rowMass,rowMoment,row_119,gap_119,PlainPrimeBins44.sourceScale])
    (by norm_num [rowMass,row_119])

end
end Section4.PlainMiddleScaledRows61
