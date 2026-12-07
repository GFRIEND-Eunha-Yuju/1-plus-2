import Section4.Next361RowsValues47
import Section4.Next361Rows47_01
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
namespace Section4.Next361Rows47
open scoped BigOperators Classical
open PlainMiddleWindows PlainPsiWindowRational
open PlainFoldTableCertificate
open OrdinaryLowerParametric OrdinaryLowerNumerical
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section
open Next361MiddleSource47 Next361MiddleNumeric47

theorem bound_62_63 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1027/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 47 62 63 ≤ ((379777119030310617:ℝ)/50000000000000000000)+2906516747/w+1113471170925/w^2 := by
  have hg : 0 ≤ rowGap 190 := by norm_num [rowGap,Next361RowsValues47.gap_190,Next361Gap47.S]
  have hm : windowMass 62 63 ≤ (30101233046237629161948601:ℝ)/2000000000000000000000000000 := by
    rw [show 62 = 63-1 by omega, mass_eq_oddBin 63 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_63 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 62 63 ≤ 37 := by
    rw [show 62 = 63-1 by omega, count_eq_oddBin 63 (by omega) (by omega), PlainFiniteMass76.count_63 165 (by omega)]
    norm_num
  exact Next361Scaled47.row_window_bound_coeffs hlo hhi w hw hs (a:=62) (b:=63)
    (by omega) (by omega) 190 (by omega) hg ((30101233046237629161948601:ℝ)/2000000000000000000000000000) 37
    ((379777119030310617:ℝ)/50000000000000000000) 2906516747 1113471170925 hm hc
    (by norm_num [rowGap,Next361RowsValues47.gap_190,Next361Gap47.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next361RowsValues47.row_190,Next361RowsValues47.gap_190,Next361Gap47.S])
    (by norm_num [rowMass,Next361RowsValues47.row_190])

theorem bound_63_64 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1027/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 47 63 64 ≤ ((108614424109489983:ℝ)/12500000000000000000)+3499305208/w+1340429710775/w^2 := by
  have hg : 0 ≤ rowGap 189 := by norm_num [rowGap,Next361RowsValues47.gap_189,Next361Gap47.S]
  have hm : windowMass 63 64 ≤ (172088334417330193220954131:ℝ)/10000000000000000000000000000 := by
    rw [show 63 = 64-1 by omega, mass_eq_oddBin 64 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_64 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 63 64 ≤ 48 := by
    rw [show 63 = 64-1 by omega, count_eq_oddBin 64 (by omega) (by omega), PlainFiniteMass76.count_64 165 (by omega)]
    norm_num
  exact Next361Scaled47.row_window_bound_coeffs hlo hhi w hw hs (a:=63) (b:=64)
    (by omega) (by omega) 189 (by omega) hg ((172088334417330193220954131:ℝ)/10000000000000000000000000000) 48
    ((108614424109489983:ℝ)/12500000000000000000) 3499305208 1340429710775 hm hc
    (by norm_num [rowGap,Next361RowsValues47.gap_189,Next361Gap47.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next361RowsValues47.row_189,Next361RowsValues47.gap_189,Next361Gap47.S])
    (by norm_num [rowMass,Next361RowsValues47.row_189])

theorem bound_64_65 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1027/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 47 64 65 ≤ ((148892441195256909:ℝ)/20000000000000000000)+3188598070/w+1221204922922/w^2 := by
  have hg : 0 ≤ rowGap 188 := by norm_num [rowGap,Next361RowsValues47.gap_188,Next361Gap47.S]
  have hm : windowMass 64 65 ≤ (7368198641330887469702879:ℝ)/500000000000000000000000000 := by
    rw [show 64 = 65-1 by omega, mass_eq_oddBin 65 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_65 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 64 65 ≤ 47 := by
    rw [show 64 = 65-1 by omega, count_eq_oddBin 65 (by omega) (by omega), PlainFiniteMass76.count_65 165 (by omega)]
    norm_num
  exact Next361Scaled47.row_window_bound_coeffs hlo hhi w hw hs (a:=64) (b:=65)
    (by omega) (by omega) 188 (by omega) hg ((7368198641330887469702879:ℝ)/500000000000000000000000000) 47
    ((148892441195256909:ℝ)/20000000000000000000) 3188598070 1221204922922 hm hc
    (by norm_num [rowGap,Next361RowsValues47.gap_188,Next361Gap47.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next361RowsValues47.row_188,Next361RowsValues47.gap_188,Next361Gap47.S])
    (by norm_num [rowMass,Next361RowsValues47.row_188])

theorem bound_65_66 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1027/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 47 65 66 ≤ ((385983539253001501:ℝ)/50000000000000000000)+3459454765/w+1324816308021/w^2 := by
  have hg : 0 ≤ rowGap 187 := by norm_num [rowGap,Next361RowsValues47.gap_187,Next361Gap47.S]
  have hm : windowMass 65 66 ≤ (152722632773852496339836053:ℝ)/10000000000000000000000000000 := by
    rw [show 65 = 66-1 by omega, mass_eq_oddBin 66 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_66 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 65 66 ≤ 55 := by
    rw [show 65 = 66-1 by omega, count_eq_oddBin 66 (by omega) (by omega), PlainFiniteMass76.count_66 165 (by omega)]
    norm_num
  exact Next361Scaled47.row_window_bound_coeffs hlo hhi w hw hs (a:=65) (b:=66)
    (by omega) (by omega) 187 (by omega) hg ((152722632773852496339836053:ℝ)/10000000000000000000000000000) 55
    ((385983539253001501:ℝ)/50000000000000000000) 3459454765 1324816308021 hm hc
    (by norm_num [rowGap,Next361RowsValues47.gap_187,Next361Gap47.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next361RowsValues47.row_187,Next361RowsValues47.gap_187,Next361Gap47.S])
    (by norm_num [rowMass,Next361RowsValues47.row_187])

theorem bound_66_67 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1027/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 47 66 67 ≤ ((23675141794547003:ℝ)/3125000000000000000)+3556544660/w+1361892374110/w^2 := by
  have hg : 0 ≤ rowGap 186 := by norm_num [rowGap,Next361RowsValues47.gap_186,Next361Gap47.S]
  have hm : windowMass 66 67 ≤ (74896557780695110846895299:ℝ)/5000000000000000000000000000 := by
    rw [show 66 = 67-1 by omega, mass_eq_oddBin 67 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_67 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 66 67 ≤ 61 := by
    rw [show 66 = 67-1 by omega, count_eq_oddBin 67 (by omega) (by omega), PlainFiniteMass76.count_67 165 (by omega)]
    norm_num
  exact Next361Scaled47.row_window_bound_coeffs hlo hhi w hw hs (a:=66) (b:=67)
    (by omega) (by omega) 186 (by omega) hg ((74896557780695110846895299:ℝ)/5000000000000000000000000000) 61
    ((23675141794547003:ℝ)/3125000000000000000) 3556544660 1361892374110 hm hc
    (by norm_num [rowGap,Next361RowsValues47.gap_186,Next361Gap47.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next361RowsValues47.row_186,Next361RowsValues47.gap_186,Next361Gap47.S])
    (by norm_num [rowMass,Next361RowsValues47.row_186])

theorem bound_67_68 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1027/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 47 67 68 ≤ ((21947973599639141:ℝ)/3125000000000000000)+3475682421/w+1330663652439/w^2 := by
  have hg : 0 ≤ rowGap 185 := by norm_num [rowGap,Next361RowsValues47.gap_185,Next361Gap47.S]
  have hm : windowMass 67 68 ≤ (69392188151827727560821219:ℝ)/5000000000000000000000000000 := by
    rw [show 67 = 68-1 by omega, mass_eq_oddBin 68 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_68 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 67 68 ≤ 64 := by
    rw [show 67 = 68-1 by omega, count_eq_oddBin 68 (by omega) (by omega), PlainFiniteMass76.count_68 165 (by omega)]
    norm_num
  exact Next361Scaled47.row_window_bound_coeffs hlo hhi w hw hs (a:=67) (b:=68)
    (by omega) (by omega) 185 (by omega) hg ((69392188151827727560821219:ℝ)/5000000000000000000000000000) 64
    ((21947973599639141:ℝ)/3125000000000000000) 3475682421 1330663652439 hm hc
    (by norm_num [rowGap,Next361RowsValues47.gap_185,Next361Gap47.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next361RowsValues47.row_185,Next361RowsValues47.gap_185,Next361Gap47.S])
    (by norm_num [rowMass,Next361RowsValues47.row_185])

theorem bound_68_69 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1027/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 47 68 69 ≤ ((191257756204860931:ℝ)/25000000000000000000)+3976862613/w+1522403935297/w^2 := by
  have hg : 0 ≤ rowGap 184 := by norm_num [rowGap,Next361RowsValues47.gap_184,Next361Gap47.S]
  have hm : windowMass 68 69 ≤ (18884586099853830782423301:ℝ)/1250000000000000000000000000 := by
    rw [show 68 = 69-1 by omega, mass_eq_oddBin 69 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_69 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 68 69 ≤ 79 := by
    rw [show 68 = 69-1 by omega, count_eq_oddBin 69 (by omega) (by omega), PlainFiniteMass76.count_69 165 (by omega)]
    norm_num
  exact Next361Scaled47.row_window_bound_coeffs hlo hhi w hw hs (a:=68) (b:=69)
    (by omega) (by omega) 184 (by omega) hg ((18884586099853830782423301:ℝ)/1250000000000000000000000000) 79
    ((191257756204860931:ℝ)/25000000000000000000) 3976862613 1522403935297 hm hc
    (by norm_num [rowGap,Next361RowsValues47.gap_184,Next361Gap47.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next361RowsValues47.row_184,Next361RowsValues47.gap_184,Next361Gap47.S])
    (by norm_num [rowMass,Next361RowsValues47.row_184])

theorem bound_69_70 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1027/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 47 69 70 ≤ ((22685041570183163:ℝ)/3125000000000000000)+3966305201/w+1518249144790/w^2 := by
  have hg : 0 ≤ rowGap 183 := by norm_num [rowGap,Next361RowsValues47.gap_183,Next361Gap47.S]
  have hm : windowMass 69 70 ≤ (14325799204016254381708071:ℝ)/1000000000000000000000000000 := by
    rw [show 69 = 70-1 by omega, mass_eq_oddBin 70 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_70 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 69 70 ≤ 85 := by
    rw [show 69 = 70-1 by omega, count_eq_oddBin 70 (by omega) (by omega), PlainFiniteMass76.count_70 165 (by omega)]
    norm_num
  exact Next361Scaled47.row_window_bound_coeffs hlo hhi w hw hs (a:=69) (b:=70)
    (by omega) (by omega) 183 (by omega) hg ((14325799204016254381708071:ℝ)/1000000000000000000000000000) 85
    ((22685041570183163:ℝ)/3125000000000000000) 3966305201 1518249144790 hm hc
    (by norm_num [rowGap,Next361RowsValues47.gap_183,Next361Gap47.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next361RowsValues47.row_183,Next361RowsValues47.gap_183,Next361Gap47.S])
    (by norm_num [rowMass,Next361RowsValues47.row_183])

theorem bound_70_71 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1027/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 47 70 71 ≤ ((710613196750465603:ℝ)/100000000000000000000)+3762153141/w+1446519080143/w^2 := by
  have hg : 0 ≤ rowGap 181 := by norm_num [rowGap,Next361RowsValues47.gap_181,Next361Gap47.S]
  have hm : windowMass 70 71 ≤ (875255104977173603420677:ℝ)/62500000000000000000000000 := by
    rw [show 70 = 71-1 by omega, mass_eq_oddBin 71 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_71 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 70 71 ≤ 94 := by
    rw [show 70 = 71-1 by omega, count_eq_oddBin 71 (by omega) (by omega), PlainFiniteMass76.count_71 165 (by omega)]
    norm_num
  exact Next361Scaled47.row_window_bound_coeffs hlo hhi w hw hs (a:=70) (b:=71)
    (by omega) (by omega) 181 (by omega) hg ((875255104977173603420677:ℝ)/62500000000000000000000000) 94
    ((710613196750465603:ℝ)/100000000000000000000) 3762153141 1446519080143 hm hc
    (by norm_num [rowGap,Next361RowsValues47.gap_181,Next361Gap47.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next361RowsValues47.row_181,Next361RowsValues47.gap_181,Next361Gap47.S])
    (by norm_num [rowMass,Next361RowsValues47.row_181])

theorem bound_71_72 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1027/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 47 71 72 ≤ ((700061932633003839:ℝ)/100000000000000000000)+3892708958/w+1496622889724/w^2 := by
  have hg : 0 ≤ rowGap 180 := by norm_num [rowGap,Next361RowsValues47.gap_180,Next361Gap47.S]
  have hm : windowMass 71 72 ≤ (27571337410785399302720961:ℝ)/2000000000000000000000000000 := by
    rw [show 71 = 72-1 by omega, mass_eq_oddBin 72 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_72 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 71 72 ≤ 105 := by
    rw [show 71 = 72-1 by omega, count_eq_oddBin 72 (by omega) (by omega), PlainFiniteMass76.count_72 165 (by omega)]
    norm_num
  exact Next361Scaled47.row_window_bound_coeffs hlo hhi w hw hs (a:=71) (b:=72)
    (by omega) (by omega) 180 (by omega) hg ((27571337410785399302720961:ℝ)/2000000000000000000000000000) 105
    ((700061932633003839:ℝ)/100000000000000000000) 3892708958 1496622889724 hm hc
    (by norm_num [rowGap,Next361RowsValues47.gap_180,Next361Gap47.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next361RowsValues47.row_180,Next361RowsValues47.gap_180,Next361Gap47.S])
    (by norm_num [rowMass,Next361RowsValues47.row_180])

theorem bound_72_73 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1027/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 47 72 73 ≤ ((175028711468160743:ℝ)/25000000000000000000)+4101717305/w+1576708347882/w^2 := by
  have hg : 0 ≤ rowGap 179 := by norm_num [rowGap,Next361RowsValues47.gap_179,Next361Gap47.S]
  have hm : windowMass 72 73 ≤ (27552319672216330518885459:ℝ)/2000000000000000000000000000 := by
    rw [show 72 = 73-1 by omega, mass_eq_oddBin 73 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_73 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 72 73 ≤ 119 := by
    rw [show 72 = 73-1 by omega, count_eq_oddBin 73 (by omega) (by omega), PlainFiniteMass76.count_73 165 (by omega)]
    norm_num
  exact Next361Scaled47.row_window_bound_coeffs hlo hhi w hw hs (a:=72) (b:=73)
    (by omega) (by omega) 179 (by omega) hg ((27552319672216330518885459:ℝ)/2000000000000000000000000000) 119
    ((175028711468160743:ℝ)/25000000000000000000) 4101717305 1576708347882 hm hc
    (by norm_num [rowGap,Next361RowsValues47.gap_179,Next361Gap47.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next361RowsValues47.row_179,Next361RowsValues47.gap_179,Next361Gap47.S])
    (by norm_num [rowMass,Next361RowsValues47.row_179])

theorem bound_73_74 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1027/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 47 73 74 ≤ ((353940747730355947:ℝ)/50000000000000000000)+4336945998/w+1667030165406/w^2 := by
  have hg : 0 ≤ rowGap 178 := by norm_num [rowGap,Next361RowsValues47.gap_178,Next361Gap47.S]
  have hm : windowMass 73 74 ≤ (8698314766273113900159821:ℝ)/625000000000000000000000000 := by
    rw [show 73 = 74-1 by omega, mass_eq_oddBin 74 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_74 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 73 74 ≤ 136 := by
    rw [show 73 = 74-1 by omega, count_eq_oddBin 74 (by omega) (by omega), PlainFiniteMass76.count_74 165 (by omega)]
    norm_num
  exact Next361Scaled47.row_window_bound_coeffs hlo hhi w hw hs (a:=73) (b:=74)
    (by omega) (by omega) 178 (by omega) hg ((8698314766273113900159821:ℝ)/625000000000000000000000000) 136
    ((353940747730355947:ℝ)/50000000000000000000) 4336945998 1667030165406 hm hc
    (by norm_num [rowGap,Next361RowsValues47.gap_178,Next361Gap47.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next361RowsValues47.row_178,Next361RowsValues47.gap_178,Next361Gap47.S])
    (by norm_num [rowMass,Next361RowsValues47.row_178])

theorem bound_74_75 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1027/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 47 74 75 ≤ ((159727835598967973:ℝ)/25000000000000000000)+4110323293/w+1579736745759/w^2 := by
  have hg : 0 ≤ rowGap 177 := by norm_num [rowGap,Next361RowsValues47.gap_177,Next361Gap47.S]
  have hm : windowMass 74 75 ≤ (62753023808805889765694089:ℝ)/5000000000000000000000000000 := by
    rw [show 74 = 75-1 by omega, mass_eq_oddBin 75 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_75 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 74 75 ≤ 139 := by
    rw [show 74 = 75-1 by omega, count_eq_oddBin 75 (by omega) (by omega), PlainFiniteMass76.count_75 165 (by omega)]
    norm_num
  exact Next361Scaled47.row_window_bound_coeffs hlo hhi w hw hs (a:=74) (b:=75)
    (by omega) (by omega) 177 (by omega) hg ((62753023808805889765694089:ℝ)/5000000000000000000000000000) 139
    ((159727835598967973:ℝ)/25000000000000000000) 4110323293 1579736745759 hm hc
    (by norm_num [rowGap,Next361RowsValues47.gap_177,Next361Gap47.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next361RowsValues47.row_177,Next361RowsValues47.gap_177,Next361Gap47.S])
    (by norm_num [rowMass,Next361RowsValues47.row_177])

theorem bound_75_76 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1027/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 47 75 76 ≤ ((698598465686416703:ℝ)/100000000000000000000)+4730647259/w+1817764679264/w^2 := by
  have hg : 0 ≤ rowGap 176 := by norm_num [rowGap,Next361RowsValues47.gap_176,Next361Gap47.S]
  have hm : windowMass 75 76 ≤ (137111909577597479647673393:ℝ)/10000000000000000000000000000 := by
    rw [show 75 = 76-1 by omega, mass_eq_oddBin 76 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_76 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 75 76 ≤ 172 := by
    rw [show 75 = 76-1 by omega, count_eq_oddBin 76 (by omega) (by omega), PlainFiniteMass76.count_76 165 (by omega)]
    norm_num
  exact Next361Scaled47.row_window_bound_coeffs hlo hhi w hw hs (a:=75) (b:=76)
    (by omega) (by omega) 176 (by omega) hg ((137111909577597479647673393:ℝ)/10000000000000000000000000000) 172
    ((698598465686416703:ℝ)/100000000000000000000) 4730647259 1817764679264 hm hc
    (by norm_num [rowGap,Next361RowsValues47.gap_176,Next361Gap47.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next361RowsValues47.row_176,Next361RowsValues47.gap_176,Next361Gap47.S])
    (by norm_num [rowMass,Next361RowsValues47.row_176])

theorem bound_76_91 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1027/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 47 76 91 ≤ ((1977546630266507479:ℝ)/20000000000000000000)+104131604633/w+39041599683961/w^2 := by
  have hg : 0 ≤ rowGap 166 := by norm_num [rowGap,Next361RowsValues47.gap_166,Next361Gap47.S]
  have hm := (PlainMiddleCertificate.inputs_76_91).1
  have hc := (PlainMiddleCertificate.inputs_76_91).2
  exact Next361Scaled47.row_window_bound_coeffs hlo hhi w hw hs (a:=76) (b:=91)
    (by omega) (by omega) 166 (by omega) hg ((383670146024837:ℝ)/2000000000000000) 7970
    ((1977546630266507479:ℝ)/20000000000000000000) 104131604633 39041599683961 hm hc
    (by norm_num [rowGap,Next361RowsValues47.gap_166,Next361Gap47.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next361RowsValues47.row_166,Next361RowsValues47.gap_166,Next361Gap47.S])
    (by norm_num [rowMass,Next361RowsValues47.row_166])
end
end Section4.Next361Rows47
