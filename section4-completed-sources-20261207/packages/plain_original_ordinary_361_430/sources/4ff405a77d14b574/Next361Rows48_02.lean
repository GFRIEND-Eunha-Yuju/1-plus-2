import Section4.Next361RowsValues48
import Section4.Next361Rows48_01
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
namespace Section4.Next361Rows48
open scoped BigOperators Classical
open PlainMiddleWindows PlainPsiWindowRational
open PlainFoldTableCertificate
open OrdinaryLowerParametric OrdinaryLowerNumerical
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section
open Next361MiddleSource48 Next361MiddleNumeric48

theorem bound_63_64 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (261/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 48 63 64 ≤ ((868740973474502251:ℝ)/100000000000000000000)+6253378761/w+2508809222318/w^2 := by
  have hg : 0 ≤ rowGap 194 := by norm_num [rowGap,Next361RowsValues48.gap_194,Next361Gap48.S]
  have hm : windowMass 63 64 ≤ (172088334417330193220954131:ℝ)/10000000000000000000000000000 := by
    rw [show 63 = 64-1 by omega, mass_eq_oddBin 64 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_64 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 63 64 ≤ 48 := by
    rw [show 63 = 64-1 by omega, count_eq_oddBin 64 (by omega) (by omega), PlainFiniteMass76.count_64 165 (by omega)]
    norm_num
  exact Next361Scaled48.row_window_bound_coeffs hlo hhi w hw hs (a:=63) (b:=64)
    (by omega) (by omega) 194 (by omega) hg ((172088334417330193220954131:ℝ)/10000000000000000000000000000) 48
    ((868740973474502251:ℝ)/100000000000000000000) 6253378761 2508809222318 hm hc
    (by norm_num [rowGap,Next361RowsValues48.gap_194,Next361Gap48.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next361RowsValues48.row_194,Next361RowsValues48.gap_194,Next361Gap48.S])
    (by norm_num [rowMass,Next361RowsValues48.row_194])

theorem bound_64_65 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (261/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 48 64 65 ≤ ((372154690693996723:ℝ)/50000000000000000000)+5675920266/w+2276920007013/w^2 := by
  have hg : 0 ≤ rowGap 193 := by norm_num [rowGap,Next361RowsValues48.gap_193,Next361Gap48.S]
  have hm : windowMass 64 65 ≤ (7368198641330887469702879:ℝ)/500000000000000000000000000 := by
    rw [show 64 = 65-1 by omega, mass_eq_oddBin 65 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_65 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 64 65 ≤ 47 := by
    rw [show 64 = 65-1 by omega, count_eq_oddBin 65 (by omega) (by omega), PlainFiniteMass76.count_65 165 (by omega)]
    norm_num
  exact Next361Scaled48.row_window_bound_coeffs hlo hhi w hw hs (a:=64) (b:=65)
    (by omega) (by omega) 193 (by omega) hg ((7368198641330887469702879:ℝ)/500000000000000000000000000) 47
    ((372154690693996723:ℝ)/50000000000000000000) 5675920266 2276920007013 hm hc
    (by norm_num [rowGap,Next361RowsValues48.gap_193,Next361Gap48.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next361RowsValues48.row_193,Next361RowsValues48.gap_193,Next361Gap48.S])
    (by norm_num [rowMass,Next361RowsValues48.row_193])

theorem bound_65_66 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (261/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 48 65 66 ≤ ((771781112984694009:ℝ)/100000000000000000000)+6169147174/w+2474417448147/w^2 := by
  have hg : 0 ≤ rowGap 192 := by norm_num [rowGap,Next361RowsValues48.gap_192,Next361Gap48.S]
  have hm : windowMass 65 66 ≤ (152722632773852496339836053:ℝ)/10000000000000000000000000000 := by
    rw [show 65 = 66-1 by omega, mass_eq_oddBin 66 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_66 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 65 66 ≤ 55 := by
    rw [show 65 = 66-1 by omega, count_eq_oddBin 66 (by omega) (by omega), PlainFiniteMass76.count_66 165 (by omega)]
    norm_num
  exact Next361Scaled48.row_window_bound_coeffs hlo hhi w hw hs (a:=65) (b:=66)
    (by omega) (by omega) 192 (by omega) hg ((152722632773852496339836053:ℝ)/10000000000000000000000000000) 55
    ((771781112984694009:ℝ)/100000000000000000000) 6169147174 2474417448147 hm hc
    (by norm_num [rowGap,Next361RowsValues48.gap_192,Next361Gap48.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next361RowsValues48.row_192,Next361RowsValues48.gap_192,Next361Gap48.S])
    (by norm_num [rowMass,Next361RowsValues48.row_192])

theorem bound_66_67 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (261/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 48 66 67 ≤ ((757395324594065917:ℝ)/100000000000000000000)+6350290596/w+2546754041030/w^2 := by
  have hg : 0 ≤ rowGap 191 := by norm_num [rowGap,Next361RowsValues48.gap_191,Next361Gap48.S]
  have hm : windowMass 66 67 ≤ (74896557780695110846895299:ℝ)/5000000000000000000000000000 := by
    rw [show 66 = 67-1 by omega, mass_eq_oddBin 67 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_67 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 66 67 ≤ 61 := by
    rw [show 66 = 67-1 by omega, count_eq_oddBin 67 (by omega) (by omega), PlainFiniteMass76.count_67 165 (by omega)]
    norm_num
  exact Next361Scaled48.row_window_bound_coeffs hlo hhi w hw hs (a:=66) (b:=67)
    (by omega) (by omega) 191 (by omega) hg ((74896557780695110846895299:ℝ)/5000000000000000000000000000) 61
    ((757395324594065917:ℝ)/100000000000000000000) 6350290596 2546754041030 hm hc
    (by norm_num [rowGap,Next361RowsValues48.gap_191,Next361Gap48.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next361RowsValues48.row_191,Next361RowsValues48.gap_191,Next361Gap48.S])
    (by norm_num [rowMass,Next361RowsValues48.row_191])

theorem bound_67_68 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (261/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 48 67 68 ≤ ((702142285514325953:ℝ)/100000000000000000000)+6176197289/w+2476668204406/w^2 := by
  have hg : 0 ≤ rowGap 190 := by norm_num [rowGap,Next361RowsValues48.gap_190,Next361Gap48.S]
  have hm : windowMass 67 68 ≤ (69392188151827727560821219:ℝ)/5000000000000000000000000000 := by
    rw [show 67 = 68-1 by omega, mass_eq_oddBin 68 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_68 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 67 68 ≤ 64 := by
    rw [show 67 = 68-1 by omega, count_eq_oddBin 68 (by omega) (by omega), PlainFiniteMass76.count_68 165 (by omega)]
    norm_num
  exact Next361Scaled48.row_window_bound_coeffs hlo hhi w hw hs (a:=67) (b:=68)
    (by omega) (by omega) 190 (by omega) hg ((69392188151827727560821219:ℝ)/5000000000000000000000000000) 64
    ((702142285514325953:ℝ)/100000000000000000000) 6176197289 2476668204406 hm hc
    (by norm_num [rowGap,Next361RowsValues48.gap_190,Next361Gap48.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next361RowsValues48.row_190,Next361RowsValues48.gap_190,Next361Gap48.S])
    (by norm_num [rowMass,Next361RowsValues48.row_190])

theorem bound_68_69 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (261/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 48 68 69 ≤ ((764797807811644169:ℝ)/100000000000000000000)+7068467816/w+2834154534789/w^2 := by
  have hg : 0 ≤ rowGap 189 := by norm_num [rowGap,Next361RowsValues48.gap_189,Next361Gap48.S]
  have hm : windowMass 68 69 ≤ (18884586099853830782423301:ℝ)/1250000000000000000000000000 := by
    rw [show 68 = 69-1 by omega, mass_eq_oddBin 69 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_69 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 68 69 ≤ 79 := by
    rw [show 68 = 69-1 by omega, count_eq_oddBin 69 (by omega) (by omega), PlainFiniteMass76.count_69 165 (by omega)]
    norm_num
  exact Next361Scaled48.row_window_bound_coeffs hlo hhi w hw hs (a:=68) (b:=69)
    (by omega) (by omega) 189 (by omega) hg ((18884586099853830782423301:ℝ)/1250000000000000000000000000) 79
    ((764797807811644169:ℝ)/100000000000000000000) 7068467816 2834154534789 hm hc
    (by norm_num [rowGap,Next361RowsValues48.gap_189,Next361Gap48.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next361RowsValues48.row_189,Next361RowsValues48.gap_189,Next361Gap48.S])
    (by norm_num [rowMass,Next361RowsValues48.row_189])

theorem bound_69_70 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (261/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 48 69 70 ≤ ((72615968523670657:ℝ)/10000000000000000000)+6502341701/w+2618601405265/w^2 := by
  have hg : 0 ≤ rowGap 187 := by norm_num [rowGap,Next361RowsValues48.gap_187,Next361Gap48.S]
  have hm : windowMass 69 70 ≤ (14325799204016254381708071:ℝ)/1000000000000000000000000000 := by
    rw [show 69 = 70-1 by omega, mass_eq_oddBin 70 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_70 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 69 70 ≤ 85 := by
    rw [show 69 = 70-1 by omega, count_eq_oddBin 70 (by omega) (by omega), PlainFiniteMass76.count_70 165 (by omega)]
    norm_num
  exact Next361Scaled48.row_window_bound_coeffs hlo hhi w hw hs (a:=69) (b:=70)
    (by omega) (by omega) 187 (by omega) hg ((14325799204016254381708071:ℝ)/1000000000000000000000000000) 85
    ((72615968523670657:ℝ)/10000000000000000000) 6502341701 2618601405265 hm hc
    (by norm_num [rowGap,Next361RowsValues48.gap_187,Next361Gap48.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next361RowsValues48.row_187,Next361RowsValues48.gap_187,Next361Gap48.S])
    (by norm_num [rowMass,Next361RowsValues48.row_187])

theorem bound_70_71 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (261/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 48 70 71 ≤ ((710342380600261443:ℝ)/100000000000000000000)+6666564848/w+2684448359720/w^2 := by
  have hg : 0 ≤ rowGap 186 := by norm_num [rowGap,Next361RowsValues48.gap_186,Next361Gap48.S]
  have hm : windowMass 70 71 ≤ (875255104977173603420677:ℝ)/62500000000000000000000000 := by
    rw [show 70 = 71-1 by omega, mass_eq_oddBin 71 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_71 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 70 71 ≤ 94 := by
    rw [show 70 = 71-1 by omega, count_eq_oddBin 71 (by omega) (by omega), PlainFiniteMass76.count_71 165 (by omega)]
    norm_num
  exact Next361Scaled48.row_window_bound_coeffs hlo hhi w hw hs (a:=70) (b:=71)
    (by omega) (by omega) 186 (by omega) hg ((875255104977173603420677:ℝ)/62500000000000000000000000) 94
    ((710342380600261443:ℝ)/100000000000000000000) 6666564848 2684448359720 hm hc
    (by norm_num [rowGap,Next361RowsValues48.gap_186,Next361Gap48.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next361RowsValues48.row_186,Next361RowsValues48.gap_186,Next361Gap48.S])
    (by norm_num [rowMass,Next361RowsValues48.row_186])

theorem bound_71_72 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (261/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 48 71 72 ≤ ((349881970297280001:ℝ)/50000000000000000000)+6904053740/w+2779775537426/w^2 := by
  have hg : 0 ≤ rowGap 185 := by norm_num [rowGap,Next361RowsValues48.gap_185,Next361Gap48.S]
  have hm : windowMass 71 72 ≤ (27571337410785399302720961:ℝ)/2000000000000000000000000000 := by
    rw [show 71 = 72-1 by omega, mass_eq_oddBin 72 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_72 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 71 72 ≤ 105 := by
    rw [show 71 = 72-1 by omega, count_eq_oddBin 72 (by omega) (by omega), PlainFiniteMass76.count_72 165 (by omega)]
    norm_num
  exact Next361Scaled48.row_window_bound_coeffs hlo hhi w hw hs (a:=71) (b:=72)
    (by omega) (by omega) 185 (by omega) hg ((27571337410785399302720961:ℝ)/2000000000000000000000000000) 105
    ((349881970297280001:ℝ)/50000000000000000000) 6904053740 2779775537426 hm hc
    (by norm_num [rowGap,Next361RowsValues48.gap_185,Next361Gap48.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next361RowsValues48.row_185,Next361RowsValues48.gap_185,Next361Gap48.S])
    (by norm_num [rowMass,Next361RowsValues48.row_185])

theorem bound_72_73 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (261/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 48 72 73 ≤ ((699809202677438597:ℝ)/100000000000000000000)+7247111131/w+2917646033780/w^2 := by
  have hg : 0 ≤ rowGap 184 := by norm_num [rowGap,Next361RowsValues48.gap_184,Next361Gap48.S]
  have hm : windowMass 72 73 ≤ (27552319672216330518885459:ℝ)/2000000000000000000000000000 := by
    rw [show 72 = 73-1 by omega, mass_eq_oddBin 73 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_73 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 72 73 ≤ 119 := by
    rw [show 72 = 73-1 by omega, count_eq_oddBin 73 (by omega) (by omega), PlainFiniteMass76.count_73 165 (by omega)]
    norm_num
  exact Next361Scaled48.row_window_bound_coeffs hlo hhi w hw hs (a:=72) (b:=73)
    (by omega) (by omega) 184 (by omega) hg ((27552319672216330518885459:ℝ)/2000000000000000000000000000) 119
    ((699809202677438597:ℝ)/100000000000000000000) 7247111131 2917646033780 hm hc
    (by norm_num [rowGap,Next361RowsValues48.gap_184,Next361Gap48.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next361RowsValues48.row_184,Next361RowsValues48.gap_184,Next361Gap48.S])
    (by norm_num [rowMass,Next361RowsValues48.row_184])

theorem bound_73_74 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (261/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 48 73 74 ≤ ((707530806018452061:ℝ)/100000000000000000000)+7677920176/w+3090752341737/w^2 := by
  have hg : 0 ≤ rowGap 183 := by norm_num [rowGap,Next361RowsValues48.gap_183,Next361Gap48.S]
  have hm : windowMass 73 74 ≤ (8698314766273113900159821:ℝ)/625000000000000000000000000 := by
    rw [show 73 = 74-1 by omega, mass_eq_oddBin 74 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_74 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 73 74 ≤ 136 := by
    rw [show 73 = 74-1 by omega, count_eq_oddBin 74 (by omega) (by omega), PlainFiniteMass76.count_74 165 (by omega)]
    norm_num
  exact Next361Scaled48.row_window_bound_coeffs hlo hhi w hw hs (a:=73) (b:=74)
    (by omega) (by omega) 183 (by omega) hg ((8698314766273113900159821:ℝ)/625000000000000000000000000) 136
    ((707530806018452061:ℝ)/100000000000000000000) 7677920176 3090752341737 hm hc
    (by norm_num [rowGap,Next361RowsValues48.gap_183,Next361Gap48.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next361RowsValues48.row_183,Next361RowsValues48.gap_183,Next361Gap48.S])
    (by norm_num [rowMass,Next361RowsValues48.row_183])

theorem bound_74_75 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (261/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 48 74 75 ≤ ((638573923454017073:ℝ)/100000000000000000000)+7265079217/w+2924330018418/w^2 := by
  have hg : 0 ≤ rowGap 182 := by norm_num [rowGap,Next361RowsValues48.gap_182,Next361Gap48.S]
  have hm : windowMass 74 75 ≤ (62753023808805889765694089:ℝ)/5000000000000000000000000000 := by
    rw [show 74 = 75-1 by omega, mass_eq_oddBin 75 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_75 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 74 75 ≤ 139 := by
    rw [show 74 = 75-1 by omega, count_eq_oddBin 75 (by omega) (by omega), PlainFiniteMass76.count_75 165 (by omega)]
    norm_num
  exact Next361Scaled48.row_window_bound_coeffs hlo hhi w hw hs (a:=74) (b:=75)
    (by omega) (by omega) 182 (by omega) hg ((62753023808805889765694089:ℝ)/5000000000000000000000000000) 139
    ((638573923454017073:ℝ)/100000000000000000000) 7265079217 2924330018418 hm hc
    (by norm_num [rowGap,Next361RowsValues48.gap_182,Next361Gap48.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next361RowsValues48.row_182,Next361RowsValues48.gap_182,Next361Gap48.S])
    (by norm_num [rowMass,Next361RowsValues48.row_182])

theorem bound_75_76 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (261/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 48 75 76 ≤ ((698223140634531947:ℝ)/100000000000000000000)+8321868760/w+3349444317202/w^2 := by
  have hg : 0 ≤ rowGap 181 := by norm_num [rowGap,Next361RowsValues48.gap_181,Next361Gap48.S]
  have hm : windowMass 75 76 ≤ (137111909577597479647673393:ℝ)/10000000000000000000000000000 := by
    rw [show 75 = 76-1 by omega, mass_eq_oddBin 76 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_76 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 75 76 ≤ 172 := by
    rw [show 75 = 76-1 by omega, count_eq_oddBin 76 (by omega) (by omega), PlainFiniteMass76.count_76 165 (by omega)]
    norm_num
  exact Next361Scaled48.row_window_bound_coeffs hlo hhi w hw hs (a:=75) (b:=76)
    (by omega) (by omega) 181 (by omega) hg ((137111909577597479647673393:ℝ)/10000000000000000000000000000) 172
    ((698223140634531947:ℝ)/100000000000000000000) 8321868760 3349444317202 hm hc
    (by norm_num [rowGap,Next361RowsValues48.gap_181,Next361Gap48.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next361RowsValues48.row_181,Next361RowsValues48.gap_181,Next361Gap48.S])
    (by norm_num [rowMass,Next361RowsValues48.row_181])

theorem bound_76_91 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (261/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 48 76 91 ≤ ((9875626878895271963:ℝ)/100000000000000000000)+182056274548/w+71550179530298/w^2 := by
  have hg : 0 ≤ rowGap 171 := by norm_num [rowGap,Next361RowsValues48.gap_171,Next361Gap48.S]
  have hm := (PlainMiddleCertificate.inputs_76_91).1
  have hc := (PlainMiddleCertificate.inputs_76_91).2
  exact Next361Scaled48.row_window_bound_coeffs hlo hhi w hw hs (a:=76) (b:=91)
    (by omega) (by omega) 171 (by omega) hg ((383670146024837:ℝ)/2000000000000000) 7970
    ((9875626878895271963:ℝ)/100000000000000000000) 182056274548 71550179530298 hm hc
    (by norm_num [rowGap,Next361RowsValues48.gap_171,Next361Gap48.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next361RowsValues48.row_171,Next361RowsValues48.gap_171,Next361Gap48.S])
    (by norm_num [rowMass,Next361RowsValues48.row_171])

theorem bound_91_103 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (261/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 48 91 103 ≤ ((6782313058534387659:ℝ)/100000000000000000000)+229144964390/w+90167447732617/w^2 := by
  have hg : 0 ≤ rowGap 158 := by norm_num [rowGap,Next361RowsValues48.gap_158,Next361Gap48.S]
  have hm := (PlainMiddleCertificate.inputs_91_103).1
  have hc := (PlainMiddleCertificate.inputs_91_103).2
  exact Next361Scaled48.row_window_bound_coeffs hlo hhi w hw hs (a:=91) (b:=103)
    (by omega) (by omega) 158 (by omega) hg ((1287556022383173:ℝ)/10000000000000000) 27164
    ((6782313058534387659:ℝ)/100000000000000000000) 229144964390 90167447732617 hm hc
    (by norm_num [rowGap,Next361RowsValues48.gap_158,Next361Gap48.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next361RowsValues48.row_158,Next361RowsValues48.gap_158,Next361Gap48.S])
    (by norm_num [rowMass,Next361RowsValues48.row_158])
end
end Section4.Next361Rows48
