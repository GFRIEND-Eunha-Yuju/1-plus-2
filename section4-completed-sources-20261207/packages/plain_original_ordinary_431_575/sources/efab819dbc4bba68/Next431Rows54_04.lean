import Section4.Next431RowsValues54
import Section4.Next431Rows54_03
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

theorem bound_69_70_217 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 69 70 ≤ ((144889891929629319:ℝ)/20000000000000000000)+201318441912/w+116650005163347/w^2 := by
  have hg : 0 ≤ rowGap 217 := by norm_num [rowGap,Next431RowsValues54.gap_217,Next431Gap54.S]
  have hm : windowMass 69 70 ≤ (14325799204016254381708071:ℝ)/1000000000000000000000000000 := by
    rw [show 69 = 70-1 by omega, mass_eq_oddBin 70 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_70 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 69 70 ≤ 85 := by
    rw [show 69 = 70-1 by omega, count_eq_oddBin 70 (by omega) (by omega), PlainFiniteMass76.count_70 165 (by omega)]
    norm_num
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=69) (b:=70)
    (by omega) (by omega) 217 (by omega) hg ((14325799204016254381708071:ℝ)/1000000000000000000000000000) 85
    ((144889891929629319:ℝ)/20000000000000000000) 201318441912 116650005163347 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_217,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_217,Next431RowsValues54.gap_217,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_217])

theorem bound_69_70_218 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 69 70 ≤ ((724084281607986509:ℝ)/100000000000000000000)+219531002159/w+126688916821119/w^2 := by
  have hg : 0 ≤ rowGap 218 := by norm_num [rowGap,Next431RowsValues54.gap_218,Next431Gap54.S]
  have hm : windowMass 69 70 ≤ (14325799204016254381708071:ℝ)/1000000000000000000000000000 := by
    rw [show 69 = 70-1 by omega, mass_eq_oddBin 70 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_70 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 69 70 ≤ 85 := by
    rw [show 69 = 70-1 by omega, count_eq_oddBin 70 (by omega) (by omega), PlainFiniteMass76.count_70 165 (by omega)]
    norm_num
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=69) (b:=70)
    (by omega) (by omega) 218 (by omega) hg ((14325799204016254381708071:ℝ)/1000000000000000000000000000) 85
    ((724084281607986509:ℝ)/100000000000000000000) 219531002159 126688916821119 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_218,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_218,Next431RowsValues54.gap_218,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_218])

theorem bound_69_70_220 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 69 70 ≤ ((723392570191076083:ℝ)/100000000000000000000)+261394170616/w+149633135772262/w^2 := by
  have hg : 0 ≤ rowGap 220 := by norm_num [rowGap,Next431RowsValues54.gap_220,Next431Gap54.S]
  have hm : windowMass 69 70 ≤ (14325799204016254381708071:ℝ)/1000000000000000000000000000 := by
    rw [show 69 = 70-1 by omega, mass_eq_oddBin 70 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_70 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 69 70 ≤ 85 := by
    rw [show 69 = 70-1 by omega, count_eq_oddBin 70 (by omega) (by omega), PlainFiniteMass76.count_70 165 (by omega)]
    norm_num
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=69) (b:=70)
    (by omega) (by omega) 220 (by omega) hg ((14325799204016254381708071:ℝ)/1000000000000000000000000000) 85
    ((723392570191076083:ℝ)/100000000000000000000) 261394170616 149633135772262 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_220,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_220,Next431RowsValues54.gap_220,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_220])

theorem bound_70_71_216 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 70 71 ≤ ((708549130492489297:ℝ)/100000000000000000000)+205138114484/w+118864556794245/w^2 := by
  have hg : 0 ≤ rowGap 216 := by norm_num [rowGap,Next431RowsValues54.gap_216,Next431Gap54.S]
  have hm : windowMass 70 71 ≤ (875255104977173603420677:ℝ)/62500000000000000000000000 := by
    rw [show 70 = 71-1 by omega, mass_eq_oddBin 71 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_71 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 70 71 ≤ 94 := by
    rw [show 70 = 71-1 by omega, count_eq_oddBin 71 (by omega) (by omega), PlainFiniteMass76.count_71 165 (by omega)]
    norm_num
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=70) (b:=71)
    (by omega) (by omega) 216 (by omega) hg ((875255104977173603420677:ℝ)/62500000000000000000000000) 94
    ((708549130492489297:ℝ)/100000000000000000000) 205138114484 118864556794245 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_216,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_216,Next431RowsValues54.gap_216,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_216])

theorem bound_70_71_217 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 70 71 ≤ ((708180343811861571:ℝ)/100000000000000000000)+223532127014/w+129001182180643/w^2 := by
  have hg : 0 ≤ rowGap 217 := by norm_num [rowGap,Next431RowsValues54.gap_217,Next431Gap54.S]
  have hm : windowMass 70 71 ≤ (875255104977173603420677:ℝ)/62500000000000000000000000 := by
    rw [show 70 = 71-1 by omega, mass_eq_oddBin 71 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_71 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 70 71 ≤ 94 := by
    rw [show 70 = 71-1 by omega, count_eq_oddBin 71 (by omega) (by omega), PlainFiniteMass76.count_71 165 (by omega)]
    norm_num
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=70) (b:=71)
    (by omega) (by omega) 217 (by omega) hg ((875255104977173603420677:ℝ)/62500000000000000000000000) 94
    ((708180343811861571:ℝ)/100000000000000000000) 223532127014 129001182180643 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_217,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_217,Next431RowsValues54.gap_217,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_217])

theorem bound_70_71_219 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 70 71 ≤ ((707477620682407503:ℝ)/100000000000000000000)+266010114916/w+152282053055514/w^2 := by
  have hg : 0 ≤ rowGap 219 := by norm_num [rowGap,Next431RowsValues54.gap_219,Next431Gap54.S]
  have hm : windowMass 70 71 ≤ (875255104977173603420677:ℝ)/62500000000000000000000000 := by
    rw [show 70 = 71-1 by omega, mass_eq_oddBin 71 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_71 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 70 71 ≤ 94 := by
    rw [show 70 = 71-1 by omega, count_eq_oddBin 71 (by omega) (by omega), PlainFiniteMass76.count_71 165 (by omega)]
    norm_num
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=70) (b:=71)
    (by omega) (by omega) 219 (by omega) hg ((875255104977173603420677:ℝ)/62500000000000000000000000) 94
    ((707477620682407503:ℝ)/100000000000000000000) 266010114916 152282053055514 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_219,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_219,Next431RowsValues54.gap_219,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_219])

theorem bound_71_72_215 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 71 72 ≤ ((348937729682493747:ℝ)/50000000000000000000)+211200625003/w+122376782079478/w^2 := by
  have hg : 0 ≤ rowGap 215 := by norm_num [rowGap,Next431RowsValues54.gap_215,Next431Gap54.S]
  have hm : windowMass 71 72 ≤ (27571337410785399302720961:ℝ)/2000000000000000000000000000 := by
    rw [show 71 = 72-1 by omega, mass_eq_oddBin 72 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_72 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 71 72 ≤ 105 := by
    rw [show 71 = 72-1 by omega, count_eq_oddBin 72 (by omega) (by omega), PlainFiniteMass76.count_72 165 (by omega)]
    norm_num
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=71) (b:=72)
    (by omega) (by omega) 215 (by omega) hg ((27571337410785399302720961:ℝ)/2000000000000000000000000000) 105
    ((348937729682493747:ℝ)/50000000000000000000) 211200625003 122376782079478 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_215,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_215,Next431RowsValues54.gap_215,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_215])

theorem bound_71_72_216 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 71 72 ≤ ((139499665853395107:ℝ)/20000000000000000000)+230067506945/w+132774238972294/w^2 := by
  have hg : 0 ≤ rowGap 216 := by norm_num [rowGap,Next431RowsValues54.gap_216,Next431Gap54.S]
  have hm : windowMass 71 72 ≤ (27571337410785399302720961:ℝ)/2000000000000000000000000000 := by
    rw [show 71 = 72-1 by omega, mass_eq_oddBin 72 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_72 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 71 72 ≤ 105 := by
    rw [show 71 = 72-1 by omega, count_eq_oddBin 72 (by omega) (by omega), PlainFiniteMass76.count_72 165 (by omega)]
    norm_num
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=71) (b:=72)
    (by omega) (by omega) 216 (by omega) hg ((27571337410785399302720961:ℝ)/2000000000000000000000000000) 105
    ((139499665853395107:ℝ)/20000000000000000000) 230067506945 132774238972294 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_216,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_216,Next431RowsValues54.gap_216,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_216])

theorem bound_71_72_218 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 71 72 ≤ ((139356776943118301:ℝ)/20000000000000000000)+273363242394/w+156498073720205/w^2 := by
  have hg : 0 ≤ rowGap 218 := by norm_num [rowGap,Next431RowsValues54.gap_218,Next431Gap54.S]
  have hm : windowMass 71 72 ≤ (27571337410785399302720961:ℝ)/2000000000000000000000000000 := by
    rw [show 71 = 72-1 by omega, mass_eq_oddBin 72 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_72 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 71 72 ≤ 105 := by
    rw [show 71 = 72-1 by omega, count_eq_oddBin 72 (by omega) (by omega), PlainFiniteMass76.count_72 165 (by omega)]
    norm_num
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=71) (b:=72)
    (by omega) (by omega) 218 (by omega) hg ((27571337410785399302720961:ℝ)/2000000000000000000000000000) 105
    ((139356776943118301:ℝ)/20000000000000000000) 273363242394 156498073720205 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_218,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_218,Next431RowsValues54.gap_218,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_218])

theorem bound_72_73_214 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 72 73 ≤ ((697784459725366289:ℝ)/100000000000000000000)+220735741433/w+127899023609661/w^2 := by
  have hg : 0 ≤ rowGap 214 := by norm_num [rowGap,Next431RowsValues54.gap_214,Next431Gap54.S]
  have hm : windowMass 72 73 ≤ (27552319672216330518885459:ℝ)/2000000000000000000000000000 := by
    rw [show 72 = 73-1 by omega, mass_eq_oddBin 73 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_73 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 72 73 ≤ 119 := by
    rw [show 72 = 73-1 by omega, count_eq_oddBin 73 (by omega) (by omega), PlainFiniteMass76.count_73 165 (by omega)]
    norm_num
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=72) (b:=73)
    (by omega) (by omega) 214 (by omega) hg ((27552319672216330518885459:ℝ)/2000000000000000000000000000) 119
    ((697784459725366289:ℝ)/100000000000000000000) 220735741433 127899023609661 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_214,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_214,Next431RowsValues54.gap_214,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_214])

theorem bound_72_73_215 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 72 73 ≤ ((34869704471240629:ℝ)/5000000000000000000)+240325765399/w+138693686356742/w^2 := by
  have hg : 0 ≤ rowGap 215 := by norm_num [rowGap,Next431RowsValues54.gap_215,Next431Gap54.S]
  have hm : windowMass 72 73 ≤ (27552319672216330518885459:ℝ)/2000000000000000000000000000 := by
    rw [show 72 = 73-1 by omega, mass_eq_oddBin 73 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_73 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 72 73 ≤ 119 := by
    rw [show 72 = 73-1 by omega, count_eq_oddBin 73 (by omega) (by omega), PlainFiniteMass76.count_73 165 (by omega)]
    norm_num
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=72) (b:=73)
    (by omega) (by omega) 215 (by omega) hg ((27552319672216330518885459:ℝ)/2000000000000000000000000000) 119
    ((34869704471240629:ℝ)/5000000000000000000) 240325765399 138693686356742 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_215,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_215,Next431RowsValues54.gap_215,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_215])

theorem bound_72_73_217 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 72 73 ≤ ((21770451091345393:ℝ)/3125000000000000000)+285254845031/w+163310007228686/w^2 := by
  have hg : 0 ≤ rowGap 217 := by norm_num [rowGap,Next431RowsValues54.gap_217,Next431Gap54.S]
  have hm : windowMass 72 73 ≤ (27552319672216330518885459:ℝ)/2000000000000000000000000000 := by
    rw [show 72 = 73-1 by omega, mass_eq_oddBin 73 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_73 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 72 73 ≤ 119 := by
    rw [show 72 = 73-1 by omega, count_eq_oddBin 73 (by omega) (by omega), PlainFiniteMass76.count_73 165 (by omega)]
    norm_num
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=72) (b:=73)
    (by omega) (by omega) 217 (by omega) hg ((27552319672216330518885459:ℝ)/2000000000000000000000000000) 119
    ((21770451091345393:ℝ)/3125000000000000000) 285254845031 163310007228686 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_217,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_217,Next431RowsValues54.gap_217,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_217])

theorem bound_73_74_213 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 73 74 ≤ ((705344387907652873:ℝ)/100000000000000000000)+232637235017/w+134790875726148/w^2 := by
  have hg : 0 ≤ rowGap 213 := by norm_num [rowGap,Next431RowsValues54.gap_213,Next431Gap54.S]
  have hm : windowMass 73 74 ≤ (8698314766273113900159821:ℝ)/625000000000000000000000000 := by
    rw [show 73 = 74-1 by omega, mass_eq_oddBin 74 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_74 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 73 74 ≤ 136 := by
    rw [show 73 = 74-1 by omega, count_eq_oddBin 74 (by omega) (by omega), PlainFiniteMass76.count_74 165 (by omega)]
    norm_num
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=73) (b:=74)
    (by omega) (by omega) 213 (by omega) hg ((8698314766273113900159821:ℝ)/625000000000000000000000000) 136
    ((705344387907652873:ℝ)/100000000000000000000) 232637235017 134790875726148 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_213,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_213,Next431RowsValues54.gap_213,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_213])

theorem bound_73_74_214 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 73 74 ≤ ((352466808858962179:ℝ)/50000000000000000000)+253286499626/w+146170312696756/w^2 := by
  have hg : 0 ≤ rowGap 214 := by norm_num [rowGap,Next431RowsValues54.gap_214,Next431Gap54.S]
  have hm : windowMass 73 74 ≤ (8698314766273113900159821:ℝ)/625000000000000000000000000 := by
    rw [show 73 = 74-1 by omega, mass_eq_oddBin 74 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_74 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 73 74 ≤ 136 := by
    rw [show 73 = 74-1 by omega, count_eq_oddBin 74 (by omega) (by omega), PlainFiniteMass76.count_74 165 (by omega)]
    norm_num
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=73) (b:=74)
    (by omega) (by omega) 214 (by omega) hg ((8698314766273113900159821:ℝ)/625000000000000000000000000) 136
    ((352466808858962179:ℝ)/50000000000000000000) 253286499626 146170312696756 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_214,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_214,Next431RowsValues54.gap_214,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_214])

theorem bound_73_74_216 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 73 74 ≤ ((352079258341116967:ℝ)/50000000000000000000)+300385458632/w+171974252383162/w^2 := by
  have hg : 0 ≤ rowGap 216 := by norm_num [rowGap,Next431RowsValues54.gap_216,Next431Gap54.S]
  have hm : windowMass 73 74 ≤ (8698314766273113900159821:ℝ)/625000000000000000000000000 := by
    rw [show 73 = 74-1 by omega, mass_eq_oddBin 74 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_74 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 73 74 ≤ 136 := by
    rw [show 73 = 74-1 by omega, count_eq_oddBin 74 (by omega) (by omega), PlainFiniteMass76.count_74 165 (by omega)]
    norm_num
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=73) (b:=74)
    (by omega) (by omega) 216 (by omega) hg ((8698314766273113900159821:ℝ)/625000000000000000000000000) 136
    ((352079258341116967:ℝ)/50000000000000000000) 300385458632 171974252383162 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_216,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_216,Next431RowsValues54.gap_216,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_216])
end
end Section4.Next431Rows54
