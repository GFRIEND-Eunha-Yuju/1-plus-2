import Section4.Next431RowsValues51
import Section4.Next431Rows51_02
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
namespace Section4.Next431Rows51
open scoped BigOperators Classical
open PlainMiddleWindows PlainPsiWindowRational
open PlainFoldTableCertificate
open OrdinaryLowerParametric OrdinaryLowerNumerical
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section
open Next431MiddleSource51 Next431MiddleNumeric51

theorem bound_66_67_205 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1107/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 51 66 67 ≤ ((94598631144250999:ℝ)/12500000000000000000)+31865633881/w+15142554950323/w^2 := by
  have hg : 0 ≤ rowGap 205 := by norm_num [rowGap,Next431RowsValues51.gap_205,Next431Gap51.S]
  have hm : windowMass 66 67 ≤ (74896557780695110846895299:ℝ)/5000000000000000000000000000 := by
    rw [show 66 = 67-1 by omega, mass_eq_oddBin 67 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_67 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 66 67 ≤ 61 := by
    rw [show 66 = 67-1 by omega, count_eq_oddBin 67 (by omega) (by omega), PlainFiniteMass76.count_67 165 (by omega)]
    norm_num
  exact Next431Scaled51.row_window_bound_coeffs hlo hhi w hw hs (a:=66) (b:=67)
    (by omega) (by omega) 205 (by omega) hg ((74896557780695110846895299:ℝ)/5000000000000000000000000000) 61
    ((94598631144250999:ℝ)/12500000000000000000) 31865633881 15142554950323 hm hc
    (by norm_num [rowGap,Next431RowsValues51.gap_205,Next431Gap51.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues51.row_205,Next431RowsValues51.gap_205,Next431Gap51.S])
    (by norm_num [rowMass,Next431RowsValues51.row_205])

theorem bound_66_67_207 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1107/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 51 66 67 ≤ ((756059978952095231:ℝ)/100000000000000000000)+37559975892/w+17698450217711/w^2 := by
  have hg : 0 ≤ rowGap 207 := by norm_num [rowGap,Next431RowsValues51.gap_207,Next431Gap51.S]
  have hm : windowMass 66 67 ≤ (74896557780695110846895299:ℝ)/5000000000000000000000000000 := by
    rw [show 66 = 67-1 by omega, mass_eq_oddBin 67 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_67 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 66 67 ≤ 61 := by
    rw [show 66 = 67-1 by omega, count_eq_oddBin 67 (by omega) (by omega), PlainFiniteMass76.count_67 165 (by omega)]
    norm_num
  exact Next431Scaled51.row_window_bound_coeffs hlo hhi w hw hs (a:=66) (b:=67)
    (by omega) (by omega) 207 (by omega) hg ((74896557780695110846895299:ℝ)/5000000000000000000000000000) 61
    ((756059978952095231:ℝ)/100000000000000000000) 37559975892 17698450217711 hm hc
    (by norm_num [rowGap,Next431RowsValues51.gap_207,Next431Gap51.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues51.row_207,Next431RowsValues51.gap_207,Next431Gap51.S])
    (by norm_num [rowMass,Next431RowsValues51.row_207])

theorem bound_67_68_204 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1107/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 51 67 68 ≤ ((140306094053190203:ℝ)/20000000000000000000)+30927034876/w+14695468820034/w^2 := by
  have hg : 0 ≤ rowGap 204 := by norm_num [rowGap,Next431RowsValues51.gap_204,Next431Gap51.S]
  have hm : windowMass 67 68 ≤ (69392188151827727560821219:ℝ)/5000000000000000000000000000 := by
    rw [show 67 = 68-1 by omega, mass_eq_oddBin 68 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_68 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 67 68 ≤ 64 := by
    rw [show 67 = 68-1 by omega, count_eq_oddBin 68 (by omega) (by omega), PlainFiniteMass76.count_68 165 (by omega)]
    norm_num
  exact Next431Scaled51.row_window_bound_coeffs hlo hhi w hw hs (a:=67) (b:=68)
    (by omega) (by omega) 204 (by omega) hg ((69392188151827727560821219:ℝ)/5000000000000000000000000000) 64
    ((140306094053190203:ℝ)/20000000000000000000) 30927034876 14695468820034 hm hc
    (by norm_num [rowGap,Next431RowsValues51.gap_204,Next431Gap51.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues51.row_204,Next431RowsValues51.gap_204,Next431Gap51.S])
    (by norm_num [rowMass,Next431RowsValues51.row_204])

theorem bound_67_68_206 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1107/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 51 67 68 ≤ ((140164770004543239:ℝ)/20000000000000000000)+36467423833/w+17182643985096/w^2 := by
  have hg : 0 ≤ rowGap 206 := by norm_num [rowGap,Next431RowsValues51.gap_206,Next431Gap51.S]
  have hm : windowMass 67 68 ≤ (69392188151827727560821219:ℝ)/5000000000000000000000000000 := by
    rw [show 67 = 68-1 by omega, mass_eq_oddBin 68 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_68 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 67 68 ≤ 64 := by
    rw [show 67 = 68-1 by omega, count_eq_oddBin 68 (by omega) (by omega), PlainFiniteMass76.count_68 165 (by omega)]
    norm_num
  exact Next431Scaled51.row_window_bound_coeffs hlo hhi w hw hs (a:=67) (b:=68)
    (by omega) (by omega) 206 (by omega) hg ((69392188151827727560821219:ℝ)/5000000000000000000000000000) 64
    ((140164770004543239:ℝ)/20000000000000000000) 36467423833 17182643985096 hm hc
    (by norm_num [rowGap,Next431RowsValues51.gap_206,Next431Gap51.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues51.row_206,Next431RowsValues51.gap_206,Next431Gap51.S])
    (by norm_num [rowMass,Next431RowsValues51.row_206])

theorem bound_68_69_203 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1107/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 51 68 69 ≤ ((152815623790194267:ℝ)/20000000000000000000)+35285946457/w+16765598123087/w^2 := by
  have hg : 0 ≤ rowGap 203 := by norm_num [rowGap,Next431RowsValues51.gap_203,Next431Gap51.S]
  have hm : windowMass 68 69 ≤ (18884586099853830782423301:ℝ)/1250000000000000000000000000 := by
    rw [show 68 = 69-1 by omega, mass_eq_oddBin 69 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_69 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 68 69 ≤ 79 := by
    rw [show 68 = 69-1 by omega, count_eq_oddBin 69 (by omega) (by omega), PlainFiniteMass76.count_69 165 (by omega)]
    norm_num
  exact Next431Scaled51.row_window_bound_coeffs hlo hhi w hw hs (a:=68) (b:=69)
    (by omega) (by omega) 203 (by omega) hg ((18884586099853830782423301:ℝ)/1250000000000000000000000000) 79
    ((152815623790194267:ℝ)/20000000000000000000) 35285946457 16765598123087 hm hc
    (by norm_num [rowGap,Next431RowsValues51.gap_203,Next431Gap51.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues51.row_203,Next431RowsValues51.gap_203,Next431Gap51.S])
    (by norm_num [rowMass,Next431RowsValues51.row_203])

theorem bound_68_69_205 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1107/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 51 68 69 ≤ ((152654790891969207:ℝ)/20000000000000000000)+41623096375/w+19610849853697/w^2 := by
  have hg : 0 ≤ rowGap 205 := by norm_num [rowGap,Next431RowsValues51.gap_205,Next431Gap51.S]
  have hm : windowMass 68 69 ≤ (18884586099853830782423301:ℝ)/1250000000000000000000000000 := by
    rw [show 68 = 69-1 by omega, mass_eq_oddBin 69 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_69 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 68 69 ≤ 79 := by
    rw [show 68 = 69-1 by omega, count_eq_oddBin 69 (by omega) (by omega), PlainFiniteMass76.count_69 165 (by omega)]
    norm_num
  exact Next431Scaled51.row_window_bound_coeffs hlo hhi w hw hs (a:=68) (b:=69)
    (by omega) (by omega) 205 (by omega) hg ((18884586099853830782423301:ℝ)/1250000000000000000000000000) 79
    ((152654790891969207:ℝ)/20000000000000000000) 41623096375 19610849853697 hm hc
    (by norm_num [rowGap,Next431RowsValues51.gap_205,Next431Gap51.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues51.row_205,Next431RowsValues51.gap_205,Next431Gap51.S])
    (by norm_num [rowMass,Next431RowsValues51.row_205])

theorem bound_69_70_202 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1107/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 51 69 70 ≤ ((724940191205018549:ℝ)/100000000000000000000)+35114923315/w+16682880754711/w^2 := by
  have hg : 0 ≤ rowGap 202 := by norm_num [rowGap,Next431RowsValues51.gap_202,Next431Gap51.S]
  have hm : windowMass 69 70 ≤ (14325799204016254381708071:ℝ)/1000000000000000000000000000 := by
    rw [show 69 = 70-1 by omega, mass_eq_oddBin 70 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_70 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 69 70 ≤ 85 := by
    rw [show 69 = 70-1 by omega, count_eq_oddBin 70 (by omega) (by omega), PlainFiniteMass76.count_70 165 (by omega)]
    norm_num
  exact Next431Scaled51.row_window_bound_coeffs hlo hhi w hw hs (a:=69) (b:=70)
    (by omega) (by omega) 202 (by omega) hg ((14325799204016254381708071:ℝ)/1000000000000000000000000000) 85
    ((724940191205018549:ℝ)/100000000000000000000) 35114923315 16682880754711 hm hc
    (by norm_num [rowGap,Next431RowsValues51.gap_202,Next431Gap51.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues51.row_202,Next431RowsValues51.gap_202,Next431Gap51.S])
    (by norm_num [rowMass,Next431RowsValues51.row_202])

theorem bound_69_70_204 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1107/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 51 69 70 ≤ ((724143806399366449:ℝ)/100000000000000000000)+41427767891/w+19517419526608/w^2 := by
  have hg : 0 ≤ rowGap 204 := by norm_num [rowGap,Next431RowsValues51.gap_204,Next431Gap51.S]
  have hm : windowMass 69 70 ≤ (14325799204016254381708071:ℝ)/1000000000000000000000000000 := by
    rw [show 69 = 70-1 by omega, mass_eq_oddBin 70 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_70 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 69 70 ≤ 85 := by
    rw [show 69 = 70-1 by omega, count_eq_oddBin 70 (by omega) (by omega), PlainFiniteMass76.count_70 165 (by omega)]
    norm_num
  exact Next431Scaled51.row_window_bound_coeffs hlo hhi w hw hs (a:=69) (b:=70)
    (by omega) (by omega) 204 (by omega) hg ((14325799204016254381708071:ℝ)/1000000000000000000000000000) 85
    ((724143806399366449:ℝ)/100000000000000000000) 41427767891 19517419526608 hm hc
    (by norm_num [rowGap,Next431RowsValues51.gap_204,Next431Gap51.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues51.row_204,Next431RowsValues51.gap_204,Next431Gap51.S])
    (by norm_num [rowMass,Next431RowsValues51.row_204])

theorem bound_70_71_201 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1107/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 51 70 71 ≤ ((709070768834586771:ℝ)/100000000000000000000)+35940393932/w+17073245212547/w^2 := by
  have hg : 0 ≤ rowGap 201 := by norm_num [rowGap,Next431RowsValues51.gap_201,Next431Gap51.S]
  have hm : windowMass 70 71 ≤ (875255104977173603420677:ℝ)/62500000000000000000000000 := by
    rw [show 70 = 71-1 by omega, mass_eq_oddBin 71 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_71 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 70 71 ≤ 94 := by
    rw [show 70 = 71-1 by omega, count_eq_oddBin 71 (by omega) (by omega), PlainFiniteMass76.count_71 165 (by omega)]
    norm_num
  exact Next431Scaled51.row_window_bound_coeffs hlo hhi w hw hs (a:=70) (b:=71)
    (by omega) (by omega) 201 (by omega) hg ((875255104977173603420677:ℝ)/62500000000000000000000000) 94
    ((709070768834586771:ℝ)/100000000000000000000) 35940393932 17073245212547 hm hc
    (by norm_num [rowGap,Next431RowsValues51.gap_201,Next431Gap51.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues51.row_201,Next431RowsValues51.gap_201,Next431Gap51.S])
    (by norm_num [rowMass,Next431RowsValues51.row_201])

theorem bound_70_71_203 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1107/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 51 70 71 ≤ ((708263629053929937:ℝ)/100000000000000000000)+42346409617/w+19948939538863/w^2 := by
  have hg : 0 ≤ rowGap 203 := by norm_num [rowGap,Next431RowsValues51.gap_203,Next431Gap51.S]
  have hm : windowMass 70 71 ≤ (875255104977173603420677:ℝ)/62500000000000000000000000 := by
    rw [show 70 = 71-1 by omega, mass_eq_oddBin 71 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_71 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 70 71 ≤ 94 := by
    rw [show 70 = 71-1 by omega, count_eq_oddBin 71 (by omega) (by omega), PlainFiniteMass76.count_71 165 (by omega)]
    norm_num
  exact Next431Scaled51.row_window_bound_coeffs hlo hhi w hw hs (a:=70) (b:=71)
    (by omega) (by omega) 203 (by omega) hg ((875255104977173603420677:ℝ)/62500000000000000000000000) 94
    ((708263629053929937:ℝ)/100000000000000000000) 42346409617 19948939538863 hm hc
    (by norm_num [rowGap,Next431RowsValues51.gap_203,Next431Gap51.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues51.row_203,Next431RowsValues51.gap_203,Next431Gap51.S])
    (by norm_num [rowMass,Next431RowsValues51.row_203])

theorem bound_71_72_200 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1107/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 51 71 72 ≤ ((174609666537961627:ℝ)/25000000000000000000)+37105660548/w+17625346469314/w^2 := by
  have hg : 0 ≤ rowGap 200 := by norm_num [rowGap,Next431RowsValues51.gap_200,Next431Gap51.S]
  have hm : windowMass 71 72 ≤ (27571337410785399302720961:ℝ)/2000000000000000000000000000 := by
    rw [show 71 = 72-1 by omega, mass_eq_oddBin 72 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_72 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 71 72 ≤ 105 := by
    rw [show 71 = 72-1 by omega, count_eq_oddBin 72 (by omega) (by omega), PlainFiniteMass76.count_72 165 (by omega)]
    norm_num
  exact Next431Scaled51.row_window_bound_coeffs hlo hhi w hw hs (a:=71) (b:=72)
    (by omega) (by omega) 200 (by omega) hg ((27571337410785399302720961:ℝ)/2000000000000000000000000000) 105
    ((174609666537961627:ℝ)/25000000000000000000) 37105660548 17625346469314 hm hc
    (by norm_num [rowGap,Next431RowsValues51.gap_200,Next431Gap51.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues51.row_200,Next431RowsValues51.gap_200,Next431Gap51.S])
    (by norm_num [rowMass,Next431RowsValues51.row_200])

theorem bound_71_72_202 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1107/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 51 71 72 ≤ ((174401880915213703:ℝ)/25000000000000000000)+43749776167/w+20608264461702/w^2 := by
  have hg : 0 ≤ rowGap 202 := by norm_num [rowGap,Next431RowsValues51.gap_202,Next431Gap51.S]
  have hm : windowMass 71 72 ≤ (27571337410785399302720961:ℝ)/2000000000000000000000000000 := by
    rw [show 71 = 72-1 by omega, mass_eq_oddBin 72 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_72 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 71 72 ≤ 105 := by
    rw [show 71 = 72-1 by omega, count_eq_oddBin 72 (by omega) (by omega), PlainFiniteMass76.count_72 165 (by omega)]
    norm_num
  exact Next431Scaled51.row_window_bound_coeffs hlo hhi w hw hs (a:=71) (b:=72)
    (by omega) (by omega) 202 (by omega) hg ((27571337410785399302720961:ℝ)/2000000000000000000000000000) 105
    ((174401880915213703:ℝ)/25000000000000000000) 43749776167 20608264461702 hm hc
    (by norm_num [rowGap,Next431RowsValues51.gap_202,Next431Gap51.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues51.row_202,Next431RowsValues51.gap_202,Next431Gap51.S])
    (by norm_num [rowMass,Next431RowsValues51.row_202])

theorem bound_72_73_199 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1107/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 51 72 73 ≤ ((174600714927718273:ℝ)/25000000000000000000)+38860666070/w+18457502690883/w^2 := by
  have hg : 0 ≤ rowGap 199 := by norm_num [rowGap,Next431RowsValues51.gap_199,Next431Gap51.S]
  have hm : windowMass 72 73 ≤ (27552319672216330518885459:ℝ)/2000000000000000000000000000 := by
    rw [show 72 = 73-1 by omega, mass_eq_oddBin 73 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_73 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 72 73 ≤ 119 := by
    rw [show 72 = 73-1 by omega, count_eq_oddBin 73 (by omega) (by omega), PlainFiniteMass76.count_73 165 (by omega)]
    norm_num
  exact Next431Scaled51.row_window_bound_coeffs hlo hhi w hw hs (a:=72) (b:=73)
    (by omega) (by omega) 199 (by omega) hg ((27552319672216330518885459:ℝ)/2000000000000000000000000000) 119
    ((174600714927718273:ℝ)/25000000000000000000) 38860666070 18457502690883 hm hc
    (by norm_num [rowGap,Next431RowsValues51.gap_199,Next431Gap51.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues51.row_199,Next431RowsValues51.gap_199,Next431Gap51.S])
    (by norm_num [rowMass,Next431RowsValues51.row_199])

theorem bound_72_73_201 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1107/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 51 72 73 ≤ ((697530367934281093:ℝ)/100000000000000000000)+45889707141/w+21614001918011/w^2 := by
  have hg : 0 ≤ rowGap 201 := by norm_num [rowGap,Next431RowsValues51.gap_201,Next431Gap51.S]
  have hm : windowMass 72 73 ≤ (27552319672216330518885459:ℝ)/2000000000000000000000000000 := by
    rw [show 72 = 73-1 by omega, mass_eq_oddBin 73 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_73 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 72 73 ≤ 119 := by
    rw [show 72 = 73-1 by omega, count_eq_oddBin 73 (by omega) (by omega), PlainFiniteMass76.count_73 165 (by omega)]
    norm_num
  exact Next431Scaled51.row_window_bound_coeffs hlo hhi w hw hs (a:=72) (b:=73)
    (by omega) (by omega) 201 (by omega) hg ((27552319672216330518885459:ℝ)/2000000000000000000000000000) 119
    ((697530367934281093:ℝ)/100000000000000000000) 45889707141 21614001918011 hm hc
    (by norm_num [rowGap,Next431RowsValues51.gap_201,Next431Gap51.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues51.row_201,Next431RowsValues51.gap_201,Next431Gap51.S])
    (by norm_num [rowMass,Next431RowsValues51.row_201])

theorem bound_73_74_198 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1107/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 51 73 74 ≤ ((706025781288886829:ℝ)/100000000000000000000)+41061911467/w+19501211114868/w^2 := by
  have hg : 0 ≤ rowGap 198 := by norm_num [rowGap,Next431RowsValues51.gap_198,Next431Gap51.S]
  have hm : windowMass 73 74 ≤ (8698314766273113900159821:ℝ)/625000000000000000000000000 := by
    rw [show 73 = 74-1 by omega, mass_eq_oddBin 74 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_74 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 73 74 ≤ 136 := by
    rw [show 73 = 74-1 by omega, count_eq_oddBin 74 (by omega) (by omega), PlainFiniteMass76.count_74 165 (by omega)]
    norm_num
  exact Next431Scaled51.row_window_bound_coeffs hlo hhi w hw hs (a:=73) (b:=74)
    (by omega) (by omega) 198 (by omega) hg ((8698314766273113900159821:ℝ)/625000000000000000000000000) 136
    ((706025781288886829:ℝ)/100000000000000000000) 41061911467 19501211114868 hm hc
    (by norm_num [rowGap,Next431RowsValues51.gap_198,Next431Gap51.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues51.row_198,Next431RowsValues51.gap_198,Next431Gap51.S])
    (by norm_num [rowMass,Next431RowsValues51.row_198])
end
end Section4.Next431Rows51
