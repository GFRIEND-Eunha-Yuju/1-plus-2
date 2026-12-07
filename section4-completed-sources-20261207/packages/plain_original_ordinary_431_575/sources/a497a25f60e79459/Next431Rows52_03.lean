import Section4.Next431RowsValues52
import Section4.Next431Rows52_02
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
namespace Section4.Next431Rows52
open scoped BigOperators Classical
open PlainMiddleWindows PlainPsiWindowRational
open PlainFoldTableCertificate
open OrdinaryLowerParametric OrdinaryLowerNumerical
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section
open Next431MiddleSource52 Next431MiddleNumeric52

theorem bound_67_68_208 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1129/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 52 67 68 ≤ ((351063670662222567:ℝ)/50000000000000000000)+52779797431/w+27199613512824/w^2 := by
  have hg : 0 ≤ rowGap 208 := by norm_num [rowGap,Next431RowsValues52.gap_208,Next431Gap52.S]
  have hm : windowMass 67 68 ≤ (69392188151827727560821219:ℝ)/5000000000000000000000000000 := by
    rw [show 67 = 68-1 by omega, mass_eq_oddBin 68 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_68 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 67 68 ≤ 64 := by
    rw [show 67 = 68-1 by omega, count_eq_oddBin 68 (by omega) (by omega), PlainFiniteMass76.count_68 165 (by omega)]
    norm_num
  exact Next431Scaled52.row_window_bound_coeffs hlo hhi w hw hs (a:=67) (b:=68)
    (by omega) (by omega) 208 (by omega) hg ((69392188151827727560821219:ℝ)/5000000000000000000000000000) 64
    ((351063670662222567:ℝ)/50000000000000000000) 52779797431 27199613512824 hm hc
    (by norm_num [rowGap,Next431RowsValues52.gap_208,Next431Gap52.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues52.row_208,Next431RowsValues52.gap_208,Next431Gap52.S])
    (by norm_num [rowMass,Next431RowsValues52.row_208])

theorem bound_67_68_211 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1129/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 52 67 68 ≤ ((140210762684770169:ℝ)/20000000000000000000)+67679170887/w+34447161473035/w^2 := by
  have hg : 0 ≤ rowGap 211 := by norm_num [rowGap,Next431RowsValues52.gap_211,Next431Gap52.S]
  have hm : windowMass 67 68 ≤ (69392188151827727560821219:ℝ)/5000000000000000000000000000 := by
    rw [show 67 = 68-1 by omega, mass_eq_oddBin 68 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_68 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 67 68 ≤ 64 := by
    rw [show 67 = 68-1 by omega, count_eq_oddBin 68 (by omega) (by omega), PlainFiniteMass76.count_68 165 (by omega)]
    norm_num
  exact Next431Scaled52.row_window_bound_coeffs hlo hhi w hw hs (a:=67) (b:=68)
    (by omega) (by omega) 211 (by omega) hg ((69392188151827727560821219:ℝ)/5000000000000000000000000000) 64
    ((140210762684770169:ℝ)/20000000000000000000) 67679170887 34447161473035 hm hc
    (by norm_num [rowGap,Next431RowsValues52.gap_211,Next431Gap52.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues52.row_211,Next431RowsValues52.gap_211,Next431Gap52.S])
    (by norm_num [rowMass,Next431RowsValues52.row_211])

theorem bound_68_69_207 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1129/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 52 68 69 ≤ ((152948576277451497:ℝ)/20000000000000000000)+60170874828/w+31006859661167/w^2 := by
  have hg : 0 ≤ rowGap 207 := by norm_num [rowGap,Next431RowsValues52.gap_207,Next431Gap52.S]
  have hm : windowMass 68 69 ≤ (18884586099853830782423301:ℝ)/1250000000000000000000000000 := by
    rw [show 68 = 69-1 by omega, mass_eq_oddBin 69 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_69 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 68 69 ≤ 79 := by
    rw [show 68 = 69-1 by omega, count_eq_oddBin 69 (by omega) (by omega), PlainFiniteMass76.count_69 165 (by omega)]
    norm_num
  exact Next431Scaled52.row_window_bound_coeffs hlo hhi w hw hs (a:=68) (b:=69)
    (by omega) (by omega) 207 (by omega) hg ((18884586099853830782423301:ℝ)/1250000000000000000000000000) 79
    ((152948576277451497:ℝ)/20000000000000000000) 60170874828 31006859661167 hm hc
    (by norm_num [rowGap,Next431RowsValues52.gap_207,Next431Gap52.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues52.row_207,Next431RowsValues52.gap_207,Next431Gap52.S])
    (by norm_num [rowMass,Next431RowsValues52.row_207])

theorem bound_68_69_210 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1129/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 52 68 69 ≤ ((763518693885363867:ℝ)/100000000000000000000)+77256908509/w+39319888572828/w^2 := by
  have hg : 0 ≤ rowGap 210 := by norm_num [rowGap,Next431RowsValues52.gap_210,Next431Gap52.S]
  have hm : windowMass 68 69 ≤ (18884586099853830782423301:ℝ)/1250000000000000000000000000 := by
    rw [show 68 = 69-1 by omega, mass_eq_oddBin 69 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_69 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 68 69 ≤ 79 := by
    rw [show 68 = 69-1 by omega, count_eq_oddBin 69 (by omega) (by omega), PlainFiniteMass76.count_69 165 (by omega)]
    norm_num
  exact Next431Scaled52.row_window_bound_coeffs hlo hhi w hw hs (a:=68) (b:=69)
    (by omega) (by omega) 210 (by omega) hg ((18884586099853830782423301:ℝ)/1250000000000000000000000000) 79
    ((763518693885363867:ℝ)/100000000000000000000) 77256908509 39319888572828 hm hc
    (by norm_num [rowGap,Next431RowsValues52.gap_210,Next431Gap52.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues52.row_210,Next431RowsValues52.gap_210,Next431Gap52.S])
    (by norm_num [rowMass,Next431RowsValues52.row_210])

theorem bound_69_70_206 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1129/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 52 69 70 ≤ ((72558885991849967:ℝ)/10000000000000000000)+59761258736/w+30794261691739/w^2 := by
  have hg : 0 ≤ rowGap 206 := by norm_num [rowGap,Next431RowsValues52.gap_206,Next431Gap52.S]
  have hm : windowMass 69 70 ≤ (14325799204016254381708071:ℝ)/1000000000000000000000000000 := by
    rw [show 69 = 70-1 by omega, mass_eq_oddBin 70 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_70 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 69 70 ≤ 85 := by
    rw [show 69 = 70-1 by omega, count_eq_oddBin 70 (by omega) (by omega), PlainFiniteMass76.count_70 165 (by omega)]
    norm_num
  exact Next431Scaled52.row_window_bound_coeffs hlo hhi w hw hs (a:=69) (b:=70)
    (by omega) (by omega) 206 (by omega) hg ((14325799204016254381708071:ℝ)/1000000000000000000000000000) 85
    ((72558885991849967:ℝ)/10000000000000000000) 59761258736 30794261691739 hm hc
    (by norm_num [rowGap,Next431RowsValues52.gap_206,Next431Gap52.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues52.row_206,Next431RowsValues52.gap_206,Next431Gap52.S])
    (by norm_num [rowMass,Next431RowsValues52.row_206])

theorem bound_69_70_209 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1129/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 52 69 70 ≤ ((724376472880676391:ℝ)/100000000000000000000)+76766790976/w+39069130688774/w^2 := by
  have hg : 0 ≤ rowGap 209 := by norm_num [rowGap,Next431RowsValues52.gap_209,Next431Gap52.S]
  have hm : windowMass 69 70 ≤ (14325799204016254381708071:ℝ)/1000000000000000000000000000 := by
    rw [show 69 = 70-1 by omega, mass_eq_oddBin 70 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_70 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 69 70 ≤ 85 := by
    rw [show 69 = 70-1 by omega, count_eq_oddBin 70 (by omega) (by omega), PlainFiniteMass76.count_70 165 (by omega)]
    norm_num
  exact Next431Scaled52.row_window_bound_coeffs hlo hhi w hw hs (a:=69) (b:=70)
    (by omega) (by omega) 209 (by omega) hg ((14325799204016254381708071:ℝ)/1000000000000000000000000000) 85
    ((724376472880676391:ℝ)/100000000000000000000) 76766790976 39069130688774 hm hc
    (by norm_num [rowGap,Next431RowsValues52.gap_209,Next431Gap52.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues52.row_209,Next431RowsValues52.gap_209,Next431Gap52.S])
    (by norm_num [rowMass,Next431RowsValues52.row_209])

theorem bound_70_71_205 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1129/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 52 70 71 ≤ ((709721463791050943:ℝ)/100000000000000000000)+61068700944/w+31465450210585/w^2 := by
  have hg : 0 ≤ rowGap 205 := by norm_num [rowGap,Next431RowsValues52.gap_205,Next431Gap52.S]
  have hm : windowMass 70 71 ≤ (875255104977173603420677:ℝ)/62500000000000000000000000 := by
    rw [show 70 = 71-1 by omega, mass_eq_oddBin 71 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_71 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 70 71 ≤ 94 := by
    rw [show 70 = 71-1 by omega, count_eq_oddBin 71 (by omega) (by omega), PlainFiniteMass76.count_71 165 (by omega)]
    norm_num
  exact Next431Scaled52.row_window_bound_coeffs hlo hhi w hw hs (a:=70) (b:=71)
    (by omega) (by omega) 205 (by omega) hg ((875255104977173603420677:ℝ)/62500000000000000000000000) 94
    ((709721463791050943:ℝ)/100000000000000000000) 61068700944 31465450210585 hm hc
    (by norm_num [rowGap,Next431RowsValues52.gap_205,Next431Gap52.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues52.row_205,Next431RowsValues52.gap_205,Next431Gap52.S])
    (by norm_num [rowMass,Next431RowsValues52.row_205])

theorem bound_70_71_208 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1129/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 52 70 71 ≤ ((177120957331300003:ℝ)/25000000000000000000)+78501889738/w+39949432346960/w^2 := by
  have hg : 0 ≤ rowGap 208 := by norm_num [rowGap,Next431RowsValues52.gap_208,Next431Gap52.S]
  have hm : windowMass 70 71 ≤ (875255104977173603420677:ℝ)/62500000000000000000000000 := by
    rw [show 70 = 71-1 by omega, mass_eq_oddBin 71 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_71 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 70 71 ≤ 94 := by
    rw [show 70 = 71-1 by omega, count_eq_oddBin 71 (by omega) (by omega), PlainFiniteMass76.count_71 165 (by omega)]
    norm_num
  exact Next431Scaled52.row_window_bound_coeffs hlo hhi w hw hs (a:=70) (b:=71)
    (by omega) (by omega) 208 (by omega) hg ((875255104977173603420677:ℝ)/62500000000000000000000000) 94
    ((177120957331300003:ℝ)/25000000000000000000) 78501889738 39949432346960 hm hc
    (by norm_num [rowGap,Next431RowsValues52.gap_208,Next431Gap52.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues52.row_208,Next431RowsValues52.gap_208,Next431Gap52.S])
    (by norm_num [rowMass,Next431RowsValues52.row_208])

theorem bound_71_72_204 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1129/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 52 71 72 ≤ ((699093758909655957:ℝ)/100000000000000000000)+62998812946/w+32457408477140/w^2 := by
  have hg : 0 ≤ rowGap 204 := by norm_num [rowGap,Next431RowsValues52.gap_204,Next431Gap52.S]
  have hm : windowMass 71 72 ≤ (27571337410785399302720961:ℝ)/2000000000000000000000000000 := by
    rw [show 71 = 72-1 by omega, mass_eq_oddBin 72 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_72 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 71 72 ≤ 105 := by
    rw [show 71 = 72-1 by omega, count_eq_oddBin 72 (by omega) (by omega), PlainFiniteMass76.count_72 165 (by omega)]
    norm_num
  exact Next431Scaled52.row_window_bound_coeffs hlo hhi w hw hs (a:=71) (b:=72)
    (by omega) (by omega) 204 (by omega) hg ((27571337410785399302720961:ℝ)/2000000000000000000000000000) 105
    ((699093758909655957:ℝ)/100000000000000000000) 62998812946 32457408477140 hm hc
    (by norm_num [rowGap,Next431RowsValues52.gap_204,Next431Gap52.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues52.row_204,Next431RowsValues52.gap_204,Next431Gap52.S])
    (by norm_num [rowMass,Next431RowsValues52.row_204])

theorem bound_71_72_207 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1129/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 52 71 72 ≤ ((4361399205360793:ℝ)/625000000000000000)+80986522617/w+41211648916741/w^2 := by
  have hg : 0 ≤ rowGap 207 := by norm_num [rowGap,Next431RowsValues52.gap_207,Next431Gap52.S]
  have hm : windowMass 71 72 ≤ (27571337410785399302720961:ℝ)/2000000000000000000000000000 := by
    rw [show 71 = 72-1 by omega, mass_eq_oddBin 72 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_72 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 71 72 ≤ 105 := by
    rw [show 71 = 72-1 by omega, count_eq_oddBin 72 (by omega) (by omega), PlainFiniteMass76.count_72 165 (by omega)]
    norm_num
  exact Next431Scaled52.row_window_bound_coeffs hlo hhi w hw hs (a:=71) (b:=72)
    (by omega) (by omega) 207 (by omega) hg ((27571337410785399302720961:ℝ)/2000000000000000000000000000) 105
    ((4361399205360793:ℝ)/625000000000000000) 80986522617 41211648916741 hm hc
    (by norm_num [rowGap,Next431RowsValues52.gap_207,Next431Gap52.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues52.row_207,Next431RowsValues52.gap_207,Next431Gap52.S])
    (by norm_num [rowMass,Next431RowsValues52.row_207])

theorem bound_72_73_203 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1129/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 52 72 73 ≤ ((699071040642053269:ℝ)/100000000000000000000)+65923244480/w+33961547335174/w^2 := by
  have hg : 0 ≤ rowGap 203 := by norm_num [rowGap,Next431RowsValues52.gap_203,Next431Gap52.S]
  have hm : windowMass 72 73 ≤ (27552319672216330518885459:ℝ)/2000000000000000000000000000 := by
    rw [show 72 = 73-1 by omega, mass_eq_oddBin 73 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_73 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 72 73 ≤ 119 := by
    rw [show 72 = 73-1 by omega, count_eq_oddBin 73 (by omega) (by omega), PlainFiniteMass76.count_73 165 (by omega)]
    norm_num
  exact Next431Scaled52.row_window_bound_coeffs hlo hhi w hw hs (a:=72) (b:=73)
    (by omega) (by omega) 203 (by omega) hg ((27552319672216330518885459:ℝ)/2000000000000000000000000000) 119
    ((699071040642053269:ℝ)/100000000000000000000) 65923244480 33961547335174 hm hc
    (by norm_num [rowGap,Next431RowsValues52.gap_203,Next431Gap52.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues52.row_203,Next431RowsValues52.gap_203,Next431Gap52.S])
    (by norm_num [rowMass,Next431RowsValues52.row_203])

theorem bound_72_73_206 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1129/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 52 72 73 ≤ ((348875059854755151:ℝ)/50000000000000000000)+84725028302/w+43111966368435/w^2 := by
  have hg : 0 ≤ rowGap 206 := by norm_num [rowGap,Next431RowsValues52.gap_206,Next431Gap52.S]
  have hm : windowMass 72 73 ≤ (27552319672216330518885459:ℝ)/2000000000000000000000000000 := by
    rw [show 72 = 73-1 by omega, mass_eq_oddBin 73 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_73 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 72 73 ≤ 119 := by
    rw [show 72 = 73-1 by omega, count_eq_oddBin 73 (by omega) (by omega), PlainFiniteMass76.count_73 165 (by omega)]
    norm_num
  exact Next431Scaled52.row_window_bound_coeffs hlo hhi w hw hs (a:=72) (b:=73)
    (by omega) (by omega) 206 (by omega) hg ((27552319672216330518885459:ℝ)/2000000000000000000000000000) 119
    ((348875059854755151:ℝ)/50000000000000000000) 84725028302 43111966368435 hm hc
    (by norm_num [rowGap,Next431RowsValues52.gap_206,Next431Gap52.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues52.row_206,Next431RowsValues52.gap_206,Next431Gap52.S])
    (by norm_num [rowMass,Next431RowsValues52.row_206])

theorem bound_73_74_202 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1129/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 52 73 74 ≤ ((706711712014201:ℝ)/100000000000000000)+69638202649/w+35871825989797/w^2 := by
  have hg : 0 ≤ rowGap 202 := by norm_num [rowGap,Next431RowsValues52.gap_202,Next431Gap52.S]
  have hm : windowMass 73 74 ≤ (8698314766273113900159821:ℝ)/625000000000000000000000000 := by
    rw [show 73 = 74-1 by omega, mass_eq_oddBin 74 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_74 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 73 74 ≤ 136 := by
    rw [show 73 = 74-1 by omega, count_eq_oddBin 74 (by omega) (by omega), PlainFiniteMass76.count_74 165 (by omega)]
    norm_num
  exact Next431Scaled52.row_window_bound_coeffs hlo hhi w hw hs (a:=73) (b:=74)
    (by omega) (by omega) 202 (by omega) hg ((8698314766273113900159821:ℝ)/625000000000000000000000000) 136
    ((706711712014201:ℝ)/100000000000000000) 69638202649 35871825989797 hm hc
    (by norm_num [rowGap,Next431RowsValues52.gap_202,Next431Gap52.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues52.row_202,Next431RowsValues52.gap_202,Next431Gap52.S])
    (by norm_num [rowMass,Next431RowsValues52.row_202])

theorem bound_73_74_205 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1129/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 52 73 74 ≤ ((705323585470051901:ℝ)/100000000000000000000)+89473258088/w+45524481155739/w^2 := by
  have hg : 0 ≤ rowGap 205 := by norm_num [rowGap,Next431RowsValues52.gap_205,Next431Gap52.S]
  have hm : windowMass 73 74 ≤ (8698314766273113900159821:ℝ)/625000000000000000000000000 := by
    rw [show 73 = 74-1 by omega, mass_eq_oddBin 74 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_74 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 73 74 ≤ 136 := by
    rw [show 73 = 74-1 by omega, count_eq_oddBin 74 (by omega) (by omega), PlainFiniteMass76.count_74 165 (by omega)]
    norm_num
  exact Next431Scaled52.row_window_bound_coeffs hlo hhi w hw hs (a:=73) (b:=74)
    (by omega) (by omega) 205 (by omega) hg ((8698314766273113900159821:ℝ)/625000000000000000000000000) 136
    ((705323585470051901:ℝ)/100000000000000000000) 89473258088 45524481155739 hm hc
    (by norm_num [rowGap,Next431RowsValues52.gap_205,Next431Gap52.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues52.row_205,Next431RowsValues52.gap_205,Next431Gap52.S])
    (by norm_num [rowMass,Next431RowsValues52.row_205])

theorem bound_74_75_201 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1129/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 52 74 75 ≤ ((159442030392985521:ℝ)/25000000000000000000)+65678640006/w+33829564733070/w^2 := by
  have hg : 0 ≤ rowGap 201 := by norm_num [rowGap,Next431RowsValues52.gap_201,Next431Gap52.S]
  have hm : windowMass 74 75 ≤ (62753023808805889765694089:ℝ)/5000000000000000000000000000 := by
    rw [show 74 = 75-1 by omega, mass_eq_oddBin 75 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_75 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 74 75 ≤ 139 := by
    rw [show 74 = 75-1 by omega, count_eq_oddBin 75 (by omega) (by omega), PlainFiniteMass76.count_75 165 (by omega)]
    norm_num
  exact Next431Scaled52.row_window_bound_coeffs hlo hhi w hw hs (a:=74) (b:=75)
    (by omega) (by omega) 201 (by omega) hg ((62753023808805889765694089:ℝ)/5000000000000000000000000000) 139
    ((159442030392985521:ℝ)/25000000000000000000) 65678640006 33829564733070 hm hc
    (by norm_num [rowGap,Next431RowsValues52.gap_201,Next431Gap52.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues52.row_201,Next431RowsValues52.gap_201,Next431Gap52.S])
    (by norm_num [rowMass,Next431RowsValues52.row_201])
end
end Section4.Next431Rows52
