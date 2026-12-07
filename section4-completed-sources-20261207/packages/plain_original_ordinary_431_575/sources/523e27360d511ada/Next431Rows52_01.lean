import Section4.Next431RowsValues52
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

theorem bound_52_53_224 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1129/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 52 52 53 ≤ ((424681375120174263:ℝ)/50000000000000000000)+35894546573/w+18414686534775/w^2 := by
  have hg : 0 ≤ rowGap 224 := by norm_num [rowGap,Next431RowsValues52.gap_224,Next431Gap52.S]
  have hm : windowMass 52 53 ≤ (168962811335824959887451047:ℝ)/10000000000000000000000000000 := by
    rw [show 52 = 53-1 by omega, mass_eq_oddBin 53 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_53 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 52 53 ≤ 12 := by
    rw [show 52 = 53-1 by omega, count_eq_oddBin 53 (by omega) (by omega), PlainFiniteMass76.count_53 165 (by omega)]
    norm_num
  exact Next431Scaled52.row_window_bound_coeffs hlo hhi w hw hs (a:=52) (b:=53)
    (by omega) (by omega) 224 (by omega) hg ((168962811335824959887451047:ℝ)/10000000000000000000000000000) 12
    ((424681375120174263:ℝ)/50000000000000000000) 35894546573 18414686534775 hm hc
    (by norm_num [rowGap,Next431RowsValues52.gap_224,Next431Gap52.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues52.row_224,Next431RowsValues52.gap_224,Next431Gap52.S])
    (by norm_num [rowMass,Next431RowsValues52.row_224])

theorem bound_52_53_226 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1129/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 52 52 53 ≤ ((424452969053038353:ℝ)/50000000000000000000)+42640974295/w+21690911533655/w^2 := by
  have hg : 0 ≤ rowGap 226 := by norm_num [rowGap,Next431RowsValues52.gap_226,Next431Gap52.S]
  have hm : windowMass 52 53 ≤ (168962811335824959887451047:ℝ)/10000000000000000000000000000 := by
    rw [show 52 = 53-1 by omega, mass_eq_oddBin 53 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_53 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 52 53 ≤ 12 := by
    rw [show 52 = 53-1 by omega, count_eq_oddBin 53 (by omega) (by omega), PlainFiniteMass76.count_53 165 (by omega)]
    norm_num
  exact Next431Scaled52.row_window_bound_coeffs hlo hhi w hw hs (a:=52) (b:=53)
    (by omega) (by omega) 226 (by omega) hg ((168962811335824959887451047:ℝ)/10000000000000000000000000000) 12
    ((424452969053038353:ℝ)/50000000000000000000) 42640974295 21690911533655 hm hc
    (by norm_num [rowGap,Next431RowsValues52.gap_226,Next431Gap52.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues52.row_226,Next431RowsValues52.gap_226,Next431Gap52.S])
    (by norm_num [rowMass,Next431RowsValues52.row_226])

theorem bound_53_54_223 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1129/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 52 53 54 ≤ ((438930122308366653:ℝ)/50000000000000000000)+38583083852/w+19795312121554/w^2 := by
  have hg : 0 ≤ rowGap 223 := by norm_num [rowGap,Next431RowsValues52.gap_223,Next431Gap52.S]
  have hm : windowMass 53 54 ≤ (174581653905581023613540729:ℝ)/10000000000000000000000000000 := by
    rw [show 53 = 54-1 by omega, mass_eq_oddBin 54 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_54 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 53 54 ≤ 14 := by
    rw [show 53 = 54-1 by omega, count_eq_oddBin 54 (by omega) (by omega), PlainFiniteMass76.count_54 165 (by omega)]
    norm_num
  exact Next431Scaled52.row_window_bound_coeffs hlo hhi w hw hs (a:=53) (b:=54)
    (by omega) (by omega) 223 (by omega) hg ((174581653905581023613540729:ℝ)/10000000000000000000000000000) 14
    ((438930122308366653:ℝ)/50000000000000000000) 38583083852 19795312121554 hm hc
    (by norm_num [rowGap,Next431RowsValues52.gap_223,Next431Gap52.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues52.row_223,Next431RowsValues52.gap_223,Next431Gap52.S])
    (by norm_num [rowMass,Next431RowsValues52.row_223])

theorem bound_53_54_225 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1129/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 52 53 54 ≤ ((438683155542429239:ℝ)/50000000000000000000)+45843934739/w+23321455780317/w^2 := by
  have hg : 0 ≤ rowGap 225 := by norm_num [rowGap,Next431RowsValues52.gap_225,Next431Gap52.S]
  have hm : windowMass 53 54 ≤ (174581653905581023613540729:ℝ)/10000000000000000000000000000 := by
    rw [show 53 = 54-1 by omega, mass_eq_oddBin 54 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_54 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 53 54 ≤ 14 := by
    rw [show 53 = 54-1 by omega, count_eq_oddBin 54 (by omega) (by omega), PlainFiniteMass76.count_54 165 (by omega)]
    norm_num
  exact Next431Scaled52.row_window_bound_coeffs hlo hhi w hw hs (a:=53) (b:=54)
    (by omega) (by omega) 225 (by omega) hg ((174581653905581023613540729:ℝ)/10000000000000000000000000000) 14
    ((438683155542429239:ℝ)/50000000000000000000) 45843934739 23321455780317 hm hc
    (by norm_num [rowGap,Next431RowsValues52.gap_225,Next431Gap52.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues52.row_225,Next431RowsValues52.gap_225,Next431Gap52.S])
    (by norm_num [rowMass,Next431RowsValues52.row_225])

theorem bound_54_55_222 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1129/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 52 54 55 ≤ ((889213443267344891:ℝ)/100000000000000000000)+40643068235/w+20853489934957/w^2 := by
  have hg : 0 ≤ rowGap 222 := by norm_num [rowGap,Next431RowsValues52.gap_222,Next431Gap52.S]
  have hm : windowMass 54 55 ≤ (35357318573591252678367669:ℝ)/2000000000000000000000000000 := by
    rw [show 54 = 55-1 by omega, mass_eq_oddBin 55 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_55 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 54 55 ≤ 16 := by
    rw [show 54 = 55-1 by omega, count_eq_oddBin 55 (by omega) (by omega), PlainFiniteMass76.count_55 165 (by omega)]
    norm_num
  exact Next431Scaled52.row_window_bound_coeffs hlo hhi w hw hs (a:=54) (b:=55)
    (by omega) (by omega) 222 (by omega) hg ((35357318573591252678367669:ℝ)/2000000000000000000000000000) 16
    ((889213443267344891:ℝ)/100000000000000000000) 40643068235 20853489934957 hm hc
    (by norm_num [rowGap,Next431RowsValues52.gap_222,Next431Gap52.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues52.row_222,Next431RowsValues52.gap_222,Next431Gap52.S])
    (by norm_num [rowMass,Next431RowsValues52.row_222])

theorem bound_54_55_224 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1129/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 52 54 55 ≤ ((888692284040557689:ℝ)/100000000000000000000)+48261574152/w+24552915379699/w^2 := by
  have hg : 0 ≤ rowGap 224 := by norm_num [rowGap,Next431RowsValues52.gap_224,Next431Gap52.S]
  have hm : windowMass 54 55 ≤ (35357318573591252678367669:ℝ)/2000000000000000000000000000 := by
    rw [show 54 = 55-1 by omega, mass_eq_oddBin 55 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_55 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 54 55 ≤ 16 := by
    rw [show 54 = 55-1 by omega, count_eq_oddBin 55 (by omega) (by omega), PlainFiniteMass76.count_55 165 (by omega)]
    norm_num
  exact Next431Scaled52.row_window_bound_coeffs hlo hhi w hw hs (a:=54) (b:=55)
    (by omega) (by omega) 224 (by omega) hg ((35357318573591252678367669:ℝ)/2000000000000000000000000000) 16
    ((888692284040557689:ℝ)/100000000000000000000) 48261574152 24552915379699 hm hc
    (by norm_num [rowGap,Next431RowsValues52.gap_224,Next431Gap52.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues52.row_224,Next431RowsValues52.gap_224,Next431Gap52.S])
    (by norm_num [rowMass,Next431RowsValues52.row_224])

theorem bound_55_56_221 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1129/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 52 55 56 ≤ ((976908398115415183:ℝ)/100000000000000000000)+46816459009/w+24022617328749/w^2 := by
  have hg : 0 ≤ rowGap 221 := by norm_num [rowGap,Next431RowsValues52.gap_221,Next431Gap52.S]
  have hm : windowMass 55 56 ≤ (194160556433195626833077609:ℝ)/10000000000000000000000000000 := by
    rw [show 55 = 56-1 by omega, mass_eq_oddBin 56 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_56 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 55 56 ≤ 20 := by
    rw [show 55 = 56-1 by omega, count_eq_oddBin 56 (by omega) (by omega), PlainFiniteMass76.count_56 165 (by omega)]
    norm_num
  exact Next431Scaled52.row_window_bound_coeffs hlo hhi w hw hs (a:=55) (b:=56)
    (by omega) (by omega) 221 (by omega) hg ((194160556433195626833077609:ℝ)/10000000000000000000000000000) 20
    ((976908398115415183:ℝ)/100000000000000000000) 46816459009 24022617328749 hm hc
    (by norm_num [rowGap,Next431RowsValues52.gap_221,Next431Gap52.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues52.row_221,Next431RowsValues52.gap_221,Next431Gap52.S])
    (by norm_num [rowMass,Next431RowsValues52.row_221])

theorem bound_55_56_223 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1129/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 52 55 56 ≤ ((976310109065345237:ℝ)/100000000000000000000)+55581903786/w+28279017316506/w^2 := by
  have hg : 0 ≤ rowGap 223 := by norm_num [rowGap,Next431RowsValues52.gap_223,Next431Gap52.S]
  have hm : windowMass 55 56 ≤ (194160556433195626833077609:ℝ)/10000000000000000000000000000 := by
    rw [show 55 = 56-1 by omega, mass_eq_oddBin 56 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_56 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 55 56 ≤ 20 := by
    rw [show 55 = 56-1 by omega, count_eq_oddBin 56 (by omega) (by omega), PlainFiniteMass76.count_56 165 (by omega)]
    norm_num
  exact Next431Scaled52.row_window_bound_coeffs hlo hhi w hw hs (a:=55) (b:=56)
    (by omega) (by omega) 223 (by omega) hg ((194160556433195626833077609:ℝ)/10000000000000000000000000000) 20
    ((976310109065345237:ℝ)/100000000000000000000) 55581903786 28279017316506 hm hc
    (by norm_num [rowGap,Next431RowsValues52.gap_223,Next431Gap52.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues52.row_223,Next431RowsValues52.gap_223,Next431Gap52.S])
    (by norm_num [rowMass,Next431RowsValues52.row_223])

theorem bound_56_57_220 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1129/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 52 56 57 ≤ ((861370930847728219:ℝ)/100000000000000000000)+43183994194/w+22159883138599/w^2 := by
  have hg : 0 ≤ rowGap 220 := by norm_num [rowGap,Next431RowsValues52.gap_220,Next431Gap52.S]
  have hm : windowMass 56 57 ≤ (34228404601797476574575129:ℝ)/2000000000000000000000000000 := by
    rw [show 56 = 57-1 by omega, mass_eq_oddBin 57 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_57 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 56 57 ≤ 20 := by
    rw [show 56 = 57-1 by omega, count_eq_oddBin 57 (by omega) (by omega), PlainFiniteMass76.count_57 165 (by omega)]
    norm_num
  exact Next431Scaled52.row_window_bound_coeffs hlo hhi w hw hs (a:=56) (b:=57)
    (by omega) (by omega) 220 (by omega) hg ((34228404601797476574575129:ℝ)/2000000000000000000000000000) 20
    ((861370930847728219:ℝ)/100000000000000000000) 43183994194 22159883138599 hm hc
    (by norm_num [rowGap,Next431RowsValues52.gap_220,Next431Gap52.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues52.row_220,Next431RowsValues52.gap_220,Next431Gap52.S])
    (by norm_num [rowMass,Next431RowsValues52.row_220])

theorem bound_56_57_222 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1129/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 52 56 57 ≤ ((430410997516160597:ℝ)/50000000000000000000)+51230812587/w+26066862418696/w^2 := by
  have hg : 0 ≤ rowGap 222 := by norm_num [rowGap,Next431RowsValues52.gap_222,Next431Gap52.S]
  have hm : windowMass 56 57 ≤ (34228404601797476574575129:ℝ)/2000000000000000000000000000 := by
    rw [show 56 = 57-1 by omega, mass_eq_oddBin 57 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_57 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 56 57 ≤ 20 := by
    rw [show 56 = 57-1 by omega, count_eq_oddBin 57 (by omega) (by omega), PlainFiniteMass76.count_57 165 (by omega)]
    norm_num
  exact Next431Scaled52.row_window_bound_coeffs hlo hhi w hw hs (a:=56) (b:=57)
    (by omega) (by omega) 222 (by omega) hg ((34228404601797476574575129:ℝ)/2000000000000000000000000000) 20
    ((430410997516160597:ℝ)/50000000000000000000) 51230812587 26066862418696 hm hc
    (by norm_num [rowGap,Next431RowsValues52.gap_222,Next431Gap52.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues52.row_222,Next431RowsValues52.gap_222,Next431Gap52.S])
    (by norm_num [rowMass,Next431RowsValues52.row_222])

theorem bound_57_58_219 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1129/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 52 57 58 ≤ ((364396303271487053:ℝ)/50000000000000000000)+37866742844/w+19432053025995/w^2 := by
  have hg : 0 ≤ rowGap 219 := by norm_num [rowGap,Next431RowsValues52.gap_219,Next431Gap52.S]
  have hm : windowMass 57 58 ≤ (144751861343379682670987177:ℝ)/10000000000000000000000000000 := by
    rw [show 57 = 58-1 by omega, mass_eq_oddBin 58 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_58 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 57 58 ≤ 19 := by
    rw [show 57 = 58-1 by omega, count_eq_oddBin 58 (by omega) (by omega), PlainFiniteMass76.count_58 165 (by omega)]
    norm_num
  exact Next431Scaled52.row_window_bound_coeffs hlo hhi w hw hs (a:=57) (b:=58)
    (by omega) (by omega) 219 (by omega) hg ((144751861343379682670987177:ℝ)/10000000000000000000000000000) 19
    ((364396303271487053:ℝ)/50000000000000000000) 37866742844 19432053025995 hm hc
    (by norm_num [rowGap,Next431RowsValues52.gap_219,Next431Gap52.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues52.row_219,Next431RowsValues52.gap_219,Next431Gap52.S])
    (by norm_num [rowMass,Next431RowsValues52.row_219])

theorem bound_57_58_221 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1129/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 52 57 58 ≤ ((145662241174962959:ℝ)/20000000000000000000)+44849453833/w+22821486462312/w^2 := by
  have hg : 0 ≤ rowGap 221 := by norm_num [rowGap,Next431RowsValues52.gap_221,Next431Gap52.S]
  have hm : windowMass 57 58 ≤ (144751861343379682670987177:ℝ)/10000000000000000000000000000 := by
    rw [show 57 = 58-1 by omega, mass_eq_oddBin 58 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_58 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 57 58 ≤ 19 := by
    rw [show 57 = 58-1 by omega, count_eq_oddBin 58 (by omega) (by omega), PlainFiniteMass76.count_58 165 (by omega)]
    norm_num
  exact Next431Scaled52.row_window_bound_coeffs hlo hhi w hw hs (a:=57) (b:=58)
    (by omega) (by omega) 221 (by omega) hg ((144751861343379682670987177:ℝ)/10000000000000000000000000000) 19
    ((145662241174962959:ℝ)/20000000000000000000) 44849453833 22821486462312 hm hc
    (by norm_num [rowGap,Next431RowsValues52.gap_221,Next431Gap52.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues52.row_221,Next431RowsValues52.gap_221,Next431Gap52.S])
    (by norm_num [rowMass,Next431RowsValues52.row_221])

theorem bound_58_59_218 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1129/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 52 58 59 ≤ ((236378386034019243:ℝ)/25000000000000000000)+51415460909/w+26386554592033/w^2 := by
  have hg : 0 ≤ rowGap 218 := by norm_num [rowGap,Next431RowsValues52.gap_218,Next431Gap52.S]
  have hm : windowMass 58 59 ≤ (11733080524904919278789959:ℝ)/625000000000000000000000000 := by
    rw [show 58 = 59-1 by omega, mass_eq_oddBin 59 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_59 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 58 59 ≤ 28 := by
    rw [show 58 = 59-1 by omega, count_eq_oddBin 59 (by omega) (by omega), PlainFiniteMass76.count_59 165 (by omega)]
    norm_num
  exact Next431Scaled52.row_window_bound_coeffs hlo hhi w hw hs (a:=58) (b:=59)
    (by omega) (by omega) 218 (by omega) hg ((11733080524904919278789959:ℝ)/625000000000000000000000000) 28
    ((236378386034019243:ℝ)/25000000000000000000) 51415460909 26386554592033 hm hc
    (by norm_num [rowGap,Next431RowsValues52.gap_218,Next431Gap52.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues52.row_218,Next431RowsValues52.gap_218,Next431Gap52.S])
    (by norm_num [rowMass,Next431RowsValues52.row_218])

theorem bound_58_59_220 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1129/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 52 58 59 ≤ ((236213977508445499:ℝ)/25000000000000000000)+60965764792/w+31023836394039/w^2 := by
  have hg : 0 ≤ rowGap 220 := by norm_num [rowGap,Next431RowsValues52.gap_220,Next431Gap52.S]
  have hm : windowMass 58 59 ≤ (11733080524904919278789959:ℝ)/625000000000000000000000000 := by
    rw [show 58 = 59-1 by omega, mass_eq_oddBin 59 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_59 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 58 59 ≤ 28 := by
    rw [show 58 = 59-1 by omega, count_eq_oddBin 59 (by omega) (by omega), PlainFiniteMass76.count_59 165 (by omega)]
    norm_num
  exact Next431Scaled52.row_window_bound_coeffs hlo hhi w hw hs (a:=58) (b:=59)
    (by omega) (by omega) 220 (by omega) hg ((11733080524904919278789959:ℝ)/625000000000000000000000000) 28
    ((236213977508445499:ℝ)/25000000000000000000) 60965764792 31023836394039 hm hc
    (by norm_num [rowGap,Next431RowsValues52.gap_220,Next431Gap52.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues52.row_220,Next431RowsValues52.gap_220,Next431Gap52.S])
    (by norm_num [rowMass,Next431RowsValues52.row_220])

theorem bound_59_60_217 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1129/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 52 59 60 ≤ ((86479692838616579:ℝ)/10000000000000000000)+49094314081/w+25196686954453/w^2 := by
  have hg : 0 ≤ rowGap 217 := by norm_num [rowGap,Next431RowsValues52.gap_217,Next431Gap52.S]
  have hm : windowMass 59 60 ≤ (171639285695571983062391749:ℝ)/10000000000000000000000000000 := by
    rw [show 59 = 60-1 by omega, mass_eq_oddBin 60 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_60 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 59 60 ≤ 29 := by
    rw [show 59 = 60-1 by omega, count_eq_oddBin 60 (by omega) (by omega), PlainFiniteMass76.count_60 165 (by omega)]
    norm_num
  exact Next431Scaled52.row_window_bound_coeffs hlo hhi w hw hs (a:=59) (b:=60)
    (by omega) (by omega) 217 (by omega) hg ((171639285695571983062391749:ℝ)/10000000000000000000000000000) 29
    ((86479692838616579:ℝ)/10000000000000000000) 49094314081 25196686954453 hm hc
    (by norm_num [rowGap,Next431RowsValues52.gap_217,Next431Gap52.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues52.row_217,Next431RowsValues52.gap_217,Next431Gap52.S])
    (by norm_num [rowMass,Next431RowsValues52.row_217])
end
end Section4.Next431Rows52
