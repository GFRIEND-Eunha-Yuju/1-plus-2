import Section4.Next431RowsValues55
import Section4.Next431Rows55_08
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
namespace Section4.Next431Rows55
open scoped BigOperators Classical
open PlainMiddleWindows PlainPsiWindowRational
open PlainFoldTableCertificate
open OrdinaryLowerParametric OrdinaryLowerNumerical
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section
open Next431MiddleSource55 Next431MiddleNumeric55

theorem bound_191_192_99 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (149/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 55 191 192 ≤ ((466637683873512403:ℝ)/100000000000000000000)+4036623519111/w+2495354638881043/w^2 := by
  have hg : 0 ≤ rowGap 99 := by norm_num [rowGap,Next431RowsValues55.gap_99,Next431Gap55.S]
  have hm := (Next431Tails.inputs_191_192).1
  have hc := (Next431Tails.inputs_191_192).2
  exact Next431Scaled55.row_window_bound_coeffs hlo hhi w hw hs (a:=191) (b:=192)
    (by omega) (by omega) 99 (by omega) hg ((1308725532409481:ℝ)/250000000000000000) 130671827
    ((466637683873512403:ℝ)/100000000000000000000) 4036623519111 2495354638881043 hm hc
    (by norm_num [rowGap,Next431RowsValues55.gap_99,Next431Gap55.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues55.row_99,Next431RowsValues55.gap_99,Next431Gap55.S])
    (by norm_num [rowMass,Next431RowsValues55.row_99])

theorem bound_192_193_96 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (149/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 55 192 193 ≤ ((474428576448882261:ℝ)/100000000000000000000)+3550383529639/w+2213498984839807/w^2 := by
  have hg : 0 ≤ rowGap 96 := by norm_num [rowGap,Next431RowsValues55.gap_96,Next431Gap55.S]
  have hm := (Next431Tails.inputs_192_193).1
  have hc := (Next431Tails.inputs_192_193).2
  exact Next431Scaled55.row_window_bound_coeffs hlo hhi w hw hs (a:=192) (b:=193)
    (by omega) (by omega) 96 (by omega) hg ((5207053333540967:ℝ)/1000000000000000000) 147282039
    ((474428576448882261:ℝ)/100000000000000000000) 3550383529639 2213498984839807 hm hc
    (by norm_num [rowGap,Next431RowsValues55.gap_96,Next431Gap55.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues55.row_96,Next431RowsValues55.gap_96,Next431Gap55.S])
    (by norm_num [rowMass,Next431RowsValues55.row_96])

theorem bound_192_193_98 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (149/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 55 192 193 ≤ ((46599968941890699:ℝ)/10000000000000000000)+4361859026727/w+2695576802216048/w^2 := by
  have hg : 0 ≤ rowGap 98 := by norm_num [rowGap,Next431RowsValues55.gap_98,Next431Gap55.S]
  have hm := (Next431Tails.inputs_192_193).1
  have hc := (Next431Tails.inputs_192_193).2
  exact Next431Scaled55.row_window_bound_coeffs hlo hhi w hw hs (a:=192) (b:=193)
    (by omega) (by omega) 98 (by omega) hg ((5207053333540967:ℝ)/1000000000000000000) 147282039
    ((46599968941890699:ℝ)/10000000000000000000) 4361859026727 2695576802216048 hm hc
    (by norm_num [rowGap,Next431RowsValues55.gap_98,Next431Gap55.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues55.row_98,Next431RowsValues55.gap_98,Next431Gap55.S])
    (by norm_num [rowMass,Next431RowsValues55.row_98])

theorem bound_193_194_95 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (149/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 55 193 194 ≤ ((236824612200069737:ℝ)/50000000000000000000)+3869135616343/w+2409911494747560/w^2 := by
  have hg : 0 ≤ rowGap 95 := by norm_num [rowGap,Next431RowsValues55.gap_95,Next431Gap55.S]
  have hm := (Next431Tails.inputs_193_194).1
  have hc := (Next431Tails.inputs_193_194).2
  exact Next431Scaled55.row_window_bound_coeffs hlo hhi w hw hs (a:=193) (b:=194)
    (by omega) (by omega) 95 (by omega) hg ((5179524806694617:ℝ)/1000000000000000000) 166009115
    ((236824612200069737:ℝ)/50000000000000000000) 3869135616343 2409911494747560 hm hc
    (by norm_num [rowGap,Next431RowsValues55.gap_95,Next431Gap55.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues55.row_95,Next431RowsValues55.gap_95,Next431Gap55.S])
    (by norm_num [rowMass,Next431RowsValues55.row_95])

theorem bound_193_194_98 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (149/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 55 193 194 ≤ ((28971003327709459:ℝ)/6250000000000000000)+4935867472675/w+3038322407733750/w^2 := by
  have hg : 0 ≤ rowGap 98 := by norm_num [rowGap,Next431RowsValues55.gap_98,Next431Gap55.S]
  have hm := (Next431Tails.inputs_193_194).1
  have hc := (Next431Tails.inputs_193_194).2
  exact Next431Scaled55.row_window_bound_coeffs hlo hhi w hw hs (a:=193) (b:=194)
    (by omega) (by omega) 98 (by omega) hg ((5179524806694617:ℝ)/1000000000000000000) 166009115
    ((28971003327709459:ℝ)/6250000000000000000) 4935867472675 3038322407733750 hm hc
    (by norm_num [rowGap,Next431RowsValues55.gap_98,Next431Gap55.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues55.row_98,Next431RowsValues55.gap_98,Next431Gap55.S])
    (by norm_num [rowMass,Next431RowsValues55.row_98])

theorem bound_194_195_93 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (149/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 55 194 195 ≤ ((485949896539029531:ℝ)/100000000000000000000)+3042226458907/w+1910914451735174/w^2 := by
  have hg : 0 ≤ rowGap 93 := by norm_num [rowGap,Next431RowsValues55.gap_93,Next431Gap55.S]
  have hm := (Next431Tails.inputs_194_195).1
  have hc := (Next431Tails.inputs_194_195).2
  exact Next431Scaled55.row_window_bound_coeffs hlo hhi w hw hs (a:=194) (b:=195)
    (by omega) (by omega) 93 (by omega) hg ((644038757253067:ℝ)/125000000000000000) 187123424
    ((485949896539029531:ℝ)/100000000000000000000) 3042226458907 1910914451735174 hm hc
    (by norm_num [rowGap,Next431RowsValues55.gap_93,Next431Gap55.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues55.row_93,Next431RowsValues55.gap_93,Next431Gap55.S])
    (by norm_num [rowMass,Next431RowsValues55.row_93])

theorem bound_194_195_96 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (149/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 55 194 195 ≤ ((469440769985270019:ℝ)/100000000000000000000)+4546665025966/w+2812274408176470/w^2 := by
  have hg : 0 ≤ rowGap 96 := by norm_num [rowGap,Next431RowsValues55.gap_96,Next431Gap55.S]
  have hm := (Next431Tails.inputs_194_195).1
  have hc := (Next431Tails.inputs_194_195).2
  exact Next431Scaled55.row_window_bound_coeffs hlo hhi w hw hs (a:=194) (b:=195)
    (by omega) (by omega) 96 (by omega) hg ((644038757253067:ℝ)/125000000000000000) 187123424
    ((469440769985270019:ℝ)/100000000000000000000) 4546665025966 2812274408176470 hm hc
    (by norm_num [rowGap,Next431RowsValues55.gap_96,Next431Gap55.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues55.row_96,Next431RowsValues55.gap_96,Next431Gap55.S])
    (by norm_num [rowMass,Next431RowsValues55.row_96])

theorem bound_195_196_93 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (149/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 55 195 196 ≤ ((483412084132193279:ℝ)/100000000000000000000)+3442967571619/w+2154027820135767/w^2 := by
  have hg : 0 ≤ rowGap 93 := by norm_num [rowGap,Next431RowsValues55.gap_93,Next431Gap55.S]
  have hm := (Next431Tails.inputs_195_196).1
  have hc := (Next431Tails.inputs_195_196).2
  exact Next431Scaled55.row_window_bound_coeffs hlo hhi w hw hs (a:=195) (b:=196)
    (by omega) (by omega) 93 (by omega) hg ((5125402764737209:ℝ)/1000000000000000000) 210929935
    ((483412084132193279:ℝ)/100000000000000000000) 3442967571619 2154027820135767 hm hc
    (by norm_num [rowGap,Next431RowsValues55.gap_93,Next431Gap55.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues55.row_93,Next431RowsValues55.gap_93,Next431Gap55.S])
    (by norm_num [rowMass,Next431RowsValues55.row_93])

theorem bound_195_196_95 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (149/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 55 195 196 ≤ ((468699955084362737:ℝ)/100000000000000000000)+4955136081364/w+3062015449831509/w^2 := by
  have hg : 0 ≤ rowGap 95 := by norm_num [rowGap,Next431RowsValues55.gap_95,Next431Gap55.S]
  have hm := (Next431Tails.inputs_195_196).1
  have hc := (Next431Tails.inputs_195_196).2
  exact Next431Scaled55.row_window_bound_coeffs hlo hhi w hw hs (a:=195) (b:=196)
    (by omega) (by omega) 95 (by omega) hg ((5125402764737209:ℝ)/1000000000000000000) 210929935
    ((468699955084362737:ℝ)/100000000000000000000) 4955136081364 3062015449831509 hm hc
    (by norm_num [rowGap,Next431RowsValues55.gap_95,Next431Gap55.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues55.row_95,Next431RowsValues55.gap_95,Next431Gap55.S])
    (by norm_num [rowMass,Next431RowsValues55.row_95])

theorem bound_196_197_93 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (149/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 55 196 197 ≤ ((480902693478373989:ℝ)/100000000000000000000)+3896557231461/w+2428147025936804/w^2 := by
  have hg : 0 ≤ rowGap 93 := by norm_num [rowGap,Next431RowsValues55.gap_93,Next431Gap55.S]
  have hm := (Next431Tails.inputs_196_197).1
  have hc := (Next431Tails.inputs_196_197).2
  exact Next431Scaled55.row_window_bound_coeffs hlo hhi w hw hs (a:=196) (b:=197)
    (by omega) (by omega) 93 (by omega) hg ((5098796814623281:ℝ)/1000000000000000000) 237772646
    ((480902693478373989:ℝ)/100000000000000000000) 3896557231461 2428147025936804 hm hc
    (by norm_num [rowGap,Next431RowsValues55.gap_93,Next431Gap55.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues55.row_93,Next431RowsValues55.gap_93,Next431Gap55.S])
    (by norm_num [rowMass,Next431RowsValues55.row_93])

theorem bound_197_198_90 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (149/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 55 197 198 ≤ ((122612479997187851:ℝ)/25000000000000000000)+3335012526682/w+2099228880341758/w^2 := by
  have hg : 0 ≤ rowGap 90 := by norm_num [rowGap,Next431RowsValues55.gap_90,Next431Gap55.S]
  have hm := (Next431Tails.inputs_197_198).1
  have hc := (Next431Tails.inputs_197_198).2
  exact Next431Scaled55.row_window_bound_coeffs hlo hhi w hw hs (a:=197) (b:=198)
    (by omega) (by omega) 90 (by omega) hg ((1014497264997751:ℝ)/200000000000000000) 268039591
    ((122612479997187851:ℝ)/25000000000000000000) 3335012526682 2099228880341758 hm hc
    (by norm_num [rowGap,Next431RowsValues55.gap_90,Next431Gap55.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues55.row_90,Next431RowsValues55.gap_90,Next431Gap55.S])
    (by norm_num [rowMass,Next431RowsValues55.row_90])

theorem bound_197_198_93 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (149/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 55 197 198 ≤ ((478421169740128453:ℝ)/100000000000000000000)+4409971169499/w+2737234693178152/w^2 := by
  have hg : 0 ≤ rowGap 93 := by norm_num [rowGap,Next431RowsValues55.gap_93,Next431Gap55.S]
  have hm := (Next431Tails.inputs_197_198).1
  have hc := (Next431Tails.inputs_197_198).2
  exact Next431Scaled55.row_window_bound_coeffs hlo hhi w hw hs (a:=197) (b:=198)
    (by omega) (by omega) 93 (by omega) hg ((1014497264997751:ℝ)/200000000000000000) 268039591
    ((478421169740128453:ℝ)/100000000000000000000) 4409971169499 2737234693178152 hm hc
    (by norm_num [rowGap,Next431RowsValues55.gap_93,Next431Gap55.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues55.row_93,Next431RowsValues55.gap_93,Next431Gap55.S])
    (by norm_num [rowMass,Next431RowsValues55.row_93])

theorem bound_198_199_90 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (149/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 55 198 199 ≤ ((48793401501773553:ℝ)/10000000000000000000)+3774663651113/w+2366519142451939/w^2 := by
  have hg : 0 ≤ rowGap 90 := by norm_num [rowGap,Next431RowsValues55.gap_90,Next431Gap55.S]
  have hm := (Next431Tails.inputs_198_199).1
  have hc := (Next431Tails.inputs_198_199).2
  exact Next431Scaled55.row_window_bound_coeffs hlo hhi w hw hs (a:=198) (b:=199)
    (by omega) (by omega) 90 (by omega) hg ((504646553664661:ℝ)/100000000000000000) 302168491
    ((48793401501773553:ℝ)/10000000000000000000) 3774663651113 2366519142451939 hm hc
    (by norm_num [rowGap,Next431RowsValues55.gap_90,Next431Gap55.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues55.row_90,Next431RowsValues55.gap_90,Next431Gap55.S])
    (by norm_num [rowMass,Next431RowsValues55.row_90])

theorem bound_198_199_93 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (149/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 55 198 199 ≤ ((95193393945761637:ℝ)/20000000000000000000)+4991106626796/w+3085760852211157/w^2 := by
  have hg : 0 ≤ rowGap 93 := by norm_num [rowGap,Next431RowsValues55.gap_93,Next431Gap55.S]
  have hm := (Next431Tails.inputs_198_199).1
  have hc := (Next431Tails.inputs_198_199).2
  exact Next431Scaled55.row_window_bound_coeffs hlo hhi w hw hs (a:=198) (b:=199)
    (by omega) (by omega) 93 (by omega) hg ((504646553664661:ℝ)/100000000000000000) 302168491
    ((95193393945761637:ℝ)/20000000000000000000) 4991106626796 3085760852211157 hm hc
    (by norm_num [rowGap,Next431RowsValues55.gap_93,Next431Gap55.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues55.row_93,Next431RowsValues55.gap_93,Next431Gap55.S])
    (by norm_num [rowMass,Next431RowsValues55.row_93])

theorem bound_199_200_90 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (149/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 55 199 200 ≤ ((242722791512299269:ℝ)/50000000000000000000)+4272333469738/w+2667922528967255/w^2 := by
  have hg : 0 ≤ rowGap 90 := by norm_num [rowGap,Next431RowsValues55.gap_90,Next431Gap55.S]
  have hm := (Next431Tails.inputs_199_200).1
  have hc := (Next431Tails.inputs_199_200).2
  exact Next431Scaled55.row_window_bound_coeffs hlo hhi w hw hs (a:=199) (b:=200)
    (by omega) (by omega) 90 (by omega) hg ((1004145777605569:ℝ)/200000000000000000) 340653118
    ((242722791512299269:ℝ)/50000000000000000000) 4272333469738 2667922528967255 hm hc
    (by norm_num [rowGap,Next431RowsValues55.gap_90,Next431Gap55.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues55.row_90,Next431RowsValues55.gap_90,Next431Gap55.S])
    (by norm_num [rowMass,Next431RowsValues55.row_90])
end
end Section4.Next431Rows55
