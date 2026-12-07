import Section4.Next431RowsValues54
import Section4.Next431Rows54_11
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

theorem bound_190_191_95 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 190 191 ≤ ((236406544405206439:ℝ)/50000000000000000000)+2623156669559/w+1523543572824763/w^2 := by
  have hg : 0 ≤ rowGap 95 := by norm_num [rowGap,Next431RowsValues54.gap_95,Next431Gap54.S]
  have hm := (Next431Tails.inputs_190_191).1
  have hc := (Next431Tails.inputs_190_191).2
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=190) (b:=191)
    (by omega) (by omega) 95 (by omega) hg ((5263077890610687:ℝ)/1000000000000000000) 115938776
    ((236406544405206439:ℝ)/50000000000000000000) 2623156669559 1523543572824763 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_95,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_95,Next431RowsValues54.gap_95,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_95])

theorem bound_190_191_96 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 190 191 ≤ ((94217431000390191:ℝ)/20000000000000000000)+2723989550453/w+1577315359727798/w^2 := by
  have hg : 0 ≤ rowGap 96 := by norm_num [rowGap,Next431RowsValues54.gap_96,Next431Gap54.S]
  have hm := (Next431Tails.inputs_190_191).1
  have hc := (Next431Tails.inputs_190_191).2
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=190) (b:=191)
    (by omega) (by omega) 96 (by omega) hg ((5263077890610687:ℝ)/1000000000000000000) 115938776
    ((94217431000390191:ℝ)/20000000000000000000) 2723989550453 1577315359727798 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_96,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_96,Next431RowsValues54.gap_96,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_96])

theorem bound_191_192_93 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 191 192 ≤ ((30315304848737337:ℝ)/6250000000000000000)+2062184772527/w+1207846052038879/w^2 := by
  have hg : 0 ≤ rowGap 93 := by norm_num [rowGap,Next431RowsValues54.gap_93,Next431Gap54.S]
  have hm := (Next431Tails.inputs_191_192).1
  have hc := (Next431Tails.inputs_191_192).2
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=191) (b:=192)
    (by omega) (by omega) 93 (by omega) hg ((1308725532409481:ℝ)/250000000000000000) 130671827
    ((30315304848737337:ℝ)/6250000000000000000) 2062184772527 1207846052038879 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_93,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_93,Next431RowsValues54.gap_93,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_93])

theorem bound_191_192_95 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 191 192 ≤ ((235140947652507593:ℝ)/50000000000000000000)+2968378387800/w+1717149594326572/w^2 := by
  have hg : 0 ≤ rowGap 95 := by norm_num [rowGap,Next431RowsValues54.gap_95,Next431Gap54.S]
  have hm := (Next431Tails.inputs_191_192).1
  have hc := (Next431Tails.inputs_191_192).2
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=191) (b:=192)
    (by omega) (by omega) 95 (by omega) hg ((1308725532409481:ℝ)/250000000000000000) 130671827
    ((235140947652507593:ℝ)/50000000000000000000) 2968378387800 1717149594326572 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_95,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_95,Next431RowsValues54.gap_95,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_95])

theorem bound_192_193_90 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 192 193 ≤ ((9891917704442171:ℝ)/2000000000000000000)+1764446743060/w+1043964365579654/w^2 := by
  have hg : 0 ≤ rowGap 90 := by norm_num [rowGap,Next431RowsValues54.gap_90,Next431Gap54.S]
  have hm := (Next431Tails.inputs_192_193).1
  have hc := (Next431Tails.inputs_192_193).2
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=192) (b:=193)
    (by omega) (by omega) 90 (by omega) hg ((5207053333540967:ℝ)/1000000000000000000) 147282039
    ((9891917704442171:ℝ)/2000000000000000000) 1764446743060 1043964365579654 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_90,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_90,Next431RowsValues54.gap_90,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_90])

theorem bound_192_193_93 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 192 193 ≤ ((482464520667847343:ℝ)/100000000000000000000)+2333714297378/w+1361380133931901/w^2 := by
  have hg : 0 ≤ rowGap 93 := by norm_num [rowGap,Next431RowsValues54.gap_93,Next431Gap54.S]
  have hm := (Next431Tails.inputs_192_193).1
  have hc := (Next431Tails.inputs_192_193).2
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=192) (b:=193)
    (by omega) (by omega) 93 (by omega) hg ((5207053333540967:ℝ)/1000000000000000000) 147282039
    ((482464520667847343:ℝ)/100000000000000000000) 2333714297378 1361380133931901 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_93,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_93,Next431RowsValues54.gap_93,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_93])

theorem bound_193_194_90 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 193 194 ≤ ((491981067352522399:ℝ)/100000000000000000000)+1996900572199/w+1176705602381121/w^2 := by
  have hg : 0 ≤ rowGap 90 := by norm_num [rowGap,Next431RowsValues54.gap_90,Next431Gap54.S]
  have hm := (Next431Tails.inputs_193_194).1
  have hc := (Next431Tails.inputs_193_194).2
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=193) (b:=194)
    (by omega) (by omega) 90 (by omega) hg ((5179524806694617:ℝ)/1000000000000000000) 166009115
    ((491981067352522399:ℝ)/100000000000000000000) 1996900572199 1176705602381121 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_90,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_90,Next431RowsValues54.gap_90,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_90])

theorem bound_193_194_93 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 193 194 ≤ ((95982767722096059:ℝ)/20000000000000000000)+2641040603235/w+1534481140722233/w^2 := by
  have hg : 0 ≤ rowGap 93 := by norm_num [rowGap,Next431RowsValues54.gap_93,Next431Gap54.S]
  have hm := (Next431Tails.inputs_193_194).1
  have hc := (Next431Tails.inputs_193_194).2
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=193) (b:=194)
    (by omega) (by omega) 93 (by omega) hg ((5179524806694617:ℝ)/1000000000000000000) 166009115
    ((95982767722096059:ℝ)/20000000000000000000) 2641040603235 1534481140722233 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_93,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_93,Next431RowsValues54.gap_93,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_93])

theorem bound_194_195_90 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 194 195 ≤ ((48939605393949049:ℝ)/10000000000000000000)+2260014644660/w+1326368021162801/w^2 := by
  have hg : 0 ≤ rowGap 90 := by norm_num [rowGap,Next431RowsValues54.gap_90,Next431Gap54.S]
  have hm := (Next431Tails.inputs_194_195).1
  have hc := (Next431Tails.inputs_194_195).2
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=194) (b:=195)
    (by omega) (by omega) 90 (by omega) hg ((644038757253067:ℝ)/125000000000000000) 187123424
    ((48939605393949049:ℝ)/10000000000000000000) 2260014644660 1326368021162801 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_90,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_90,Next431RowsValues54.gap_90,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_90])

theorem bound_194_195_93 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 194 195 ≤ ((119348057492744479:ℝ)/25000000000000000000)+2988887432006/w+1729648188988719/w^2 := by
  have hg : 0 ≤ rowGap 93 := by norm_num [rowGap,Next431RowsValues54.gap_93,Next431Gap54.S]
  have hm := (Next431Tails.inputs_194_195).1
  have hc := (Next431Tails.inputs_194_195).2
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=194) (b:=195)
    (by omega) (by omega) 93 (by omega) hg ((644038757253067:ℝ)/125000000000000000) 187123424
    ((119348057492744479:ℝ)/25000000000000000000) 2988887432006 1729648188988719 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_93,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_93,Next431RowsValues54.gap_93,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_93])

theorem bound_195_196_90 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 195 196 ≤ ((486840244407705579:ℝ)/100000000000000000000)+2557836702563/w+1495113302811028/w^2 := by
  have hg : 0 ≤ rowGap 90 := by norm_num [rowGap,Next431RowsValues54.gap_90,Next431Gap54.S]
  have hm := (Next431Tails.inputs_195_196).1
  have hc := (Next431Tails.inputs_195_196).2
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=195) (b:=196)
    (by omega) (by omega) 90 (by omega) hg ((5125402764737209:ℝ)/1000000000000000000) 210929935
    ((486840244407705579:ℝ)/100000000000000000000) 2557836702563 1495113302811028 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_90,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_90,Next431RowsValues54.gap_90,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_90])

theorem bound_196_197_87 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 196 197 ≤ ((498236941643429197:ℝ)/100000000000000000000)+2165942216161/w+1280185152901034/w^2 := by
  have hg : 0 ≤ rowGap 87 := by norm_num [rowGap,Next431RowsValues54.gap_87,Next431Gap54.S]
  have hm := (Next431Tails.inputs_196_197).1
  have hc := (Next431Tails.inputs_196_197).2
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=196) (b:=197)
    (by omega) (by omega) 87 (by omega) hg ((5098796814623281:ℝ)/1000000000000000000) 237772646
    ((498236941643429197:ℝ)/100000000000000000000) 2165942216161 1280185152901034 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_87,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_87,Next431RowsValues54.gap_87,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_87])

theorem bound_196_197_90 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 196 197 ≤ ((484313058184355569:ℝ)/100000000000000000000)+2894949215966/w+1685379773521370/w^2 := by
  have hg : 0 ≤ rowGap 90 := by norm_num [rowGap,Next431RowsValues54.gap_90,Next431Gap54.S]
  have hm := (Next431Tails.inputs_196_197).1
  have hc := (Next431Tails.inputs_196_197).2
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=196) (b:=197)
    (by omega) (by omega) 90 (by omega) hg ((5098796814623281:ℝ)/1000000000000000000) 237772646
    ((484313058184355569:ℝ)/100000000000000000000) 2894949215966 1685379773521370 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_90,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_90,Next431RowsValues54.gap_90,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_90])

theorem bound_197_198_87 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 197 198 ≤ ((247832985405718873:ℝ)/50000000000000000000)+2451556844957/w+1443144577647783/w^2 := by
  have hg : 0 ≤ rowGap 87 := by norm_num [rowGap,Next431RowsValues54.gap_87,Next431Gap54.S]
  have hm := (Next431Tails.inputs_197_198).1
  have hc := (Next431Tails.inputs_197_198).2
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=197) (b:=198)
    (by omega) (by omega) 87 (by omega) hg ((1014497264997751:ℝ)/200000000000000000) 268039591
    ((247832985405718873:ℝ)/50000000000000000000) 2451556844957 1443144577647783 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_87,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_87,Next431RowsValues54.gap_87,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_87])

theorem bound_197_198_90 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 197 198 ≤ ((30113371031082351:ℝ)/6250000000000000000)+3276540113376/w+1899917895409805/w^2 := by
  have hg : 0 ≤ rowGap 90 := by norm_num [rowGap,Next431RowsValues54.gap_90,Next431Gap54.S]
  have hm := (Next431Tails.inputs_197_198).1
  have hc := (Next431Tails.inputs_197_198).2
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=197) (b:=198)
    (by omega) (by omega) 90 (by omega) hg ((1014497264997751:ℝ)/200000000000000000) 268039591
    ((30113371031082351:ℝ)/6250000000000000000) 3276540113376 1899917895409805 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_90,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_90,Next431RowsValues54.gap_90,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_90])
end
end Section4.Next431Rows54
