import Section4.Next431RowsValues55
import Section4.Next431Rows55_06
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

theorem bound_175_176_114 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (149/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 55 175 176 ≤ ((225697601450403049:ℝ)/50000000000000000000)+2578175203909/w+1599127477976878/w^2 := by
  have hg : 0 ≤ rowGap 114 := by norm_num [rowGap,Next431RowsValues55.gap_114,Next431Gap55.S]
  have hm := (Next361Tails.inputs_175_176).1
  have hc := (Next361Tails.inputs_175_176).2
  exact Next431Scaled55.row_window_bound_coeffs hlo hhi w hw hs (a:=175) (b:=176)
    (by omega) (by omega) 114 (by omega) hg ((2865154393837531:ℝ)/500000000000000000) 19358819
    ((225697601450403049:ℝ)/50000000000000000000) 2578175203909 1599127477976878 hm hc
    (by norm_num [rowGap,Next431RowsValues55.gap_114,Next431Gap55.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues55.row_114,Next431RowsValues55.gap_114,Next431Gap55.S])
    (by norm_num [rowMass,Next431RowsValues55.row_114])

theorem bound_175_176_117 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (149/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 55 175 176 ≤ ((21923860898779909:ℝ)/5000000000000000000)+3808709632530/w+2332133336851264/w^2 := by
  have hg : 0 ≤ rowGap 117 := by norm_num [rowGap,Next431RowsValues55.gap_117,Next431Gap55.S]
  have hm := (Next361Tails.inputs_175_176).1
  have hc := (Next361Tails.inputs_175_176).2
  exact Next431Scaled55.row_window_bound_coeffs hlo hhi w hw hs (a:=175) (b:=176)
    (by omega) (by omega) 117 (by omega) hg ((2865154393837531:ℝ)/500000000000000000) 19358819
    ((21923860898779909:ℝ)/5000000000000000000) 3808709632530 2332133336851264 hm hc
    (by norm_num [rowGap,Next431RowsValues55.gap_117,Next431Gap55.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues55.row_117,Next431RowsValues55.gap_117,Next431Gap55.S])
    (by norm_num [rowMass,Next431RowsValues55.row_117])

theorem bound_176_177_114 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (149/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 55 176 177 ≤ ((224355801131031043:ℝ)/50000000000000000000)+2915630433419/w+1801278856595178/w^2 := by
  have hg : 0 ≤ rowGap 114 := by norm_num [rowGap,Next431RowsValues55.gap_114,Next431Gap55.S]
  have hm := (Next361Tails.inputs_176_177).1
  have hc := (Next361Tails.inputs_176_177).2
  exact Next431Scaled55.row_window_bound_coeffs hlo hhi w hw hs (a:=176) (b:=177)
    (by omega) (by omega) 114 (by omega) hg ((5696241389031961:ℝ)/1000000000000000000) 21806036
    ((224355801131031043:ℝ)/50000000000000000000) 2915630433419 1801278856595178 hm hc
    (by norm_num [rowGap,Next431RowsValues55.gap_114,Next431Gap55.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues55.row_114,Next431RowsValues55.gap_114,Next431Gap55.S])
    (by norm_num [rowMass,Next431RowsValues55.row_114])

theorem bound_176_177_116 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (149/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 55 176 177 ≤ ((10935851892801161:ℝ)/2500000000000000000)+4111303812457/w+2514991351013762/w^2 := by
  have hg : 0 ≤ rowGap 116 := by norm_num [rowGap,Next431RowsValues55.gap_116,Next431Gap55.S]
  have hm := (Next361Tails.inputs_176_177).1
  have hc := (Next361Tails.inputs_176_177).2
  exact Next431Scaled55.row_window_bound_coeffs hlo hhi w hw hs (a:=176) (b:=177)
    (by omega) (by omega) 116 (by omega) hg ((5696241389031961:ℝ)/1000000000000000000) 21806036
    ((10935851892801161:ℝ)/2500000000000000000) 4111303812457 2514991351013762 hm hc
    (by norm_num [rowGap,Next431RowsValues55.gap_116,Next431Gap55.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues55.row_116,Next431RowsValues55.gap_116,Next431Gap55.S])
    (by norm_num [rowMass,Next431RowsValues55.row_116])

theorem bound_177_178_114 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (149/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 55 177 178 ≤ ((446064351184608061:ℝ)/100000000000000000000)+3297351670131/w+2029076237209005/w^2 := by
  have hg : 0 ≤ rowGap 114 := by norm_num [rowGap,Next431RowsValues55.gap_114,Next431Gap55.S]
  have hm := (Next361Tails.inputs_177_178).1
  have hc := (Next361Tails.inputs_177_178).2
  exact Next431Scaled55.row_window_bound_coeffs hlo hhi w hw hs (a:=177) (b:=178)
    (by omega) (by omega) 114 (by omega) hg ((353914714732723:ℝ)/62500000000000000) 24563720
    ((446064351184608061:ℝ)/100000000000000000000) 3297351670131 2029076237209005 hm hc
    (by norm_num [rowGap,Next431RowsValues55.gap_114,Next431Gap55.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues55.row_114,Next431RowsValues55.gap_114,Next431Gap55.S])
    (by norm_num [rowMass,Next431RowsValues55.row_114])

theorem bound_178_179_111 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (149/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 55 178 179 ≤ ((45286633772546801:ℝ)/10000000000000000000)+2848545408262/w+1764994219385733/w^2 := by
  have hg : 0 ≤ rowGap 111 := by norm_num [rowGap,Next431RowsValues55.gap_111,Next431Gap55.S]
  have hm := (Next361Tails.inputs_178_179).1
  have hc := (Next361Tails.inputs_178_179).2
  exact Next431Scaled55.row_window_bound_coeffs hlo hhi w hw hs (a:=178) (b:=179)
    (by omega) (by omega) 111 (by omega) hg ((225179171142121:ℝ)/40000000000000000) 27671374
    ((45286633772546801:ℝ)/10000000000000000000) 2848545408262 1764994219385733 hm hc
    (by norm_num [rowGap,Next431RowsValues55.gap_111,Next431Gap55.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues55.row_111,Next431RowsValues55.gap_111,Next431Gap55.S])
    (by norm_num [rowMass,Next431RowsValues55.row_111])

theorem bound_178_179_114 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (149/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 55 178 179 ≤ ((88690506404606021:ℝ)/20000000000000000000)+3729155431495/w+2285782749287286/w^2 := by
  have hg : 0 ≤ rowGap 114 := by norm_num [rowGap,Next431RowsValues55.gap_114,Next431Gap55.S]
  have hm := (Next361Tails.inputs_178_179).1
  have hc := (Next361Tails.inputs_178_179).2
  exact Next431Scaled55.row_window_bound_coeffs hlo hhi w hw hs (a:=178) (b:=179)
    (by omega) (by omega) 114 (by omega) hg ((225179171142121:ℝ)/40000000000000000) 27671374
    ((88690506404606021:ℝ)/20000000000000000000) 3729155431495 2285782749287286 hm hc
    (by norm_num [rowGap,Next431RowsValues55.gap_114,Next431Gap55.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues55.row_114,Next431RowsValues55.gap_114,Next431Gap55.S])
    (by norm_num [rowMass,Next431RowsValues55.row_114])

theorem bound_179_180_111 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (149/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 55 179 180 ≤ ((112558602494962167:ℝ)/25000000000000000000)+3221798147611/w+1988376346719552/w^2 := by
  have hg : 0 ≤ rowGap 111 := by norm_num [rowGap,Next431RowsValues55.gap_111,Next431Gap55.S]
  have hm := (Next361Tails.inputs_179_180).1
  have hc := (Next361Tails.inputs_179_180).2
  exact Next431Scaled55.row_window_bound_coeffs hlo hhi w hw hs (a:=179) (b:=180)
    (by omega) (by omega) 111 (by omega) hg ((1119352475700941:ℝ)/200000000000000000) 31173533
    ((112558602494962167:ℝ)/25000000000000000000) 3221798147611 1988376346719552 hm hc
    (by norm_num [rowGap,Next431RowsValues55.gap_111,Next431Gap55.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues55.row_111,Next431RowsValues55.gap_111,Next431Gap55.S])
    (by norm_num [rowMass,Next431RowsValues55.row_111])

theorem bound_179_180_114 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (149/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 55 179 180 ≤ ((220437657292264107:ℝ)/50000000000000000000)+4217622653466/w+2575077188640432/w^2 := by
  have hg : 0 ≤ rowGap 114 := by norm_num [rowGap,Next431RowsValues55.gap_114,Next431Gap55.S]
  have hm := (Next361Tails.inputs_179_180).1
  have hc := (Next361Tails.inputs_179_180).2
  exact Next431Scaled55.row_window_bound_coeffs hlo hhi w hw hs (a:=179) (b:=180)
    (by omega) (by omega) 114 (by omega) hg ((1119352475700941:ℝ)/200000000000000000) 31173533
    ((220437657292264107:ℝ)/50000000000000000000) 4217622653466 2575077188640432 hm hc
    (by norm_num [rowGap,Next431RowsValues55.gap_114,Next431Gap55.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues55.row_114,Next431RowsValues55.gap_114,Next431Gap55.S])
    (by norm_num [rowMass,Next431RowsValues55.row_114])

theorem bound_180_181_108 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (149/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 55 180 181 ≤ ((457726544142213433:ℝ)/100000000000000000000)+2758652973754/w+1714424808517761/w^2 := by
  have hg : 0 ≤ rowGap 108 := by norm_num [rowGap,Next431RowsValues55.gap_108,Next431Gap55.S]
  have hm := (Next361Tails.inputs_180_181).1
  have hc := (Next361Tails.inputs_180_181).2
  exact Next431Scaled55.row_window_bound_coeffs hlo hhi w hw hs (a:=180) (b:=181)
    (by omega) (by omega) 108 (by omega) hg ((5564473892772799:ℝ)/1000000000000000000) 35120418
    ((457726544142213433:ℝ)/100000000000000000000) 2758652973754 1714424808517761 hm hc
    (by norm_num [rowGap,Next431RowsValues55.gap_108,Next431Gap55.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues55.row_108,Next431RowsValues55.gap_108,Next431Gap55.S])
    (by norm_num [rowMass,Next431RowsValues55.row_108])

theorem bound_180_181_111 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (149/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 55 180 181 ≤ ((447636946242870891:ℝ)/100000000000000000000)+3644056266589/w+2240124930276705/w^2 := by
  have hg : 0 ≤ rowGap 111 := by norm_num [rowGap,Next431RowsValues55.gap_111,Next431Gap55.S]
  have hm := (Next361Tails.inputs_180_181).1
  have hc := (Next361Tails.inputs_180_181).2
  exact Next431Scaled55.row_window_bound_coeffs hlo hhi w hw hs (a:=180) (b:=181)
    (by omega) (by omega) 111 (by omega) hg ((5564473892772799:ℝ)/1000000000000000000) 35120418
    ((447636946242870891:ℝ)/100000000000000000000) 3644056266589 2240124930276705 hm hc
    (by norm_num [rowGap,Next431RowsValues55.gap_111,Next431Gap55.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues55.row_111,Next431RowsValues55.gap_111,Next431Gap55.S])
    (by norm_num [rowMass,Next431RowsValues55.row_111])

theorem bound_181_182_108 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (149/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 55 181 182 ≤ ((455104925104865857:ℝ)/100000000000000000000)+3120419939596/w+1931568380392135/w^2 := by
  have hg : 0 ≤ rowGap 108 := by norm_num [rowGap,Next431RowsValues55.gap_108,Next431Gap55.S]
  have hm := (Next431Tails.inputs_181_182).1
  have hc := (Next431Tails.inputs_181_182).2
  exact Next431Scaled55.row_window_bound_coeffs hlo hhi w hw hs (a:=181) (b:=182)
    (by omega) (by omega) 108 (by omega) hg ((5532603487010217:ℝ)/1000000000000000000) 39568658
    ((455104925104865857:ℝ)/100000000000000000000) 3120419939596 1931568380392135 hm hc
    (by norm_num [rowGap,Next431RowsValues55.gap_108,Next431Gap55.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues55.row_108,Next431RowsValues55.gap_108,Next431Gap55.S])
    (by norm_num [rowMass,Next431RowsValues55.row_108])

theorem bound_181_182_111 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (149/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 55 181 182 ≤ ((445073115162701259:ℝ)/100000000000000000000)+4121763639578/w+2523852000946936/w^2 := by
  have hg : 0 ≤ rowGap 111 := by norm_num [rowGap,Next431RowsValues55.gap_111,Next431Gap55.S]
  have hm := (Next431Tails.inputs_181_182).1
  have hc := (Next431Tails.inputs_181_182).2
  exact Next431Scaled55.row_window_bound_coeffs hlo hhi w hw hs (a:=181) (b:=182)
    (by omega) (by omega) 111 (by omega) hg ((5532603487010217:ℝ)/1000000000000000000) 39568658
    ((445073115162701259:ℝ)/100000000000000000000) 4121763639578 2523852000946936 hm hc
    (by norm_num [rowGap,Next431RowsValues55.gap_111,Next431Gap55.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues55.row_111,Next431RowsValues55.gap_111,Next431Gap55.S])
    (by norm_num [rowMass,Next431RowsValues55.row_111])

theorem bound_182_183_108 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (149/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 55 182 183 ≤ ((226258457779491369:ℝ)/50000000000000000000)+3529716235913/w+2176302830835297/w^2 := by
  have hg : 0 ≤ rowGap 108 := by norm_num [rowGap,Next431RowsValues55.gap_108,Next431Gap55.S]
  have hm := (Next431Tails.inputs_182_183).1
  have hc := (Next431Tails.inputs_182_183).2
  exact Next431Scaled55.row_window_bound_coeffs hlo hhi w hw hs (a:=182) (b:=183)
    (by omega) (by omega) 108 (by omega) hg ((5501141663926959:ℝ)/1000000000000000000) 44582104
    ((226258457779491369:ℝ)/50000000000000000000) 3529716235913 2176302830835297 hm hc
    (by norm_num [rowGap,Next431RowsValues55.gap_108,Next431Gap55.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues55.row_108,Next431RowsValues55.gap_108,Next431Gap55.S])
    (by norm_num [rowMass,Next431RowsValues55.row_108])

theorem bound_183_184_105 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (149/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 55 183 184 ≤ ((232327048121823689:ℝ)/50000000000000000000)+2683719674735/w+1670489565598023/w^2 := by
  have hg : 0 ≤ rowGap 105 := by norm_num [rowGap,Next431RowsValues55.gap_105,Next431Gap55.S]
  have hm := (Next431Tails.inputs_183_184).1
  have hc := (Next431Tails.inputs_183_184).2
  exact Next431Scaled55.row_window_bound_coeffs hlo hhi w hw hs (a:=183) (b:=184)
    (by omega) (by omega) 105 (by omega) hg ((5470078742385063:ℝ)/1000000000000000000) 50232762
    ((232327048121823689:ℝ)/50000000000000000000) 2683719674735 1670489565598023 hm hc
    (by norm_num [rowGap,Next431RowsValues55.gap_105,Next431Gap55.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues55.row_105,Next431RowsValues55.gap_105,Next431Gap55.S])
    (by norm_num [rowMass,Next431RowsValues55.row_105])
end
end Section4.Next431Rows55
