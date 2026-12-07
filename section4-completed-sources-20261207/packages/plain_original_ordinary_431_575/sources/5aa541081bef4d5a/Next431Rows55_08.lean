import Section4.Next431RowsValues55
import Section4.Next431Rows55_07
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

theorem bound_183_184_108 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (149/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 55 183 184 ≤ ((449961719146470193:ℝ)/100000000000000000000)+3992795185594/w+2452143177030759/w^2 := by
  have hg : 0 ≤ rowGap 108 := by norm_num [rowGap,Next431RowsValues55.gap_108,Next431Gap55.S]
  have hm := (Next431Tails.inputs_183_184).1
  have hc := (Next431Tails.inputs_183_184).2
  exact Next431Scaled55.row_window_bound_coeffs hlo hhi w hw hs (a:=183) (b:=184)
    (by omega) (by omega) 108 (by omega) hg ((5470078742385063:ℝ)/1000000000000000000) 50232762
    ((449961719146470193:ℝ)/100000000000000000000) 3992795185594 2452143177030759 hm hc
    (by norm_num [rowGap,Next431RowsValues55.gap_108,Next431Gap55.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues55.row_108,Next431RowsValues55.gap_108,Next431Gap55.S])
    (by norm_num [rowMass,Next431RowsValues55.row_108])

theorem bound_184_185_105 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (149/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 55 184 185 ≤ ((57756070918212987:ℝ)/12500000000000000000)+3036031145736/w+1882292869934811/w^2 := by
  have hg : 0 ≤ rowGap 105 := by norm_num [rowGap,Next431RowsValues55.gap_105,Next431Gap55.S]
  have hm := (Next431Tails.inputs_184_185).1
  have hc := (Next431Tails.inputs_184_185).2
  exact Next431Scaled55.row_window_bound_coeffs hlo hhi w hw hs (a:=184) (b:=185)
    (by omega) (by omega) 105 (by omega) hg ((1359851374721289:ℝ)/250000000000000000) 56601832
    ((57756070918212987:ℝ)/12500000000000000000) 3036031145736 1882292869934811 hm hc
    (by norm_num [rowGap,Next431RowsValues55.gap_105,Next431Gap55.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues55.row_105,Next431RowsValues55.gap_105,Next431Gap55.S])
    (by norm_num [rowMass,Next431RowsValues55.row_105])

theorem bound_184_185_108 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (149/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 55 184 185 ≤ ((111859644288500633:ℝ)/25000000000000000000)+4516733782185/w+2763053246927599/w^2 := by
  have hg : 0 ≤ rowGap 108 := by norm_num [rowGap,Next431RowsValues55.gap_108,Next431Gap55.S]
  have hm := (Next431Tails.inputs_184_185).1
  have hc := (Next431Tails.inputs_184_185).2
  exact Next431Scaled55.row_window_bound_coeffs hlo hhi w hw hs (a:=184) (b:=185)
    (by omega) (by omega) 108 (by omega) hg ((1359851374721289:ℝ)/250000000000000000) 56601832
    ((111859644288500633:ℝ)/25000000000000000000) 4516733782185 2763053246927599 hm hc
    (by norm_num [rowGap,Next431RowsValues55.gap_108,Next431Gap55.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues55.row_108,Next431RowsValues55.gap_108,Next431Gap55.S])
    (by norm_num [rowMass,Next431RowsValues55.row_108])

theorem bound_185_186_105 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (149/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 55 185 186 ≤ ((9189508014482473:ℝ)/2000000000000000000)+3434670298624/w+2121031977589838/w^2 := by
  have hg : 0 ≤ rowGap 105 := by norm_num [rowGap,Next431RowsValues55.gap_105,Next431Gap55.S]
  have hm := (Next431Tails.inputs_185_186).1
  have hc := (Next431Tails.inputs_185_186).2
  exact Next431Scaled55.row_window_bound_coeffs hlo hhi w hw hs (a:=185) (b:=186)
    (by omega) (by omega) 105 (by omega) hg ((5409113235993019:ℝ)/1000000000000000000) 63780880
    ((9189508014482473:ℝ)/2000000000000000000) 3434670298624 2121031977589838 hm hc
    (by norm_num [rowGap,Next431RowsValues55.gap_105,Next431Gap55.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues55.row_105,Next431RowsValues55.gap_105,Next431Gap55.S])
    (by norm_num [rowMass,Next431RowsValues55.row_105])

theorem bound_186_187_102 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (149/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 55 186 187 ≤ ((116369167104824497:ℝ)/25000000000000000000)+3107451268285/w+1932189551323526/w^2 := by
  have hg : 0 ≤ rowGap 102 := by norm_num [rowGap,Next431RowsValues55.gap_102,Next431Gap55.S]
  have hm := (Next431Tails.inputs_186_187).1
  have hc := (Next431Tails.inputs_186_187).2
  exact Next431Scaled55.row_window_bound_coeffs hlo hhi w hw hs (a:=186) (b:=187)
    (by omega) (by omega) 102 (by omega) hg ((1344798364953619:ℝ)/250000000000000000) 71873169
    ((116369167104824497:ℝ)/25000000000000000000) 3107451268285 1932189551323526 hm hc
    (by norm_num [rowGap,Next431RowsValues55.gap_102,Next431Gap55.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues55.row_102,Next431RowsValues55.gap_102,Next431Gap55.S])
    (by norm_num [rowMass,Next431RowsValues55.row_102])

theorem bound_186_187_105 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (149/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 55 186 187 ≤ ((456933874867771643:ℝ)/100000000000000000000)+3885736785328/w+2390140897706627/w^2 := by
  have hg : 0 ≤ rowGap 105 := by norm_num [rowGap,Next431RowsValues55.gap_105,Next431Gap55.S]
  have hm := (Next431Tails.inputs_186_187).1
  have hc := (Next431Tails.inputs_186_187).2
  exact Next431Scaled55.row_window_bound_coeffs hlo hhi w hw hs (a:=186) (b:=187)
    (by omega) (by omega) 105 (by omega) hg ((1344798364953619:ℝ)/250000000000000000) 71873169
    ((456933874867771643:ℝ)/100000000000000000000) 3885736785328 2390140897706627 hm hc
    (by norm_num [rowGap,Next431RowsValues55.gap_105,Next431Gap55.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues55.row_105,Next431RowsValues55.gap_105,Next431Gap55.S])
    (by norm_num [rowMass,Next431RowsValues55.row_105])

theorem bound_187_188_102 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (149/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 55 187 188 ≤ ((115729784289970739:ℝ)/25000000000000000000)+3515761145954/w+2177418919644382/w^2 := by
  have hg : 0 ≤ rowGap 102 := by norm_num [rowGap,Next431RowsValues55.gap_102,Next431Gap55.S]
  have hm := (Next431Tails.inputs_187_188).1
  have hc := (Next431Tails.inputs_187_188).2
  exact Next431Scaled55.row_window_bound_coeffs hlo hhi w hw hs (a:=187) (b:=188)
    (by omega) (by omega) 102 (by omega) hg ((534963783145047:ℝ)/100000000000000000) 80995158
    ((115729784289970739:ℝ)/25000000000000000000) 3515761145954 2177418919644382 hm hc
    (by norm_num [rowGap,Next431RowsValues55.gap_102,Next431Gap55.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues55.row_102,Next431RowsValues55.gap_102,Next431Gap55.S])
    (by norm_num [rowMass,Next431RowsValues55.row_102])

theorem bound_187_188_105 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (149/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 55 187 188 ≤ ((454423281431523887:ℝ)/100000000000000000000)+4396134349215/w+2693492472163152/w^2 := by
  have hg : 0 ≤ rowGap 105 := by norm_num [rowGap,Next431RowsValues55.gap_105,Next431Gap55.S]
  have hm := (Next431Tails.inputs_187_188).1
  have hc := (Next431Tails.inputs_187_188).2
  exact Next431Scaled55.row_window_bound_coeffs hlo hhi w hw hs (a:=187) (b:=188)
    (by omega) (by omega) 105 (by omega) hg ((534963783145047:ℝ)/100000000000000000) 80995158
    ((454423281431523887:ℝ)/100000000000000000000) 4396134349215 2693492472163152 hm hc
    (by norm_num [rowGap,Next431RowsValues55.gap_105,Next431Gap55.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues55.row_105,Next431RowsValues55.gap_105,Next431Gap55.S])
    (by norm_num [rowMass,Next431RowsValues55.row_105])

theorem bound_188_189_101 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (149/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 55 188 189 ≤ ((115558612975389979:ℝ)/25000000000000000000)+3810107312560/w+2358203499248336/w^2 := by
  have hg : 0 ≤ rowGap 101 := by norm_num [rowGap,Next431RowsValues55.gap_101,Next431Gap55.S]
  have hm := (Next431Tails.inputs_188_189).1
  have hc := (Next431Tails.inputs_188_189).2
  exact Next431Scaled55.row_window_bound_coeffs hlo hhi w hw hs (a:=188) (b:=189)
    (by omega) (by omega) 101 (by omega) hg ((1064087681989361:ℝ)/200000000000000000) 91278183
    ((115558612975389979:ℝ)/25000000000000000000) 3810107312560 2358203499248336 hm hc
    (by norm_num [rowGap,Next431RowsValues55.gap_101,Next431Gap55.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues55.row_101,Next431RowsValues55.gap_101,Next431Gap55.S])
    (by norm_num [rowMass,Next431RowsValues55.row_101])

theorem bound_188_189_102 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (149/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 55 188 189 ≤ ((92078485895449457:ℝ)/20000000000000000000)+3977802875656/w+2453860792702722/w^2 := by
  have hg : 0 ≤ rowGap 102 := by norm_num [rowGap,Next431RowsValues55.gap_102,Next431Gap55.S]
  have hm := (Next431Tails.inputs_188_189).1
  have hc := (Next431Tails.inputs_188_189).2
  exact Next431Scaled55.row_window_bound_coeffs hlo hhi w hw hs (a:=188) (b:=189)
    (by omega) (by omega) 102 (by omega) hg ((1064087681989361:ℝ)/200000000000000000) 91278183
    ((92078485895449457:ℝ)/20000000000000000000) 3977802875656 2453860792702722 hm hc
    (by norm_num [rowGap,Next431RowsValues55.gap_102,Next431Gap55.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues55.row_102,Next431RowsValues55.gap_102,Next431Gap55.S])
    (by norm_num [rowMass,Next431RowsValues55.row_102])

theorem bound_189_190_99 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (149/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 55 189 190 ≤ ((471690608519190597:ℝ)/100000000000000000000)+3152717689513/w+1964448331219511/w^2 := by
  have hg : 0 ≤ rowGap 99 := by norm_num [rowGap,Next431RowsValues55.gap_99,Next431Gap55.S]
  have hm := (Next431Tails.inputs_189_190).1
  have hc := (Next431Tails.inputs_189_190).2
  exact Next431Scaled55.row_window_bound_coeffs hlo hhi w hw hs (a:=189) (b:=190)
    (by omega) (by omega) 99 (by omega) hg ((5291587577261847:ℝ)/1000000000000000000) 102870369
    ((471690608519190597:ℝ)/100000000000000000000) 3152717689513 1964448331219511 hm hc
    (by norm_num [rowGap,Next431RowsValues55.gap_99,Next431Gap55.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues55.row_99,Next431RowsValues55.gap_99,Next431Gap55.S])
    (by norm_num [rowMass,Next431RowsValues55.row_99])

theorem bound_189_190_102 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (149/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 55 189 190 ≤ ((114473971540230671:ℝ)/25000000000000000000)+4500655599864/w+2765497262582029/w^2 := by
  have hg : 0 ≤ rowGap 102 := by norm_num [rowGap,Next431RowsValues55.gap_102,Next431Gap55.S]
  have hm := (Next431Tails.inputs_189_190).1
  have hc := (Next431Tails.inputs_189_190).2
  exact Next431Scaled55.row_window_bound_coeffs hlo hhi w hw hs (a:=189) (b:=190)
    (by omega) (by omega) 102 (by omega) hg ((5291587577261847:ℝ)/1000000000000000000) 102870369
    ((114473971540230671:ℝ)/25000000000000000000) 4500655599864 2765497262582029 hm hc
    (by norm_num [rowGap,Next431RowsValues55.gap_102,Next431Gap55.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues55.row_102,Next431RowsValues55.gap_102,Next431Gap55.S])
    (by norm_num [rowMass,Next431RowsValues55.row_102])

theorem bound_190_191_98 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (149/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 55 190 191 ≤ ((94202709490753491:ℝ)/20000000000000000000)+3406518759697/w+2121927949835911/w^2 := by
  have hg : 0 ≤ rowGap 98 := by norm_num [rowGap,Next431RowsValues55.gap_98,Next431Gap55.S]
  have hm := (Next431Tails.inputs_190_191).1
  have hc := (Next431Tails.inputs_190_191).2
  exact Next431Scaled55.row_window_bound_coeffs hlo hhi w hw hs (a:=190) (b:=191)
    (by omega) (by omega) 98 (by omega) hg ((5263077890610687:ℝ)/1000000000000000000) 115938776
    ((94202709490753491:ℝ)/20000000000000000000) 3406518759697 2121927949835911 hm hc
    (by norm_num [rowGap,Next431RowsValues55.gap_98,Next431Gap55.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues55.row_98,Next431RowsValues55.gap_98,Next431Gap55.S])
    (by norm_num [rowMass,Next431RowsValues55.row_98])

theorem bound_190_191_99 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (149/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 55 190 191 ≤ ((469149263176450243:ℝ)/100000000000000000000)+3567365882109/w+2214007174766066/w^2 := by
  have hg : 0 ≤ rowGap 99 := by norm_num [rowGap,Next431RowsValues55.gap_99,Next431Gap55.S]
  have hm := (Next431Tails.inputs_190_191).1
  have hc := (Next431Tails.inputs_190_191).2
  exact Next431Scaled55.row_window_bound_coeffs hlo hhi w hw hs (a:=190) (b:=191)
    (by omega) (by omega) 99 (by omega) hg ((5263077890610687:ℝ)/1000000000000000000) 115938776
    ((469149263176450243:ℝ)/100000000000000000000) 3567365882109 2214007174766066 hm hc
    (by norm_num [rowGap,Next431RowsValues55.gap_99,Next431Gap55.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues55.row_99,Next431RowsValues55.gap_99,Next431Gap55.S])
    (by norm_num [rowMass,Next431RowsValues55.row_99])

theorem bound_191_192_98 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (149/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 55 191 192 ≤ ((468491987749764931:ℝ)/100000000000000000000)+3854671069614/w+2391574342370346/w^2 := by
  have hg : 0 ≤ rowGap 98 := by norm_num [rowGap,Next431RowsValues55.gap_98,Next431Gap55.S]
  have hm := (Next431Tails.inputs_191_192).1
  have hc := (Next431Tails.inputs_191_192).2
  exact Next431Scaled55.row_window_bound_coeffs hlo hhi w hw hs (a:=191) (b:=192)
    (by omega) (by omega) 98 (by omega) hg ((1308725532409481:ℝ)/250000000000000000) 130671827
    ((468491987749764931:ℝ)/100000000000000000000) 3854671069614 2391574342370346 hm hc
    (by norm_num [rowGap,Next431RowsValues55.gap_98,Next431Gap55.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues55.row_98,Next431RowsValues55.gap_98,Next431Gap55.S])
    (by norm_num [rowMass,Next431RowsValues55.row_98])
end
end Section4.Next431Rows55
