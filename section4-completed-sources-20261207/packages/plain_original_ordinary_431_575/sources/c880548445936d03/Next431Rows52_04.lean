import Section4.Next431RowsValues52
import Section4.Next431Rows52_03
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

theorem bound_74_75_204 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1129/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 52 74 75 ≤ ((636461650645702987:ℝ)/100000000000000000000)+84454143248/w+42967426460214/w^2 := by
  have hg : 0 ≤ rowGap 204 := by norm_num [rowGap,Next431RowsValues52.gap_204,Next431Gap52.S]
  have hm : windowMass 74 75 ≤ (62753023808805889765694089:ℝ)/5000000000000000000000000000 := by
    rw [show 74 = 75-1 by omega, mass_eq_oddBin 75 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_75 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 74 75 ≤ 139 := by
    rw [show 74 = 75-1 by omega, count_eq_oddBin 75 (by omega) (by omega), PlainFiniteMass76.count_75 165 (by omega)]
    norm_num
  exact Next431Scaled52.row_window_bound_coeffs hlo hhi w hw hs (a:=74) (b:=75)
    (by omega) (by omega) 204 (by omega) hg ((62753023808805889765694089:ℝ)/5000000000000000000000000000) 139
    ((636461650645702987:ℝ)/100000000000000000000) 84454143248 42967426460214 hm hc
    (by norm_num [rowGap,Next431RowsValues52.gap_204,Next431Gap52.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues52.row_204,Next431RowsValues52.gap_204,Next431Gap52.S])
    (by norm_num [rowMass,Next431RowsValues52.row_204])

theorem bound_75_76_200 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1129/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 52 75 76 ≤ ((69726212652641597:ℝ)/10000000000000000000)+75007429244/w+38631891927188/w^2 := by
  have hg : 0 ≤ rowGap 200 := by norm_num [rowGap,Next431RowsValues52.gap_200,Next431Gap52.S]
  have hm : windowMass 75 76 ≤ (137111909577597479647673393:ℝ)/10000000000000000000000000000 := by
    rw [show 75 = 76-1 by omega, mass_eq_oddBin 76 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_76 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 75 76 ≤ 172 := by
    rw [show 75 = 76-1 by omega, count_eq_oddBin 76 (by omega) (by omega), PlainFiniteMass76.count_76 165 (by omega)]
    norm_num
  exact Next431Scaled52.row_window_bound_coeffs hlo hhi w hw hs (a:=75) (b:=76)
    (by omega) (by omega) 200 (by omega) hg ((137111909577597479647673393:ℝ)/10000000000000000000000000000) 172
    ((69726212652641597:ℝ)/10000000000000000000) 75007429244 38631891927188 hm hc
    (by norm_num [rowGap,Next431RowsValues52.gap_200,Next431Gap52.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues52.row_200,Next431RowsValues52.gap_200,Next431Gap52.S])
    (by norm_num [rowMass,Next431RowsValues52.row_200])

theorem bound_75_76_203 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1129/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 52 75 76 ≤ ((347887097903723809:ℝ)/50000000000000000000)+96490097373/w+49087278501260/w^2 := by
  have hg : 0 ≤ rowGap 203 := by norm_num [rowGap,Next431RowsValues52.gap_203,Next431Gap52.S]
  have hm : windowMass 75 76 ≤ (137111909577597479647673393:ℝ)/10000000000000000000000000000 := by
    rw [show 75 = 76-1 by omega, mass_eq_oddBin 76 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_76 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 75 76 ≤ 172 := by
    rw [show 75 = 76-1 by omega, count_eq_oddBin 76 (by omega) (by omega), PlainFiniteMass76.count_76 165 (by omega)]
    norm_num
  exact Next431Scaled52.row_window_bound_coeffs hlo hhi w hw hs (a:=75) (b:=76)
    (by omega) (by omega) 203 (by omega) hg ((137111909577597479647673393:ℝ)/10000000000000000000000000000) 172
    ((347887097903723809:ℝ)/50000000000000000000) 96490097373 49087278501260 hm hc
    (by norm_num [rowGap,Next431RowsValues52.gap_203,Next431Gap52.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues52.row_203,Next431RowsValues52.gap_203,Next431Gap52.S])
    (by norm_num [rowMass,Next431RowsValues52.row_203])

theorem bound_76_91_190 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1129/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 52 76 91 ≤ ((1230727407691225591:ℝ)/12500000000000000000)+1589828705911/w+801281910595856/w^2 := by
  have hg : 0 ≤ rowGap 190 := by norm_num [rowGap,Next431RowsValues52.gap_190,Next431Gap52.S]
  have hm := (PlainMiddleCertificate.inputs_76_91).1
  have hc := (PlainMiddleCertificate.inputs_76_91).2
  exact Next431Scaled52.row_window_bound_coeffs hlo hhi w hw hs (a:=76) (b:=91)
    (by omega) (by omega) 190 (by omega) hg ((383670146024837:ℝ)/2000000000000000) 7970
    ((1230727407691225591:ℝ)/12500000000000000000) 1589828705911 801281910595856 hm hc
    (by norm_num [rowGap,Next431RowsValues52.gap_190,Next431Gap52.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues52.row_190,Next431RowsValues52.gap_190,Next431Gap52.S])
    (by norm_num [rowMass,Next431RowsValues52.row_190])

theorem bound_76_91_192 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1129/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 52 76 91 ≤ ((2456249633644741889:ℝ)/25000000000000000000)+1880948767691/w+940402652110546/w^2 := by
  have hg : 0 ≤ rowGap 192 := by norm_num [rowGap,Next431RowsValues52.gap_192,Next431Gap52.S]
  have hm := (PlainMiddleCertificate.inputs_76_91).1
  have hc := (PlainMiddleCertificate.inputs_76_91).2
  exact Next431Scaled52.row_window_bound_coeffs hlo hhi w hw hs (a:=76) (b:=91)
    (by omega) (by omega) 192 (by omega) hg ((383670146024837:ℝ)/2000000000000000) 7970
    ((2456249633644741889:ℝ)/25000000000000000000) 1880948767691 940402652110546 hm hc
    (by norm_num [rowGap,Next431RowsValues52.gap_192,Next431Gap52.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues52.row_192,Next431RowsValues52.gap_192,Next431Gap52.S])
    (by norm_num [rowMass,Next431RowsValues52.row_192])

theorem bound_91_103_176 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1129/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 52 91 103 ≤ ((674442658997300031:ℝ)/10000000000000000000)+1734616502797/w+880280634793085/w^2 := by
  have hg : 0 ≤ rowGap 176 := by norm_num [rowGap,Next431RowsValues52.gap_176,Next431Gap52.S]
  have hm := (PlainMiddleCertificate.inputs_91_103).1
  have hc := (PlainMiddleCertificate.inputs_91_103).2
  exact Next431Scaled52.row_window_bound_coeffs hlo hhi w hw hs (a:=91) (b:=103)
    (by omega) (by omega) 176 (by omega) hg ((1287556022383173:ℝ)/10000000000000000) 27164
    ((674442658997300031:ℝ)/10000000000000000000) 1734616502797 880280634793085 hm hc
    (by norm_num [rowGap,Next431RowsValues52.gap_176,Next431Gap52.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues52.row_176,Next431RowsValues52.gap_176,Next431Gap52.S])
    (by norm_num [rowMass,Next431RowsValues52.row_176])

theorem bound_91_103_179 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1129/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 52 91 103 ≤ ((1341724163023200857:ℝ)/20000000000000000000)+2236210051024/w+1121340346043407/w^2 := by
  have hg : 0 ≤ rowGap 179 := by norm_num [rowGap,Next431RowsValues52.gap_179,Next431Gap52.S]
  have hm := (PlainMiddleCertificate.inputs_91_103).1
  have hc := (PlainMiddleCertificate.inputs_91_103).2
  exact Next431Scaled52.row_window_bound_coeffs hlo hhi w hw hs (a:=91) (b:=103)
    (by omega) (by omega) 179 (by omega) hg ((1287556022383173:ℝ)/10000000000000000) 27164
    ((1341724163023200857:ℝ)/20000000000000000000) 2236210051024 1121340346043407 hm hc
    (by norm_num [rowGap,Next431RowsValues52.gap_179,Next431Gap52.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues52.row_179,Next431RowsValues52.gap_179,Next431Gap52.S])
    (by norm_num [rowMass,Next431RowsValues52.row_179])

theorem bound_103_112_166 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1129/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 52 103 112 ≤ ((4614006385544450813:ℝ)/100000000000000000000)+1841542101565/w+936342608231917/w^2 := by
  have hg : 0 ≤ rowGap 166 := by norm_num [rowGap,Next431RowsValues52.gap_166,Next431Gap52.S]
  have hm := (PlainMiddleCertificate.inputs_103_112).1
  have hc := (PlainMiddleCertificate.inputs_103_112).2
  exact Next431Scaled52.row_window_bound_coeffs hlo hhi w hw hs (a:=103) (b:=112)
    (by omega) (by omega) 166 (by omega) hg ((43053486995003:ℝ)/500000000000000) 64072
    ((4614006385544450813:ℝ)/100000000000000000000) 1841542101565 936342608231917 hm hc
    (by norm_num [rowGap,Next431RowsValues52.gap_166,Next431Gap52.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues52.row_166,Next431RowsValues52.gap_166,Next431Gap52.S])
    (by norm_num [rowMass,Next431RowsValues52.row_166])

theorem bound_103_112_169 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1129/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 52 103 112 ≤ ((2289252640546546511:ℝ)/50000000000000000000)+2360925461522/w+1186559209972896/w^2 := by
  have hg : 0 ≤ rowGap 169 := by norm_num [rowGap,Next431RowsValues52.gap_169,Next431Gap52.S]
  have hm := (PlainMiddleCertificate.inputs_103_112).1
  have hc := (PlainMiddleCertificate.inputs_103_112).2
  exact Next431Scaled52.row_window_bound_coeffs hlo hhi w hw hs (a:=103) (b:=112)
    (by omega) (by omega) 169 (by omega) hg ((43053486995003:ℝ)/500000000000000) 64072
    ((2289252640546546511:ℝ)/50000000000000000000) 2360925461522 1186559209972896 hm hc
    (by norm_num [rowGap,Next431RowsValues52.gap_169,Next431Gap52.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues52.row_169,Next431RowsValues52.gap_169,Next431Gap52.S])
    (by norm_num [rowMass,Next431RowsValues52.row_169])

theorem bound_112_120_158 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1129/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 52 112 120 ≤ ((120988353583544873:ℝ)/3125000000000000000)+2264640634328/w+1150110882217620/w^2 := by
  have hg : 0 ≤ rowGap 158 := by norm_num [rowGap,Next431RowsValues52.gap_158,Next431Gap52.S]
  have hm := (PlainMiddleCertificate.inputs_112_120).1
  have hc := (PlainMiddleCertificate.inputs_112_120).2
  exact Next431Scaled52.row_window_bound_coeffs hlo hhi w hw hs (a:=112) (b:=120)
    (by omega) (by omega) 158 (by omega) hg ((351915912901333:ℝ)/5000000000000000) 149379
    ((120988353583544873:ℝ)/3125000000000000000) 2264640634328 1150110882217620 hm hc
    (by norm_num [rowGap,Next431RowsValues52.gap_158,Next431Gap52.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues52.row_158,Next431RowsValues52.gap_158,Next431Gap52.S])
    (by norm_num [rowMass,Next431RowsValues52.row_158])

theorem bound_112_120_160 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1129/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 52 112 120 ≤ ((960760084152806901:ℝ)/25000000000000000000)+2678456359091/w+1349320489050799/w^2 := by
  have hg : 0 ≤ rowGap 160 := by norm_num [rowGap,Next431RowsValues52.gap_160,Next431Gap52.S]
  have hm := (PlainMiddleCertificate.inputs_112_120).1
  have hc := (PlainMiddleCertificate.inputs_112_120).2
  exact Next431Scaled52.row_window_bound_coeffs hlo hhi w hw hs (a:=112) (b:=120)
    (by omega) (by omega) 160 (by omega) hg ((351915912901333:ℝ)/5000000000000000) 149379
    ((960760084152806901:ℝ)/25000000000000000000) 2678456359091 1349320489050799 hm hc
    (by norm_num [rowGap,Next431RowsValues52.gap_160,Next431Gap52.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues52.row_160,Next431RowsValues52.gap_160,Next431Gap52.S])
    (by norm_num [rowMass,Next431RowsValues52.row_160])

theorem bound_120_127_151 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1129/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 52 120 127 ≤ ((3298644536700325961:ℝ)/100000000000000000000)+2191160464190/w+1112654983156187/w^2 := by
  have hg : 0 ≤ rowGap 151 := by norm_num [rowGap,Next431RowsValues52.gap_151,Next431Gap52.S]
  have hm := (PlainMiddleCertificate.inputs_120_127).1
  have hc := (PlainMiddleCertificate.inputs_120_127).2
  exact Next431Scaled52.row_window_bound_coeffs hlo hhi w hw hs (a:=120) (b:=127)
    (by omega) (by omega) 151 (by omega) hg ((575637399200687:ℝ)/10000000000000000) 307832
    ((3298644536700325961:ℝ)/100000000000000000000) 2191160464190 1112654983156187 hm hc
    (by norm_num [rowGap,Next431RowsValues52.gap_151,Next431Gap52.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues52.row_151,Next431RowsValues52.gap_151,Next431Gap52.S])
    (by norm_num [rowMass,Next431RowsValues52.row_151])

theorem bound_120_127_154 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1129/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 52 120 127 ≤ ((3242254311466329931:ℝ)/100000000000000000000)+3040437718281/w+1525125758755769/w^2 := by
  have hg : 0 ≤ rowGap 154 := by norm_num [rowGap,Next431RowsValues52.gap_154,Next431Gap52.S]
  have hm := (PlainMiddleCertificate.inputs_120_127).1
  have hc := (PlainMiddleCertificate.inputs_120_127).2
  exact Next431Scaled52.row_window_bound_coeffs hlo hhi w hw hs (a:=120) (b:=127)
    (by omega) (by omega) 154 (by omega) hg ((575637399200687:ℝ)/10000000000000000) 307832
    ((3242254311466329931:ℝ)/100000000000000000000) 3040437718281 1525125758755769 hm hc
    (by norm_num [rowGap,Next431RowsValues52.gap_154,Next431Gap52.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues52.row_154,Next431RowsValues52.gap_154,Next431Gap52.S])
    (by norm_num [rowMass,Next431RowsValues52.row_154])

theorem bound_127_133_145 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1129/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 52 127 133 ≤ ((1390462945087594969:ℝ)/50000000000000000000)+2045105545787/w+1038427422604398/w^2 := by
  have hg : 0 ≤ rowGap 145 := by norm_num [rowGap,Next431RowsValues52.gap_145,Next431Gap52.S]
  have hm := (PlainMiddleCertificate.inputs_127_133).1
  have hc := (PlainMiddleCertificate.inputs_127_133).2
  exact Next431Scaled52.row_window_bound_coeffs hlo hhi w hw hs (a:=127) (b:=133)
    (by omega) (by omega) 145 (by omega) hg ((467328672487579:ℝ)/10000000000000000) 556395
    ((1390462945087594969:ℝ)/50000000000000000000) 2045105545787 1038427422604398 hm hc
    (by norm_num [rowGap,Next431RowsValues52.gap_145,Next431Gap52.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues52.row_145,Next431RowsValues52.gap_145,Next431Gap52.S])
    (by norm_num [rowMass,Next431RowsValues52.row_145])

theorem bound_127_133_148 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1129/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 52 127 133 ≤ ((681884507260229643:ℝ)/25000000000000000000)+2898830072862/w+1453716160723786/w^2 := by
  have hg : 0 ≤ rowGap 148 := by norm_num [rowGap,Next431RowsValues52.gap_148,Next431Gap52.S]
  have hm := (PlainMiddleCertificate.inputs_127_133).1
  have hc := (PlainMiddleCertificate.inputs_127_133).2
  exact Next431Scaled52.row_window_bound_coeffs hlo hhi w hw hs (a:=127) (b:=133)
    (by omega) (by omega) 148 (by omega) hg ((467328672487579:ℝ)/10000000000000000) 556395
    ((681884507260229643:ℝ)/25000000000000000000) 2898830072862 1453716160723786 hm hc
    (by norm_num [rowGap,Next431RowsValues52.gap_148,Next431Gap52.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues52.row_148,Next431RowsValues52.gap_148,Next431Gap52.S])
    (by norm_num [rowMass,Next431RowsValues52.row_148])
end
end Section4.Next431Rows52
