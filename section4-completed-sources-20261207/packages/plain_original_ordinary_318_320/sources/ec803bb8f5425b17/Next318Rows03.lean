import Section4.Next318RowsValues
import Section4.Next318Rows02
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
namespace Section4.Next318Rows
open scoped BigOperators Classical
open PlainMiddleWindows PlainPsiWindowRational Next318MiddleWindows Next318MiddleSource
open PlainFoldTableCertificate Next318MiddleNumeric
open OrdinaryLowerParametric OrdinaryLowerNumerical
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section

theorem bound_72_73 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1971/32)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next318MiddleWindows.windowSum N 72 73 ≤ ((3514397720078281:ℝ)/500000000000000000)+1874439650/w+674690229979/w^2 := by
  have hg : 0 ≤ rowGap 171 := by norm_num [rowGap,Next318RowsValues.gap_171,Next318Gap.S]
  have hm : windowMass 72 73 ≤ (27552319672216330518885459:ℝ)/2000000000000000000000000000 := by
    rw [show 72 = 73-1 by omega, mass_eq_oddBin 73 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_73 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 72 73 ≤ 119 := by
    rw [show 72 = 73-1 by omega, count_eq_oddBin 73 (by omega) (by omega), PlainFiniteMass76.count_73 165 (by omega)]
    norm_num
  exact Next318Scaled.row_window_bound_coeffs hlo hhi w hw hs (a:=72) (b:=73)
    (by omega) (by omega) 171 (by omega) hg ((27552319672216330518885459:ℝ)/2000000000000000000000000000) 119
    ((3514397720078281:ℝ)/500000000000000000) 1874439650 674690229979 hm hc
    (by norm_num [rowGap,Next318RowsValues.gap_171,Next318Gap.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next318RowsValues.row_171,Next318RowsValues.gap_171,Next318Gap.S])
    (by norm_num [rowMass,Next318RowsValues.row_171])

theorem bound_73_74 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1971/32)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next318MiddleWindows.windowSum N 73 74 ≤ ((355402684371911:ℝ)/50000000000000000)+1986016949/w+714757642850/w^2 := by
  have hg : 0 ≤ rowGap 170 := by norm_num [rowGap,Next318RowsValues.gap_170,Next318Gap.S]
  have hm : windowMass 73 74 ≤ (8698314766273113900159821:ℝ)/625000000000000000000000000 := by
    rw [show 73 = 74-1 by omega, mass_eq_oddBin 74 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_74 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 73 74 ≤ 136 := by
    rw [show 73 = 74-1 by omega, count_eq_oddBin 74 (by omega) (by omega), PlainFiniteMass76.count_74 165 (by omega)]
    norm_num
  exact Next318Scaled.row_window_bound_coeffs hlo hhi w hw hs (a:=73) (b:=74)
    (by omega) (by omega) 170 (by omega) hg ((8698314766273113900159821:ℝ)/625000000000000000000000000) 136
    ((355402684371911:ℝ)/50000000000000000) 1986016949 714757642850 hm hc
    (by norm_num [rowGap,Next318RowsValues.gap_170,Next318Gap.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next318RowsValues.row_170,Next318RowsValues.gap_170,Next318Gap.S])
    (by norm_num [rowMass,Next318RowsValues.row_170])

theorem bound_74_75 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1971/32)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next318MiddleWindows.windowSum N 74 75 ≤ ((802123817561701:ℝ)/125000000000000000)+1879030871/w+676179521471/w^2 := by
  have hg : 0 ≤ rowGap 169 := by norm_num [rowGap,Next318RowsValues.gap_169,Next318Gap.S]
  have hm : windowMass 74 75 ≤ (62753023808805889765694089:ℝ)/5000000000000000000000000000 := by
    rw [show 74 = 75-1 by omega, mass_eq_oddBin 75 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_75 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 74 75 ≤ 139 := by
    rw [show 74 = 75-1 by omega, count_eq_oddBin 75 (by omega) (by omega), PlainFiniteMass76.count_75 165 (by omega)]
    norm_num
  exact Next318Scaled.row_window_bound_coeffs hlo hhi w hw hs (a:=74) (b:=75)
    (by omega) (by omega) 169 (by omega) hg ((62753023808805889765694089:ℝ)/5000000000000000000000000000) 139
    ((802123817561701:ℝ)/125000000000000000) 1879030871 676179521471 hm hc
    (by norm_num [rowGap,Next318RowsValues.gap_169,Next318Gap.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next318RowsValues.row_169,Next318RowsValues.gap_169,Next318Gap.S])
    (by norm_num [rowMass,Next318RowsValues.row_169])

theorem bound_75_76 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1971/32)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next318MiddleWindows.windowSum N 75 76 ≤ ((7018262357957063:ℝ)/1000000000000000000)+2153438083/w+774844334503/w^2 := by
  have hg : 0 ≤ rowGap 168 := by norm_num [rowGap,Next318RowsValues.gap_168,Next318Gap.S]
  have hm : windowMass 75 76 ≤ (137111909577597479647673393:ℝ)/10000000000000000000000000000 := by
    rw [show 75 = 76-1 by omega, mass_eq_oddBin 76 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_76 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 75 76 ≤ 172 := by
    rw [show 75 = 76-1 by omega, count_eq_oddBin 76 (by omega) (by omega), PlainFiniteMass76.count_76 165 (by omega)]
    norm_num
  exact Next318Scaled.row_window_bound_coeffs hlo hhi w hw hs (a:=75) (b:=76)
    (by omega) (by omega) 168 (by omega) hg ((137111909577597479647673393:ℝ)/10000000000000000000000000000) 172
    ((7018262357957063:ℝ)/1000000000000000000) 2153438083 774844334503 hm hc
    (by norm_num [rowGap,Next318RowsValues.gap_168,Next318Gap.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next318RowsValues.row_168,Next318RowsValues.gap_168,Next318Gap.S])
    (by norm_num [rowMass,Next318RowsValues.row_168])

theorem bound_76_91 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1971/32)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next318MiddleWindows.windowSum N 76 91 ≤ ((4980571744197759:ℝ)/50000000000000000)+48454715999/w+16977570138218/w^2 := by
  have hg : 0 ≤ rowGap 158 := by norm_num [rowGap,Next318RowsValues.gap_158,Next318Gap.S]
  have hm := (PlainMiddleCertificate.inputs_76_91).1
  have hc := (PlainMiddleCertificate.inputs_76_91).2
  exact Next318Scaled.row_window_bound_coeffs hlo hhi w hw hs (a:=76) (b:=91)
    (by omega) (by omega) 158 (by omega) hg ((383670146024837:ℝ)/2000000000000000) 7970
    ((4980571744197759:ℝ)/50000000000000000) 48454715999 16977570138218 hm hc
    (by norm_num [rowGap,Next318RowsValues.gap_158,Next318Gap.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next318RowsValues.row_158,Next318RowsValues.gap_158,Next318Gap.S])
    (by norm_num [rowMass,Next318RowsValues.row_158])

theorem bound_91_103 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1971/32)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next318MiddleWindows.windowSum N 91 103 ≤ ((69035418215552863:ℝ)/1000000000000000000)+62355071303/w+21886228861545/w^2 := by
  have hg : 0 ≤ rowGap 145 := by norm_num [rowGap,Next318RowsValues.gap_145,Next318Gap.S]
  have hm := (PlainMiddleCertificate.inputs_91_103).1
  have hc := (PlainMiddleCertificate.inputs_91_103).2
  exact Next318Scaled.row_window_bound_coeffs hlo hhi w hw hs (a:=91) (b:=103)
    (by omega) (by omega) 145 (by omega) hg ((1287556022383173:ℝ)/10000000000000000) 27164
    ((69035418215552863:ℝ)/1000000000000000000) 62355071303 21886228861545 hm hc
    (by norm_num [rowGap,Next318RowsValues.gap_145,Next318Gap.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next318RowsValues.row_145,Next318RowsValues.gap_145,Next318Gap.S])
    (by norm_num [rowMass,Next318RowsValues.row_145])

theorem bound_103_112 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1971/32)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next318MiddleWindows.windowSum N 103 112 ≤ ((6023796698849029:ℝ)/125000000000000000)+69321849205/w+24308261397305/w^2 := by
  have hg : 0 ≤ rowGap 136 := by norm_num [rowGap,Next318RowsValues.gap_136,Next318Gap.S]
  have hm := (PlainMiddleCertificate.inputs_103_112).1
  have hc := (PlainMiddleCertificate.inputs_103_112).2
  exact Next318Scaled.row_window_bound_coeffs hlo hhi w hw hs (a:=103) (b:=112)
    (by omega) (by omega) 136 (by omega) hg ((43053486995003:ℝ)/500000000000000) 64072
    ((6023796698849029:ℝ)/125000000000000000) 69321849205 24308261397305 hm hc
    (by norm_num [rowGap,Next318RowsValues.gap_136,Next318Gap.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next318RowsValues.row_136,Next318RowsValues.gap_136,Next318Gap.S])
    (by norm_num [rowMass,Next318RowsValues.row_136])

theorem bound_112_120 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1971/32)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next318MiddleWindows.windowSum N 112 120 ≤ ((5238817946716287:ℝ)/125000000000000000)+61957628589/w+21765480385744/w^2 := by
  have hg : 0 ≤ rowGap 128 := by norm_num [rowGap,Next318RowsValues.gap_128,Next318Gap.S]
  have hm := (PlainMiddleCertificate.inputs_112_120).1
  have hc := (PlainMiddleCertificate.inputs_112_120).2
  exact Next318Scaled.row_window_bound_coeffs hlo hhi w hw hs (a:=112) (b:=120)
    (by omega) (by omega) 128 (by omega) hg ((351915912901333:ℝ)/5000000000000000) 149379
    ((5238817946716287:ℝ)/125000000000000000) 61957628589 21765480385744 hm hc
    (by norm_num [rowGap,Next318RowsValues.gap_128,Next318Gap.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next318RowsValues.row_128,Next318RowsValues.gap_128,Next318Gap.S])
    (by norm_num [rowMass,Next318RowsValues.row_128])

theorem bound_120_127 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1971/32)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next318MiddleWindows.windowSum N 120 127 ≤ ((36511815173548681:ℝ)/1000000000000000000)+51265212819/w+18137612545163/w^2 := by
  have hg : 0 ≤ rowGap 120 := by norm_num [rowGap,Next318RowsValues.gap_120,Next318Gap.S]
  have hm := (PlainMiddleCertificate.inputs_120_127).1
  have hc := (PlainMiddleCertificate.inputs_120_127).2
  exact Next318Scaled.row_window_bound_coeffs hlo hhi w hw hs (a:=120) (b:=127)
    (by omega) (by omega) 120 (by omega) hg ((575637399200687:ℝ)/10000000000000000) 307832
    ((36511815173548681:ℝ)/1000000000000000000) 51265212819 18137612545163 hm hc
    (by norm_num [rowGap,Next318RowsValues.gap_120,Next318Gap.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next318RowsValues.row_120,Next318RowsValues.gap_120,Next318Gap.S])
    (by norm_num [rowMass,Next318RowsValues.row_120])

theorem bound_127_133 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1971/32)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next318MiddleWindows.windowSum N 127 133 ≤ ((30995855305717167:ℝ)/1000000000000000000)+51784512830/w+18320154947114/w^2 := by
  have hg : 0 ≤ rowGap 114 := by norm_num [rowGap,Next318RowsValues.gap_114,Next318Gap.S]
  have hm := (PlainMiddleCertificate.inputs_127_133).1
  have hc := (PlainMiddleCertificate.inputs_127_133).2
  exact Next318Scaled.row_window_bound_coeffs hlo hhi w hw hs (a:=127) (b:=133)
    (by omega) (by omega) 114 (by omega) hg ((467328672487579:ℝ)/10000000000000000) 556395
    ((30995855305717167:ℝ)/1000000000000000000) 51784512830 18320154947114 hm hc
    (by norm_num [rowGap,Next318RowsValues.gap_114,Next318Gap.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next318RowsValues.row_114,Next318RowsValues.gap_114,Next318Gap.S])
    (by norm_num [rowMass,Next318RowsValues.row_114])

theorem bound_133_138 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1971/32)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next318MiddleWindows.windowSum N 133 138 ≤ ((25835107517400807:ℝ)/1000000000000000000)+47948835298/w+16997155540270/w^2 := by
  have hg : 0 ≤ rowGap 108 := by norm_num [rowGap,Next318RowsValues.gap_108,Next318Gap.S]
  have hm := (PlainMiddleCertificate.inputs_133_138).1
  have hc := (PlainMiddleCertificate.inputs_133_138).2
  exact Next318Scaled.row_window_bound_coeffs hlo hhi w hw hs (a:=133) (b:=138)
    (by omega) (by omega) 108 (by omega) hg ((186499224799729:ℝ)/5000000000000000) 873714
    ((25835107517400807:ℝ)/1000000000000000000) 47948835298 16997155540270 hm hc
    (by norm_num [rowGap,Next318RowsValues.gap_108,Next318Gap.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next318RowsValues.row_108,Next318RowsValues.gap_108,Next318Gap.S])
    (by norm_num [rowMass,Next318RowsValues.row_108])

theorem bound_138_143 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1971/32)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next318MiddleWindows.windowSum N 138 143 ≤ ((408625242572417:ℝ)/15625000000000000)+47224436048/w+16819322315923/w^2 := by
  have hg : 0 ≤ rowGap 102 := by norm_num [rowGap,Next318RowsValues.gap_102,Next318Gap.S]
  have hm := (PlainMiddleCertificate.inputs_138_143).1
  have hc := (PlainMiddleCertificate.inputs_138_143).2
  exact Next318Scaled.row_window_bound_coeffs hlo hhi w hw hs (a:=138) (b:=143)
    (by omega) (by omega) 102 (by omega) hg ((22431689871643:ℝ)/625000000000000) 1570594
    ((408625242572417:ℝ)/15625000000000000) 47224436048 16819322315923 hm hc
    (by norm_num [rowGap,Next318RowsValues.gap_102,Next318Gap.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next318RowsValues.row_102,Next318RowsValues.gap_102,Next318Gap.S])
    (by norm_num [rowMass,Next318RowsValues.row_102])

theorem bound_143_147 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1971/32)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next318MiddleWindows.windowSum N 143 147 ≤ ((20955530641488339:ℝ)/1000000000000000000)+43230202187/w+15418289567201/w^2 := by
  have hg : 0 ≤ rowGap 98 := by norm_num [rowGap,Next318RowsValues.gap_98,Next318Gap.S]
  have hm := (PlainMiddleCertificate.inputs_143_147).1
  have hc := (PlainMiddleCertificate.inputs_143_147).2
  exact Next318Scaled.row_window_bound_coeffs hlo hhi w hw hs (a:=143) (b:=147)
    (by omega) (by omega) 98 (by omega) hg ((55613359783487:ℝ)/2000000000000000) 2115765
    ((20955530641488339:ℝ)/1000000000000000000) 43230202187 15418289567201 hm hc
    (by norm_num [rowGap,Next318RowsValues.gap_98,Next318Gap.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next318RowsValues.row_98,Next318RowsValues.gap_98,Next318Gap.S])
    (by norm_num [rowMass,Next318RowsValues.row_98])
end
end Section4.Next318Rows
