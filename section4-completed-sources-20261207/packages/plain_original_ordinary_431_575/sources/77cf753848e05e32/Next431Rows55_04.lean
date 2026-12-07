import Section4.Next431RowsValues55
import Section4.Next431Rows55_03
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

theorem bound_91_103_194 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (149/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 55 91 103 ≤ ((6667993751699511469:ℝ)/100000000000000000000)+11617158925924/w+7010266600092972/w^2 := by
  have hg : 0 ≤ rowGap 194 := by norm_num [rowGap,Next431RowsValues55.gap_194,Next431Gap55.S]
  have hm := (PlainMiddleCertificate.inputs_91_103).1
  have hc := (PlainMiddleCertificate.inputs_91_103).2
  exact Next431Scaled55.row_window_bound_coeffs hlo hhi w hw hs (a:=91) (b:=103)
    (by omega) (by omega) 194 (by omega) hg ((1287556022383173:ℝ)/10000000000000000) 27164
    ((6667993751699511469:ℝ)/100000000000000000000) 11617158925924 7010266600092972 hm hc
    (by norm_num [rowGap,Next431RowsValues55.gap_194,Next431Gap55.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues55.row_194,Next431RowsValues55.gap_194,Next431Gap55.S])
    (by norm_num [rowMass,Next431RowsValues55.row_194])

theorem bound_103_112_182 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (149/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 55 103 112 ≤ ((4551291503029841089:ℝ)/100000000000000000000)+10044129304331/w+6125433431818203/w^2 := by
  have hg : 0 ≤ rowGap 182 := by norm_num [rowGap,Next431RowsValues55.gap_182,Next431Gap55.S]
  have hm := (PlainMiddleCertificate.inputs_103_112).1
  have hc := (PlainMiddleCertificate.inputs_103_112).2
  exact Next431Scaled55.row_window_bound_coeffs hlo hhi w hw hs (a:=103) (b:=112)
    (by omega) (by omega) 182 (by omega) hg ((43053486995003:ℝ)/500000000000000) 64072
    ((4551291503029841089:ℝ)/100000000000000000000) 10044129304331 6125433431818203 hm hc
    (by norm_num [rowGap,Next431RowsValues55.gap_182,Next431Gap55.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues55.row_182,Next431RowsValues55.gap_182,Next431Gap55.S])
    (by norm_num [rowMass,Next431RowsValues55.row_182])

theorem bound_103_112_184 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (149/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 55 103 112 ≤ ((2266490850414195489:ℝ)/50000000000000000000)+11933044157285/w+7222841037048002/w^2 := by
  have hg : 0 ≤ rowGap 184 := by norm_num [rowGap,Next431RowsValues55.gap_184,Next431Gap55.S]
  have hm := (PlainMiddleCertificate.inputs_103_112).1
  have hc := (PlainMiddleCertificate.inputs_103_112).2
  exact Next431Scaled55.row_window_bound_coeffs hlo hhi w hw hs (a:=103) (b:=112)
    (by omega) (by omega) 184 (by omega) hg ((43053486995003:ℝ)/500000000000000) 64072
    ((2266490850414195489:ℝ)/50000000000000000000) 11933044157285 7222841037048002 hm hc
    (by norm_num [rowGap,Next431RowsValues55.gap_184,Next431Gap55.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues55.row_184,Next431RowsValues55.gap_184,Next431Gap55.S])
    (by norm_num [rowMass,Next431RowsValues55.row_184])

theorem bound_112_120_173 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (149/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 55 112 120 ≤ ((3803128213577275689:ℝ)/100000000000000000000)+11198880657458/w+6845178800058329/w^2 := by
  have hg : 0 ≤ rowGap 173 := by norm_num [rowGap,Next431RowsValues55.gap_173,Next431Gap55.S]
  have hm := (PlainMiddleCertificate.inputs_112_120).1
  have hc := (PlainMiddleCertificate.inputs_112_120).2
  exact Next431Scaled55.row_window_bound_coeffs hlo hhi w hw hs (a:=112) (b:=120)
    (by omega) (by omega) 173 (by omega) hg ((351915912901333:ℝ)/5000000000000000) 149379
    ((3803128213577275689:ℝ)/100000000000000000000) 11198880657458 6845178800058329 hm hc
    (by norm_num [rowGap,Next431RowsValues55.gap_173,Next431Gap55.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues55.row_173,Next431RowsValues55.gap_173,Next431Gap55.S])
    (by norm_num [rowMass,Next431RowsValues55.row_173])

theorem bound_112_120_175 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (149/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 55 112 120 ≤ ((151290105775944521:ℝ)/4000000000000000000)+13263025883249/w+8047434020920932/w^2 := by
  have hg : 0 ≤ rowGap 175 := by norm_num [rowGap,Next431RowsValues55.gap_175,Next431Gap55.S]
  have hm := (PlainMiddleCertificate.inputs_112_120).1
  have hc := (PlainMiddleCertificate.inputs_112_120).2
  exact Next431Scaled55.row_window_bound_coeffs hlo hhi w hw hs (a:=112) (b:=120)
    (by omega) (by omega) 175 (by omega) hg ((351915912901333:ℝ)/5000000000000000) 149379
    ((151290105775944521:ℝ)/4000000000000000000) 13263025883249 8047434020920932 hm hc
    (by norm_num [rowGap,Next431RowsValues55.gap_175,Next431Gap55.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues55.row_175,Next431RowsValues55.gap_175,Next431Gap55.S])
    (by norm_num [rowMass,Next431RowsValues55.row_175])

theorem bound_120_127_166 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (149/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 55 120 127 ≤ ((795800225719025619:ℝ)/25000000000000000000)+13034075780899/w+7957745014209709/w^2 := by
  have hg : 0 ≤ rowGap 166 := by norm_num [rowGap,Next431RowsValues55.gap_166,Next431Gap55.S]
  have hm := (PlainMiddleCertificate.inputs_120_127).1
  have hc := (PlainMiddleCertificate.inputs_120_127).2
  exact Next431Scaled55.row_window_bound_coeffs hlo hhi w hw hs (a:=120) (b:=127)
    (by omega) (by omega) 166 (by omega) hg ((575637399200687:ℝ)/10000000000000000) 307832
    ((795800225719025619:ℝ)/25000000000000000000) 13034075780899 7957745014209709 hm hc
    (by norm_num [rowGap,Next431RowsValues55.gap_166,Next431Gap55.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues55.row_166,Next431RowsValues55.gap_166,Next431Gap55.S])
    (by norm_num [rowMass,Next431RowsValues55.row_166])

theorem bound_120_127_167 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (149/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 55 120 127 ≤ ((634279661994798827:ℝ)/20000000000000000000)+14201160339965/w+8637537539331496/w^2 := by
  have hg : 0 ≤ rowGap 167 := by norm_num [rowGap,Next431RowsValues55.gap_167,Next431Gap55.S]
  have hm := (PlainMiddleCertificate.inputs_120_127).1
  have hc := (PlainMiddleCertificate.inputs_120_127).2
  exact Next431Scaled55.row_window_bound_coeffs hlo hhi w hw hs (a:=120) (b:=127)
    (by omega) (by omega) 167 (by omega) hg ((575637399200687:ℝ)/10000000000000000) 307832
    ((634279661994798827:ℝ)/20000000000000000000) 14201160339965 8637537539331496 hm hc
    (by norm_num [rowGap,Next431RowsValues55.gap_167,Next431Gap55.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues55.row_167,Next431RowsValues55.gap_167,Next431Gap55.S])
    (by norm_num [rowMass,Next431RowsValues55.row_167])

theorem bound_127_133_160 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (149/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 55 127 133 ≤ ((2673576239912455323:ℝ)/100000000000000000000)+12090023627208/w+7380891624345150/w^2 := by
  have hg : 0 ≤ rowGap 160 := by norm_num [rowGap,Next431RowsValues55.gap_160,Next431Gap55.S]
  have hm := (PlainMiddleCertificate.inputs_127_133).1
  have hc := (PlainMiddleCertificate.inputs_127_133).2
  exact Next431Scaled55.row_window_bound_coeffs hlo hhi w hw hs (a:=127) (b:=133)
    (by omega) (by omega) 160 (by omega) hg ((467328672487579:ℝ)/10000000000000000) 556395
    ((2673576239912455323:ℝ)/100000000000000000000) 12090023627208 7380891624345150 hm hc
    (by norm_num [rowGap,Next431RowsValues55.gap_160,Next431Gap55.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues55.row_160,Next431RowsValues55.gap_160,Next431Gap55.S])
    (by norm_num [rowMass,Next431RowsValues55.row_160])

theorem bound_127_133_161 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (149/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 55 127 133 ≤ ((532667127220256689:ℝ)/20000000000000000000)+13148687923506/w+7996750088106710/w^2 := by
  have hg : 0 ≤ rowGap 161 := by norm_num [rowGap,Next431RowsValues55.gap_161,Next431Gap55.S]
  have hm := (PlainMiddleCertificate.inputs_127_133).1
  have hc := (PlainMiddleCertificate.inputs_127_133).2
  exact Next431Scaled55.row_window_bound_coeffs hlo hhi w hw hs (a:=127) (b:=133)
    (by omega) (by omega) 161 (by omega) hg ((467328672487579:ℝ)/10000000000000000) 556395
    ((532667127220256689:ℝ)/20000000000000000000) 13148687923506 7996750088106710 hm hc
    (by norm_num [rowGap,Next431RowsValues55.gap_161,Next431Gap55.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues55.row_161,Next431RowsValues55.gap_161,Next431Gap55.S])
    (by norm_num [rowMass,Next431RowsValues55.row_161])

theorem bound_133_138_154 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (149/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 55 133 138 ≤ ((2213985575866246669:ℝ)/100000000000000000000)+9501644305768/w+5824092994347056/w^2 := by
  have hg : 0 ≤ rowGap 154 := by norm_num [rowGap,Next431RowsValues55.gap_154,Next431Gap55.S]
  have hm := (PlainMiddleCertificate.inputs_133_138).1
  have hc := (PlainMiddleCertificate.inputs_133_138).2
  exact Next431Scaled55.row_window_bound_coeffs hlo hhi w hw hs (a:=133) (b:=138)
    (by omega) (by omega) 154 (by omega) hg ((186499224799729:ℝ)/5000000000000000) 873714
    ((2213985575866246669:ℝ)/100000000000000000000) 9501644305768 5824092994347056 hm hc
    (by norm_num [rowGap,Next431RowsValues55.gap_154,Next431Gap55.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues55.row_154,Next431RowsValues55.gap_154,Next431Gap55.S])
    (by norm_num [rowMass,Next431RowsValues55.row_154])

theorem bound_133_138_157 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (149/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 55 133 138 ≤ ((2170827957799747927:ℝ)/100000000000000000000)+13809022951965/w+8364433343303939/w^2 := by
  have hg : 0 ≤ rowGap 157 := by norm_num [rowGap,Next431RowsValues55.gap_157,Next431Gap55.S]
  have hm := (PlainMiddleCertificate.inputs_133_138).1
  have hc := (PlainMiddleCertificate.inputs_133_138).2
  exact Next431Scaled55.row_window_bound_coeffs hlo hhi w hw hs (a:=133) (b:=138)
    (by omega) (by omega) 157 (by omega) hg ((186499224799729:ℝ)/5000000000000000) 873714
    ((2170827957799747927:ℝ)/100000000000000000000) 13809022951965 8364433343303939 hm hc
    (by norm_num [rowGap,Next431RowsValues55.gap_157,Next431Gap55.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues55.row_157,Next431RowsValues55.gap_157,Next431Gap55.S])
    (by norm_num [rowMass,Next431RowsValues55.row_157])

theorem bound_138_143_149 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (149/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 55 138 143 ≤ ((2198662557322337333:ℝ)/100000000000000000000)+9693097806154/w+5941444515430565/w^2 := by
  have hg : 0 ≤ rowGap 149 := by norm_num [rowGap,Next431RowsValues55.gap_149,Next431Gap55.S]
  have hm := (PlainMiddleCertificate.inputs_138_143).1
  have hc := (PlainMiddleCertificate.inputs_138_143).2
  exact Next431Scaled55.row_window_bound_coeffs hlo hhi w hw hs (a:=138) (b:=143)
    (by omega) (by omega) 149 (by omega) hg ((22431689871643:ℝ)/625000000000000) 1570594
    ((2198662557322337333:ℝ)/100000000000000000000) 9693097806154 5941444515430565 hm hc
    (by norm_num [rowGap,Next431RowsValues55.gap_149,Next431Gap55.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues55.row_149,Next431RowsValues55.gap_149,Next431Gap55.S])
    (by norm_num [rowMass,Next431RowsValues55.row_149])

theorem bound_138_143_151 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (149/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 55 138 143 ≤ ((216738208571789879:ℝ)/10000000000000000000)+12560690431122/w+7637971081475879/w^2 := by
  have hg : 0 ≤ rowGap 151 := by norm_num [rowGap,Next431RowsValues55.gap_151,Next431Gap55.S]
  have hm := (PlainMiddleCertificate.inputs_138_143).1
  have hc := (PlainMiddleCertificate.inputs_138_143).2
  exact Next431Scaled55.row_window_bound_coeffs hlo hhi w hw hs (a:=138) (b:=143)
    (by omega) (by omega) 151 (by omega) hg ((22431689871643:ℝ)/625000000000000) 1570594
    ((216738208571789879:ℝ)/10000000000000000000) 12560690431122 7637971081475879 hm hc
    (by norm_num [rowGap,Next431RowsValues55.gap_151,Next431Gap55.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues55.row_151,Next431RowsValues55.gap_151,Next431Gap55.S])
    (by norm_num [rowMass,Next431RowsValues55.row_151])

theorem bound_143_147_145 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (149/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 55 143 147 ≤ ((1743722505026337987:ℝ)/100000000000000000000)+8669362086885/w+5312860377760131/w^2 := by
  have hg : 0 ≤ rowGap 145 := by norm_num [rowGap,Next431RowsValues55.gap_145,Next431Gap55.S]
  have hm := (PlainMiddleCertificate.inputs_143_147).1
  have hc := (PlainMiddleCertificate.inputs_143_147).2
  exact Next431Scaled55.row_window_bound_coeffs hlo hhi w hw hs (a:=143) (b:=147)
    (by omega) (by omega) 145 (by omega) hg ((55613359783487:ℝ)/2000000000000000) 2115765
    ((1743722505026337987:ℝ)/100000000000000000000) 8669362086885 5312860377760131 hm hc
    (by norm_num [rowGap,Next431RowsValues55.gap_145,Next431Gap55.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues55.row_145,Next431RowsValues55.gap_145,Next431Gap55.S])
    (by norm_num [rowMass,Next431RowsValues55.row_145])

theorem bound_143_147_146 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (149/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 55 143 147 ≤ ((217083794184735031:ℝ)/12500000000000000000)+9352369441323/w+5710484123305200/w^2 := by
  have hg : 0 ≤ rowGap 146 := by norm_num [rowGap,Next431RowsValues55.gap_146,Next431Gap55.S]
  have hm := (PlainMiddleCertificate.inputs_143_147).1
  have hc := (PlainMiddleCertificate.inputs_143_147).2
  exact Next431Scaled55.row_window_bound_coeffs hlo hhi w hw hs (a:=143) (b:=147)
    (by omega) (by omega) 146 (by omega) hg ((55613359783487:ℝ)/2000000000000000) 2115765
    ((217083794184735031:ℝ)/12500000000000000000) 9352369441323 5710484123305200 hm hc
    (by norm_num [rowGap,Next431RowsValues55.gap_146,Next431Gap55.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues55.row_146,Next431RowsValues55.gap_146,Next431Gap55.S])
    (by norm_num [rowMass,Next431RowsValues55.row_146])
end
end Section4.Next431Rows55
