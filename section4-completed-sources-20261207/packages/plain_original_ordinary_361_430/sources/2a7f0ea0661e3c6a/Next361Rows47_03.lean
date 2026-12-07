import Section4.Next361RowsValues47
import Section4.Next361Rows47_02
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
namespace Section4.Next361Rows47
open scoped BigOperators Classical
open PlainMiddleWindows PlainPsiWindowRational
open PlainFoldTableCertificate
open OrdinaryLowerParametric OrdinaryLowerNumerical
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section
open Next361MiddleSource47 Next361MiddleNumeric47

theorem bound_91_103 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1027/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 47 91 103 ≤ ((1360573937132193697:ℝ)/20000000000000000000)+133188703378/w+49980192809576/w^2 := by
  have hg : 0 ≤ rowGap 153 := by norm_num [rowGap,Next361RowsValues47.gap_153,Next361Gap47.S]
  have hm := (PlainMiddleCertificate.inputs_91_103).1
  have hc := (PlainMiddleCertificate.inputs_91_103).2
  exact Next361Scaled47.row_window_bound_coeffs hlo hhi w hw hs (a:=91) (b:=103)
    (by omega) (by omega) 153 (by omega) hg ((1287556022383173:ℝ)/10000000000000000) 27164
    ((1360573937132193697:ℝ)/20000000000000000000) 133188703378 49980192809576 hm hc
    (by norm_num [rowGap,Next361RowsValues47.gap_153,Next361Gap47.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next361RowsValues47.row_153,Next361RowsValues47.gap_153,Next361Gap47.S])
    (by norm_num [rowMass,Next361RowsValues47.row_153])

theorem bound_103_112 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1027/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 47 103 112 ≤ ((2350130946356721241:ℝ)/50000000000000000000)+147894062639/w+55671385471362/w^2 := by
  have hg : 0 ≤ rowGap 143 := by norm_num [rowGap,Next361RowsValues47.gap_143,Next361Gap47.S]
  have hm := (PlainMiddleCertificate.inputs_103_112).1
  have hc := (PlainMiddleCertificate.inputs_103_112).2
  exact Next361Scaled47.row_window_bound_coeffs hlo hhi w hw hs (a:=103) (b:=112)
    (by omega) (by omega) 143 (by omega) hg ((43053486995003:ℝ)/500000000000000) 64072
    ((2350130946356721241:ℝ)/50000000000000000000) 147894062639 55671385471362 hm hc
    (by norm_num [rowGap,Next361RowsValues47.gap_143,Next361Gap47.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next361RowsValues47.row_143,Next361RowsValues47.gap_143,Next361Gap47.S])
    (by norm_num [rowMass,Next361RowsValues47.row_143])

theorem bound_112_120 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1027/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 47 112 120 ≤ ((4061459531120918943:ℝ)/100000000000000000000)+139157846716/w+52423133150450/w^2 := by
  have hg : 0 ≤ rowGap 135 := by norm_num [rowGap,Next361RowsValues47.gap_135,Next361Gap47.S]
  have hm := (PlainMiddleCertificate.inputs_112_120).1
  have hc := (PlainMiddleCertificate.inputs_112_120).2
  exact Next361Scaled47.row_window_bound_coeffs hlo hhi w hw hs (a:=112) (b:=120)
    (by omega) (by omega) 135 (by omega) hg ((351915912901333:ℝ)/5000000000000000) 149379
    ((4061459531120918943:ℝ)/100000000000000000000) 139157846716 52423133150450 hm hc
    (by norm_num [rowGap,Next361RowsValues47.gap_135,Next361Gap47.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next361RowsValues47.row_135,Next361RowsValues47.gap_135,Next361Gap47.S])
    (by norm_num [rowMass,Next361RowsValues47.row_135])

theorem bound_120_127 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1027/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 47 120 127 ≤ ((872413888538331001:ℝ)/25000000000000000000)+134303215178/w+50646953310742/w^2 := by
  have hg : 0 ≤ rowGap 128 := by norm_num [rowGap,Next361RowsValues47.gap_128,Next361Gap47.S]
  have hm := (PlainMiddleCertificate.inputs_120_127).1
  have hc := (PlainMiddleCertificate.inputs_120_127).2
  exact Next361Scaled47.row_window_bound_coeffs hlo hhi w hw hs (a:=120) (b:=127)
    (by omega) (by omega) 128 (by omega) hg ((575637399200687:ℝ)/10000000000000000) 307832
    ((872413888538331001:ℝ)/25000000000000000000) 134303215178 50646953310742 hm hc
    (by norm_num [rowGap,Next361RowsValues47.gap_128,Next361Gap47.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next361RowsValues47.row_128,Next361RowsValues47.gap_128,Next361Gap47.S])
    (by norm_num [rowMass,Next361RowsValues47.row_128])

theorem bound_127_133 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1027/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 47 127 133 ≤ ((2977197825028802907:ℝ)/100000000000000000000)+118060056589/w+44782706047582/w^2 := by
  have hg : 0 ≤ rowGap 121 := by norm_num [rowGap,Next361RowsValues47.gap_121,Next361Gap47.S]
  have hm := (PlainMiddleCertificate.inputs_127_133).1
  have hc := (PlainMiddleCertificate.inputs_127_133).2
  exact Next361Scaled47.row_window_bound_coeffs hlo hhi w hw hs (a:=127) (b:=133)
    (by omega) (by omega) 121 (by omega) hg ((467328672487579:ℝ)/10000000000000000) 556395
    ((2977197825028802907:ℝ)/100000000000000000000) 118060056589 44782706047582 hm hc
    (by norm_num [rowGap,Next361RowsValues47.gap_121,Next361Gap47.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next361RowsValues47.row_121,Next361RowsValues47.gap_121,Next361Gap47.S])
    (by norm_num [rowMass,Next361RowsValues47.row_121])

theorem bound_133_138 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1027/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 47 133 138 ≤ ((2455259381938618531:ℝ)/100000000000000000000)+119729563440/w+45360100948166/w^2 := by
  have hg : 0 ≤ rowGap 116 := by norm_num [rowGap,Next361RowsValues47.gap_116,Next361Gap47.S]
  have hm := (PlainMiddleCertificate.inputs_133_138).1
  have hc := (PlainMiddleCertificate.inputs_133_138).2
  exact Next361Scaled47.row_window_bound_coeffs hlo hhi w hw hs (a:=133) (b:=138)
    (by omega) (by omega) 116 (by omega) hg ((186499224799729:ℝ)/5000000000000000) 873714
    ((2455259381938618531:ℝ)/100000000000000000000) 119729563440 45360100948166 hm hc
    (by norm_num [rowGap,Next361RowsValues47.gap_116,Next361Gap47.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next361RowsValues47.row_116,Next361RowsValues47.gap_116,Next361Gap47.S])
    (by norm_num [rowMass,Next361RowsValues47.row_116])

theorem bound_138_143 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1027/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 47 138 143 ≤ ((309370416861995063:ℝ)/12500000000000000000)+118903613056/w+45086658954060/w^2 := by
  have hg : 0 ≤ rowGap 111 := by norm_num [rowGap,Next361RowsValues47.gap_111,Next361Gap47.S]
  have hm := (PlainMiddleCertificate.inputs_138_143).1
  have hc := (PlainMiddleCertificate.inputs_138_143).2
  exact Next361Scaled47.row_window_bound_coeffs hlo hhi w hw hs (a:=138) (b:=143)
    (by omega) (by omega) 111 (by omega) hg ((22431689871643:ℝ)/625000000000000) 1570594
    ((309370416861995063:ℝ)/12500000000000000000) 118903613056 45086658954060 hm hc
    (by norm_num [rowGap,Next361RowsValues47.gap_111,Next361Gap47.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next361RowsValues47.row_111,Next361RowsValues47.gap_111,Next361Gap47.S])
    (by norm_num [rowMass,Next361RowsValues47.row_111])

theorem bound_143_147 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1027/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 47 143 147 ≤ ((1012421384565438471:ℝ)/50000000000000000000)+82697061715/w+31655189589872/w^2 := by
  have hg : 0 ≤ rowGap 105 := by norm_num [rowGap,Next361RowsValues47.gap_105,Next361Gap47.S]
  have hm := (PlainMiddleCertificate.inputs_143_147).1
  have hc := (PlainMiddleCertificate.inputs_143_147).2
  exact Next361Scaled47.row_window_bound_coeffs hlo hhi w hw hs (a:=143) (b:=147)
    (by omega) (by omega) 105 (by omega) hg ((55613359783487:ℝ)/2000000000000000) 2115765
    ((1012421384565438471:ℝ)/50000000000000000000) 82697061715 31655189589872 hm hc
    (by norm_num [rowGap,Next361RowsValues47.gap_105,Next361Gap47.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next361RowsValues47.row_105,Next361RowsValues47.gap_105,Next361Gap47.S])
    (by norm_num [rowMass,Next361RowsValues47.row_105])

theorem bound_147_151 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1027/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 47 147 151 ≤ ((2004542231947065539:ℝ)/100000000000000000000)+107750477777/w+40991519196041/w^2 := by
  have hg : 0 ≤ rowGap 102 := by norm_num [rowGap,Next361RowsValues47.gap_102,Next361Gap47.S]
  have hm := (PlainMiddleCertificate.inputs_147_151).1
  have hc := (PlainMiddleCertificate.inputs_147_151).2
  exact Next361Scaled47.row_window_bound_coeffs hlo hhi w hw hs (a:=147) (b:=151)
    (by omega) (by omega) 102 (by omega) hg ((270222551900827:ℝ)/10000000000000000) 3389729
    ((2004542231947065539:ℝ)/100000000000000000000) 107750477777 40991519196041 hm hc
    (by norm_num [rowGap,Next361RowsValues47.gap_102,Next361Gap47.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next361RowsValues47.row_102,Next361RowsValues47.gap_102,Next361Gap47.S])
    (by norm_num [rowMass,Next361RowsValues47.row_102])

theorem bound_151_155 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1027/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 47 151 155 ≤ ((80665915240960909:ℝ)/4000000000000000000)+117419885063/w+44733183286199/w^2 := by
  have hg : 0 ≤ rowGap 98 := by norm_num [rowGap,Next361RowsValues47.gap_98,Next361Gap47.S]
  have hm := (PlainMiddleCertificate.inputs_151_155).1
  have hc := (PlainMiddleCertificate.inputs_151_155).2
  exact Next361Scaled47.row_window_bound_coeffs hlo hhi w hw hs (a:=151) (b:=155)
    (by omega) (by omega) 98 (by omega) hg ((262852077649009:ℝ)/10000000000000000) 5435814
    ((80665915240960909:ℝ)/4000000000000000000) 117419885063 44733183286199 hm hc
    (by norm_num [rowGap,Next361RowsValues47.gap_98,Next361Gap47.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next361RowsValues47.row_98,Next361RowsValues47.gap_98,Next361Gap47.S])
    (by norm_num [rowMass,Next361RowsValues47.row_98])

theorem bound_155_159 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1027/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 47 155 159 ≤ ((2069274922345288721:ℝ)/100000000000000000000)+104196998864/w+40018293967489/w^2 := by
  have hg : 0 ≤ rowGap 93 := by norm_num [rowGap,Next361RowsValues47.gap_93,Next361Gap47.S]
  have hm := (PlainMiddleCertificate.inputs_155_159).1
  have hc := (PlainMiddleCertificate.inputs_155_159).2
  exact Next361Scaled47.row_window_bound_coeffs hlo hhi w hw hs (a:=155) (b:=159)
    (by omega) (by omega) 93 (by omega) hg ((255908912953889:ℝ)/10000000000000000) 8724413
    ((2069274922345288721:ℝ)/100000000000000000000) 104196998864 40018293967489 hm hc
    (by norm_num [rowGap,Next361RowsValues47.gap_93,Next361Gap47.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next361RowsValues47.row_93,Next361RowsValues47.gap_93,Next361Gap47.S])
    (by norm_num [rowMass,Next361RowsValues47.row_93])

theorem bound_159_162 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1027/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 47 159 162 ≤ ((778301703020070399:ℝ)/50000000000000000000)+89934024269/w+34585580521428/w^2 := by
  have hg : 0 ≤ rowGap 90 := by norm_num [rowGap,Next361RowsValues47.gap_90,Next361Gap47.S]
  have hm := (PlainMiddleCertificate.inputs_159_162).1
  have hc := (PlainMiddleCertificate.inputs_159_162).2
  exact Next361Scaled47.row_window_bound_coeffs hlo hhi w hw hs (a:=159) (b:=162)
    (by omega) (by omega) 90 (by omega) hg ((93890710865819:ℝ)/5000000000000000) 9838693
    ((778301703020070399:ℝ)/50000000000000000000) 89934024269 34585580521428 hm hc
    (by norm_num [rowGap,Next361RowsValues47.gap_90,Next361Gap47.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next361RowsValues47.row_90,Next361RowsValues47.gap_90,Next361Gap47.S])
    (by norm_num [rowMass,Next361RowsValues47.row_90])

theorem bound_162_165 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1027/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 47 162 165 ≤ ((1570994434624927109:ℝ)/100000000000000000000)+97211712302/w+37464156594690/w^2 := by
  have hg : 0 ≤ rowGap 87 := by norm_num [rowGap,Next361RowsValues47.gap_87,Next361Gap47.S]
  have hm := (PlainMiddleCertificate.inputs_162_165).1
  have hc := (PlainMiddleCertificate.inputs_162_165).2
  exact Next361Scaled47.row_window_bound_coeffs hlo hhi w hw hs (a:=162) (b:=165)
    (by omega) (by omega) 87 (by omega) hg ((36843532081699:ℝ)/2000000000000000) 14042725
    ((1570994434624927109:ℝ)/100000000000000000000) 97211712302 37464156594690 hm hc
    (by norm_num [rowGap,Next361RowsValues47.gap_87,Next361Gap47.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next361RowsValues47.row_87,Next361RowsValues47.gap_87,Next361Gap47.S])
    (by norm_num [rowMass,Next361RowsValues47.row_87])

theorem bound_165_166 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1027/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 47 165 166 ≤ ((134015948445495301:ℝ)/25000000000000000000)+30541484297/w+11901746543783/w^2 := by
  have hg : 0 ≤ rowGap 84 := by norm_num [rowGap,Next361RowsValues47.gap_84,Next361Gap47.S]
  have hm := PlainMiddle166Inputs.inputs_165_166.1
  have hc := PlainMiddle166Inputs.inputs_165_166.2
  exact Next361Scaled47.row_window_bound_coeffs hlo hhi w hw hs (a:=165) (b:=166)
    (by omega) (by omega) 84 (by omega) hg ((2439683106777:ℝ)/400000000000000) 5903082
    ((134015948445495301:ℝ)/25000000000000000000) 30541484297 11901746543783 hm hc
    (by norm_num [rowGap,Next361RowsValues47.gap_84,Next361Gap47.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next361RowsValues47.row_84,Next361RowsValues47.gap_84,Next361Gap47.S])
    (by norm_num [rowMass,Next361RowsValues47.row_84])

theorem bound_166_167 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1027/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 47 166 167 ≤ ((532599522453977381:ℝ)/100000000000000000000)+34546289035/w+13399438459397/w^2 := by
  have hg : 0 ≤ rowGap 84 := by norm_num [rowGap,Next361RowsValues47.gap_84,Next361Gap47.S]
  have hm := PlainMiddle167Inputs.inputs_166_167.1
  have hc := PlainMiddle167Inputs.inputs_166_167.2
  exact Next361Scaled47.row_window_bound_coeffs hlo hhi w hw hs (a:=166) (b:=167)
    (by omega) (by omega) 84 (by omega) hg ((12119584205093:ℝ)/2000000000000000) 6645914
    ((532599522453977381:ℝ)/100000000000000000000) 34546289035 13399438459397 hm hc
    (by norm_num [rowGap,Next361RowsValues47.gap_84,Next361Gap47.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next361RowsValues47.row_84,Next361RowsValues47.gap_84,Next361Gap47.S])
    (by norm_num [rowMass,Next361RowsValues47.row_84])
end
end Section4.Next361Rows47
