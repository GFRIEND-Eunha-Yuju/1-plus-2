import Section4.Next431RowsValues53
import Section4.Next431Rows53_03
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
namespace Section4.Next431Rows53
open scoped BigOperators Classical
open PlainMiddleWindows PlainPsiWindowRational
open PlainFoldTableCertificate
open OrdinaryLowerParametric OrdinaryLowerNumerical
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section
open Next431MiddleSource53 Next431MiddleNumeric53

theorem bound_75_76_208 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (575/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 53 75 76 ≤ ((695270858431150653:ℝ)/100000000000000000000)+168535113283/w+90889700741274/w^2 := by
  have hg : 0 ≤ rowGap 208 := by norm_num [rowGap,Next431RowsValues53.gap_208,Next431Gap53.S]
  have hm : windowMass 75 76 ≤ (137111909577597479647673393:ℝ)/10000000000000000000000000000 := by
    rw [show 75 = 76-1 by omega, mass_eq_oddBin 76 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_76 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 75 76 ≤ 172 := by
    rw [show 75 = 76-1 by omega, count_eq_oddBin 76 (by omega) (by omega), PlainFiniteMass76.count_76 165 (by omega)]
    norm_num
  exact Next431Scaled53.row_window_bound_coeffs hlo hhi w hw hs (a:=75) (b:=76)
    (by omega) (by omega) 208 (by omega) hg ((137111909577597479647673393:ℝ)/10000000000000000000000000000) 172
    ((695270858431150653:ℝ)/100000000000000000000) 168535113283 90889700741274 hm hc
    (by norm_num [rowGap,Next431RowsValues53.gap_208,Next431Gap53.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues53.row_208,Next431RowsValues53.gap_208,Next431Gap53.S])
    (by norm_num [rowMass,Next431RowsValues53.row_208])

theorem bound_76_91_195 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (575/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 53 76 91 ≤ ((491590069512654549:ℝ)/5000000000000000000)+2754253451264/w+1471913709253785/w^2 := by
  have hg : 0 ≤ rowGap 195 := by norm_num [rowGap,Next431RowsValues53.gap_195,Next431Gap53.S]
  have hm := (PlainMiddleCertificate.inputs_76_91).1
  have hc := (PlainMiddleCertificate.inputs_76_91).2
  exact Next431Scaled53.row_window_bound_coeffs hlo hhi w hw hs (a:=76) (b:=91)
    (by omega) (by omega) 195 (by omega) hg ((383670146024837:ℝ)/2000000000000000) 7970
    ((491590069512654549:ℝ)/5000000000000000000) 2754253451264 1471913709253785 hm hc
    (by norm_num [rowGap,Next431RowsValues53.gap_195,Next431Gap53.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues53.row_195,Next431RowsValues53.gap_195,Next431Gap53.S])
    (by norm_num [rowMass,Next431RowsValues53.row_195])

theorem bound_76_91_198 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (575/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 53 76 91 ≤ ((9802826432256513341:ℝ)/100000000000000000000)+3558147849200/w+1879128227361743/w^2 := by
  have hg : 0 ≤ rowGap 198 := by norm_num [rowGap,Next431RowsValues53.gap_198,Next431Gap53.S]
  have hm := (PlainMiddleCertificate.inputs_76_91).1
  have hc := (PlainMiddleCertificate.inputs_76_91).2
  exact Next431Scaled53.row_window_bound_coeffs hlo hhi w hw hs (a:=76) (b:=91)
    (by omega) (by omega) 198 (by omega) hg ((383670146024837:ℝ)/2000000000000000) 7970
    ((9802826432256513341:ℝ)/100000000000000000000) 3558147849200 1879128227361743 hm hc
    (by norm_num [rowGap,Next431RowsValues53.gap_198,Next431Gap53.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues53.row_198,Next431RowsValues53.gap_198,Next431Gap53.S])
    (by norm_num [rowMass,Next431RowsValues53.row_198])

theorem bound_91_103_182 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (575/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 53 91 103 ≤ ((6713794615307385487:ℝ)/100000000000000000000)+3242440234047/w+1738052163335793/w^2 := by
  have hg : 0 ≤ rowGap 182 := by norm_num [rowGap,Next431RowsValues53.gap_182,Next431Gap53.S]
  have hm := (PlainMiddleCertificate.inputs_91_103).1
  have hc := (PlainMiddleCertificate.inputs_91_103).2
  exact Next431Scaled53.row_window_bound_coeffs hlo hhi w hw hs (a:=91) (b:=103)
    (by omega) (by omega) 182 (by omega) hg ((1287556022383173:ℝ)/10000000000000000) 27164
    ((6713794615307385487:ℝ)/100000000000000000000) 3242440234047 1738052163335793 hm hc
    (by norm_num [rowGap,Next431RowsValues53.gap_182,Next431Gap53.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues53.row_182,Next431RowsValues53.gap_182,Next431Gap53.S])
    (by norm_num [rowMass,Next431RowsValues53.row_182])

theorem bound_91_103_185 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (575/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 53 91 103 ≤ ((6681962989197738299:ℝ)/100000000000000000000)+4194452023479/w+2221900233175440/w^2 := by
  have hg : 0 ≤ rowGap 185 := by norm_num [rowGap,Next431RowsValues53.gap_185,Next431Gap53.S]
  have hm := (PlainMiddleCertificate.inputs_91_103).1
  have hc := (PlainMiddleCertificate.inputs_91_103).2
  exact Next431Scaled53.row_window_bound_coeffs hlo hhi w hw hs (a:=91) (b:=103)
    (by omega) (by omega) 185 (by omega) hg ((1287556022383173:ℝ)/10000000000000000) 27164
    ((6681962989197738299:ℝ)/100000000000000000000) 4194452023479 2221900233175440 hm hc
    (by norm_num [rowGap,Next431RowsValues53.gap_185,Next431Gap53.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues53.row_185,Next431RowsValues53.gap_185,Next431Gap53.S])
    (by norm_num [rowMass,Next431RowsValues53.row_185])

theorem bound_103_112_171 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (575/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 53 103 112 ≤ ((287052829296151753:ℝ)/6250000000000000000)+3120066735989/w+1683036854986062/w^2 := by
  have hg : 0 ≤ rowGap 171 := by norm_num [rowGap,Next431RowsValues53.gap_171,Next431Gap53.S]
  have hm := (PlainMiddleCertificate.inputs_103_112).1
  have hc := (PlainMiddleCertificate.inputs_103_112).2
  exact Next431Scaled53.row_window_bound_coeffs hlo hhi w hw hs (a:=103) (b:=112)
    (by omega) (by omega) 171 (by omega) hg ((43053486995003:ℝ)/500000000000000) 64072
    ((287052829296151753:ℝ)/6250000000000000000) 3120066735989 1683036854986062 hm hc
    (by norm_num [rowGap,Next431RowsValues53.gap_171,Next431Gap53.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues53.row_171,Next431RowsValues53.gap_171,Next431Gap53.S])
    (by norm_num [rowMass,Next431RowsValues53.row_171])

theorem bound_103_112_174 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (575/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 53 103 112 ≤ ((2280168608862961123:ℝ)/50000000000000000000)+4016955525156/w+2141931126985639/w^2 := by
  have hg : 0 ≤ rowGap 174 := by norm_num [rowGap,Next431RowsValues53.gap_174,Next431Gap53.S]
  have hm := (PlainMiddleCertificate.inputs_103_112).1
  have hc := (PlainMiddleCertificate.inputs_103_112).2
  exact Next431Scaled53.row_window_bound_coeffs hlo hhi w hw hs (a:=103) (b:=112)
    (by omega) (by omega) 174 (by omega) hg ((43053486995003:ℝ)/500000000000000) 64072
    ((2280168608862961123:ℝ)/50000000000000000000) 4016955525156 2141931126985639 hm hc
    (by norm_num [rowGap,Next431RowsValues53.gap_174,Next431Gap53.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues53.row_174,Next431RowsValues53.gap_174,Next431Gap53.S])
    (by norm_num [rowMass,Next431RowsValues53.row_174])

theorem bound_112_120_163 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (575/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 53 112 120 ≤ ((1921806154405319499:ℝ)/50000000000000000000)+3833827733272/w+2064663115769922/w^2 := by
  have hg : 0 ≤ rowGap 163 := by norm_num [rowGap,Next431RowsValues53.gap_163,Next431Gap53.S]
  have hm := (PlainMiddleCertificate.inputs_112_120).1
  have hc := (PlainMiddleCertificate.inputs_112_120).2
  exact Next431Scaled53.row_window_bound_coeffs hlo hhi w hw hs (a:=112) (b:=120)
    (by omega) (by omega) 163 (by omega) hg ((351915912901333:ℝ)/5000000000000000) 149379
    ((1921806154405319499:ℝ)/50000000000000000000) 3833827733272 2064663115769922 hm hc
    (by norm_num [rowGap,Next431RowsValues53.gap_163,Next431Gap53.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues53.row_163,Next431RowsValues53.gap_163,Next431Gap53.S])
    (by norm_num [rowMass,Next431RowsValues53.row_163])

theorem bound_112_120_166 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (575/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 53 112 120 ≤ ((1903107539674953531:ℝ)/50000000000000000000)+4946714442792/w+2632881678202411/w^2 := by
  have hg : 0 ≤ rowGap 166 := by norm_num [rowGap,Next431RowsValues53.gap_166,Next431Gap53.S]
  have hm := (PlainMiddleCertificate.inputs_112_120).1
  have hc := (PlainMiddleCertificate.inputs_112_120).2
  exact Next431Scaled53.row_window_bound_coeffs hlo hhi w hw hs (a:=112) (b:=120)
    (by omega) (by omega) 166 (by omega) hg ((351915912901333:ℝ)/5000000000000000) 149379
    ((1903107539674953531:ℝ)/50000000000000000000) 4946714442792 2632881678202411 hm hc
    (by norm_num [rowGap,Next431RowsValues53.gap_166,Next431Gap53.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues53.row_166,Next431RowsValues53.gap_166,Next431Gap53.S])
    (by norm_num [rowMass,Next431RowsValues53.row_166])

theorem bound_120_127_157 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (575/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 53 120 127 ≤ ((3233619351366075861:ℝ)/100000000000000000000)+4496503140806/w+2410809608372273/w^2 := by
  have hg : 0 ≤ rowGap 157 := by norm_num [rowGap,Next431RowsValues53.gap_157,Next431Gap53.S]
  have hm := (PlainMiddleCertificate.inputs_120_127).1
  have hc := (PlainMiddleCertificate.inputs_120_127).2
  exact Next431Scaled53.row_window_bound_coeffs hlo hhi w hw hs (a:=120) (b:=127)
    (by omega) (by omega) 157 (by omega) hg ((575637399200687:ℝ)/10000000000000000) 307832
    ((3233619351366075861:ℝ)/100000000000000000000) 4496503140806 2410809608372273 hm hc
    (by norm_num [rowGap,Next431RowsValues53.gap_157,Next431Gap53.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues53.row_157,Next431RowsValues53.gap_157,Next431Gap53.S])
    (by norm_num [rowMass,Next431RowsValues53.row_157])

theorem bound_120_127_160 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (575/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 53 120 127 ≤ ((317862110071777283:ℝ)/10000000000000000000)+6306177522315/w+3340576100010052/w^2 := by
  have hg : 0 ≤ rowGap 160 := by norm_num [rowGap,Next431RowsValues53.gap_160,Next431Gap53.S]
  have hm := (PlainMiddleCertificate.inputs_120_127).1
  have hc := (PlainMiddleCertificate.inputs_120_127).2
  exact Next431Scaled53.row_window_bound_coeffs hlo hhi w hw hs (a:=120) (b:=127)
    (by omega) (by omega) 160 (by omega) hg ((575637399200687:ℝ)/10000000000000000) 307832
    ((317862110071777283:ℝ)/10000000000000000000) 6306177522315 3340576100010052 hm hc
    (by norm_num [rowGap,Next431RowsValues53.gap_160,Next431Gap53.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues53.row_160,Next431RowsValues53.gap_160,Next431Gap53.S])
    (by norm_num [rowMass,Next431RowsValues53.row_160])

theorem bound_127_133_151 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (575/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 53 127 133 ≤ ((170247774108122439:ℝ)/6250000000000000000)+4128483628957/w+2213497062422662/w^2 := by
  have hg : 0 ≤ rowGap 151 := by norm_num [rowGap,Next431RowsValues53.gap_151,Next431Gap53.S]
  have hm := (PlainMiddleCertificate.inputs_127_133).1
  have hc := (PlainMiddleCertificate.inputs_127_133).2
  exact Next431Scaled53.row_window_bound_coeffs hlo hhi w hw hs (a:=127) (b:=133)
    (by omega) (by omega) 151 (by omega) hg ((467328672487579:ℝ)/10000000000000000) 556395
    ((170247774108122439:ℝ)/6250000000000000000) 4128483628957 2213497062422662 hm hc
    (by norm_num [rowGap,Next431RowsValues53.gap_151,Next431Gap53.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues53.row_151,Next431RowsValues53.gap_151,Next431Gap53.S])
    (by norm_num [rowMass,Next431RowsValues53.row_151])

theorem bound_127_133_152 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (575/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 53 127 133 ≤ ((2713205335993356017:ℝ)/100000000000000000000)+4468239804552/w+2386408463175783/w^2 := by
  have hg : 0 ≤ rowGap 152 := by norm_num [rowGap,Next431RowsValues53.gap_152,Next431Gap53.S]
  have hm := (PlainMiddleCertificate.inputs_127_133).1
  have hc := (PlainMiddleCertificate.inputs_127_133).2
  exact Next431Scaled53.row_window_bound_coeffs hlo hhi w hw hs (a:=127) (b:=133)
    (by omega) (by omega) 152 (by omega) hg ((467328672487579:ℝ)/10000000000000000) 556395
    ((2713205335993356017:ℝ)/100000000000000000000) 4468239804552 2386408463175783 hm hc
    (by norm_num [rowGap,Next431RowsValues53.gap_152,Next431Gap53.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues53.row_152,Next431RowsValues53.gap_152,Next431Gap53.S])
    (by norm_num [rowMass,Next431RowsValues53.row_152])

theorem bound_133_138_145 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (575/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 53 133 138 ≤ ((2257691873368743687:ℝ)/100000000000000000000)+3334128441401/w+1794780827821256/w^2 := by
  have hg : 0 ≤ rowGap 145 := by norm_num [rowGap,Next431RowsValues53.gap_145,Next431Gap53.S]
  have hm := (PlainMiddleCertificate.inputs_133_138).1
  have hc := (PlainMiddleCertificate.inputs_133_138).2
  exact Next431Scaled53.row_window_bound_coeffs hlo hhi w hw hs (a:=133) (b:=138)
    (by omega) (by omega) 145 (by omega) hg ((186499224799729:ℝ)/5000000000000000) 873714
    ((2257691873368743687:ℝ)/100000000000000000000) 3334128441401 1794780827821256 hm hc
    (by norm_num [rowGap,Next431RowsValues53.gap_145,Next431Gap53.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues53.row_145,Next431RowsValues53.gap_145,Next431Gap53.S])
    (by norm_num [rowMass,Next431RowsValues53.row_145])

theorem bound_133_138_148 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (575/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 53 133 138 ≤ ((1107176867056578789:ℝ)/50000000000000000000)+4724763096859/w+2512550285122643/w^2 := by
  have hg : 0 ≤ rowGap 148 := by norm_num [rowGap,Next431RowsValues53.gap_148,Next431Gap53.S]
  have hm := (PlainMiddleCertificate.inputs_133_138).1
  have hc := (PlainMiddleCertificate.inputs_133_138).2
  exact Next431Scaled53.row_window_bound_coeffs hlo hhi w hw hs (a:=133) (b:=138)
    (by omega) (by omega) 148 (by omega) hg ((186499224799729:ℝ)/5000000000000000) 873714
    ((1107176867056578789:ℝ)/50000000000000000000) 4724763096859 2512550285122643 hm hc
    (by norm_num [rowGap,Next431RowsValues53.gap_148,Next431Gap53.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues53.row_148,Next431RowsValues53.gap_148,Next431Gap53.S])
    (by norm_num [rowMass,Next431RowsValues53.row_148])
end
end Section4.Next431Rows53
