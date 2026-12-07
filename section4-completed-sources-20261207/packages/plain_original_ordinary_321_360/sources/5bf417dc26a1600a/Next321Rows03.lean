import Section4.Next321RowsValues
import Section4.Next321Rows02
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
namespace Section4.Next321Rows
open scoped BigOperators Classical
open PlainMiddleWindows PlainPsiWindowRational Next318MiddleWindows Next318MiddleSource
open PlainFoldTableCertificate Next318MiddleNumeric
open OrdinaryLowerParametric OrdinaryLowerNumerical
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section

theorem bound_74_75 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 63) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next318MiddleWindows.windowSum N 74 75 ≤ ((3198583254103197:ℝ)/500000000000000000)+2399944542/w+882100097979/w^2 := by
  have hg : 0 ≤ rowGap 172 := by norm_num [rowGap,Next321RowsValues.gap_172,Next318Gap.S]
  have hm : windowMass 74 75 ≤ (62753023808805889765694089:ℝ)/5000000000000000000000000000 := by
    rw [show 74 = 75-1 by omega, mass_eq_oddBin 75 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_75 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 74 75 ≤ 139 := by
    rw [show 74 = 75-1 by omega, count_eq_oddBin 75 (by omega) (by omega), PlainFiniteMass76.count_75 165 (by omega)]
    norm_num
  exact Next321Scaled.row_window_bound_coeffs hlo hhi w hw hs (a:=74) (b:=75)
    (by omega) (by omega) 172 (by omega) hg ((62753023808805889765694089:ℝ)/5000000000000000000000000000) 139
    ((3198583254103197:ℝ)/500000000000000000) 2399944542 882100097979 hm hc
    (by norm_num [rowGap,Next321RowsValues.gap_172,Next318Gap.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next321RowsValues.row_172,Next321RowsValues.gap_172,Next318Gap.S])
    (by norm_num [rowMass,Next321RowsValues.row_172])

theorem bound_75_76 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 63) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next318MiddleWindows.windowSum N 75 76 ≤ ((6995647381385457:ℝ)/1000000000000000000)+2748930390/w+1010287402361/w^2 := by
  have hg : 0 ≤ rowGap 171 := by norm_num [rowGap,Next321RowsValues.gap_171,Next318Gap.S]
  have hm : windowMass 75 76 ≤ (137111909577597479647673393:ℝ)/10000000000000000000000000000 := by
    rw [show 75 = 76-1 by omega, mass_eq_oddBin 76 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_76 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 75 76 ≤ 172 := by
    rw [show 75 = 76-1 by omega, count_eq_oddBin 76 (by omega) (by omega), PlainFiniteMass76.count_76 165 (by omega)]
    norm_num
  exact Next321Scaled.row_window_bound_coeffs hlo hhi w hw hs (a:=75) (b:=76)
    (by omega) (by omega) 171 (by omega) hg ((137111909577597479647673393:ℝ)/10000000000000000000000000000) 172
    ((6995647381385457:ℝ)/1000000000000000000) 2748930390 1010287402361 hm hc
    (by norm_num [rowGap,Next321RowsValues.gap_171,Next318Gap.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next321RowsValues.row_171,Next321RowsValues.gap_171,Next318Gap.S])
    (by norm_num [rowMass,Next321RowsValues.row_171])

theorem bound_76_91 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 63) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next318MiddleWindows.windowSum N 76 91 ≤ ((19822623610257417:ℝ)/200000000000000000)+61653428327/w+22081330212283/w^2 := by
  have hg : 0 ≤ rowGap 161 := by norm_num [rowGap,Next321RowsValues.gap_161,Next318Gap.S]
  have hm := (PlainMiddleCertificate.inputs_76_91).1
  have hc := (PlainMiddleCertificate.inputs_76_91).2
  exact Next321Scaled.row_window_bound_coeffs hlo hhi w hw hs (a:=76) (b:=91)
    (by omega) (by omega) 161 (by omega) hg ((383670146024837:ℝ)/2000000000000000) 7970
    ((19822623610257417:ℝ)/200000000000000000) 61653428327 22081330212283 hm hc
    (by norm_num [rowGap,Next321RowsValues.gap_161,Next318Gap.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next321RowsValues.row_161,Next321RowsValues.gap_161,Next318Gap.S])
    (by norm_num [rowMass,Next321RowsValues.row_161])

theorem bound_91_103 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 63) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next318MiddleWindows.windowSum N 91 103 ≤ ((34195947188901111:ℝ)/500000000000000000)+79140252365/w+28381679271878/w^2 := by
  have hg : 0 ≤ rowGap 148 := by norm_num [rowGap,Next321RowsValues.gap_148,Next318Gap.S]
  have hm := (PlainMiddleCertificate.inputs_91_103).1
  have hc := (PlainMiddleCertificate.inputs_91_103).2
  exact Next321Scaled.row_window_bound_coeffs hlo hhi w hw hs (a:=91) (b:=103)
    (by omega) (by omega) 148 (by omega) hg ((1287556022383173:ℝ)/10000000000000000) 27164
    ((34195947188901111:ℝ)/500000000000000000) 79140252365 28381679271878 hm hc
    (by norm_num [rowGap,Next321RowsValues.gap_148,Next318Gap.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next321RowsValues.row_148,Next321RowsValues.gap_148,Next318Gap.S])
    (by norm_num [rowMass,Next321RowsValues.row_148])

theorem bound_103_112 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 63) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next318MiddleWindows.windowSum N 103 112 ≤ ((47785472923060727:ℝ)/1000000000000000000)+80249469678/w+28888949903479/w^2 := by
  have hg : 0 ≤ rowGap 138 := by norm_num [rowGap,Next321RowsValues.gap_138,Next318Gap.S]
  have hm := (PlainMiddleCertificate.inputs_103_112).1
  have hc := (PlainMiddleCertificate.inputs_103_112).2
  exact Next321Scaled.row_window_bound_coeffs hlo hhi w hw hs (a:=103) (b:=112)
    (by omega) (by omega) 138 (by omega) hg ((43053486995003:ℝ)/500000000000000) 64072
    ((47785472923060727:ℝ)/1000000000000000000) 80249469678 28888949903479 hm hc
    (by norm_num [rowGap,Next321RowsValues.gap_138,Next318Gap.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next321RowsValues.row_138,Next321RowsValues.gap_138,Next318Gap.S])
    (by norm_num [rowMass,Next321RowsValues.row_138])

theorem bound_112_120 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 63) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next318MiddleWindows.windowSum N 112 120 ≤ ((41140086970075811:ℝ)/1000000000000000000)+82781221874/w+29811418933953/w^2 := by
  have hg : 0 ≤ rowGap 130 := by norm_num [rowGap,Next321RowsValues.gap_130,Next318Gap.S]
  have hm := (PlainMiddleCertificate.inputs_112_120).1
  have hc := (PlainMiddleCertificate.inputs_112_120).2
  exact Next321Scaled.row_window_bound_coeffs hlo hhi w hw hs (a:=112) (b:=120)
    (by omega) (by omega) 130 (by omega) hg ((351915912901333:ℝ)/5000000000000000) 149379
    ((41140086970075811:ℝ)/1000000000000000000) 82781221874 29811418933953 hm hc
    (by norm_num [rowGap,Next321RowsValues.gap_130,Next318Gap.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next321RowsValues.row_130,Next321RowsValues.gap_130,Next318Gap.S])
    (by norm_num [rowMass,Next321RowsValues.row_130])

theorem bound_120_127 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 63) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next318MiddleWindows.windowSum N 120 127 ≤ ((8931013615295863:ℝ)/250000000000000000)+70541958600/w+25478254690020/w^2 := by
  have hg : 0 ≤ rowGap 123 := by norm_num [rowGap,Next321RowsValues.gap_123,Next318Gap.S]
  have hm := (PlainMiddleCertificate.inputs_120_127).1
  have hc := (PlainMiddleCertificate.inputs_120_127).2
  exact Next321Scaled.row_window_bound_coeffs hlo hhi w hw hs (a:=120) (b:=127)
    (by omega) (by omega) 123 (by omega) hg ((575637399200687:ℝ)/10000000000000000) 307832
    ((8931013615295863:ℝ)/250000000000000000) 70541958600 25478254690020 hm hc
    (by norm_num [rowGap,Next321RowsValues.gap_123,Next318Gap.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next321RowsValues.row_123,Next321RowsValues.gap_123,Next318Gap.S])
    (by norm_num [rowMass,Next321RowsValues.row_123])

theorem bound_127_133 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 63) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next318MiddleWindows.windowSum N 127 133 ≤ ((30216029210679707:ℝ)/1000000000000000000)+73167819072/w+26502038231176/w^2 := by
  have hg : 0 ≤ rowGap 116 := by norm_num [rowGap,Next321RowsValues.gap_116,Next318Gap.S]
  have hm := (PlainMiddleCertificate.inputs_127_133).1
  have hc := (PlainMiddleCertificate.inputs_127_133).2
  exact Next321Scaled.row_window_bound_coeffs hlo hhi w hw hs (a:=127) (b:=133)
    (by omega) (by omega) 116 (by omega) hg ((467328672487579:ℝ)/10000000000000000) 556395
    ((30216029210679707:ℝ)/1000000000000000000) 73167819072 26502038231176 hm hc
    (by norm_num [rowGap,Next321RowsValues.gap_116,Next318Gap.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next321RowsValues.row_116,Next321RowsValues.gap_116,Next318Gap.S])
    (by norm_num [rowMass,Next321RowsValues.row_116])

theorem bound_133_138 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 63) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next318MiddleWindows.windowSum N 133 138 ≤ ((2526506580085781:ℝ)/100000000000000000)+63474686776/w+23011116532633/w^2 := by
  have hg : 0 ≤ rowGap 111 := by norm_num [rowGap,Next321RowsValues.gap_111,Next318Gap.S]
  have hm := (PlainMiddleCertificate.inputs_133_138).1
  have hc := (PlainMiddleCertificate.inputs_133_138).2
  exact Next321Scaled.row_window_bound_coeffs hlo hhi w hw hs (a:=133) (b:=138)
    (by omega) (by omega) 111 (by omega) hg ((186499224799729:ℝ)/5000000000000000) 873714
    ((2526506580085781:ℝ)/100000000000000000) 63474686776 23011116532633 hm hc
    (by norm_num [rowGap,Next321RowsValues.gap_111,Next318Gap.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next321RowsValues.row_111,Next321RowsValues.gap_111,Next318Gap.S])
    (by norm_num [rowMass,Next321RowsValues.row_111])

theorem bound_138_143 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 63) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next318MiddleWindows.windowSum N 138 143 ≤ ((25671602708015219:ℝ)/1000000000000000000)+59179252599/w+21558134990730/w^2 := by
  have hg : 0 ≤ rowGap 105 := by norm_num [rowGap,Next321RowsValues.gap_105,Next318Gap.S]
  have hm := (PlainMiddleCertificate.inputs_138_143).1
  have hc := (PlainMiddleCertificate.inputs_138_143).2
  exact Next321Scaled.row_window_bound_coeffs hlo hhi w hw hs (a:=138) (b:=143)
    (by omega) (by omega) 105 (by omega) hg ((22431689871643:ℝ)/625000000000000) 1570594
    ((25671602708015219:ℝ)/1000000000000000000) 59179252599 21558134990730 hm hc
    (by norm_num [rowGap,Next321RowsValues.gap_105,Next318Gap.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next321RowsValues.row_105,Next321RowsValues.gap_105,Next318Gap.S])
    (by norm_num [rowMass,Next321RowsValues.row_105])

theorem bound_143_147 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 63) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next318MiddleWindows.windowSum N 143 147 ≤ ((20872512818610419:ℝ)/1000000000000000000)+45304616687/w+16666795864044/w^2 := by
  have hg : 0 ≤ rowGap 99 := by norm_num [rowGap,Next321RowsValues.gap_99,Next318Gap.S]
  have hm := (PlainMiddleCertificate.inputs_143_147).1
  have hc := (PlainMiddleCertificate.inputs_143_147).2
  exact Next321Scaled.row_window_bound_coeffs hlo hhi w hw hs (a:=143) (b:=147)
    (by omega) (by omega) 99 (by omega) hg ((55613359783487:ℝ)/2000000000000000) 2115765
    ((20872512818610419:ℝ)/1000000000000000000) 45304616687 16666795864044 hm hc
    (by norm_num [rowGap,Next321RowsValues.gap_99,Next318Gap.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next321RowsValues.row_99,Next321RowsValues.gap_99,Next318Gap.S])
    (by norm_num [rowMass,Next321RowsValues.row_99])

theorem bound_147_151 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 63) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next318MiddleWindows.windowSum N 147 151 ≤ ((5183264125474247:ℝ)/250000000000000000)+57372672818/w+21007094058105/w^2 := by
  have hg : 0 ≤ rowGap 96 := by norm_num [rowGap,Next321RowsValues.gap_96,Next318Gap.S]
  have hm := (PlainMiddleCertificate.inputs_147_151).1
  have hc := (PlainMiddleCertificate.inputs_147_151).2
  exact Next321Scaled.row_window_bound_coeffs hlo hhi w hw hs (a:=147) (b:=151)
    (by omega) (by omega) 96 (by omega) hg ((270222551900827:ℝ)/10000000000000000) 3389729
    ((5183264125474247:ℝ)/250000000000000000) 57372672818 21007094058105 hm hc
    (by norm_num [rowGap,Next321RowsValues.gap_96,Next318Gap.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next321RowsValues.row_96,Next321RowsValues.gap_96,Next318Gap.S])
    (by norm_num [rowMass,Next321RowsValues.row_96])

theorem bound_151_155 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 63) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next318MiddleWindows.windowSum N 151 155 ≤ ((20877428013549647:ℝ)/1000000000000000000)+62585417744/w+22871157027202/w^2 := by
  have hg : 0 ≤ rowGap 93 := by norm_num [rowGap,Next321RowsValues.gap_93,Next318Gap.S]
  have hm := (PlainMiddleCertificate.inputs_151_155).1
  have hc := (PlainMiddleCertificate.inputs_151_155).2
  exact Next321Scaled.row_window_bound_coeffs hlo hhi w hw hs (a:=151) (b:=155)
    (by omega) (by omega) 93 (by omega) hg ((262852077649009:ℝ)/10000000000000000) 5435814
    ((20877428013549647:ℝ)/1000000000000000000) 62585417744 22871157027202 hm hc
    (by norm_num [rowGap,Next321RowsValues.gap_93,Next318Gap.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next321RowsValues.row_93,Next321RowsValues.gap_93,Next318Gap.S])
    (by norm_num [rowMass,Next321RowsValues.row_93])

theorem bound_155_159 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 63) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next318MiddleWindows.windowSum N 155 159 ≤ ((21436972549549447:ℝ)/1000000000000000000)+57670649252/w+21346704452536/w^2 := by
  have hg : 0 ≤ rowGap 87 := by norm_num [rowGap,Next321RowsValues.gap_87,Next318Gap.S]
  have hm := (PlainMiddleCertificate.inputs_155_159).1
  have hc := (PlainMiddleCertificate.inputs_155_159).2
  exact Next321Scaled.row_window_bound_coeffs hlo hhi w hw hs (a:=155) (b:=159)
    (by omega) (by omega) 87 (by omega) hg ((255908912953889:ℝ)/10000000000000000) 8724413
    ((21436972549549447:ℝ)/1000000000000000000) 57670649252 21346704452536 hm hc
    (by norm_num [rowGap,Next321RowsValues.gap_87,Next318Gap.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next321RowsValues.row_87,Next321RowsValues.gap_87,Next318Gap.S])
    (by norm_num [rowMass,Next321RowsValues.row_87])
end
end Section4.Next321Rows
