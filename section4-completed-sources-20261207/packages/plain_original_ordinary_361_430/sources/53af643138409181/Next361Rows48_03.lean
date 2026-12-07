import Section4.Next361RowsValues48
import Section4.Next361Rows48_02
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
namespace Section4.Next361Rows48
open scoped BigOperators Classical
open PlainMiddleWindows PlainPsiWindowRational
open PlainFoldTableCertificate
open OrdinaryLowerParametric OrdinaryLowerNumerical
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section
open Next361MiddleSource48 Next361MiddleNumeric48

theorem bound_103_112 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (261/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 48 103 112 ≤ ((934361687053264309:ℝ)/20000000000000000000)+250289788165/w+98771672397508/w^2 := by
  have hg : 0 ≤ rowGap 148 := by norm_num [rowGap,Next361RowsValues48.gap_148,Next361Gap48.S]
  have hm := (PlainMiddleCertificate.inputs_103_112).1
  have hc := (PlainMiddleCertificate.inputs_103_112).2
  exact Next361Scaled48.row_window_bound_coeffs hlo hhi w hw hs (a:=103) (b:=112)
    (by omega) (by omega) 148 (by omega) hg ((43053486995003:ℝ)/500000000000000) 64072
    ((934361687053264309:ℝ)/20000000000000000000) 250289788165 98771672397508 hm hc
    (by norm_num [rowGap,Next361RowsValues48.gap_148,Next361Gap48.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next361RowsValues48.row_148,Next361RowsValues48.gap_148,Next361Gap48.S])
    (by norm_num [rowMass,Next361RowsValues48.row_148])

theorem bound_112_120 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (261/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 48 112 120 ≤ ((999639690109718983:ℝ)/25000000000000000000)+263227358684/w+103834944482163/w^2 := by
  have hg : 0 ≤ rowGap 140 := by norm_num [rowGap,Next361RowsValues48.gap_140,Next361Gap48.S]
  have hm := (PlainMiddleCertificate.inputs_112_120).1
  have hc := (PlainMiddleCertificate.inputs_112_120).2
  exact Next361Scaled48.row_window_bound_coeffs hlo hhi w hw hs (a:=112) (b:=120)
    (by omega) (by omega) 140 (by omega) hg ((351915912901333:ℝ)/5000000000000000) 149379
    ((999639690109718983:ℝ)/25000000000000000000) 263227358684 103834944482163 hm hc
    (by norm_num [rowGap,Next361RowsValues48.gap_140,Next361Gap48.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next361RowsValues48.row_140,Next361RowsValues48.gap_140,Next361Gap48.S])
    (by norm_num [rowMass,Next361RowsValues48.row_140])

theorem bound_120_127 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (261/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 48 120 127 ≤ ((855453580778009861:ℝ)/25000000000000000000)+262028721468/w+103413622449649/w^2 := by
  have hg : 0 ≤ rowGap 133 := by norm_num [rowGap,Next361RowsValues48.gap_133,Next361Gap48.S]
  have hm := (PlainMiddleCertificate.inputs_120_127).1
  have hc := (PlainMiddleCertificate.inputs_120_127).2
  exact Next361Scaled48.row_window_bound_coeffs hlo hhi w hw hs (a:=120) (b:=127)
    (by omega) (by omega) 133 (by omega) hg ((575637399200687:ℝ)/10000000000000000) 307832
    ((855453580778009861:ℝ)/25000000000000000000) 262028721468 103413622449649 hm hc
    (by norm_num [rowGap,Next361RowsValues48.gap_133,Next361Gap48.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next361RowsValues48.row_133,Next361RowsValues48.gap_133,Next361Gap48.S])
    (by norm_num [rowMass,Next361RowsValues48.row_133])

theorem bound_127_133 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (261/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 48 127 133 ≤ ((183637818184695821:ℝ)/6250000000000000000)+201029908379/w+79854948475805/w^2 := by
  have hg : 0 ≤ rowGap 126 := by norm_num [rowGap,Next361RowsValues48.gap_126,Next361Gap48.S]
  have hm := (PlainMiddleCertificate.inputs_127_133).1
  have hc := (PlainMiddleCertificate.inputs_127_133).2
  exact Next361Scaled48.row_window_bound_coeffs hlo hhi w hw hs (a:=127) (b:=133)
    (by omega) (by omega) 126 (by omega) hg ((467328672487579:ℝ)/10000000000000000) 556395
    ((183637818184695821:ℝ)/6250000000000000000) 201029908379 79854948475805 hm hc
    (by norm_num [rowGap,Next361RowsValues48.gap_126,Next361Gap48.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next361RowsValues48.row_126,Next361RowsValues48.gap_126,Next361Gap48.S])
    (by norm_num [rowMass,Next361RowsValues48.row_126])

theorem bound_133_138 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (261/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 48 133 138 ≤ ((1213654413560707553:ℝ)/50000000000000000000)+193732854837/w+77001055469270/w^2 := by
  have hg : 0 ≤ rowGap 121 := by norm_num [rowGap,Next361RowsValues48.gap_121,Next361Gap48.S]
  have hm := (PlainMiddleCertificate.inputs_133_138).1
  have hc := (PlainMiddleCertificate.inputs_133_138).2
  exact Next361Scaled48.row_window_bound_coeffs hlo hhi w hw hs (a:=133) (b:=138)
    (by omega) (by omega) 121 (by omega) hg ((186499224799729:ℝ)/5000000000000000) 873714
    ((1213654413560707553:ℝ)/50000000000000000000) 193732854837 77001055469270 hm hc
    (by norm_num [rowGap,Next361RowsValues48.gap_121,Next361Gap48.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next361RowsValues48.row_121,Next361RowsValues48.gap_121,Next361Gap48.S])
    (by norm_num [rowMass,Next361RowsValues48.row_121])

theorem bound_138_143 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (261/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 48 138 143 ≤ ((2413253529182600151:ℝ)/100000000000000000000)+224903553546/w+89283941649668/w^2 := by
  have hg : 0 ≤ rowGap 116 := by norm_num [rowGap,Next361RowsValues48.gap_116,Next361Gap48.S]
  have hm := (PlainMiddleCertificate.inputs_138_143).1
  have hc := (PlainMiddleCertificate.inputs_138_143).2
  exact Next361Scaled48.row_window_bound_coeffs hlo hhi w hw hs (a:=138) (b:=143)
    (by omega) (by omega) 116 (by omega) hg ((22431689871643:ℝ)/625000000000000) 1570594
    ((2413253529182600151:ℝ)/100000000000000000000) 224903553546 89283941649668 hm hc
    (by norm_num [rowGap,Next361RowsValues48.gap_116,Next361Gap48.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next361RowsValues48.row_116,Next361RowsValues48.gap_116,Next361Gap48.S])
    (by norm_num [rowMass,Next361RowsValues48.row_116])

theorem bound_143_147 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (261/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 48 143 147 ≤ ((391736151821130841:ℝ)/20000000000000000000)+166622554248/w+66506845742893/w^2 := by
  have hg : 0 ≤ rowGap 111 := by norm_num [rowGap,Next361RowsValues48.gap_111,Next361Gap48.S]
  have hm := (PlainMiddleCertificate.inputs_143_147).1
  have hc := (PlainMiddleCertificate.inputs_143_147).2
  exact Next361Scaled48.row_window_bound_coeffs hlo hhi w hw hs (a:=143) (b:=147)
    (by omega) (by omega) 111 (by omega) hg ((55613359783487:ℝ)/2000000000000000) 2115765
    ((391736151821130841:ℝ)/20000000000000000000) 166622554248 66506845742893 hm hc
    (by norm_num [rowGap,Next361RowsValues48.gap_111,Next361Gap48.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next361RowsValues48.row_111,Next361RowsValues48.gap_111,Next361Gap48.S])
    (by norm_num [rowMass,Next361RowsValues48.row_111])

theorem bound_147_151 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (261/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 48 147 151 ≤ ((389272456506029659:ℝ)/20000000000000000000)+205472751349/w+81539243780475/w^2 := by
  have hg : 0 ≤ rowGap 108 := by norm_num [rowGap,Next361RowsValues48.gap_108,Next361Gap48.S]
  have hm := (PlainMiddleCertificate.inputs_147_151).1
  have hc := (PlainMiddleCertificate.inputs_147_151).2
  exact Next361Scaled48.row_window_bound_coeffs hlo hhi w hw hs (a:=147) (b:=151)
    (by omega) (by omega) 108 (by omega) hg ((270222551900827:ℝ)/10000000000000000) 3389729
    ((389272456506029659:ℝ)/20000000000000000000) 205472751349 81539243780475 hm hc
    (by norm_num [rowGap,Next361RowsValues48.gap_108,Next361Gap48.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next361RowsValues48.row_108,Next361RowsValues48.gap_108,Next361Gap48.S])
    (by norm_num [rowMass,Next361RowsValues48.row_108])

theorem bound_151_155 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (261/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 48 151 155 ≤ ((1991720862501214357:ℝ)/100000000000000000000)+179750283700/w+71984577331808/w^2 := by
  have hg : 0 ≤ rowGap 102 := by norm_num [rowGap,Next361RowsValues48.gap_102,Next361Gap48.S]
  have hm := (PlainMiddleCertificate.inputs_151_155).1
  have hc := (PlainMiddleCertificate.inputs_151_155).2
  exact Next361Scaled48.row_window_bound_coeffs hlo hhi w hw hs (a:=151) (b:=155)
    (by omega) (by omega) 102 (by omega) hg ((262852077649009:ℝ)/10000000000000000) 5435814
    ((1991720862501214357:ℝ)/100000000000000000000) 179750283700 71984577331808 hm hc
    (by norm_num [rowGap,Next361RowsValues48.gap_102,Next361Gap48.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next361RowsValues48.row_102,Next361RowsValues48.gap_102,Next361Gap48.S])
    (by norm_num [rowMass,Next361RowsValues48.row_102])

theorem bound_155_159 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (261/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 48 155 159 ≤ ((2005513718950471343:ℝ)/100000000000000000000)+196049984955/w+78627133277065/w^2 := by
  have hg : 0 ≤ rowGap 98 := by norm_num [rowGap,Next361RowsValues48.gap_98,Next361Gap48.S]
  have hm := (PlainMiddleCertificate.inputs_155_159).1
  have hc := (PlainMiddleCertificate.inputs_155_159).2
  exact Next361Scaled48.row_window_bound_coeffs hlo hhi w hw hs (a:=155) (b:=159)
    (by omega) (by omega) 98 (by omega) hg ((255908912953889:ℝ)/10000000000000000) 8724413
    ((2005513718950471343:ℝ)/100000000000000000000) 196049984955 78627133277065 hm hc
    (by norm_num [rowGap,Next361RowsValues48.gap_98,Next361Gap48.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next361RowsValues48.row_98,Next361RowsValues48.gap_98,Next361Gap48.S])
    (by norm_num [rowMass,Next361RowsValues48.row_98])

theorem bound_159_162 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (261/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 48 159 162 ≤ ((1550972759479148019:ℝ)/100000000000000000000)+121691307816/w+49430309918492/w^2 := by
  have hg : 0 ≤ rowGap 93 := by norm_num [rowGap,Next361RowsValues48.gap_93,Next361Gap48.S]
  have hm := (PlainMiddleCertificate.inputs_159_162).1
  have hc := (PlainMiddleCertificate.inputs_159_162).2
  exact Next361Scaled48.row_window_bound_coeffs hlo hhi w hw hs (a:=159) (b:=162)
    (by omega) (by omega) 93 (by omega) hg ((93890710865819:ℝ)/5000000000000000) 9838693
    ((1550972759479148019:ℝ)/100000000000000000000) 121691307816 49430309918492 hm hc
    (by norm_num [rowGap,Next361RowsValues48.gap_93,Next361Gap48.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next361RowsValues48.row_93,Next361RowsValues48.gap_93,Next361Gap48.S])
    (by norm_num [rowMass,Next361RowsValues48.row_93])

theorem bound_162_165 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (261/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 48 162 165 ≤ ((1521538022631861159:ℝ)/100000000000000000000)+176086918160/w+70551672752687/w^2 := by
  have hg : 0 ≤ rowGap 93 := by norm_num [rowGap,Next361RowsValues48.gap_93,Next361Gap48.S]
  have hm := (PlainMiddleCertificate.inputs_162_165).1
  have hc := (PlainMiddleCertificate.inputs_162_165).2
  exact Next361Scaled48.row_window_bound_coeffs hlo hhi w hw hs (a:=162) (b:=165)
    (by omega) (by omega) 93 (by omega) hg ((36843532081699:ℝ)/2000000000000000) 14042725
    ((1521538022631861159:ℝ)/100000000000000000000) 176086918160 70551672752687 hm hc
    (by norm_num [rowGap,Next361RowsValues48.gap_93,Next361Gap48.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next361RowsValues48.row_93,Next361RowsValues48.gap_93,Next361Gap48.S])
    (by norm_num [rowMass,Next361RowsValues48.row_93])

theorem bound_165_166 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (261/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 48 165 166 ≤ ((51643571818436629:ℝ)/10000000000000000000)+56138143999/w+22730716852852/w^2 := by
  have hg : 0 ≤ rowGap 90 := by norm_num [rowGap,Next361RowsValues48.gap_90,Next361Gap48.S]
  have hm := PlainMiddle166Inputs.inputs_165_166.1
  have hc := PlainMiddle166Inputs.inputs_165_166.2
  exact Next361Scaled48.row_window_bound_coeffs hlo hhi w hw hs (a:=165) (b:=166)
    (by omega) (by omega) 90 (by omega) hg ((2439683106777:ℝ)/400000000000000) 5903082
    ((51643571818436629:ℝ)/10000000000000000000) 56138143999 22730716852852 hm hc
    (by norm_num [rowGap,Next361RowsValues48.gap_90,Next361Gap48.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next361RowsValues48.row_90,Next361RowsValues48.gap_90,Next361Gap48.S])
    (by norm_num [rowMass,Next361RowsValues48.row_90])

theorem bound_166_167 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (261/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 48 166 167 ≤ ((128274572948977879:ℝ)/25000000000000000000)+63491769373/w+25591104674203/w^2 := by
  have hg : 0 ≤ rowGap 90 := by norm_num [rowGap,Next361RowsValues48.gap_90,Next361Gap48.S]
  have hm := PlainMiddle167Inputs.inputs_166_167.1
  have hc := PlainMiddle167Inputs.inputs_166_167.2
  exact Next361Scaled48.row_window_bound_coeffs hlo hhi w hw hs (a:=166) (b:=167)
    (by omega) (by omega) 90 (by omega) hg ((12119584205093:ℝ)/2000000000000000) 6645914
    ((128274572948977879:ℝ)/25000000000000000000) 63491769373 25591104674203 hm hc
    (by norm_num [rowGap,Next361RowsValues48.gap_90,Next361Gap48.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next361RowsValues48.row_90,Next361RowsValues48.gap_90,Next361Gap48.S])
    (by norm_num [rowMass,Next361RowsValues48.row_90])

theorem bound_167_168 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (261/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 48 167 168 ≤ ((131119309692595411:ℝ)/25000000000000000000)+53643887495/w+21870309766152/w^2 := by
  have hg : 0 ≤ rowGap 87 := by norm_num [rowGap,Next361RowsValues48.gap_87,Next361Gap48.S]
  have hm := PlainTop45Tails.inputs_167_168.1
  have hc := PlainTop45Tails.inputs_167_168.2
  exact Next361Scaled48.row_window_bound_coeffs hlo hhi w hw hs (a:=167) (b:=168)
    (by omega) (by omega) 87 (by omega) hg ((1505245008488089:ℝ)/250000000000000000) 7482645
    ((131119309692595411:ℝ)/25000000000000000000) 53643887495 21870309766152 hm hc
    (by norm_num [rowGap,Next361RowsValues48.gap_87,Next361Gap48.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next361RowsValues48.row_87,Next361RowsValues48.gap_87,Next361Gap48.S])
    (by norm_num [rowMass,Next361RowsValues48.row_87])
end
end Section4.Next361Rows48
