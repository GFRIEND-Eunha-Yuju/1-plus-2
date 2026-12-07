import Section4.Next431RowsValues50
import Section4.Next431Rows50_02
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
namespace Section4.Next431Rows50
open scoped BigOperators Classical
open PlainMiddleWindows PlainPsiWindowRational
open PlainFoldTableCertificate
open OrdinaryLowerParametric OrdinaryLowerNumerical
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section
open Next431MiddleSource50 Next431MiddleNumeric50

theorem bound_120_127_142 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (543/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 50 120 127 ≤ ((670779697490793307:ℝ)/20000000000000000000)+748250410917/w+332249740094448/w^2 := by
  have hg : 0 ≤ rowGap 142 := by norm_num [rowGap,Next431RowsValues50.gap_142,Next431Gap50.S]
  have hm := (PlainMiddleCertificate.inputs_120_127).1
  have hc := (PlainMiddleCertificate.inputs_120_127).2
  exact Next431Scaled50.row_window_bound_coeffs hlo hhi w hw hs (a:=120) (b:=127)
    (by omega) (by omega) 142 (by omega) hg ((575637399200687:ℝ)/10000000000000000) 307832
    ((670779697490793307:ℝ)/20000000000000000000) 748250410917 332249740094448 hm hc
    (by norm_num [rowGap,Next431RowsValues50.gap_142,Next431Gap50.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues50.row_142,Next431RowsValues50.gap_142,Next431Gap50.S])
    (by norm_num [rowMass,Next431RowsValues50.row_142])

theorem bound_127_133_136 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (543/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 50 127 133 ≤ ((2830474063798166173:ℝ)/100000000000000000000)+716083910519/w+318054293205773/w^2 := by
  have hg : 0 ≤ rowGap 136 := by norm_num [rowGap,Next431RowsValues50.gap_136,Next431Gap50.S]
  have hm := (PlainMiddleCertificate.inputs_127_133).1
  have hc := (PlainMiddleCertificate.inputs_127_133).2
  exact Next431Scaled50.row_window_bound_coeffs hlo hhi w hw hs (a:=127) (b:=133)
    (by omega) (by omega) 136 (by omega) hg ((467328672487579:ℝ)/10000000000000000) 556395
    ((2830474063798166173:ℝ)/100000000000000000000) 716083910519 318054293205773 hm hc
    (by norm_num [rowGap,Next431RowsValues50.gap_136,Next431Gap50.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues50.row_136,Next431RowsValues50.gap_136,Next431Gap50.S])
    (by norm_num [rowMass,Next431RowsValues50.row_136])

theorem bound_133_138_130 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (543/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 50 133 138 ≤ ((2359431599925222191:ℝ)/100000000000000000000)+568098198508/w+253595270833703/w^2 := by
  have hg : 0 ≤ rowGap 130 := by norm_num [rowGap,Next431RowsValues50.gap_130,Next431Gap50.S]
  have hm := (PlainMiddleCertificate.inputs_133_138).1
  have hc := (PlainMiddleCertificate.inputs_133_138).2
  exact Next431Scaled50.row_window_bound_coeffs hlo hhi w hw hs (a:=133) (b:=138)
    (by omega) (by omega) 130 (by omega) hg ((186499224799729:ℝ)/5000000000000000) 873714
    ((2359431599925222191:ℝ)/100000000000000000000) 568098198508 253595270833703 hm hc
    (by norm_num [rowGap,Next431RowsValues50.gap_130,Next431Gap50.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues50.row_130,Next431RowsValues50.gap_130,Next431Gap50.S])
    (by norm_num [rowMass,Next431RowsValues50.row_130])

theorem bound_138_143_126 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (543/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 50 138 143 ≤ ((2348141179811148483:ℝ)/100000000000000000000)+617068800674/w+274705603538545/w^2 := by
  have hg : 0 ≤ rowGap 126 := by norm_num [rowGap,Next431RowsValues50.gap_126,Next431Gap50.S]
  have hm := (PlainMiddleCertificate.inputs_138_143).1
  have hc := (PlainMiddleCertificate.inputs_138_143).2
  exact Next431Scaled50.row_window_bound_coeffs hlo hhi w hw hs (a:=138) (b:=143)
    (by omega) (by omega) 126 (by omega) hg ((22431689871643:ℝ)/625000000000000) 1570594
    ((2348141179811148483:ℝ)/100000000000000000000) 617068800674 274705603538545 hm hc
    (by norm_num [rowGap,Next431RowsValues50.gap_126,Next431Gap50.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues50.row_126,Next431RowsValues50.gap_126,Next431Gap50.S])
    (by norm_num [rowMass,Next431RowsValues50.row_126])

theorem bound_143_147_121 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (543/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 50 143 147 ≤ ((470744985735561907:ℝ)/25000000000000000000)+507944434495/w+227240211276490/w^2 := by
  have hg : 0 ≤ rowGap 121 := by norm_num [rowGap,Next431RowsValues50.gap_121,Next431Gap50.S]
  have hm := (PlainMiddleCertificate.inputs_143_147).1
  have hc := (PlainMiddleCertificate.inputs_143_147).2
  exact Next431Scaled50.row_window_bound_coeffs hlo hhi w hw hs (a:=143) (b:=147)
    (by omega) (by omega) 121 (by omega) hg ((55613359783487:ℝ)/2000000000000000) 2115765
    ((470744985735561907:ℝ)/25000000000000000000) 507944434495 227240211276490 hm hc
    (by norm_num [rowGap,Next431RowsValues50.gap_121,Next431Gap50.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues50.row_121,Next431RowsValues50.gap_121,Next431Gap50.S])
    (by norm_num [rowMass,Next431RowsValues50.row_121])

theorem bound_147_151_117 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (543/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 50 147 151 ≤ ((1883915231620091713:ℝ)/100000000000000000000)+548324658069/w+245295530509301/w^2 := by
  have hg : 0 ≤ rowGap 117 := by norm_num [rowGap,Next431RowsValues50.gap_117,Next431Gap50.S]
  have hm := (PlainMiddleCertificate.inputs_147_151).1
  have hc := (PlainMiddleCertificate.inputs_147_151).2
  exact Next431Scaled50.row_window_bound_coeffs hlo hhi w hw hs (a:=147) (b:=151)
    (by omega) (by omega) 117 (by omega) hg ((270222551900827:ℝ)/10000000000000000) 3389729
    ((1883915231620091713:ℝ)/100000000000000000000) 548324658069 245295530509301 hm hc
    (by norm_num [rowGap,Next431RowsValues50.gap_117,Next431Gap50.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues50.row_117,Next431RowsValues50.gap_117,Next431Gap50.S])
    (by norm_num [rowMass,Next431RowsValues50.row_117])

theorem bound_151_155_114 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (543/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 50 151 155 ≤ ((1886548622337141471:ℝ)/100000000000000000000)+604882933926/w+269708177946983/w^2 := by
  have hg : 0 ≤ rowGap 114 := by norm_num [rowGap,Next431RowsValues50.gap_114,Next431Gap50.S]
  have hm := (PlainMiddleCertificate.inputs_151_155).1
  have hc := (PlainMiddleCertificate.inputs_151_155).2
  exact Next431Scaled50.row_window_bound_coeffs hlo hhi w hw hs (a:=151) (b:=155)
    (by omega) (by omega) 114 (by omega) hg ((262852077649009:ℝ)/10000000000000000) 5435814
    ((1886548622337141471:ℝ)/100000000000000000000) 604882933926 269708177946983 hm hc
    (by norm_num [rowGap,Next431RowsValues50.gap_114,Next431Gap50.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues50.row_114,Next431RowsValues50.gap_114,Next431Gap50.S])
    (by norm_num [rowMass,Next431RowsValues50.row_114])

theorem bound_155_159_108 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (543/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 50 155 159 ≤ ((119876772173076743:ℝ)/6250000000000000000)+570043587192/w+255779409153861/w^2 := by
  have hg : 0 ≤ rowGap 108 := by norm_num [rowGap,Next431RowsValues50.gap_108,Next431Gap50.S]
  have hm := (PlainMiddleCertificate.inputs_155_159).1
  have hc := (PlainMiddleCertificate.inputs_155_159).2
  exact Next431Scaled50.row_window_bound_coeffs hlo hhi w hw hs (a:=155) (b:=159)
    (by omega) (by omega) 108 (by omega) hg ((255908912953889:ℝ)/10000000000000000) 8724413
    ((119876772173076743:ℝ)/6250000000000000000) 570043587192 255779409153861 hm hc
    (by norm_num [rowGap,Next431RowsValues50.gap_108,Next431Gap50.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues50.row_108,Next431RowsValues50.gap_108,Next431Gap50.S])
    (by norm_num [rowMass,Next431RowsValues50.row_108])

theorem bound_159_162_105 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (543/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 50 159 162 ≤ ((363348652472021359:ℝ)/25000000000000000000)+437210043082/w+196472662461251/w^2 := by
  have hg : 0 ≤ rowGap 105 := by norm_num [rowGap,Next431RowsValues50.gap_105,Next431Gap50.S]
  have hm := (PlainMiddleCertificate.inputs_159_162).1
  have hc := (PlainMiddleCertificate.inputs_159_162).2
  exact Next431Scaled50.row_window_bound_coeffs hlo hhi w hw hs (a:=159) (b:=162)
    (by omega) (by omega) 105 (by omega) hg ((93890710865819:ℝ)/5000000000000000) 9838693
    ((363348652472021359:ℝ)/25000000000000000000) 437210043082 196472662461251 hm hc
    (by norm_num [rowGap,Next431RowsValues50.gap_105,Next431Gap50.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues50.row_105,Next431RowsValues50.gap_105,Next431Gap50.S])
    (by norm_num [rowMass,Next431RowsValues50.row_105])

theorem bound_162_165_102 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (543/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 50 162 165 ≤ ((1452481941713824727:ℝ)/100000000000000000000)+505080987406/w+226670915177133/w^2 := by
  have hg : 0 ≤ rowGap 102 := by norm_num [rowGap,Next431RowsValues50.gap_102,Next431Gap50.S]
  have hm := (PlainMiddleCertificate.inputs_162_165).1
  have hc := (PlainMiddleCertificate.inputs_162_165).2
  exact Next431Scaled50.row_window_bound_coeffs hlo hhi w hw hs (a:=162) (b:=165)
    (by omega) (by omega) 102 (by omega) hg ((36843532081699:ℝ)/2000000000000000) 14042725
    ((1452481941713824727:ℝ)/100000000000000000000) 505080987406 226670915177133 hm hc
    (by norm_num [rowGap,Next431RowsValues50.gap_102,Next431Gap50.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues50.row_102,Next431RowsValues50.gap_102,Next431Gap50.S])
    (by norm_num [rowMass,Next431RowsValues50.row_102])

theorem bound_165_166_99 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (543/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 50 165 166 ≤ ((123848186885862199:ℝ)/25000000000000000000)+149179459905/w+67669276762355/w^2 := by
  have hg : 0 ≤ rowGap 99 := by norm_num [rowGap,Next431RowsValues50.gap_99,Next431Gap50.S]
  have hm := PlainMiddle166Inputs.inputs_165_166.1
  have hc := PlainMiddle166Inputs.inputs_165_166.2
  exact Next431Scaled50.row_window_bound_coeffs hlo hhi w hw hs (a:=165) (b:=166)
    (by omega) (by omega) 99 (by omega) hg ((2439683106777:ℝ)/400000000000000) 5903082
    ((123848186885862199:ℝ)/25000000000000000000) 149179459905 67669276762355 hm hc
    (by norm_num [rowGap,Next431RowsValues50.gap_99,Next431Gap50.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues50.row_99,Next431RowsValues50.gap_99,Next431Gap50.S])
    (by norm_num [rowMass,Next431RowsValues50.row_99])

theorem bound_166_167_98 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (543/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 50 166 167 ≤ ((494148091721758671:ℝ)/100000000000000000000)+161025776498/w+73013673951041/w^2 := by
  have hg : 0 ≤ rowGap 98 := by norm_num [rowGap,Next431RowsValues50.gap_98,Next431Gap50.S]
  have hm := PlainMiddle167Inputs.inputs_166_167.1
  have hc := PlainMiddle167Inputs.inputs_166_167.2
  exact Next431Scaled50.row_window_bound_coeffs hlo hhi w hw hs (a:=166) (b:=167)
    (by omega) (by omega) 98 (by omega) hg ((12119584205093:ℝ)/2000000000000000) 6645914
    ((494148091721758671:ℝ)/100000000000000000000) 161025776498 73013673951041 hm hc
    (by norm_num [rowGap,Next431RowsValues50.gap_98,Next431Gap50.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues50.row_98,Next431RowsValues50.gap_98,Next431Gap50.S])
    (by norm_num [rowMass,Next431RowsValues50.row_98])

theorem bound_167_168_96 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (543/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 50 167 168 ≤ ((499868153468888251:ℝ)/100000000000000000000)+148092259432/w+67492343228508/w^2 := by
  have hg : 0 ≤ rowGap 96 := by norm_num [rowGap,Next431RowsValues50.gap_96,Next431Gap50.S]
  have hm := PlainTop45Tails.inputs_167_168.1
  have hc := PlainTop45Tails.inputs_167_168.2
  exact Next431Scaled50.row_window_bound_coeffs hlo hhi w hw hs (a:=167) (b:=168)
    (by omega) (by omega) 96 (by omega) hg ((1505245008488089:ℝ)/250000000000000000) 7482645
    ((499868153468888251:ℝ)/100000000000000000000) 148092259432 67492343228508 hm hc
    (by norm_num [rowGap,Next431RowsValues50.gap_96,Next431Gap50.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues50.row_96,Next431RowsValues50.gap_96,Next431Gap50.S])
    (by norm_num [rowMass,Next431RowsValues50.row_96])

theorem bound_168_169_96 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (543/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 50 168 169 ≤ ((248347311474931107:ℝ)/50000000000000000000)+167482586924/w+75993949700012/w^2 := by
  have hg : 0 ≤ rowGap 96 := by norm_num [rowGap,Next431RowsValues50.gap_96,Next431Gap50.S]
  have hm := PlainTop45Tails.inputs_168_169.1
  have hc := PlainTop45Tails.inputs_168_169.2
  exact Next431Scaled50.row_window_bound_coeffs hlo hhi w hw hs (a:=168) (b:=169)
    (by omega) (by omega) 96 (by omega) hg ((5982754426340441:ℝ)/1000000000000000000) 8425189
    ((248347311474931107:ℝ)/50000000000000000000) 167482586924 75993949700012 hm hc
    (by norm_num [rowGap,Next431RowsValues50.gap_96,Next431Gap50.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues50.row_96,Next431RowsValues50.gap_96,Next431Gap50.S])
    (by norm_num [rowMass,Next431RowsValues50.row_96])

theorem bound_169_170_95 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (543/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 50 169 170 ≤ ((123844354220077437:ℝ)/25000000000000000000)+182359028528/w+82651599760173/w^2 := by
  have hg : 0 ≤ rowGap 95 := by norm_num [rowGap,Next431RowsValues50.gap_95,Next431Gap50.S]
  have hm := PlainTop45Tails.inputs_169_170.1
  have hc := PlainTop45Tails.inputs_169_170.2
  exact Next431Scaled50.row_window_bound_coeffs hlo hhi w hw hs (a:=169) (b:=170)
    (by omega) (by omega) 95 (by omega) hg ((1486274721766031:ℝ)/250000000000000000) 9486972
    ((123844354220077437:ℝ)/25000000000000000000) 182359028528 82651599760173 hm hc
    (by norm_num [rowGap,Next431RowsValues50.gap_95,Next431Gap50.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues50.row_95,Next431RowsValues50.gap_95,Next431Gap50.S])
    (by norm_num [rowMass,Next431RowsValues50.row_95])
end
end Section4.Next431Rows50
