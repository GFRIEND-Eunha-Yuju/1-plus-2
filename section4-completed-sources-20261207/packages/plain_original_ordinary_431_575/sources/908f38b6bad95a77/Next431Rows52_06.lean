import Section4.Next431RowsValues52
import Section4.Next431Rows52_05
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

theorem bound_162_165_114 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1129/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 52 162 165 ≤ ((1377144141006764967:ℝ)/100000000000000000000)+1697712695805/w+862072278741396/w^2 := by
  have hg : 0 ≤ rowGap 114 := by norm_num [rowGap,Next431RowsValues52.gap_114,Next431Gap52.S]
  have hm := (PlainMiddleCertificate.inputs_162_165).1
  have hc := (PlainMiddleCertificate.inputs_162_165).2
  exact Next431Scaled52.row_window_bound_coeffs hlo hhi w hw hs (a:=162) (b:=165)
    (by omega) (by omega) 114 (by omega) hg ((36843532081699:ℝ)/2000000000000000) 14042725
    ((1377144141006764967:ℝ)/100000000000000000000) 1697712695805 862072278741396 hm hc
    (by norm_num [rowGap,Next431RowsValues52.gap_114,Next431Gap52.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues52.row_114,Next431RowsValues52.gap_114,Next431Gap52.S])
    (by norm_num [rowMass,Next431RowsValues52.row_114])

theorem bound_165_166_108 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1129/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 52 165 166 ≤ ((238067265256400339:ℝ)/50000000000000000000)+413887735610/w+214138238861995/w^2 := by
  have hg : 0 ≤ rowGap 108 := by norm_num [rowGap,Next431RowsValues52.gap_108,Next431Gap52.S]
  have hm := PlainMiddle166Inputs.inputs_165_166.1
  have hc := PlainMiddle166Inputs.inputs_165_166.2
  exact Next431Scaled52.row_window_bound_coeffs hlo hhi w hw hs (a:=165) (b:=166)
    (by omega) (by omega) 108 (by omega) hg ((2439683106777:ℝ)/400000000000000) 5903082
    ((238067265256400339:ℝ)/50000000000000000000) 413887735610 214138238861995 hm hc
    (by norm_num [rowGap,Next431RowsValues52.gap_108,Next431Gap52.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues52.row_108,Next431RowsValues52.gap_108,Next431Gap52.S])
    (by norm_num [rowMass,Next431RowsValues52.row_108])

theorem bound_165_166_111 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1129/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 52 165 166 ≤ ((232818207829371689:ℝ)/50000000000000000000)+547089205536/w+279811815049161/w^2 := by
  have hg : 0 ≤ rowGap 111 := by norm_num [rowGap,Next431RowsValues52.gap_111,Next431Gap52.S]
  have hm := PlainMiddle166Inputs.inputs_165_166.1
  have hc := PlainMiddle166Inputs.inputs_165_166.2
  exact Next431Scaled52.row_window_bound_coeffs hlo hhi w hw hs (a:=165) (b:=166)
    (by omega) (by omega) 111 (by omega) hg ((2439683106777:ℝ)/400000000000000) 5903082
    ((232818207829371689:ℝ)/50000000000000000000) 547089205536 279811815049161 hm hc
    (by norm_num [rowGap,Next431RowsValues52.gap_111,Next431Gap52.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues52.row_111,Next431RowsValues52.gap_111,Next431Gap52.S])
    (by norm_num [rowMass,Next431RowsValues52.row_111])

theorem bound_166_167_108 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1129/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 52 166 167 ≤ ((9461150949437253:ℝ)/2000000000000000000)+467941954132/w+241084965377115/w^2 := by
  have hg : 0 ≤ rowGap 108 := by norm_num [rowGap,Next431RowsValues52.gap_108,Next431Gap52.S]
  have hm := PlainMiddle167Inputs.inputs_166_167.1
  have hc := PlainMiddle167Inputs.inputs_166_167.2
  exact Next431Scaled52.row_window_bound_coeffs hlo hhi w hw hs (a:=166) (b:=167)
    (by omega) (by omega) 108 (by omega) hg ((12119584205093:ℝ)/2000000000000000) 6645914
    ((9461150949437253:ℝ)/2000000000000000000) 467941954132 241084965377115 hm hc
    (by norm_num [rowGap,Next431RowsValues52.gap_108,Next431Gap52.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues52.row_108,Next431RowsValues52.gap_108,Next431Gap52.S])
    (by norm_num [rowMass,Next431RowsValues52.row_108])

theorem bound_166_167_111 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1129/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 52 166 167 ≤ ((115656818970826577:ℝ)/25000000000000000000)+618510783520/w+315022772680548/w^2 := by
  have hg : 0 ≤ rowGap 111 := by norm_num [rowGap,Next431RowsValues52.gap_111,Next431Gap52.S]
  have hm := PlainMiddle167Inputs.inputs_166_167.1
  have hc := PlainMiddle167Inputs.inputs_166_167.2
  exact Next431Scaled52.row_window_bound_coeffs hlo hhi w hw hs (a:=166) (b:=167)
    (by omega) (by omega) 111 (by omega) hg ((12119584205093:ℝ)/2000000000000000) 6645914
    ((115656818970826577:ℝ)/25000000000000000000) 618510783520 315022772680548 hm hc
    (by norm_num [rowGap,Next431RowsValues52.gap_111,Next431Gap52.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues52.row_111,Next431RowsValues52.gap_111,Next431Gap52.S])
    (by norm_num [rowMass,Next431RowsValues52.row_111])

theorem bound_167_168_108 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1129/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 52 167 168 ≤ ((9400553682498871:ℝ)/2000000000000000000)+529076200657/w+271437940778988/w^2 := by
  have hg : 0 ≤ rowGap 108 := by norm_num [rowGap,Next431RowsValues52.gap_108,Next431Gap52.S]
  have hm := PlainTop45Tails.inputs_167_168.1
  have hc := PlainTop45Tails.inputs_167_168.2
  exact Next431Scaled52.row_window_bound_coeffs hlo hhi w hw hs (a:=167) (b:=168)
    (by omega) (by omega) 108 (by omega) hg ((1505245008488089:ℝ)/250000000000000000) 7482645
    ((9400553682498871:ℝ)/2000000000000000000) 529076200657 271437940778988 hm hc
    (by norm_num [rowGap,Next431RowsValues52.gap_108,Next431Gap52.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues52.row_108,Next431RowsValues52.gap_108,Next431Gap52.S])
    (by norm_num [rowMass,Next431RowsValues52.row_108])

theorem bound_167_168_111 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1129/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 52 167 168 ≤ ((459664216877113763:ℝ)/100000000000000000000)+699283675687/w+354684634029907/w^2 := by
  have hg : 0 ≤ rowGap 111 := by norm_num [rowGap,Next431RowsValues52.gap_111,Next431Gap52.S]
  have hm := PlainTop45Tails.inputs_167_168.1
  have hc := PlainTop45Tails.inputs_167_168.2
  exact Next431Scaled52.row_window_bound_coeffs hlo hhi w hw hs (a:=167) (b:=168)
    (by omega) (by omega) 111 (by omega) hg ((1505245008488089:ℝ)/250000000000000000) 7482645
    ((459664216877113763:ℝ)/100000000000000000000) 699283675687 354684634029907 hm hc
    (by norm_num [rowGap,Next431RowsValues52.gap_111,Next431Gap52.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues52.row_111,Next431RowsValues52.gap_111,Next431Gap52.S])
    (by norm_num [rowMass,Next431RowsValues52.row_111])

theorem bound_168_169_105 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1129/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 52 168 169 ≤ ((30143609102988757:ℝ)/6250000000000000000)+401767714381/w+208188656494918/w^2 := by
  have hg : 0 ≤ rowGap 105 := by norm_num [rowGap,Next431RowsValues52.gap_105,Next431Gap52.S]
  have hm := PlainTop45Tails.inputs_168_169.1
  have hc := PlainTop45Tails.inputs_168_169.2
  exact Next431Scaled52.row_window_bound_coeffs hlo hhi w hw hs (a:=168) (b:=169)
    (by omega) (by omega) 105 (by omega) hg ((5982754426340441:ℝ)/1000000000000000000) 8425189
    ((30143609102988757:ℝ)/6250000000000000000) 401767714381 208188656494918 hm hc
    (by norm_num [rowGap,Next431RowsValues52.gap_105,Next431Gap52.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues52.row_105,Next431RowsValues52.gap_105,Next431Gap52.S])
    (by norm_num [rowMass,Next431RowsValues52.row_105])

theorem bound_168_169_108 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1129/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 52 168 169 ≤ ((233521801421348517:ℝ)/50000000000000000000)+598219975222/w+305629353368198/w^2 := by
  have hg : 0 ≤ rowGap 108 := by norm_num [rowGap,Next431RowsValues52.gap_108,Next431Gap52.S]
  have hm := PlainTop45Tails.inputs_168_169.1
  have hc := PlainTop45Tails.inputs_168_169.2
  exact Next431Scaled52.row_window_bound_coeffs hlo hhi w hw hs (a:=168) (b:=169)
    (by omega) (by omega) 108 (by omega) hg ((5982754426340441:ℝ)/1000000000000000000) 8425189
    ((233521801421348517:ℝ)/50000000000000000000) 598219975222 305629353368198 hm hc
    (by norm_num [rowGap,Next431RowsValues52.gap_108,Next431Gap52.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues52.row_108,Next431RowsValues52.gap_108,Next431Gap52.S])
    (by norm_num [rowMass,Next431RowsValues52.row_108])

theorem bound_169_170_105 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1129/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 52 169 170 ≤ ((479262156952392151:ℝ)/100000000000000000000)+454315980657/w+234425596254862/w^2 := by
  have hg : 0 ≤ rowGap 105 := by norm_num [rowGap,Next431RowsValues52.gap_105,Next431Gap52.S]
  have hm := PlainTop45Tails.inputs_169_170.1
  have hc := PlainTop45Tails.inputs_169_170.2
  exact Next431Scaled52.row_window_bound_coeffs hlo hhi w hw hs (a:=169) (b:=170)
    (by omega) (by omega) 105 (by omega) hg ((1486274721766031:ℝ)/250000000000000000) 9486972
    ((479262156952392151:ℝ)/100000000000000000000) 454315980657 234425596254862 hm hc
    (by norm_num [rowGap,Next431RowsValues52.gap_105,Next431Gap52.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues52.row_105,Next431RowsValues52.gap_105,Next431Gap52.S])
    (by norm_num [rowMass,Next431RowsValues52.row_105])

theorem bound_169_170_108 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1129/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 52 169 170 ≤ ((464104023933496621:ℝ)/100000000000000000000)+676424720512/w+344146240254337/w^2 := by
  have hg : 0 ≤ rowGap 108 := by norm_num [rowGap,Next431RowsValues52.gap_108,Next431Gap52.S]
  have hm := PlainTop45Tails.inputs_169_170.1
  have hc := PlainTop45Tails.inputs_169_170.2
  exact Next431Scaled52.row_window_bound_coeffs hlo hhi w hw hs (a:=169) (b:=170)
    (by omega) (by omega) 108 (by omega) hg ((1486274721766031:ℝ)/250000000000000000) 9486972
    ((464104023933496621:ℝ)/100000000000000000000) 676424720512 344146240254337 hm hc
    (by norm_num [rowGap,Next431RowsValues52.gap_108,Next431Gap52.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues52.row_108,Next431RowsValues52.gap_108,Next431Gap52.S])
    (by norm_num [rowMass,Next431RowsValues52.row_108])

theorem bound_170_171_105 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1129/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 52 170 171 ≤ ((95254254354506739:ℝ)/20000000000000000000)+513755163120/w+263982977932074/w^2 := by
  have hg : 0 ≤ rowGap 105 := by norm_num [rowGap,Next431RowsValues52.gap_105,Next431Gap52.S]
  have hm := Extension278Tail171.inputs_170_171.1
  have hc := Extension278Tail171.inputs_170_171.2
  exact Next431Scaled52.row_window_bound_coeffs hlo hhi w hw hs (a:=170) (b:=171)
    (by omega) (by omega) 105 (by omega) hg ((184624933783681:ℝ)/31250000000000000) 10683130
    ((95254254354506739:ℝ)/20000000000000000000) 513755163120 263982977932074 hm hc
    (by norm_num [rowGap,Next431RowsValues52.gap_105,Next431Gap52.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues52.row_105,Next431RowsValues52.gap_105,Next431Gap52.S])
    (by norm_num [rowMass,Next431RowsValues52.row_105])

theorem bound_171_172_102 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1129/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 52 171 172 ≤ ((241087662572787397:ℝ)/50000000000000000000)+464323453958/w+240308285946773/w^2 := by
  have hg : 0 ≤ rowGap 102 := by norm_num [rowGap,Next431RowsValues52.gap_102,Next431Gap52.S]
  have hm := (Next321Tails.inputs_171_172).1
  have hc := (Next321Tails.inputs_171_172).2
  exact Next431Scaled52.row_window_bound_coeffs hlo hhi w hw hs (a:=171) (b:=172)
    (by omega) (by omega) 102 (by omega) hg ((2935718066085963:ℝ)/500000000000000000) 12030726
    ((241087662572787397:ℝ)/50000000000000000000) 464323453958 240308285946773 hm hc
    (by norm_num [rowGap,Next431RowsValues52.gap_102,Next431Gap52.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues52.row_102,Next431RowsValues52.gap_102,Next431Gap52.S])
    (by norm_num [rowMass,Next431RowsValues52.row_102])

theorem bound_171_172_105 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1129/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 52 171 172 ≤ ((473323858621727327:ℝ)/100000000000000000000)+580990669061/w+297282432785600/w^2 := by
  have hg : 0 ≤ rowGap 105 := by norm_num [rowGap,Next431RowsValues52.gap_105,Next431Gap52.S]
  have hm := (Next321Tails.inputs_171_172).1
  have hc := (Next321Tails.inputs_171_172).2
  exact Next431Scaled52.row_window_bound_coeffs hlo hhi w hw hs (a:=171) (b:=172)
    (by omega) (by omega) 105 (by omega) hg ((2935718066085963:ℝ)/500000000000000000) 12030726
    ((473323858621727327:ℝ)/100000000000000000000) 580990669061 297282432785600 hm hc
    (by norm_num [rowGap,Next431RowsValues52.gap_105,Next431Gap52.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues52.row_105,Next431RowsValues52.gap_105,Next431Gap52.S])
    (by norm_num [rowMass,Next431RowsValues52.row_105])

theorem bound_172_173_102 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1129/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 52 172 173 ≤ ((479215948048415553:ℝ)/100000000000000000000)+525130896846/w+270634979479611/w^2 := by
  have hg : 0 ≤ rowGap 102 := by norm_num [rowGap,Next431RowsValues52.gap_102,Next431Gap52.S]
  have hm := (Next321Tails.inputs_172_173).1
  have hc := (Next321Tails.inputs_172_173).2
  exact Next431Scaled52.row_window_bound_coeffs hlo hhi w hw hs (a:=172) (b:=173)
    (by omega) (by omega) 102 (by omega) hg ((1458849968958389:ℝ)/250000000000000000) 13548993
    ((479215948048415553:ℝ)/100000000000000000000) 525130896846 270634979479611 hm hc
    (by norm_num [rowGap,Next431RowsValues52.gap_102,Next431Gap52.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues52.row_102,Next431RowsValues52.gap_102,Next431Gap52.S])
    (by norm_num [rowMass,Next431RowsValues52.row_102])
end
end Section4.Next431Rows52
