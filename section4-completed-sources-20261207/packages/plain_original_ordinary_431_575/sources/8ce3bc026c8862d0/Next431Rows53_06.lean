import Section4.Next431RowsValues53
import Section4.Next431Rows53_05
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

theorem bound_165_166_117 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (575/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 53 165 166 ≤ ((450495266211476683:ℝ)/100000000000000000000)+1077271461362/w+581719806297196/w^2 := by
  have hg : 0 ≤ rowGap 117 := by norm_num [rowGap,Next431RowsValues53.gap_117,Next431Gap53.S]
  have hm := PlainMiddle166Inputs.inputs_165_166.1
  have hc := PlainMiddle166Inputs.inputs_165_166.2
  exact Next431Scaled53.row_window_bound_coeffs hlo hhi w hw hs (a:=165) (b:=166)
    (by omega) (by omega) 117 (by omega) hg ((2439683106777:ℝ)/400000000000000) 5903082
    ((450495266211476683:ℝ)/100000000000000000000) 1077271461362 581719806297196 hm hc
    (by norm_num [rowGap,Next431RowsValues53.gap_117,Next431Gap53.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues53.row_117,Next431RowsValues53.gap_117,Next431Gap53.S])
    (by norm_num [rowMass,Next431RowsValues53.row_117])

theorem bound_166_167_114 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (575/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 53 166 167 ≤ ((460772789307789733:ℝ)/100000000000000000000)+823957232498/w+449065327885851/w^2 := by
  have hg : 0 ≤ rowGap 114 := by norm_num [rowGap,Next431RowsValues53.gap_114,Next431Gap53.S]
  have hm := PlainMiddle167Inputs.inputs_166_167.1
  have hc := PlainMiddle167Inputs.inputs_166_167.2
  exact Next431Scaled53.row_window_bound_coeffs hlo hhi w hw hs (a:=166) (b:=167)
    (by omega) (by omega) 114 (by omega) hg ((12119584205093:ℝ)/2000000000000000) 6645914
    ((460772789307789733:ℝ)/100000000000000000000) 823957232498 449065327885851 hm hc
    (by norm_num [rowGap,Next431RowsValues53.gap_114,Next431Gap53.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues53.row_114,Next431RowsValues53.gap_114,Next431Gap53.S])
    (by norm_num [rowMass,Next431RowsValues53.row_114])

theorem bound_166_167_116 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (575/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 53 166 167 ≤ ((112297491175319541:ℝ)/25000000000000000000)+1162311511250/w+627009383521840/w^2 := by
  have hg : 0 ≤ rowGap 116 := by norm_num [rowGap,Next431RowsValues53.gap_116,Next431Gap53.S]
  have hm := PlainMiddle167Inputs.inputs_166_167.1
  have hc := PlainMiddle167Inputs.inputs_166_167.2
  exact Next431Scaled53.row_window_bound_coeffs hlo hhi w hw hs (a:=166) (b:=167)
    (by omega) (by omega) 116 (by omega) hg ((12119584205093:ℝ)/2000000000000000) 6645914
    ((112297491175319541:ℝ)/25000000000000000000) 1162311511250 627009383521840 hm hc
    (by norm_num [rowGap,Next431RowsValues53.gap_116,Next431Gap53.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues53.row_116,Next431RowsValues53.gap_116,Next431Gap53.S])
    (by norm_num [rowMass,Next431RowsValues53.row_116])

theorem bound_167_168_114 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (575/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 53 167 168 ≤ ((228910804006369697:ℝ)/50000000000000000000)+931517492998/w+505603357247539/w^2 := by
  have hg : 0 ≤ rowGap 114 := by norm_num [rowGap,Next431RowsValues53.gap_114,Next431Gap53.S]
  have hm := PlainTop45Tails.inputs_167_168.1
  have hc := PlainTop45Tails.inputs_167_168.2
  exact Next431Scaled53.row_window_bound_coeffs hlo hhi w hw hs (a:=167) (b:=168)
    (by omega) (by omega) 114 (by omega) hg ((1505245008488089:ℝ)/250000000000000000) 7482645
    ((228910804006369697:ℝ)/50000000000000000000) 931517492998 505603357247539 hm hc
    (by norm_num [rowGap,Next431RowsValues53.gap_114,Next431Gap53.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues53.row_114,Next431RowsValues53.gap_114,Next431Gap53.S])
    (by norm_num [rowMass,Next431RowsValues53.row_114])

theorem bound_167_168_116 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (575/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 53 167 168 ≤ ((223156484838945499:ℝ)/50000000000000000000)+1313987333686/w+705950848681277/w^2 := by
  have hg : 0 ≤ rowGap 116 := by norm_num [rowGap,Next431RowsValues53.gap_116,Next431Gap53.S]
  have hm := PlainTop45Tails.inputs_167_168.1
  have hc := PlainTop45Tails.inputs_167_168.2
  exact Next431Scaled53.row_window_bound_coeffs hlo hhi w hw hs (a:=167) (b:=168)
    (by omega) (by omega) 116 (by omega) hg ((1505245008488089:ℝ)/250000000000000000) 7482645
    ((223156484838945499:ℝ)/50000000000000000000) 1313987333686 705950848681277 hm hc
    (by norm_num [rowGap,Next431RowsValues53.gap_116,Next431Gap53.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues53.row_116,Next431RowsValues53.gap_116,Next431Gap53.S])
    (by norm_num [rowMass,Next431RowsValues53.row_116])

theorem bound_168_169_111 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (575/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 53 168 169 ≤ ((58071744973549331:ℝ)/12500000000000000000)+804116986824/w+439575489426012/w^2 := by
  have hg : 0 ≤ rowGap 111 := by norm_num [rowGap,Next431RowsValues53.gap_111,Next431Gap53.S]
  have hm := PlainTop45Tails.inputs_168_169.1
  have hc := PlainTop45Tails.inputs_168_169.2
  exact Next431Scaled53.row_window_bound_coeffs hlo hhi w hw hs (a:=168) (b:=169)
    (by omega) (by omega) 111 (by omega) hg ((5982754426340441:ℝ)/1000000000000000000) 8425189
    ((58071744973549331:ℝ)/12500000000000000000) 804116986824 439575489426012 hm hc
    (by norm_num [rowGap,Next431RowsValues53.gap_111,Next431Gap53.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues53.row_111,Next431RowsValues53.gap_111,Next431Gap53.S])
    (by norm_num [rowMass,Next431RowsValues53.row_111])

theorem bound_168_169_114 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (575/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 53 168 169 ≤ ((454915019875016727:ℝ)/100000000000000000000)+1053159456933/w+569291185649598/w^2 := by
  have hg : 0 ≤ rowGap 114 := by norm_num [rowGap,Next431RowsValues53.gap_114,Next431Gap53.S]
  have hm := PlainTop45Tails.inputs_168_169.1
  have hc := PlainTop45Tails.inputs_168_169.2
  exact Next431Scaled53.row_window_bound_coeffs hlo hhi w hw hs (a:=168) (b:=169)
    (by omega) (by omega) 114 (by omega) hg ((5982754426340441:ℝ)/1000000000000000000) 8425189
    ((454915019875016727:ℝ)/100000000000000000000) 1053159456933 569291185649598 hm hc
    (by norm_num [rowGap,Next431RowsValues53.gap_114,Next431Gap53.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues53.row_114,Next431RowsValues53.gap_114,Next431Gap53.S])
    (by norm_num [rowMass,Next431RowsValues53.row_114])

theorem bound_169_170_111 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (575/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 53 169 170 ≤ ((461649924846805597:ℝ)/100000000000000000000)+909197016251/w+494972915156072/w^2 := by
  have hg : 0 ≤ rowGap 111 := by norm_num [rowGap,Next431RowsValues53.gap_111,Next431Gap53.S]
  have hm := PlainTop45Tails.inputs_169_170.1
  have hc := PlainTop45Tails.inputs_169_170.2
  exact Next431Scaled53.row_window_bound_coeffs hlo hhi w hw hs (a:=169) (b:=170)
    (by omega) (by omega) 111 (by omega) hg ((1486274721766031:ℝ)/250000000000000000) 9486972
    ((461649924846805597:ℝ)/100000000000000000000) 909197016251 494972915156072 hm hc
    (by norm_num [rowGap,Next431RowsValues53.gap_111,Next431Gap53.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues53.row_111,Next431RowsValues53.gap_111,Next431Gap53.S])
    (by norm_num [rowMass,Next431RowsValues53.row_111])

theorem bound_169_170_114 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (575/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 53 169 170 ≤ ((452051778435108851:ℝ)/100000000000000000000)+1190730424694/w+641036009768391/w^2 := by
  have hg : 0 ≤ rowGap 114 := by norm_num [rowGap,Next431RowsValues53.gap_114,Next431Gap53.S]
  have hm := PlainTop45Tails.inputs_169_170.1
  have hc := PlainTop45Tails.inputs_169_170.2
  exact Next431Scaled53.row_window_bound_coeffs hlo hhi w hw hs (a:=169) (b:=170)
    (by omega) (by omega) 114 (by omega) hg ((1486274721766031:ℝ)/250000000000000000) 9486972
    ((452051778435108851:ℝ)/100000000000000000000) 1190730424694 641036009768391 hm hc
    (by norm_num [rowGap,Next431RowsValues53.gap_114,Next431Gap53.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues53.row_114,Next431RowsValues53.gap_114,Next431Gap53.S])
    (by norm_num [rowMass,Next431RowsValues53.row_114])

theorem bound_170_171_108 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (575/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 53 170 171 ≤ ((11727783784803481:ℝ)/2500000000000000000)+777922914741/w+426565746608269/w^2 := by
  have hg : 0 ≤ rowGap 108 := by norm_num [rowGap,Next431RowsValues53.gap_108,Next431Gap53.S]
  have hm := Extension278Tail171.inputs_170_171.1
  have hc := Extension278Tail171.inputs_170_171.2
  exact Next431Scaled53.row_window_bound_coeffs hlo hhi w hw hs (a:=170) (b:=171)
    (by omega) (by omega) 108 (by omega) hg ((184624933783681:ℝ)/31250000000000000) 10683130
    ((11727783784803481:ℝ)/2500000000000000000) 777922914741 426565746608269 hm hc
    (by norm_num [rowGap,Next431RowsValues53.gap_108,Next431Gap53.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues53.row_108,Next431RowsValues53.gap_108,Next431Gap53.S])
    (by norm_num [rowMass,Next431RowsValues53.row_108])

theorem bound_170_171_114 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (575/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 53 170 171 ≤ ((449230702443530967:ℝ)/100000000000000000000)+1346320632517/w+721860571216715/w^2 := by
  have hg : 0 ≤ rowGap 114 := by norm_num [rowGap,Next431RowsValues53.gap_114,Next431Gap53.S]
  have hm := Extension278Tail171.inputs_170_171.1
  have hc := Extension278Tail171.inputs_170_171.2
  exact Next431Scaled53.row_window_bound_coeffs hlo hhi w hw hs (a:=170) (b:=171)
    (by omega) (by omega) 114 (by omega) hg ((184624933783681:ℝ)/31250000000000000) 10683130
    ((449230702443530967:ℝ)/100000000000000000000) 1346320632517 721860571216715 hm hc
    (by norm_num [rowGap,Next431RowsValues53.gap_114,Next431Gap53.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues53.row_114,Next431RowsValues53.gap_114,Next431Gap53.S])
    (by norm_num [rowMass,Next431RowsValues53.row_114])

theorem bound_171_172_108 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (575/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 53 171 172 ≤ ((466208247534667659:ℝ)/100000000000000000000)+879681600967/w+480373787310415/w^2 := by
  have hg : 0 ≤ rowGap 108 := by norm_num [rowGap,Next431RowsValues53.gap_108,Next431Gap53.S]
  have hm := (Next321Tails.inputs_171_172).1
  have hc := (Next321Tails.inputs_171_172).2
  exact Next431Scaled53.row_window_bound_coeffs hlo hhi w hw hs (a:=171) (b:=172)
    (by omega) (by omega) 108 (by omega) hg ((2935718066085963:ℝ)/500000000000000000) 12030726
    ((466208247534667659:ℝ)/100000000000000000000) 879681600967 480373787310415 hm hc
    (by norm_num [rowGap,Next431RowsValues53.gap_108,Next431Gap53.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues53.row_108,Next431RowsValues53.gap_108,Next431Gap53.S])
    (by norm_num [rowMass,Next431RowsValues53.row_108])

theorem bound_171_172_111 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (575/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 53 171 172 ≤ ((227964925449586767:ℝ)/50000000000000000000)+1162470161107/w+627690639296074/w^2 := by
  have hg : 0 ≤ rowGap 111 := by norm_num [rowGap,Next431RowsValues53.gap_111,Next431Gap53.S]
  have hm := (Next321Tails.inputs_171_172).1
  have hc := (Next321Tails.inputs_171_172).2
  exact Next431Scaled53.row_window_bound_coeffs hlo hhi w hw hs (a:=171) (b:=172)
    (by omega) (by omega) 111 (by omega) hg ((2935718066085963:ℝ)/500000000000000000) 12030726
    ((227964925449586767:ℝ)/50000000000000000000) 1162470161107 627690639296074 hm hc
    (by norm_num [rowGap,Next431RowsValues53.gap_111,Next431Gap53.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues53.row_111,Next431RowsValues53.gap_111,Next431Gap53.S])
    (by norm_num [rowMass,Next431RowsValues53.row_111])

theorem bound_172_173_108 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (575/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 53 172 173 ≤ ((46334686923862089:ℝ)/10000000000000000000)+994784292253/w+540996535176040/w^2 := by
  have hg : 0 ≤ rowGap 108 := by norm_num [rowGap,Next431RowsValues53.gap_108,Next431Gap53.S]
  have hm := (Next321Tails.inputs_172_173).1
  have hc := (Next321Tails.inputs_172_173).2
  exact Next431Scaled53.row_window_bound_coeffs hlo hhi w hw hs (a:=172) (b:=173)
    (by omega) (by omega) 108 (by omega) hg ((1458849968958389:ℝ)/250000000000000000) 13548993
    ((46334686923862089:ℝ)/10000000000000000000) 994784292253 540996535176040 hm hc
    (by norm_num [rowGap,Next431RowsValues53.gap_108,Next431Gap53.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues53.row_108,Next431RowsValues53.gap_108,Next431Gap53.S])
    (by norm_num [rowMass,Next431RowsValues53.row_108])

theorem bound_172_173_111 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (575/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 53 172 173 ≤ ((453131556817544863:ℝ)/100000000000000000000)+1314516109564/w+706904643825155/w^2 := by
  have hg : 0 ≤ rowGap 111 := by norm_num [rowGap,Next431RowsValues53.gap_111,Next431Gap53.S]
  have hm := (Next321Tails.inputs_172_173).1
  have hc := (Next321Tails.inputs_172_173).2
  exact Next431Scaled53.row_window_bound_coeffs hlo hhi w hw hs (a:=172) (b:=173)
    (by omega) (by omega) 111 (by omega) hg ((1458849968958389:ℝ)/250000000000000000) 13548993
    ((453131556817544863:ℝ)/100000000000000000000) 1314516109564 706904643825155 hm hc
    (by norm_num [rowGap,Next431RowsValues53.gap_111,Next431Gap53.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues53.row_111,Next431RowsValues53.gap_111,Next431Gap53.S])
    (by norm_num [rowMass,Next431RowsValues53.row_111])
end
end Section4.Next431Rows53
