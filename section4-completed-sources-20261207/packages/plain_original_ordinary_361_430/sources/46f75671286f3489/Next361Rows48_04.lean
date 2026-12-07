import Section4.Next361RowsValues48
import Section4.Next361Rows48_03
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

theorem bound_168_169 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (261/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 48 168 169 ≤ ((260573735843179071:ℝ)/50000000000000000000)+60678751101/w+24625181773073/w^2 := by
  have hg : 0 ≤ rowGap 87 := by norm_num [rowGap,Next361RowsValues48.gap_87,Next361Gap48.S]
  have hm := PlainTop45Tails.inputs_168_169.1
  have hc := PlainTop45Tails.inputs_168_169.2
  exact Next361Scaled48.row_window_bound_coeffs hlo hhi w hw hs (a:=168) (b:=169)
    (by omega) (by omega) 87 (by omega) hg ((5982754426340441:ℝ)/1000000000000000000) 8425189
    ((260573735843179071:ℝ)/50000000000000000000) 60678751101 24625181773073 hm hc
    (by norm_num [rowGap,Next361RowsValues48.gap_87,Next361Gap48.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next361RowsValues48.row_87,Next361RowsValues48.gap_87,Next361Gap48.S])
    (by norm_num [rowMass,Next361RowsValues48.row_87])

theorem bound_169_170 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (261/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 48 169 170 ≤ ((258933681138406347:ℝ)/50000000000000000000)+68638437101/w+27728566086298/w^2 := by
  have hg : 0 ≤ rowGap 87 := by norm_num [rowGap,Next361RowsValues48.gap_87,Next361Gap48.S]
  have hm := PlainTop45Tails.inputs_169_170.1
  have hc := PlainTop45Tails.inputs_169_170.2
  exact Next361Scaled48.row_window_bound_coeffs hlo hhi w hw hs (a:=169) (b:=170)
    (by omega) (by omega) 87 (by omega) hg ((1486274721766031:ℝ)/250000000000000000) 9486972
    ((258933681138406347:ℝ)/50000000000000000000) 68638437101 27728566086298 hm hc
    (by norm_num [rowGap,Next361RowsValues48.gap_87,Next361Gap48.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next361RowsValues48.row_87,Next361RowsValues48.gap_87,Next361Gap48.S])
    (by norm_num [rowMass,Next361RowsValues48.row_87])

theorem bound_170_171 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (261/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 48 170 171 ≤ ((106078650488617107:ℝ)/20000000000000000000)+57777590739/w+23601746216855/w^2 := by
  have hg : 0 ≤ rowGap 84 := by norm_num [rowGap,Next361RowsValues48.gap_84,Next361Gap48.S]
  have hm := Extension278Tail171.inputs_170_171.1
  have hc := Extension278Tail171.inputs_170_171.2
  exact Next361Scaled48.row_window_bound_coeffs hlo hhi w hw hs (a:=170) (b:=171)
    (by omega) (by omega) 84 (by omega) hg ((184624933783681:ℝ)/31250000000000000) 10683130
    ((106078650488617107:ℝ)/20000000000000000000) 57777590739 23601746216855 hm hc
    (by norm_num [rowGap,Next361RowsValues48.gap_84,Next361Gap48.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next361RowsValues48.row_84,Next361RowsValues48.gap_84,Next361Gap48.S])
    (by norm_num [rowMass,Next361RowsValues48.row_84])

theorem bound_171_172 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (261/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 48 171 172 ≤ ((263555452231001999:ℝ)/50000000000000000000)+65364434747/w+26578927885041/w^2 := by
  have hg : 0 ≤ rowGap 84 := by norm_num [rowGap,Next361RowsValues48.gap_84,Next361Gap48.S]
  have hm := (Next321Tails.inputs_171_172).1
  have hc := (Next321Tails.inputs_171_172).2
  exact Next361Scaled48.row_window_bound_coeffs hlo hhi w hw hs (a:=171) (b:=172)
    (by omega) (by omega) 84 (by omega) hg ((2935718066085963:ℝ)/500000000000000000) 12030726
    ((263555452231001999:ℝ)/50000000000000000000) 65364434747 26578927885041 hm hc
    (by norm_num [rowGap,Next361RowsValues48.gap_84,Next361Gap48.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next361RowsValues48.row_84,Next361RowsValues48.gap_84,Next361Gap48.S])
    (by norm_num [rowMass,Next361RowsValues48.row_84])

theorem bound_172_173 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (261/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 48 172 173 ≤ ((523875732820118781:ℝ)/100000000000000000000)+73949694776/w+29933165119206/w^2 := by
  have hg : 0 ≤ rowGap 84 := by norm_num [rowGap,Next361RowsValues48.gap_84,Next361Gap48.S]
  have hm := (Next321Tails.inputs_172_173).1
  have hc := (Next321Tails.inputs_172_173).2
  exact Next361Scaled48.row_window_bound_coeffs hlo hhi w hw hs (a:=172) (b:=173)
    (by omega) (by omega) 84 (by omega) hg ((1458849968958389:ℝ)/250000000000000000) 13548993
    ((523875732820118781:ℝ)/100000000000000000000) 73949694776 29933165119206 hm hc
    (by norm_num [rowGap,Next361RowsValues48.gap_84,Next361Gap48.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next361RowsValues48.row_84,Next361RowsValues48.gap_84,Next361Gap48.S])
    (by norm_num [rowMass,Next361RowsValues48.row_84])

theorem bound_173_174 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (261/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 48 173 174 ≤ ((539701265255471101:ℝ)/100000000000000000000)+59600087611/w+24503084126322/w^2 := by
  have hg : 0 ≤ rowGap 81 := by norm_num [rowGap,Next361RowsValues48.gap_81,Next361Gap48.S]
  have hm := (Next321Tails.inputs_173_174).1
  have hc := (Next321Tails.inputs_173_174).2
  exact Next361Scaled48.row_window_bound_coeffs hlo hhi w hw hs (a:=173) (b:=174)
    (by omega) (by omega) 81 (by omega) hg ((2899937852049741:ℝ)/500000000000000000) 15259613
    ((539701265255471101:ℝ)/100000000000000000000) 59600087611 24503084126322 hm hc
    (by norm_num [rowGap,Next361RowsValues48.gap_81,Next361Gap48.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next361RowsValues48.row_81,Next361RowsValues48.gap_81,Next361Gap48.S])
    (by norm_num [rowMass,Next361RowsValues48.row_81])

theorem bound_174_175 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (261/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 48 174 175 ≤ ((268220974295622337:ℝ)/50000000000000000000)+67436498881/w+27598037020142/w^2 := by
  have hg : 0 ≤ rowGap 81 := by norm_num [rowGap,Next361RowsValues48.gap_81,Next361Gap48.S]
  have hm := (Next321Tails.inputs_174_175).1
  have hc := (Next321Tails.inputs_174_175).2
  exact Next361Scaled48.row_window_bound_coeffs hlo hhi w hw hs (a:=174) (b:=175)
    (by omega) (by omega) 81 (by omega) hg ((5764849602161653:ℝ)/1000000000000000000) 17187035
    ((268220974295622337:ℝ)/50000000000000000000) 67436498881 27598037020142 hm hc
    (by norm_num [rowGap,Next361RowsValues48.gap_81,Next361Gap48.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next361RowsValues48.row_81,Next361RowsValues48.gap_81,Next361Gap48.S])
    (by norm_num [rowMass,Next361RowsValues48.row_81])

theorem bound_175_176 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (261/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 48 175 176 ≤ ((266613894917335723:ℝ)/50000000000000000000)+76305264938/w+31085373563749/w^2 := by
  have hg : 0 ≤ rowGap 81 := by norm_num [rowGap,Next361RowsValues48.gap_81,Next361Gap48.S]
  have hm := (Next361Tails.inputs_175_176).1
  have hc := (Next361Tails.inputs_175_176).2
  exact Next361Scaled48.row_window_bound_coeffs hlo hhi w hw hs (a:=175) (b:=176)
    (by omega) (by omega) 81 (by omega) hg ((2865154393837531:ℝ)/500000000000000000) 19358819
    ((266613894917335723:ℝ)/50000000000000000000) 76305264938 31085373563749 hm hc
    (by norm_num [rowGap,Next361RowsValues48.gap_81,Next361Gap48.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next361RowsValues48.row_81,Next361RowsValues48.gap_81,Next361Gap48.S])
    (by norm_num [rowMass,Next361RowsValues48.row_81])

theorem bound_176_177 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (261/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 48 176 177 ≤ ((553071600087330607:ℝ)/100000000000000000000)+59461746510/w+24709200912564/w^2 := by
  have hg : 0 ≤ rowGap 77 := by norm_num [rowGap,Next361RowsValues48.gap_77,Next361Gap48.S]
  have hm := (Next361Tails.inputs_176_177).1
  have hc := (Next361Tails.inputs_176_177).2
  exact Next361Scaled48.row_window_bound_coeffs hlo hhi w hw hs (a:=176) (b:=177)
    (by omega) (by omega) 77 (by omega) hg ((5696241389031961:ℝ)/1000000000000000000) 21806036
    ((553071600087330607:ℝ)/100000000000000000000) 59461746510 24709200912564 hm hc
    (by norm_num [rowGap,Next361RowsValues48.gap_77,Next361Gap48.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next361RowsValues48.row_77,Next361RowsValues48.gap_77,Next361Gap48.S])
    (by norm_num [rowMass,Next361RowsValues48.row_77])

theorem bound_177_178 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (261/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 48 177 178 ≤ ((549808659298950203:ℝ)/100000000000000000000)+67289971453/w+27834031487427/w^2 := by
  have hg : 0 ≤ rowGap 77 := by norm_num [rowGap,Next361RowsValues48.gap_77,Next361Gap48.S]
  have hm := (Next361Tails.inputs_177_178).1
  have hc := (Next361Tails.inputs_177_178).2
  exact Next361Scaled48.row_window_bound_coeffs hlo hhi w hw hs (a:=177) (b:=178)
    (by omega) (by omega) 77 (by omega) hg ((353914714732723:ℝ)/62500000000000000) 24563720
    ((549808659298950203:ℝ)/100000000000000000000) 67289971453 27834031487427 hm hc
    (by norm_num [rowGap,Next361RowsValues48.gap_77,Next361Gap48.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next361RowsValues48.row_77,Next361RowsValues48.gap_77,Next361Gap48.S])
    (by norm_num [rowMass,Next361RowsValues48.row_77])

theorem bound_178_179 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (261/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 48 178 179 ≤ ((136647347768776391:ℝ)/25000000000000000000)+76150555282/w+31355425612097/w^2 := by
  have hg : 0 ≤ rowGap 77 := by norm_num [rowGap,Next361RowsValues48.gap_77,Next361Gap48.S]
  have hm := (Next361Tails.inputs_178_179).1
  have hc := (Next361Tails.inputs_178_179).2
  exact Next361Scaled48.row_window_bound_coeffs hlo hhi w hw hs (a:=178) (b:=179)
    (by omega) (by omega) 77 (by omega) hg ((225179171142121:ℝ)/40000000000000000) 27671374
    ((136647347768776391:ℝ)/25000000000000000000) 76150555282 31355425612097 hm hc
    (by norm_num [rowGap,Next361RowsValues48.gap_77,Next361Gap48.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next361RowsValues48.row_77,Next361RowsValues48.gap_77,Next361Gap48.S])
    (by norm_num [rowMass,Next361RowsValues48.row_77])

theorem bound_179_180 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (261/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 48 179 180 ≤ ((135853193034811689:ℝ)/25000000000000000000)+86179799239/w+35323847491193/w^2 := by
  have hg : 0 ≤ rowGap 77 := by norm_num [rowGap,Next361RowsValues48.gap_77,Next361Gap48.S]
  have hm := (Next361Tails.inputs_179_180).1
  have hc := (Next361Tails.inputs_179_180).2
  exact Next361Scaled48.row_window_bound_coeffs hlo hhi w hw hs (a:=179) (b:=180)
    (by omega) (by omega) 77 (by omega) hg ((1119352475700941:ℝ)/200000000000000000) 31173533
    ((135853193034811689:ℝ)/25000000000000000000) 86179799239 35323847491193 hm hc
    (by norm_num [rowGap,Next361RowsValues48.gap_77,Next361Gap48.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next361RowsValues48.row_77,Next361RowsValues48.gap_77,Next361Gap48.S])
    (by norm_num [rowMass,Next361RowsValues48.row_77])

theorem bound_180_181 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (261/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 48 180 181 ≤ ((285106681214608063:ℝ)/50000000000000000000)+63480646601/w+26750795792822/w^2 := by
  have hg : 0 ≤ rowGap 72 := by norm_num [rowGap,Next361RowsValues48.gap_72,Next361Gap48.S]
  have hm := (Next361Tails.inputs_180_181).1
  have hc := (Next361Tails.inputs_180_181).2
  exact Next361Scaled48.row_window_bound_coeffs hlo hhi w hw hs (a:=180) (b:=181)
    (by omega) (by omega) 72 (by omega) hg ((5564473892772799:ℝ)/1000000000000000000) 35120418
    ((285106681214608063:ℝ)/50000000000000000000) 63480646601 26750795792822 hm hc
    (by norm_num [rowGap,Next361RowsValues48.gap_72,Next361Gap48.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next361RowsValues48.row_72,Next361RowsValues48.gap_72,Next361Gap48.S])
    (by norm_num [rowMass,Next361RowsValues48.row_72])

theorem bound_181_182 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (261/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 48 181 182 ≤ ((566947477534784587:ℝ)/100000000000000000000)+71850221957/w+30138966169309/w^2 := by
  have hg : 0 ≤ rowGap 72 := by norm_num [rowGap,Next361RowsValues48.gap_72,Next361Gap48.S]
  have hm := (Next361Tails.inputs_181_182).1
  have hc := (Next361Tails.inputs_181_182).2
  exact Next361Scaled48.row_window_bound_coeffs hlo hhi w hw hs (a:=181) (b:=182)
    (by omega) (by omega) 72 (by omega) hg ((5532603487010217:ℝ)/1000000000000000000) 39568658
    ((566947477534784587:ℝ)/100000000000000000000) 71850221957 30138966169309 hm hc
    (by norm_num [rowGap,Next361RowsValues48.gap_72,Next361Gap48.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next361RowsValues48.row_72,Next361RowsValues48.gap_72,Next361Gap48.S])
    (by norm_num [rowMass,Next361RowsValues48.row_72])
end
end Section4.Next361Rows48
