import Section4.Next431RowsValues50
import Section4.Next431Rows50_03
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

theorem bound_170_171_93 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (543/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 50 170 171 ≤ ((507745633232012409:ℝ)/100000000000000000000)+143154900599/w+65444978722578/w^2 := by
  have hg : 0 ≤ rowGap 93 := by norm_num [rowGap,Next431RowsValues50.gap_93,Next431Gap50.S]
  have hm := Extension278Tail171.inputs_170_171.1
  have hc := Extension278Tail171.inputs_170_171.2
  exact Next431Scaled50.row_window_bound_coeffs hlo hhi w hw hs (a:=170) (b:=171)
    (by omega) (by omega) 93 (by omega) hg ((184624933783681:ℝ)/31250000000000000) 10683130
    ((507745633232012409:ℝ)/100000000000000000000) 143154900599 65444978722578 hm hc
    (by norm_num [rowGap,Next431RowsValues50.gap_93,Next431Gap50.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues50.row_93,Next431RowsValues50.gap_93,Next431Gap50.S])
    (by norm_num [rowMass,Next431RowsValues50.row_93])

theorem bound_171_172_93 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (543/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 50 171 172 ≤ ((504603440441162569:ℝ)/100000000000000000000)+161925052346/w+73700367503453/w^2 := by
  have hg : 0 ≤ rowGap 93 := by norm_num [rowGap,Next431RowsValues50.gap_93,Next431Gap50.S]
  have hm := (Next321Tails.inputs_171_172).1
  have hc := (Next321Tails.inputs_171_172).2
  exact Next431Scaled50.row_window_bound_coeffs hlo hhi w hw hs (a:=171) (b:=172)
    (by omega) (by omega) 93 (by omega) hg ((2935718066085963:ℝ)/500000000000000000) 12030726
    ((504603440441162569:ℝ)/100000000000000000000) 161925052346 73700367503453 hm hc
    (by norm_num [rowGap,Next431RowsValues50.gap_93,Next431Gap50.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues50.row_93,Next431RowsValues50.gap_93,Next431Gap50.S])
    (by norm_num [rowMass,Next431RowsValues50.row_93])

theorem bound_172_173_93 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (543/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 50 172 173 ≤ ((50150640957518351:ℝ)/10000000000000000000)+183161980043/w+83001288816794/w^2 := by
  have hg : 0 ≤ rowGap 93 := by norm_num [rowGap,Next431RowsValues50.gap_93,Next431Gap50.S]
  have hm := (Next321Tails.inputs_172_173).1
  have hc := (Next321Tails.inputs_172_173).2
  exact Next431Scaled50.row_window_bound_coeffs hlo hhi w hw hs (a:=172) (b:=173)
    (by omega) (by omega) 93 (by omega) hg ((1458849968958389:ℝ)/250000000000000000) 13548993
    ((50150640957518351:ℝ)/10000000000000000000) 183161980043 83001288816794 hm hc
    (by norm_num [rowGap,Next431RowsValues50.gap_93,Next431Gap50.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues50.row_93,Next431RowsValues50.gap_93,Next431Gap50.S])
    (by norm_num [rowMass,Next431RowsValues50.row_93])

theorem bound_173_174_90 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (543/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 50 173 174 ≤ ((510991458158806693:ℝ)/100000000000000000000)+156497308878/w+71659623176033/w^2 := by
  have hg : 0 ≤ rowGap 90 := by norm_num [rowGap,Next431RowsValues50.gap_90,Next431Gap50.S]
  have hm := (Next321Tails.inputs_173_174).1
  have hc := (Next321Tails.inputs_173_174).2
  exact Next431Scaled50.row_window_bound_coeffs hlo hhi w hw hs (a:=173) (b:=174)
    (by omega) (by omega) 90 (by omega) hg ((2899937852049741:ℝ)/500000000000000000) 15259613
    ((510991458158806693:ℝ)/100000000000000000000) 156497308878 71659623176033 hm hc
    (by norm_num [rowGap,Next431RowsValues50.gap_90,Next431Gap50.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues50.row_90,Next431RowsValues50.gap_90,Next431Gap50.S])
    (by norm_num [rowMass,Next431RowsValues50.row_90])

theorem bound_174_175_90 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (543/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 50 174 175 ≤ ((507905523249860367:ℝ)/100000000000000000000)+177042640581/w+80710857582908/w^2 := by
  have hg : 0 ≤ rowGap 90 := by norm_num [rowGap,Next431RowsValues50.gap_90,Next431Gap50.S]
  have hm := (Next321Tails.inputs_174_175).1
  have hc := (Next321Tails.inputs_174_175).2
  exact Next431Scaled50.row_window_bound_coeffs hlo hhi w hw hs (a:=174) (b:=175)
    (by omega) (by omega) 90 (by omega) hg ((5764849602161653:ℝ)/1000000000000000000) 17187035
    ((507905523249860367:ℝ)/100000000000000000000) 177042640581 80710857582908 hm hc
    (by norm_num [rowGap,Next431RowsValues50.gap_90,Next431Gap50.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues50.row_90,Next431RowsValues50.gap_90,Next431Gap50.S])
    (by norm_num [rowMass,Next431RowsValues50.row_90])

theorem bound_175_176_90 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (543/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 50 175 176 ≤ ((504862344040343771:ℝ)/100000000000000000000)+200290773959/w+90909623636788/w^2 := by
  have hg : 0 ≤ rowGap 90 := by norm_num [rowGap,Next431RowsValues50.gap_90,Next431Gap50.S]
  have hm := (Next361Tails.inputs_175_176).1
  have hc := (Next361Tails.inputs_175_176).2
  exact Next431Scaled50.row_window_bound_coeffs hlo hhi w hw hs (a:=175) (b:=176)
    (by omega) (by omega) 90 (by omega) hg ((2865154393837531:ℝ)/500000000000000000) 19358819
    ((504862344040343771:ℝ)/100000000000000000000) 200290773959 90909623636788 hm hc
    (by norm_num [rowGap,Next431RowsValues50.gap_90,Next431Gap50.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues50.row_90,Next431RowsValues50.gap_90,Next431Gap50.S])
    (by norm_num [rowMass,Next431RowsValues50.row_90])

theorem bound_176_177_87 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (543/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 50 176 177 ≤ ((20651779999064879:ℝ)/4000000000000000000)+169360627256/w+77745423948544/w^2 := by
  have hg : 0 ≤ rowGap 87 := by norm_num [rowGap,Next431RowsValues50.gap_87,Next431Gap50.S]
  have hm := (Next361Tails.inputs_176_177).1
  have hc := (Next361Tails.inputs_176_177).2
  exact Next431Scaled50.row_window_bound_coeffs hlo hhi w hw hs (a:=176) (b:=177)
    (by omega) (by omega) 87 (by omega) hg ((5696241389031961:ℝ)/1000000000000000000) 21806036
    ((20651779999064879:ℝ)/4000000000000000000) 169360627256 77745423948544 hm hc
    (by norm_num [rowGap,Next431RowsValues50.gap_87,Next431Gap50.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues50.row_87,Next431RowsValues50.gap_87,Next431Gap50.S])
    (by norm_num [rowMass,Next431RowsValues50.row_87])

theorem bound_177_178_87 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (543/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 50 177 178 ≤ ((102649706399947529:ℝ)/20000000000000000000)+191620859933/w+87577440721153/w^2 := by
  have hg : 0 ≤ rowGap 87 := by norm_num [rowGap,Next431RowsValues50.gap_87,Next431Gap50.S]
  have hm := (Next361Tails.inputs_177_178).1
  have hc := (Next361Tails.inputs_177_178).2
  exact Next431Scaled50.row_window_bound_coeffs hlo hhi w hw hs (a:=177) (b:=178)
    (by omega) (by omega) 87 (by omega) hg ((353914714732723:ℝ)/62500000000000000) 24563720
    ((102649706399947529:ℝ)/20000000000000000000) 191620859933 87577440721153 hm hc
    (by norm_num [rowGap,Next431RowsValues50.gap_87,Next431Gap50.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues50.row_87,Next431RowsValues50.gap_87,Next431Gap50.S])
    (by norm_num [rowMass,Next431RowsValues50.row_87])

theorem bound_178_179_87 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (543/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 50 178 179 ≤ ((408194666026009:ℝ)/80000000000000000)+216812291614/w+98657211373434/w^2 := by
  have hg : 0 ≤ rowGap 87 := by norm_num [rowGap,Next431RowsValues50.gap_87,Next431Gap50.S]
  have hm := (Next361Tails.inputs_178_179).1
  have hc := (Next361Tails.inputs_178_179).2
  exact Next431Scaled50.row_window_bound_coeffs hlo hhi w hw hs (a:=178) (b:=179)
    (by omega) (by omega) 87 (by omega) hg ((225179171142121:ℝ)/40000000000000000) 27671374
    ((408194666026009:ℝ)/80000000000000000) 216812291614 98657211373434 hm hc
    (by norm_num [rowGap,Next431RowsValues50.gap_87,Next431Gap50.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues50.row_87,Next431RowsValues50.gap_87,Next431Gap50.S])
    (by norm_num [rowMass,Next431RowsValues50.row_87])

theorem bound_179_180_84 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (543/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 50 179 180 ≤ ((522807305610346027:ℝ)/100000000000000000000)+182637717401/w+84036152474678/w^2 := by
  have hg : 0 ≤ rowGap 84 := by norm_num [rowGap,Next431RowsValues50.gap_84,Next431Gap50.S]
  have hm := (Next361Tails.inputs_179_180).1
  have hc := (Next361Tails.inputs_179_180).2
  exact Next431Scaled50.row_window_bound_coeffs hlo hhi w hw hs (a:=179) (b:=180)
    (by omega) (by omega) 84 (by omega) hg ((1119352475700941:ℝ)/200000000000000000) 31173533
    ((522807305610346027:ℝ)/100000000000000000000) 182637717401 84036152474678 hm hc
    (by norm_num [rowGap,Next431RowsValues50.gap_84,Next431Gap50.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues50.row_84,Next431RowsValues50.gap_84,Next431Gap50.S])
    (by norm_num [rowMass,Next431RowsValues50.row_84])

theorem bound_180_181_84 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (543/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 50 180 181 ≤ ((25989557946865181:ℝ)/5000000000000000000)+206668439910/w+94675980487114/w^2 := by
  have hg : 0 ≤ rowGap 84 := by norm_num [rowGap,Next431RowsValues50.gap_84,Next431Gap50.S]
  have hm := (Next361Tails.inputs_180_181).1
  have hc := (Next361Tails.inputs_180_181).2
  exact Next431Scaled50.row_window_bound_coeffs hlo hhi w hw hs (a:=180) (b:=181)
    (by omega) (by omega) 84 (by omega) hg ((5564473892772799:ℝ)/1000000000000000000) 35120418
    ((25989557946865181:ℝ)/5000000000000000000) 206668439910 94675980487114 hm hc
    (by norm_num [rowGap,Next431RowsValues50.gap_84,Next431Gap50.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues50.row_84,Next431RowsValues50.gap_84,Next431Gap50.S])
    (by norm_num [rowMass,Next431RowsValues50.row_84])

theorem bound_181_182_84 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (543/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 50 181 182 ≤ ((64601758267496031:ℝ)/12500000000000000000)+233866212180/w+106667337863385/w^2 := by
  have hg : 0 ≤ rowGap 84 := by norm_num [rowGap,Next431RowsValues50.gap_84,Next431Gap50.S]
  have hm := (Next431Tails.inputs_181_182).1
  have hc := (Next431Tails.inputs_181_182).2
  exact Next431Scaled50.row_window_bound_coeffs hlo hhi w hw hs (a:=181) (b:=182)
    (by omega) (by omega) 84 (by omega) hg ((5532603487010217:ℝ)/1000000000000000000) 39568658
    ((64601758267496031:ℝ)/12500000000000000000) 233866212180 106667337863385 hm hc
    (by norm_num [rowGap,Next431RowsValues50.gap_84,Next431Gap50.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues50.row_84,Next431RowsValues50.gap_84,Next431Gap50.S])
    (by norm_num [rowMass,Next431RowsValues50.row_84])

theorem bound_182_183_81 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (543/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 50 182 183 ≤ ((133159387755856243:ℝ)/25000000000000000000)+188635794105/w+87394055133803/w^2 := by
  have hg : 0 ≤ rowGap 81 := by norm_num [rowGap,Next431RowsValues50.gap_81,Next431Gap50.S]
  have hm := (Next431Tails.inputs_182_183).1
  have hc := (Next431Tails.inputs_182_183).2
  exact Next431Scaled50.row_window_bound_coeffs hlo hhi w hw hs (a:=182) (b:=183)
    (by omega) (by omega) 81 (by omega) hg ((5501141663926959:ℝ)/1000000000000000000) 44582104
    ((133159387755856243:ℝ)/25000000000000000000) 188635794105 87394055133803 hm hc
    (by norm_num [rowGap,Next431RowsValues50.gap_81,Next431Gap50.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues50.row_81,Next431RowsValues50.gap_81,Next431Gap50.S])
    (by norm_num [rowMass,Next431RowsValues50.row_81])

theorem bound_183_184_81 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (543/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 50 183 184 ≤ ((21185197715264371:ℝ)/4000000000000000000)+213482563196/w+98471009168863/w^2 := by
  have hg : 0 ≤ rowGap 81 := by norm_num [rowGap,Next431RowsValues50.gap_81,Next431Gap50.S]
  have hm := (Next431Tails.inputs_183_184).1
  have hc := (Next431Tails.inputs_183_184).2
  exact Next431Scaled50.row_window_bound_coeffs hlo hhi w hw hs (a:=183) (b:=184)
    (by omega) (by omega) 81 (by omega) hg ((5470078742385063:ℝ)/1000000000000000000) 50232762
    ((21185197715264371:ℝ)/4000000000000000000) 213482563196 98471009168863 hm hc
    (by norm_num [rowGap,Next431RowsValues50.gap_81,Next431Gap50.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues50.row_81,Next431RowsValues50.gap_81,Next431Gap50.S])
    (by norm_num [rowMass,Next431RowsValues50.row_81])

theorem bound_184_185_81 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (543/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 50 184 185 ≤ ((526660064573099571:ℝ)/100000000000000000000)+241606862605/w+110956262326297/w^2 := by
  have hg : 0 ≤ rowGap 81 := by norm_num [rowGap,Next431RowsValues50.gap_81,Next431Gap50.S]
  have hm := (Next431Tails.inputs_184_185).1
  have hc := (Next431Tails.inputs_184_185).2
  exact Next431Scaled50.row_window_bound_coeffs hlo hhi w hw hs (a:=184) (b:=185)
    (by omega) (by omega) 81 (by omega) hg ((1359851374721289:ℝ)/250000000000000000) 56601832
    ((526660064573099571:ℝ)/100000000000000000000) 241606862605 110956262326297 hm hc
    (by norm_num [rowGap,Next431RowsValues50.gap_81,Next431Gap50.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues50.row_81,Next431RowsValues50.gap_81,Next431Gap50.S])
    (by norm_num [rowMass,Next431RowsValues50.row_81])
end
end Section4.Next431Rows50
