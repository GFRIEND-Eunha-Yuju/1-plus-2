import Section4.Next431RowsValues54
import Section4.Next431Rows54_08
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
namespace Section4.Next431Rows54
open scoped BigOperators Classical
open PlainMiddleWindows PlainPsiWindowRational
open PlainFoldTableCertificate
open OrdinaryLowerParametric OrdinaryLowerNumerical
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section
open Next431MiddleSource54 Next431MiddleNumeric54

theorem bound_170_171_117 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 170 171 ≤ ((88820915008030111:ℝ)/20000000000000000000)+2024466233844/w+1165237581401245/w^2 := by
  have hg : 0 ≤ rowGap 117 := by norm_num [rowGap,Next431RowsValues54.gap_117,Next431Gap54.S]
  have hm := Extension278Tail171.inputs_170_171.1
  have hc := Extension278Tail171.inputs_170_171.2
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=170) (b:=171)
    (by omega) (by omega) 117 (by omega) hg ((184624933783681:ℝ)/31250000000000000) 10683130
    ((88820915008030111:ℝ)/20000000000000000000) 2024466233844 1165237581401245 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_117,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_117,Next431RowsValues54.gap_117,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_117])

theorem bound_171_172_114 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 171 172 ≤ ((45436028993294977:ℝ)/10000000000000000000)+1549121847052/w+899771456129279/w^2 := by
  have hg : 0 ≤ rowGap 114 := by norm_num [rowGap,Next431RowsValues54.gap_114,Next431Gap54.S]
  have hm := (Next321Tails.inputs_171_172).1
  have hc := (Next321Tails.inputs_171_172).2
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=171) (b:=172)
    (by omega) (by omega) 114 (by omega) hg ((2935718066085963:ℝ)/500000000000000000) 12030726
    ((45436028993294977:ℝ)/10000000000000000000) 1549121847052 899771456129279 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_114,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_114,Next431RowsValues54.gap_114,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_114])

theorem bound_171_172_117 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 171 172 ≤ ((441356226058413587:ℝ)/100000000000000000000)+2288961848473/w+1312223483823661/w^2 := by
  have hg : 0 ≤ rowGap 117 := by norm_num [rowGap,Next431RowsValues54.gap_117,Next431Gap54.S]
  have hm := (Next321Tails.inputs_171_172).1
  have hc := (Next321Tails.inputs_171_172).2
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=171) (b:=172)
    (by omega) (by omega) 117 (by omega) hg ((2935718066085963:ℝ)/500000000000000000) 12030726
    ((441356226058413587:ℝ)/100000000000000000000) 2288961848473 1312223483823661 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_117,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_117,Next431RowsValues54.gap_117,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_117])

theorem bound_172_173_114 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 172 173 ≤ ((225785814558256417:ℝ)/50000000000000000000)+1751663582007/w+1013321819539021/w^2 := by
  have hg : 0 ≤ rowGap 114 := by norm_num [rowGap,Next431RowsValues54.gap_114,Next431Gap54.S]
  have hm := (Next321Tails.inputs_172_173).1
  have hc := (Next321Tails.inputs_172_173).2
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=172) (b:=173)
    (by omega) (by omega) 114 (by omega) hg ((1458849968958389:ℝ)/250000000000000000) 13548993
    ((225785814558256417:ℝ)/50000000000000000000) 1751663582007 1013321819539021 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_114,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_114,Next431RowsValues54.gap_114,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_114])

theorem bound_172_173_116 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 172 173 ≤ ((220110576230958139:ℝ)/50000000000000000000)+2470384000438/w+1414841293674560/w^2 := by
  have hg : 0 ≤ rowGap 116 := by norm_num [rowGap,Next431RowsValues54.gap_116,Next431Gap54.S]
  have hm := (Next321Tails.inputs_172_173).1
  have hc := (Next321Tails.inputs_172_173).2
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=172) (b:=173)
    (by omega) (by omega) 116 (by omega) hg ((1458849968958389:ℝ)/250000000000000000) 13548993
    ((220110576230958139:ℝ)/50000000000000000000) 2470384000438 1414841293674560 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_116,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_116,Next431RowsValues54.gap_116,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_116])

theorem bound_173_174_111 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 173 174 ≤ ((114587824209301981:ℝ)/25000000000000000000)+1512693323243/w+881225901682863/w^2 := by
  have hg : 0 ≤ rowGap 111 := by norm_num [rowGap,Next431RowsValues54.gap_111,Next431Gap54.S]
  have hm := (Next321Tails.inputs_173_174).1
  have hc := (Next321Tails.inputs_173_174).2
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=173) (b:=174)
    (by omega) (by omega) 111 (by omega) hg ((2899937852049741:ℝ)/500000000000000000) 15259613
    ((114587824209301981:ℝ)/25000000000000000000) 1512693323243 881225901682863 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_111,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_111,Next431RowsValues54.gap_111,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_111])

theorem bound_173_174_114 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 173 174 ≤ ((14025706121807153:ℝ)/3125000000000000000)+1980752070985/w+1141258159231560/w^2 := by
  have hg : 0 ≤ rowGap 114 := by norm_num [rowGap,Next431RowsValues54.gap_114,Next431Gap54.S]
  have hm := (Next321Tails.inputs_173_174).1
  have hc := (Next321Tails.inputs_173_174).2
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=173) (b:=174)
    (by omega) (by omega) 114 (by omega) hg ((2899937852049741:ℝ)/500000000000000000) 15259613
    ((14025706121807153:ℝ)/3125000000000000000) 1980752070985 1141258159231560 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_114,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_114,Next431RowsValues54.gap_114,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_114])

theorem bound_174_175_111 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 174 175 ≤ ((455583261785179369:ℝ)/100000000000000000000)+1710657061924/w+992532406629836/w^2 := by
  have hg : 0 ≤ rowGap 111 := by norm_num [rowGap,Next431RowsValues54.gap_111,Next431Gap54.S]
  have hm := (Next321Tails.inputs_174_175).1
  have hc := (Next321Tails.inputs_174_175).2
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=174) (b:=175)
    (by omega) (by omega) 111 (by omega) hg ((5764849602161653:ℝ)/1000000000000000000) 17187035
    ((455583261785179369:ℝ)/100000000000000000000) 1710657061924 992532406629836 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_111,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_111,Next431RowsValues54.gap_111,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_111])

theorem bound_174_175_114 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 174 175 ≤ ((446112105742874923:ℝ)/100000000000000000000)+2239873596498/w+1285409002623356/w^2 := by
  have hg : 0 ≤ rowGap 114 := by norm_num [rowGap,Next431RowsValues54.gap_114,Next431Gap54.S]
  have hm := (Next321Tails.inputs_174_175).1
  have hc := (Next321Tails.inputs_174_175).2
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=174) (b:=175)
    (by omega) (by omega) 114 (by omega) hg ((5764849602161653:ℝ)/1000000000000000000) 17187035
    ((446112105742874923:ℝ)/100000000000000000000) 2239873596498 1285409002623356 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_114,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_114,Next431RowsValues54.gap_114,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_114])

theorem bound_175_176_111 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 175 176 ≤ ((2264267889613607:ℝ)/500000000000000000)+1934587667090/w+1117950548863221/w^2 := by
  have hg : 0 ≤ rowGap 111 := by norm_num [rowGap,Next431RowsValues54.gap_111,Next431Gap54.S]
  have hm := (Next361Tails.inputs_175_176).1
  have hc := (Next361Tails.inputs_175_176).2
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=175) (b:=176)
    (by omega) (by omega) 111 (by omega) hg ((2865154393837531:ℝ)/500000000000000000) 19358819
    ((2264267889613607:ℝ)/500000000000000000) 1934587667090 1117950548863221 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_111,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_111,Next431RowsValues54.gap_111,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_111])

theorem bound_175_176_114 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 175 176 ≤ ((443439169491613633:ℝ)/100000000000000000000)+2532972337386/w+1447835547129338/w^2 := by
  have hg : 0 ≤ rowGap 114 := by norm_num [rowGap,Next431RowsValues54.gap_114,Next431Gap54.S]
  have hm := (Next361Tails.inputs_175_176).1
  have hc := (Next361Tails.inputs_175_176).2
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=175) (b:=176)
    (by omega) (by omega) 114 (by omega) hg ((2865154393837531:ℝ)/500000000000000000) 19358819
    ((443439169491613633:ℝ)/100000000000000000000) 2532972337386 1447835547129338 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_114,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_114,Next431RowsValues54.gap_114,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_114])

theorem bound_176_177_108 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 176 177 ≤ ((115077184705637957:ℝ)/25000000000000000000)+1656019852597/w+963740171754928/w^2 := by
  have hg : 0 ≤ rowGap 108 := by norm_num [rowGap,Next431RowsValues54.gap_108,Next431Gap54.S]
  have hm := (Next361Tails.inputs_176_177).1
  have hc := (Next361Tails.inputs_176_177).2
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=176) (b:=177)
    (by omega) (by omega) 108 (by omega) hg ((5696241389031961:ℝ)/1000000000000000000) 21806036
    ((115077184705637957:ℝ)/25000000000000000000) 1656019852597 963740171754928 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_108,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_108,Next431RowsValues54.gap_108,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_108])

theorem bound_176_177_111 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 176 177 ≤ ((225080653531518767:ℝ)/50000000000000000000)+2187896828478/w+1259274644529253/w^2 := by
  have hg : 0 ≤ rowGap 111 := by norm_num [rowGap,Next431RowsValues54.gap_111,Next431Gap54.S]
  have hm := (Next361Tails.inputs_176_177).1
  have hc := (Next361Tails.inputs_176_177).2
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=176) (b:=177)
    (by omega) (by omega) 111 (by omega) hg ((5696241389031961:ℝ)/1000000000000000000) 21806036
    ((225080653531518767:ℝ)/50000000000000000000) 2187896828478 1259274644529253 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_111,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_111,Next431RowsValues54.gap_111,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_111])

theorem bound_177_178_108 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 177 178 ≤ ((228796534224190837:ℝ)/50000000000000000000)+1872988485155/w+1085618850291725/w^2 := by
  have hg : 0 ≤ rowGap 108 := by norm_num [rowGap,Next431RowsValues54.gap_108,Next431Gap54.S]
  have hm := (Next361Tails.inputs_177_178).1
  have hc := (Next361Tails.inputs_177_178).2
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=177) (b:=178)
    (by omega) (by omega) 108 (by omega) hg ((353914714732723:ℝ)/62500000000000000) 24563720
    ((228796534224190837:ℝ)/50000000000000000000) 1872988485155 1085618850291725 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_108,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_108,Next431RowsValues54.gap_108,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_108])

theorem bound_177_178_111 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 177 178 ≤ ((447505503203402203:ℝ)/100000000000000000000)+2474445328618/w+1418527868674348/w^2 := by
  have hg : 0 ≤ rowGap 111 := by norm_num [rowGap,Next431RowsValues54.gap_111,Next431Gap54.S]
  have hm := (Next361Tails.inputs_177_178).1
  have hc := (Next361Tails.inputs_177_178).2
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=177) (b:=178)
    (by omega) (by omega) 111 (by omega) hg ((353914714732723:ℝ)/62500000000000000) 24563720
    ((447505503203402203:ℝ)/100000000000000000000) 2474445328618 1418527868674348 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_111,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_111,Next431RowsValues54.gap_111,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_111])
end
end Section4.Next431Rows54
