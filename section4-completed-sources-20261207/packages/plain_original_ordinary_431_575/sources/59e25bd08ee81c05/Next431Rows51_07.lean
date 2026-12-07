import Section4.Next431RowsValues51
import Section4.Next431Rows51_06
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
namespace Section4.Next431Rows51
open scoped BigOperators Classical
open PlainMiddleWindows PlainPsiWindowRational
open PlainFoldTableCertificate
open OrdinaryLowerParametric OrdinaryLowerNumerical
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section
open Next431MiddleSource51 Next431MiddleNumeric51

theorem bound_172_173_96 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1107/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 51 172 173 ≤ ((492490110633436923:ℝ)/100000000000000000000)+278594628373/w+133766694891351/w^2 := by
  have hg : 0 ≤ rowGap 96 := by norm_num [rowGap,Next431RowsValues51.gap_96,Next431Gap51.S]
  have hm := (Next321Tails.inputs_172_173).1
  have hc := (Next321Tails.inputs_172_173).2
  exact Next431Scaled51.row_window_bound_coeffs hlo hhi w hw hs (a:=172) (b:=173)
    (by omega) (by omega) 96 (by omega) hg ((1458849968958389:ℝ)/250000000000000000) 13548993
    ((492490110633436923:ℝ)/100000000000000000000) 278594628373 133766694891351 hm hc
    (by norm_num [rowGap,Next431RowsValues51.gap_96,Next431Gap51.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues51.row_96,Next431RowsValues51.gap_96,Next431Gap51.S])
    (by norm_num [rowMass,Next431RowsValues51.row_96])

theorem bound_172_173_99 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1107/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 51 172 173 ≤ ((6022768179724949:ℝ)/1250000000000000000)+358767213657/w+169998989499524/w^2 := by
  have hg : 0 ≤ rowGap 99 := by norm_num [rowGap,Next431RowsValues51.gap_99,Next431Gap51.S]
  have hm := (Next321Tails.inputs_172_173).1
  have hc := (Next321Tails.inputs_172_173).2
  exact Next431Scaled51.row_window_bound_coeffs hlo hhi w hw hs (a:=172) (b:=173)
    (by omega) (by omega) 99 (by omega) hg ((1458849968958389:ℝ)/250000000000000000) 13548993
    ((6022768179724949:ℝ)/1250000000000000000) 358767213657 169998989499524 hm hc
    (by norm_num [rowGap,Next431RowsValues51.gap_99,Next431Gap51.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues51.row_99,Next431RowsValues51.gap_99,Next431Gap51.S])
    (by norm_num [rowMass,Next431RowsValues51.row_99])

theorem bound_173_174_96 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1107/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 51 173 174 ≤ ((489491977919356861:ℝ)/100000000000000000000)+315123516856/w+150655328874337/w^2 := by
  have hg : 0 ≤ rowGap 96 := by norm_num [rowGap,Next431RowsValues51.gap_96,Next431Gap51.S]
  have hm := (Next321Tails.inputs_173_174).1
  have hc := (Next321Tails.inputs_173_174).2
  exact Next431Scaled51.row_window_bound_coeffs hlo hhi w hw hs (a:=173) (b:=174)
    (by omega) (by omega) 96 (by omega) hg ((2899937852049741:ℝ)/500000000000000000) 15259613
    ((489491977919356861:ℝ)/100000000000000000000) 315123516856 150655328874337 hm hc
    (by norm_num [rowGap,Next431RowsValues51.gap_96,Next431Gap51.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues51.row_96,Next431RowsValues51.gap_96,Next431Gap51.S])
    (by norm_num [rowMass,Next431RowsValues51.row_96])

theorem bound_173_174_98 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1107/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 51 173 174 ≤ ((60099003038822811:ℝ)/12500000000000000000)+387393623187/w+183494061580013/w^2 := by
  have hg : 0 ≤ rowGap 98 := by norm_num [rowGap,Next431RowsValues51.gap_98,Next431Gap51.S]
  have hm := (Next321Tails.inputs_173_174).1
  have hc := (Next321Tails.inputs_173_174).2
  exact Next431Scaled51.row_window_bound_coeffs hlo hhi w hw hs (a:=173) (b:=174)
    (by omega) (by omega) 98 (by omega) hg ((2899937852049741:ℝ)/500000000000000000) 15259613
    ((60099003038822811:ℝ)/12500000000000000000) 387393623187 183494061580013 hm hc
    (by norm_num [rowGap,Next431RowsValues51.gap_98,Next431Gap51.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues51.row_98,Next431RowsValues51.gap_98,Next431Gap51.S])
    (by norm_num [rowMass,Next431RowsValues51.row_98])

theorem bound_174_175_93 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1107/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 51 174 175 ≤ ((50365297855814727:ℝ)/10000000000000000000)+238245254281/w+115253375962881/w^2 := by
  have hg : 0 ≤ rowGap 93 := by norm_num [rowGap,Next431RowsValues51.gap_93,Next431Gap51.S]
  have hm := (Next321Tails.inputs_174_175).1
  have hc := (Next321Tails.inputs_174_175).2
  exact Next431Scaled51.row_window_bound_coeffs hlo hhi w hw hs (a:=174) (b:=175)
    (by omega) (by omega) 93 (by omega) hg ((5764849602161653:ℝ)/1000000000000000000) 17187035
    ((50365297855814727:ℝ)/10000000000000000000) 238245254281 115253375962881 hm hc
    (by norm_num [rowGap,Next431RowsValues51.gap_93,Next431Gap51.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues51.row_93,Next431RowsValues51.gap_93,Next431Gap51.S])
    (by norm_num [rowMass,Next431RowsValues51.row_93])

theorem bound_174_175_96 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1107/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 51 174 175 ≤ ((48653588079054521:ℝ)/10000000000000000000)+356452611262/w+169684408792002/w^2 := by
  have hg : 0 ≤ rowGap 96 := by norm_num [rowGap,Next431RowsValues51.gap_96,Next431Gap51.S]
  have hm := (Next321Tails.inputs_174_175).1
  have hc := (Next321Tails.inputs_174_175).2
  exact Next431Scaled51.row_window_bound_coeffs hlo hhi w hw hs (a:=174) (b:=175)
    (by omega) (by omega) 96 (by omega) hg ((5764849602161653:ℝ)/1000000000000000000) 17187035
    ((48653588079054521:ℝ)/10000000000000000000) 356452611262 169684408792002 hm hc
    (by norm_num [rowGap,Next431RowsValues51.gap_96,Next431Gap51.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues51.row_96,Next431RowsValues51.gap_96,Next431Gap51.S])
    (by norm_num [rowMass,Next431RowsValues51.row_96])

theorem bound_175_176_93 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1107/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 51 175 176 ≤ ((100127055799973381:ℝ)/20000000000000000000)+269515338289/w+129816995450604/w^2 := by
  have hg : 0 ≤ rowGap 93 := by norm_num [rowGap,Next431RowsValues51.gap_93,Next431Gap51.S]
  have hm := (Next361Tails.inputs_175_176).1
  have hc := (Next361Tails.inputs_175_176).2
  exact Next431Scaled51.row_window_bound_coeffs hlo hhi w hw hs (a:=175) (b:=176)
    (by omega) (by omega) 93 (by omega) hg ((2865154393837531:ℝ)/500000000000000000) 19358819
    ((100127055799973381:ℝ)/20000000000000000000) 269515338289 129816995450604 hm hc
    (by norm_num [rowGap,Next431RowsValues51.gap_93,Next431Gap51.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues51.row_93,Next431RowsValues51.gap_93,Next431Gap51.S])
    (by norm_num [rowMass,Next431RowsValues51.row_93])

theorem bound_175_176_96 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1107/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 51 175 176 ≤ ((241810370227860531:ℝ)/50000000000000000000)+403213700595/w+191126029412657/w^2 := by
  have hg : 0 ≤ rowGap 96 := by norm_num [rowGap,Next431RowsValues51.gap_96,Next431Gap51.S]
  have hm := (Next361Tails.inputs_175_176).1
  have hc := (Next361Tails.inputs_175_176).2
  exact Next431Scaled51.row_window_bound_coeffs hlo hhi w hw hs (a:=175) (b:=176)
    (by omega) (by omega) 96 (by omega) hg ((2865154393837531:ℝ)/500000000000000000) 19358819
    ((241810370227860531:ℝ)/50000000000000000000) 403213700595 191126029412657 hm hc
    (by norm_num [rowGap,Next431RowsValues51.gap_96,Next431Gap51.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues51.row_96,Next431RowsValues51.gap_96,Next431Gap51.S])
    (by norm_num [rowMass,Next431RowsValues51.row_96])

theorem bound_176_177_93 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1107/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 51 176 177 ≤ ((497658939982819211:ℝ)/100000000000000000000)+304897993822/w+146227622470550/w^2 := by
  have hg : 0 ≤ rowGap 93 := by norm_num [rowGap,Next431RowsValues51.gap_93,Next431Gap51.S]
  have hm := (Next361Tails.inputs_176_177).1
  have hc := (Next361Tails.inputs_176_177).2
  exact Next431Scaled51.row_window_bound_coeffs hlo hhi w hw hs (a:=176) (b:=177)
    (by omega) (by omega) 93 (by omega) hg ((5696241389031961:ℝ)/1000000000000000000) 21806036
    ((497658939982819211:ℝ)/100000000000000000000) 304897993822 146227622470550 hm hc
    (by norm_num [rowGap,Next431RowsValues51.gap_93,Next431Gap51.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues51.row_93,Next431RowsValues51.gap_93,Next431Gap51.S])
    (by norm_num [rowMass,Next431RowsValues51.row_93])

theorem bound_177_178_90 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1107/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 51 177 178 ≤ ((126791573238638009:ℝ)/25000000000000000000)+260596973916/w+126279130781628/w^2 := by
  have hg : 0 ≤ rowGap 90 := by norm_num [rowGap,Next431RowsValues51.gap_90,Next431Gap51.S]
  have hm := (Next361Tails.inputs_177_178).1
  have hc := (Next361Tails.inputs_177_178).2
  exact Next431Scaled51.row_window_bound_coeffs hlo hhi w hw hs (a:=177) (b:=178)
    (by omega) (by omega) 90 (by omega) hg ((353914714732723:ℝ)/62500000000000000) 24563720
    ((126791573238638009:ℝ)/25000000000000000000) 260596973916 126279130781628 hm hc
    (by norm_num [rowGap,Next431RowsValues51.gap_90,Next431Gap51.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues51.row_90,Next431RowsValues51.gap_90,Next431Gap51.S])
    (by norm_num [rowMass,Next431RowsValues51.row_90])

theorem bound_177_178_93 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1107/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 51 177 178 ≤ ((12368072892229781:ℝ)/2500000000000000000)+344934910059/w+164720189154612/w^2 := by
  have hg : 0 ≤ rowGap 93 := by norm_num [rowGap,Next431RowsValues51.gap_93,Next431Gap51.S]
  have hm := (Next361Tails.inputs_177_178).1
  have hc := (Next361Tails.inputs_177_178).2
  exact Next431Scaled51.row_window_bound_coeffs hlo hhi w hw hs (a:=177) (b:=178)
    (by omega) (by omega) 93 (by omega) hg ((353914714732723:ℝ)/62500000000000000) 24563720
    ((12368072892229781:ℝ)/2500000000000000000) 344934910059 164720189154612 hm hc
    (by norm_num [rowGap,Next431RowsValues51.gap_93,Next431Gap51.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues51.row_93,Next431RowsValues51.gap_93,Next431Gap51.S])
    (by norm_num [rowMass,Next431RowsValues51.row_93])

theorem bound_178_179_90 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1107/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 51 178 179 ≤ ((3939036769760533:ℝ)/781250000000000000)+294839981629/w+142255206306428/w^2 := by
  have hg : 0 ≤ rowGap 90 := by norm_num [rowGap,Next431RowsValues51.gap_90,Next431Gap51.S]
  have hm := (Next361Tails.inputs_178_179).1
  have hc := (Next361Tails.inputs_178_179).2
  exact Next431Scaled51.row_window_bound_coeffs hlo hhi w hw hs (a:=178) (b:=179)
    (by omega) (by omega) 90 (by omega) hg ((225179171142121:ℝ)/40000000000000000) 27671374
    ((3939036769760533:ℝ)/781250000000000000) 294839981629 142255206306428 hm hc
    (by norm_num [rowGap,Next431RowsValues51.gap_90,Next431Gap51.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues51.row_90,Next431RowsValues51.gap_90,Next431Gap51.S])
    (by norm_num [rowMass,Next431RowsValues51.row_90])

theorem bound_178_179_93 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1107/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 51 178 179 ≤ ((245913094186485239:ℝ)/50000000000000000000)+390239234089/w+185559595999630/w^2 := by
  have hg : 0 ≤ rowGap 93 := by norm_num [rowGap,Next431RowsValues51.gap_93,Next431Gap51.S]
  have hm := (Next361Tails.inputs_178_179).1
  have hc := (Next361Tails.inputs_178_179).2
  exact Next431Scaled51.row_window_bound_coeffs hlo hhi w hw hs (a:=178) (b:=179)
    (by omega) (by omega) 93 (by omega) hg ((225179171142121:ℝ)/40000000000000000) 27671374
    ((245913094186485239:ℝ)/50000000000000000000) 390239234089 185559595999630 hm hc
    (by norm_num [rowGap,Next431RowsValues51.gap_93,Next431Gap51.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues51.row_93,Next431RowsValues51.gap_93,Next431Gap51.S])
    (by norm_num [rowMass,Next431RowsValues51.row_93])

theorem bound_179_180_90 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1107/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 51 179 180 ≤ ((125316615393722247:ℝ)/25000000000000000000)+333590743040/w+160259384597788/w^2 := by
  have hg : 0 ≤ rowGap 90 := by norm_num [rowGap,Next431RowsValues51.gap_90,Next431Gap51.S]
  have hm := (Next361Tails.inputs_179_180).1
  have hc := (Next361Tails.inputs_179_180).2
  exact Next431Scaled51.row_window_bound_coeffs hlo hhi w hw hs (a:=179) (b:=180)
    (by omega) (by omega) 90 (by omega) hg ((1119352475700941:ℝ)/200000000000000000) 31173533
    ((125316615393722247:ℝ)/25000000000000000000) 333590743040 160259384597788 hm hc
    (by norm_num [rowGap,Next431RowsValues51.gap_90,Next431Gap51.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues51.row_90,Next431RowsValues51.gap_90,Next431Gap51.S])
    (by norm_num [rowMass,Next431RowsValues51.row_90])

theorem bound_180_181_90 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1107/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 51 180 181 ≤ ((12459364674247999:ℝ)/2500000000000000000)+377443472362/w+180549845777733/w^2 := by
  have hg : 0 ≤ rowGap 90 := by norm_num [rowGap,Next431RowsValues51.gap_90,Next431Gap51.S]
  have hm := (Next361Tails.inputs_180_181).1
  have hc := (Next361Tails.inputs_180_181).2
  exact Next431Scaled51.row_window_bound_coeffs hlo hhi w hw hs (a:=180) (b:=181)
    (by omega) (by omega) 90 (by omega) hg ((5564473892772799:ℝ)/1000000000000000000) 35120418
    ((12459364674247999:ℝ)/2500000000000000000) 377443472362 180549845777733 hm hc
    (by norm_num [rowGap,Next431RowsValues51.gap_90,Next431Gap51.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues51.row_90,Next431RowsValues51.gap_90,Next431Gap51.S])
    (by norm_num [rowMass,Next431RowsValues51.row_90])
end
end Section4.Next431Rows51
