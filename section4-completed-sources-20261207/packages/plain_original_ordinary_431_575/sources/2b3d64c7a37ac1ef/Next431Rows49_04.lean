import Section4.Next431RowsValues49
import Section4.Next431Rows49_03
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
namespace Section4.Next431Rows49
open scoped BigOperators Classical
open PlainMiddleWindows PlainPsiWindowRational
open PlainFoldTableCertificate
open OrdinaryLowerParametric OrdinaryLowerNumerical
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section
open Next431MiddleSource49 Next431MiddleNumeric49

theorem bound_169_170_90 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (133/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 49 169 170 ≤ ((514055854151976597:ℝ)/100000000000000000000)+93809357694/w+40428510102082/w^2 := by
  have hg : 0 ≤ rowGap 90 := by norm_num [rowGap,Next431RowsValues49.gap_90,Next431Gap49.S]
  have hm := PlainTop45Tails.inputs_169_170.1
  have hc := PlainTop45Tails.inputs_169_170.2
  exact Next431Scaled49.row_window_bound_coeffs hlo hhi w hw hs (a:=169) (b:=170)
    (by omega) (by omega) 90 (by omega) hg ((1486274721766031:ℝ)/250000000000000000) 9486972
    ((514055854151976597:ℝ)/100000000000000000000) 93809357694 40428510102082 hm hc
    (by norm_num [rowGap,Next431RowsValues49.gap_90,Next431Gap49.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues49.row_90,Next431RowsValues49.gap_90,Next431Gap49.S])
    (by norm_num [rowMass,Next431RowsValues49.row_90])

theorem bound_170_171_90 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (133/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 49 170 171 ≤ ((510847835297370153:ℝ)/100000000000000000000)+106112110019/w+45525909544884/w^2 := by
  have hg : 0 ≤ rowGap 90 := by norm_num [rowGap,Next431RowsValues49.gap_90,Next431Gap49.S]
  have hm := Extension278Tail171.inputs_170_171.1
  have hc := Extension278Tail171.inputs_170_171.2
  exact Next431Scaled49.row_window_bound_coeffs hlo hhi w hw hs (a:=170) (b:=171)
    (by omega) (by omega) 90 (by omega) hg ((184624933783681:ℝ)/31250000000000000) 10683130
    ((510847835297370153:ℝ)/100000000000000000000) 106112110019 45525909544884 hm hc
    (by norm_num [rowGap,Next431RowsValues49.gap_90,Next431Gap49.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues49.row_90,Next431RowsValues49.gap_90,Next431Gap49.S])
    (by norm_num [rowMass,Next431RowsValues49.row_90])

theorem bound_171_172_87 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (133/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 49 171 172 ≤ ((104457782457933159:ℝ)/20000000000000000000)+89686979244/w+38919848760813/w^2 := by
  have hg : 0 ≤ rowGap 87 := by norm_num [rowGap,Next431RowsValues49.gap_87,Next431Gap49.S]
  have hm := (Next321Tails.inputs_171_172).1
  have hc := (Next321Tails.inputs_171_172).2
  exact Next431Scaled49.row_window_bound_coeffs hlo hhi w hw hs (a:=171) (b:=172)
    (by omega) (by omega) 87 (by omega) hg ((2935718066085963:ℝ)/500000000000000000) 12030726
    ((104457782457933159:ℝ)/20000000000000000000) 89686979244 38919848760813 hm hc
    (by norm_num [rowGap,Next431RowsValues49.gap_87,Next431Gap49.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues49.row_87,Next431RowsValues49.gap_87,Next431Gap49.S])
    (by norm_num [rowMass,Next431RowsValues49.row_87])

theorem bound_172_173_87 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (133/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 49 172 173 ≤ ((51908333588514199:ℝ)/10000000000000000000)+101461335528/w+43831499314449/w^2 := by
  have hg : 0 ≤ rowGap 87 := by norm_num [rowGap,Next431RowsValues49.gap_87,Next431Gap49.S]
  have hm := (Next321Tails.inputs_172_173).1
  have hc := (Next321Tails.inputs_172_173).2
  exact Next431Scaled49.row_window_bound_coeffs hlo hhi w hw hs (a:=172) (b:=173)
    (by omega) (by omega) 87 (by omega) hg ((1458849968958389:ℝ)/250000000000000000) 13548993
    ((51908333588514199:ℝ)/10000000000000000000) 101461335528 43831499314449 hm hc
    (by norm_num [rowGap,Next431RowsValues49.gap_87,Next431Gap49.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues49.row_87,Next431RowsValues49.gap_87,Next431Gap49.S])
    (by norm_num [rowMass,Next431RowsValues49.row_87])

theorem bound_173_174_87 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (133/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 49 173 174 ≤ ((515923311557649653:ℝ)/100000000000000000000)+114784778652/w+49365419020310/w^2 := by
  have hg : 0 ≤ rowGap 87 := by norm_num [rowGap,Next431RowsValues49.gap_87,Next431Gap49.S]
  have hm := (Next321Tails.inputs_173_174).1
  have hc := (Next321Tails.inputs_173_174).2
  exact Next431Scaled49.row_window_bound_coeffs hlo hhi w hw hs (a:=173) (b:=174)
    (by omega) (by omega) 87 (by omega) hg ((2899937852049741:ℝ)/500000000000000000) 15259613
    ((515923311557649653:ℝ)/100000000000000000000) 114784778652 49365419020310 hm hc
    (by norm_num [rowGap,Next431RowsValues49.gap_87,Next431Gap49.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues49.row_87,Next431RowsValues49.gap_87,Next431Gap49.S])
    (by norm_num [rowMass,Next431RowsValues49.row_87])

theorem bound_174_175_84 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (133/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 49 174 175 ≤ ((16515862123485611:ℝ)/3125000000000000000)+96654487242/w+42033745171967/w^2 := by
  have hg : 0 ≤ rowGap 84 := by norm_num [rowGap,Next431RowsValues49.gap_84,Next431Gap49.S]
  have hm := (Next321Tails.inputs_174_175).1
  have hc := (Next321Tails.inputs_174_175).2
  exact Next431Scaled49.row_window_bound_coeffs hlo hhi w hw hs (a:=174) (b:=175)
    (by omega) (by omega) 84 (by omega) hg ((5764849602161653:ℝ)/1000000000000000000) 17187035
    ((16515862123485611:ℝ)/3125000000000000000) 96654487242 42033745171967 hm hc
    (by norm_num [rowGap,Next431RowsValues49.gap_84,Next431Gap49.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues49.row_84,Next431RowsValues49.gap_84,Next431Gap49.S])
    (by norm_num [rowMass,Next431RowsValues49.row_84])

theorem bound_175_176_84 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (133/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 49 175 176 ≤ ((131335242226269569:ℝ)/25000000000000000000)+109358590716/w+47345203211387/w^2 := by
  have hg : 0 ≤ rowGap 84 := by norm_num [rowGap,Next431RowsValues49.gap_84,Next431Gap49.S]
  have hm := (Next361Tails.inputs_175_176).1
  have hc := (Next361Tails.inputs_175_176).2
  exact Next431Scaled49.row_window_bound_coeffs hlo hhi w hw hs (a:=175) (b:=176)
    (by omega) (by omega) 84 (by omega) hg ((2865154393837531:ℝ)/500000000000000000) 19358819
    ((131335242226269569:ℝ)/25000000000000000000) 109358590716 47345203211387 hm hc
    (by norm_num [rowGap,Next431RowsValues49.gap_84,Next431Gap49.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues49.row_84,Next431RowsValues49.gap_84,Next431Gap49.S])
    (by norm_num [rowMass,Next431RowsValues49.row_84])

theorem bound_176_177_84 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (133/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 49 176 177 ≤ ((6527721893599261:ℝ)/1250000000000000000)+123735698138/w+53330278342642/w^2 := by
  have hg : 0 ≤ rowGap 84 := by norm_num [rowGap,Next431RowsValues49.gap_84,Next431Gap49.S]
  have hm := (Next361Tails.inputs_176_177).1
  have hc := (Next361Tails.inputs_176_177).2
  exact Next431Scaled49.row_window_bound_coeffs hlo hhi w hw hs (a:=176) (b:=177)
    (by omega) (by omega) 84 (by omega) hg ((5696241389031961:ℝ)/1000000000000000000) 21806036
    ((6527721893599261:ℝ)/1250000000000000000) 123735698138 53330278342642 hm hc
    (by norm_num [rowGap,Next431RowsValues49.gap_84,Next431Gap49.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues49.row_84,Next431RowsValues49.gap_84,Next431Gap49.S])
    (by norm_num [rowMass,Next431RowsValues49.row_84])

theorem bound_177_178_81 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (133/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 49 177 178 ≤ ((134523237834296477:ℝ)/25000000000000000000)+99762017088/w+43675076436808/w^2 := by
  have hg : 0 ≤ rowGap 81 := by norm_num [rowGap,Next431RowsValues49.gap_81,Next431Gap49.S]
  have hm := (Next361Tails.inputs_177_178).1
  have hc := (Next361Tails.inputs_177_178).2
  exact Next431Scaled49.row_window_bound_coeffs hlo hhi w hw hs (a:=177) (b:=178)
    (by omega) (by omega) 81 (by omega) hg ((353914714732723:ℝ)/62500000000000000) 24563720
    ((134523237834296477:ℝ)/25000000000000000000) 99762017088 43675076436808 hm hc
    (by norm_num [rowGap,Next431RowsValues49.gap_81,Next431Gap49.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues49.row_81,Next431RowsValues49.gap_81,Next431Gap49.S])
    (by norm_num [rowMass,Next431RowsValues49.row_81])

theorem bound_178_179_81 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (133/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 49 178 179 ≤ ((534942281535216331:ℝ)/100000000000000000000)+112890303571/w+49200584217761/w^2 := by
  have hg : 0 ≤ rowGap 81 := by norm_num [rowGap,Next431RowsValues49.gap_81,Next431Gap49.S]
  have hm := (Next361Tails.inputs_178_179).1
  have hc := (Next361Tails.inputs_178_179).2
  exact Next431Scaled49.row_window_bound_coeffs hlo hhi w hw hs (a:=178) (b:=179)
    (by omega) (by omega) 81 (by omega) hg ((225179171142121:ℝ)/40000000000000000) 27671374
    ((534942281535216331:ℝ)/100000000000000000000) 112890303571 49200584217761 hm hc
    (by norm_num [rowGap,Next431RowsValues49.gap_81,Next431Gap49.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues49.row_81,Next431RowsValues49.gap_81,Next431Gap49.S])
    (by norm_num [rowMass,Next431RowsValues49.row_81])

theorem bound_179_180_81 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (133/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 49 179 180 ≤ ((531833352220335457:ℝ)/100000000000000000000)+127749148924/w+55427534452450/w^2 := by
  have hg : 0 ≤ rowGap 81 := by norm_num [rowGap,Next431RowsValues49.gap_81,Next431Gap49.S]
  have hm := (Next361Tails.inputs_179_180).1
  have hc := (Next361Tails.inputs_179_180).2
  exact Next431Scaled49.row_window_bound_coeffs hlo hhi w hw hs (a:=179) (b:=180)
    (by omega) (by omega) 81 (by omega) hg ((1119352475700941:ℝ)/200000000000000000) 31173533
    ((531833352220335457:ℝ)/100000000000000000000) 127749148924 55427534452450 hm hc
    (by norm_num [rowGap,Next431RowsValues49.gap_81,Next431Gap49.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues49.row_81,Next431RowsValues49.gap_81,Next431Gap49.S])
    (by norm_num [rowMass,Next431RowsValues49.row_81])

theorem bound_180_181_81 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (133/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 49 180 181 ≤ ((528765133052969997:ℝ)/100000000000000000000)+144566963407/w+62445221678257/w^2 := by
  have hg : 0 ≤ rowGap 81 := by norm_num [rowGap,Next431RowsValues49.gap_81,Next431Gap49.S]
  have hm := (Next361Tails.inputs_180_181).1
  have hc := (Next361Tails.inputs_180_181).2
  exact Next431Scaled49.row_window_bound_coeffs hlo hhi w hw hs (a:=180) (b:=181)
    (by omega) (by omega) 81 (by omega) hg ((5564473892772799:ℝ)/1000000000000000000) 35120418
    ((528765133052969997:ℝ)/100000000000000000000) 144566963407 62445221678257 hm hc
    (by norm_num [rowGap,Next431RowsValues49.gap_81,Next431Gap49.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues49.row_81,Next431RowsValues49.gap_81,Next431Gap49.S])
    (by norm_num [rowMass,Next431RowsValues49.row_81])

theorem bound_181_182_77 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (133/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 49 181 182 ≤ ((274280297373866389:ℝ)/50000000000000000000)+112708677794/w+49666633021958/w^2 := by
  have hg : 0 ≤ rowGap 77 := by norm_num [rowGap,Next431RowsValues49.gap_77,Next431Gap49.S]
  have hm := (Next431Tails.inputs_181_182).1
  have hc := (Next431Tails.inputs_181_182).2
  exact Next431Scaled49.row_window_bound_coeffs hlo hhi w hw hs (a:=181) (b:=182)
    (by omega) (by omega) 77 (by omega) hg ((5532603487010217:ℝ)/1000000000000000000) 39568658
    ((274280297373866389:ℝ)/50000000000000000000) 112708677794 49666633021958 hm hc
    (by norm_num [rowGap,Next431RowsValues49.gap_77,Next431Gap49.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues49.row_77,Next431RowsValues49.gap_77,Next431Gap49.S])
    (by norm_num [rowMass,Next431RowsValues49.row_77])

theorem bound_182_183_77 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (133/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 49 182 183 ≤ ((545441138162253443:ℝ)/100000000000000000000)+127560748524/w+55959517219784/w^2 := by
  have hg : 0 ≤ rowGap 77 := by norm_num [rowGap,Next431RowsValues49.gap_77,Next431Gap49.S]
  have hm := (Next431Tails.inputs_182_183).1
  have hc := (Next431Tails.inputs_182_183).2
  exact Next431Scaled49.row_window_bound_coeffs hlo hhi w hw hs (a:=182) (b:=183)
    (by omega) (by omega) 77 (by omega) hg ((5501141663926959:ℝ)/1000000000000000000) 44582104
    ((545441138162253443:ℝ)/100000000000000000000) 127560748524 55959517219784 hm hc
    (by norm_num [rowGap,Next431RowsValues49.gap_77,Next431Gap49.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues49.row_77,Next431RowsValues49.gap_77,Next431Gap49.S])
    (by norm_num [rowMass,Next431RowsValues49.row_77])

theorem bound_183_184_77 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (133/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 49 183 184 ≤ ((542361232877945263:ℝ)/100000000000000000000)+144372773712/w+63052230781578/w^2 := by
  have hg : 0 ≤ rowGap 77 := by norm_num [rowGap,Next431RowsValues49.gap_77,Next431Gap49.S]
  have hm := (Next431Tails.inputs_183_184).1
  have hc := (Next431Tails.inputs_183_184).2
  exact Next431Scaled49.row_window_bound_coeffs hlo hhi w hw hs (a:=183) (b:=184)
    (by omega) (by omega) 77 (by omega) hg ((5470078742385063:ℝ)/1000000000000000000) 50232762
    ((542361232877945263:ℝ)/100000000000000000000) 144372773712 63052230781578 hm hc
    (by norm_num [rowGap,Next431RowsValues49.gap_77,Next431Gap49.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues49.row_77,Next431RowsValues49.gap_77,Next431Gap49.S])
    (by norm_num [rowMass,Next431RowsValues49.row_77])
end
end Section4.Next431Rows49
