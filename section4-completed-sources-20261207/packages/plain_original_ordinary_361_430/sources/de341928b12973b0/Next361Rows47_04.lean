import Section4.Next361RowsValues47
import Section4.Next361Rows47_03
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
namespace Section4.Next361Rows47
open scoped BigOperators Classical
open PlainMiddleWindows PlainPsiWindowRational
open PlainFoldTableCertificate
open OrdinaryLowerParametric OrdinaryLowerNumerical
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section
open Next361MiddleSource47 Next361MiddleNumeric47

theorem bound_167_168 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1027/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 47 167 168 ≤ ((529188301598726351:ℝ)/100000000000000000000)+39077582961/w+15086448785076/w^2 := by
  have hg : 0 ≤ rowGap 84 := by norm_num [rowGap,Next361RowsValues47.gap_84,Next361Gap47.S]
  have hm := PlainTop45Tails.inputs_167_168.1
  have hc := PlainTop45Tails.inputs_167_168.2
  exact Next361Scaled47.row_window_bound_coeffs hlo hhi w hw hs (a:=167) (b:=168)
    (by omega) (by omega) 84 (by omega) hg ((1505245008488089:ℝ)/250000000000000000) 7482645
    ((529188301598726351:ℝ)/100000000000000000000) 39077582961 15086448785076 hm hc
    (by norm_num [rowGap,Next361RowsValues47.gap_84,Next361Gap47.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next361RowsValues47.row_84,Next361RowsValues47.gap_84,Next361Gap47.S])
    (by norm_num [rowMass,Next361RowsValues47.row_84])

theorem bound_168_169 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1027/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 47 168 169 ≤ ((272516625331961359:ℝ)/50000000000000000000)+31479192942/w+12343042837353/w^2 := by
  have hg : 0 ≤ rowGap 81 := by norm_num [rowGap,Next361RowsValues47.gap_81,Next361Gap47.S]
  have hm := PlainTop45Tails.inputs_168_169.1
  have hc := PlainTop45Tails.inputs_168_169.2
  exact Next361Scaled47.row_window_bound_coeffs hlo hhi w hw hs (a:=168) (b:=169)
    (by omega) (by omega) 81 (by omega) hg ((5982754426340441:ℝ)/1000000000000000000) 8425189
    ((272516625331961359:ℝ)/50000000000000000000) 31479192942 12343042837353 hm hc
    (by norm_num [rowGap,Next361RowsValues47.gap_81,Next361Gap47.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next361RowsValues47.row_81,Next361RowsValues47.gap_81,Next361Gap47.S])
    (by norm_num [rowMass,Next361RowsValues47.row_81])

theorem bound_169_170 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1027/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 47 169 170 ≤ ((67700350478806467:ℝ)/12500000000000000000)+35613029920/w+13898572695849/w^2 := by
  have hg : 0 ≤ rowGap 81 := by norm_num [rowGap,Next361RowsValues47.gap_81,Next361Gap47.S]
  have hm := PlainTop45Tails.inputs_169_170.1
  have hc := PlainTop45Tails.inputs_169_170.2
  exact Next361Scaled47.row_window_bound_coeffs hlo hhi w hw hs (a:=169) (b:=170)
    (by omega) (by omega) 81 (by omega) hg ((1486274721766031:ℝ)/250000000000000000) 9486972
    ((67700350478806467:ℝ)/12500000000000000000) 35613029920 13898572695849 hm hc
    (by norm_num [rowGap,Next361RowsValues47.gap_81,Next361Gap47.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next361RowsValues47.row_81,Next361RowsValues47.gap_81,Next361Gap47.S])
    (by norm_num [rowMass,Next361RowsValues47.row_81])

theorem bound_170_171 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1027/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 47 170 171 ≤ ((538222875380337959:ℝ)/100000000000000000000)+40290965470/w+15650964177422/w^2 := by
  have hg : 0 ≤ rowGap 81 := by norm_num [rowGap,Next361RowsValues47.gap_81,Next361Gap47.S]
  have hm := Extension278Tail171.inputs_170_171.1
  have hc := Extension278Tail171.inputs_170_171.2
  exact Next361Scaled47.row_window_bound_coeffs hlo hhi w hw hs (a:=170) (b:=171)
    (by omega) (by omega) 81 (by omega) hg ((184624933783681:ℝ)/31250000000000000) 10683130
    ((538222875380337959:ℝ)/100000000000000000000) 40290965470 15650964177422 hm hc
    (by norm_num [rowGap,Next361RowsValues47.gap_81,Next361Gap47.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next361RowsValues47.row_81,Next361RowsValues47.gap_81,Next361Gap47.S])
    (by norm_num [rowMass,Next361RowsValues47.row_81])

theorem bound_171_172 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1027/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 47 171 172 ≤ ((558118352221778697:ℝ)/100000000000000000000)+31381211771/w+12432386383926/w^2 := by
  have hg : 0 ≤ rowGap 77 := by norm_num [rowGap,Next361RowsValues47.gap_77,Next361Gap47.S]
  have hm := (Next321Tails.inputs_171_172).1
  have hc := (Next321Tails.inputs_171_172).2
  exact Next361Scaled47.row_window_bound_coeffs hlo hhi w hw hs (a:=171) (b:=172)
    (by omega) (by omega) 77 (by omega) hg ((2935718066085963:ℝ)/500000000000000000) 12030726
    ((558118352221778697:ℝ)/100000000000000000000) 31381211771 12432386383926 hm hc
    (by norm_num [rowGap,Next361RowsValues47.gap_77,Next361Gap47.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next361RowsValues47.row_77,Next361RowsValues47.gap_77,Next361Gap47.S])
    (by norm_num [rowMass,Next361RowsValues47.row_77])

theorem bound_172_173 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1027/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 47 172 173 ≤ ((554692870694762103:ℝ)/100000000000000000000)+35508070496/w+14001342569776/w^2 := by
  have hg : 0 ≤ rowGap 77 := by norm_num [rowGap,Next361RowsValues47.gap_77,Next361Gap47.S]
  have hm := (Next321Tails.inputs_172_173).1
  have hc := (Next321Tails.inputs_172_173).2
  exact Next361Scaled47.row_window_bound_coeffs hlo hhi w hw hs (a:=172) (b:=173)
    (by omega) (by omega) 77 (by omega) hg ((1458849968958389:ℝ)/250000000000000000) 13548993
    ((554692870694762103:ℝ)/100000000000000000000) 35508070496 14001342569776 hm hc
    (by norm_num [rowGap,Next361RowsValues47.gap_77,Next361Gap47.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next361RowsValues47.row_77,Next361RowsValues47.gap_77,Next361Gap47.S])
    (by norm_num [rowMass,Next361RowsValues47.row_77])

theorem bound_173_174 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1027/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 47 173 174 ≤ ((137829016538485011:ℝ)/25000000000000000000)+40178729325/w+15769073693905/w^2 := by
  have hg : 0 ≤ rowGap 77 := by norm_num [rowGap,Next361RowsValues47.gap_77,Next361Gap47.S]
  have hm := (Next321Tails.inputs_173_174).1
  have hc := (Next321Tails.inputs_173_174).2
  exact Next361Scaled47.row_window_bound_coeffs hlo hhi w hw hs (a:=173) (b:=174)
    (by omega) (by omega) 77 (by omega) hg ((2899937852049741:ℝ)/500000000000000000) 15259613
    ((137829016538485011:ℝ)/25000000000000000000) 40178729325 15769073693905 hm hc
    (by norm_num [rowGap,Next361RowsValues47.gap_77,Next361Gap47.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next361RowsValues47.row_77,Next361RowsValues47.gap_77,Next361Gap47.S])
    (by norm_num [rowMass,Next361RowsValues47.row_77])

theorem bound_174_175 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1027/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 47 174 175 ≤ ((273993303200136479:ℝ)/50000000000000000000)+45464957961/w+17760845015842/w^2 := by
  have hg : 0 ≤ rowGap 77 := by norm_num [rowGap,Next361RowsValues47.gap_77,Next361Gap47.S]
  have hm := (Next321Tails.inputs_174_175).1
  have hc := (Next321Tails.inputs_174_175).2
  exact Next361Scaled47.row_window_bound_coeffs hlo hhi w hw hs (a:=174) (b:=175)
    (by omega) (by omega) 77 (by omega) hg ((5764849602161653:ℝ)/1000000000000000000) 17187035
    ((273993303200136479:ℝ)/50000000000000000000) 45464957961 17760845015842 hm hc
    (by norm_num [rowGap,Next361RowsValues47.gap_77,Next361Gap47.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next361RowsValues47.row_77,Next361RowsValues47.gap_77,Next361Gap47.S])
    (by norm_num [rowMass,Next361RowsValues47.row_77])

theorem bound_175_176 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1027/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 47 175 176 ≤ ((544703276388383147:ℝ)/100000000000000000000)+51447996244/w+20005136659623/w^2 := by
  have hg : 0 ≤ rowGap 77 := by norm_num [rowGap,Next361RowsValues47.gap_77,Next361Gap47.S]
  have hm := (Next361Tails.inputs_175_176).1
  have hc := (Next361Tails.inputs_175_176).2
  exact Next361Scaled47.row_window_bound_coeffs hlo hhi w hw hs (a:=175) (b:=176)
    (by omega) (by omega) 77 (by omega) hg ((2865154393837531:ℝ)/500000000000000000) 19358819
    ((544703276388383147:ℝ)/100000000000000000000) 51447996244 20005136659623 hm hc
    (by norm_num [rowGap,Next361RowsValues47.gap_77,Next361Gap47.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next361RowsValues47.row_77,Next361RowsValues47.gap_77,Next361Gap47.S])
    (by norm_num [rowMass,Next361RowsValues47.row_77])

theorem bound_176_177 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1027/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 47 176 177 ≤ ((71433673946127783:ℝ)/12500000000000000000)+37880708225/w+15136598747883/w^2 := by
  have hg : 0 ≤ rowGap 72 := by norm_num [rowGap,Next361RowsValues47.gap_72,Next361Gap47.S]
  have hm := (Next361Tails.inputs_176_177).1
  have hc := (Next361Tails.inputs_176_177).2
  exact Next361Scaled47.row_window_bound_coeffs hlo hhi w hw hs (a:=176) (b:=177)
    (by omega) (by omega) 72 (by omega) hg ((5696241389031961:ℝ)/1000000000000000000) 21806036
    ((71433673946127783:ℝ)/12500000000000000000) 37880708225 15136598747883 hm hc
    (by norm_num [rowGap,Next361RowsValues47.gap_72,Next361Gap47.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next361RowsValues47.row_72,Next361RowsValues47.gap_72,Next361Gap47.S])
    (by norm_num [rowMass,Next361RowsValues47.row_72])

theorem bound_177_178 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1027/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 47 177 178 ≤ ((142024477463378427:ℝ)/25000000000000000000)+42871430945/w+17050837364267/w^2 := by
  have hg : 0 ≤ rowGap 72 := by norm_num [rowGap,Next361RowsValues47.gap_72,Next361Gap47.S]
  have hm := (Next361Tails.inputs_177_178).1
  have hc := (Next361Tails.inputs_177_178).2
  exact Next361Scaled47.row_window_bound_coeffs hlo hhi w hw hs (a:=177) (b:=178)
    (by omega) (by omega) 72 (by omega) hg ((353914714732723:ℝ)/62500000000000000) 24563720
    ((142024477463378427:ℝ)/25000000000000000000) 42871430945 17050837364267 hm hc
    (by norm_num [rowGap,Next361RowsValues47.gap_72,Next361Gap47.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next361RowsValues47.row_72,Next361RowsValues47.gap_72,Next361Gap47.S])
    (by norm_num [rowMass,Next361RowsValues47.row_72])

theorem bound_178_179 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1027/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 47 178 179 ≤ ((296431830630461649:ℝ)/50000000000000000000)+30382956821/w+12533524920608/w^2 := by
  have hg : 0 ≤ rowGap 69 := by norm_num [rowGap,Next361RowsValues47.gap_69,Next361Gap47.S]
  have hm := (Next361Tails.inputs_178_179).1
  have hc := (Next361Tails.inputs_178_179).2
  exact Next361Scaled47.row_window_bound_coeffs hlo hhi w hw hs (a:=178) (b:=179)
    (by omega) (by omega) 69 (by omega) hg ((225179171142121:ℝ)/40000000000000000) 27671374
    ((296431830630461649:ℝ)/50000000000000000000) 30382956821 12533524920608 hm hc
    (by norm_num [rowGap,Next361RowsValues47.gap_69,Next361Gap47.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next361RowsValues47.row_69,Next361RowsValues47.gap_69,Next361Gap47.S])
    (by norm_num [rowMass,Next361RowsValues47.row_69])
end
end Section4.Next361Rows47
