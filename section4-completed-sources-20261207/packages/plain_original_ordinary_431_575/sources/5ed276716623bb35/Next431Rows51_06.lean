import Section4.Next431RowsValues51
import Section4.Next431Rows51_05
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

theorem bound_162_165_108 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1107/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 51 162 165 ≤ ((140359824411704867:ℝ)/10000000000000000000)+957074511464/w+450581765020686/w^2 := by
  have hg : 0 ≤ rowGap 108 := by norm_num [rowGap,Next431RowsValues51.gap_108,Next431Gap51.S]
  have hm := (PlainMiddleCertificate.inputs_162_165).1
  have hc := (PlainMiddleCertificate.inputs_162_165).2
  exact Next431Scaled51.row_window_bound_coeffs hlo hhi w hw hs (a:=162) (b:=165)
    (by omega) (by omega) 108 (by omega) hg ((36843532081699:ℝ)/2000000000000000) 14042725
    ((140359824411704867:ℝ)/10000000000000000000) 957074511464 450581765020686 hm hc
    (by norm_num [rowGap,Next431RowsValues51.gap_108,Next431Gap51.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues51.row_108,Next431RowsValues51.gap_108,Next431Gap51.S])
    (by norm_num [rowMass,Next431RowsValues51.row_108])

theorem bound_165_166_105 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1107/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 51 165 166 ≤ ((479893876640163193:ℝ)/100000000000000000000)+271302686545/w+129016880635014/w^2 := by
  have hg : 0 ≤ rowGap 105 := by norm_num [rowGap,Next431RowsValues51.gap_105,Next431Gap51.S]
  have hm := PlainMiddle166Inputs.inputs_165_166.1
  have hc := PlainMiddle166Inputs.inputs_165_166.2
  exact Next431Scaled51.row_window_bound_coeffs hlo hhi w hw hs (a:=165) (b:=166)
    (by omega) (by omega) 105 (by omega) hg ((2439683106777:ℝ)/400000000000000) 5903082
    ((479893876640163193:ℝ)/100000000000000000000) 271302686545 129016880635014 hm hc
    (by norm_num [rowGap,Next431RowsValues51.gap_105,Next431Gap51.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues51.row_105,Next431RowsValues51.gap_105,Next431Gap51.S])
    (by norm_num [rowMass,Next431RowsValues51.row_105])

theorem bound_165_166_108 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1107/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 51 165 166 ≤ ((464713170995780629:ℝ)/100000000000000000000)+404030801343/w+189409185654625/w^2 := by
  have hg : 0 ≤ rowGap 108 := by norm_num [rowGap,Next431RowsValues51.gap_108,Next431Gap51.S]
  have hm := PlainMiddle166Inputs.inputs_165_166.1
  have hc := PlainMiddle166Inputs.inputs_165_166.2
  exact Next431Scaled51.row_window_bound_coeffs hlo hhi w hw hs (a:=165) (b:=166)
    (by omega) (by omega) 108 (by omega) hg ((2439683106777:ℝ)/400000000000000) 5903082
    ((464713170995780629:ℝ)/100000000000000000000) 404030801343 189409185654625 hm hc
    (by norm_num [rowGap,Next431RowsValues51.gap_108,Next431Gap51.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues51.row_108,Next431RowsValues51.gap_108,Next431Gap51.S])
    (by norm_num [rowMass,Next431RowsValues51.row_108])

theorem bound_166_167_102 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1107/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 51 166 167 ≤ ((121427614086615277:ℝ)/25000000000000000000)+245097492482/w+117411238074010/w^2 := by
  have hg : 0 ≤ rowGap 102 := by norm_num [rowGap,Next431RowsValues51.gap_102,Next431Gap51.S]
  have hm := PlainMiddle167Inputs.inputs_166_167.1
  have hc := PlainMiddle167Inputs.inputs_166_167.2
  exact Next431Scaled51.row_window_bound_coeffs hlo hhi w hw hs (a:=166) (b:=167)
    (by omega) (by omega) 102 (by omega) hg ((12119584205093:ℝ)/2000000000000000) 6645914
    ((121427614086615277:ℝ)/25000000000000000000) 245097492482 117411238074010 hm hc
    (by norm_num [rowGap,Next431RowsValues51.gap_102,Next431Gap51.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues51.row_102,Next431RowsValues51.gap_102,Next431Gap51.S])
    (by norm_num [rowMass,Next431RowsValues51.row_102])

theorem bound_166_167_105 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1107/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 51 166 167 ≤ ((59599074888997399:ℝ)/12500000000000000000)+306752821940/w+145252106145327/w^2 := by
  have hg : 0 ≤ rowGap 105 := by norm_num [rowGap,Next431RowsValues51.gap_105,Next431Gap51.S]
  have hm := PlainMiddle167Inputs.inputs_166_167.1
  have hc := PlainMiddle167Inputs.inputs_166_167.2
  exact Next431Scaled51.row_window_bound_coeffs hlo hhi w hw hs (a:=166) (b:=167)
    (by omega) (by omega) 105 (by omega) hg ((12119584205093:ℝ)/2000000000000000) 6645914
    ((59599074888997399:ℝ)/12500000000000000000) 306752821940 145252106145327 hm hc
    (by norm_num [rowGap,Next431RowsValues51.gap_105,Next431Gap51.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues51.row_105,Next431RowsValues51.gap_105,Next431Gap51.S])
    (by norm_num [rowMass,Next431RowsValues51.row_105])

theorem bound_167_168_102 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1107/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 51 167 168 ≤ ((241299776498519641:ℝ)/50000000000000000000)+277147217290/w+132193497165070/w^2 := by
  have hg : 0 ≤ rowGap 102 := by norm_num [rowGap,Next431RowsValues51.gap_102,Next431Gap51.S]
  have hm := PlainTop45Tails.inputs_167_168.1
  have hc := PlainTop45Tails.inputs_167_168.2
  exact Next431Scaled51.row_window_bound_coeffs hlo hhi w hw hs (a:=167) (b:=168)
    (by omega) (by omega) 102 (by omega) hg ((1505245008488089:ℝ)/250000000000000000) 7482645
    ((241299776498519641:ℝ)/50000000000000000000) 277147217290 132193497165070 hm hc
    (by norm_num [rowGap,Next431RowsValues51.gap_102,Next431Gap51.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues51.row_102,Next431RowsValues51.gap_102,Next431Gap51.S])
    (by norm_num [rowMass,Next431RowsValues51.row_102])

theorem bound_167_168_105 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1107/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 51 167 168 ≤ ((236869406656962757:ℝ)/50000000000000000000)+346848357633/w+163539574208724/w^2 := by
  have hg : 0 ≤ rowGap 105 := by norm_num [rowGap,Next431RowsValues51.gap_105,Next431Gap51.S]
  have hm := PlainTop45Tails.inputs_167_168.1
  have hc := PlainTop45Tails.inputs_167_168.2
  exact Next431Scaled51.row_window_bound_coeffs hlo hhi w hw hs (a:=167) (b:=168)
    (by omega) (by omega) 105 (by omega) hg ((1505245008488089:ℝ)/250000000000000000) 7482645
    ((236869406656962757:ℝ)/50000000000000000000) 346848357633 163539574208724 hm hc
    (by norm_num [rowGap,Next431RowsValues51.gap_105,Next431Gap51.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues51.row_105,Next431RowsValues51.gap_105,Next431Gap51.S])
    (by norm_num [rowMass,Next431RowsValues51.row_105])

theorem bound_168_169_101 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1107/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 51 168 169 ≤ ((481455070490280183:ℝ)/100000000000000000000)+300105310925/w+143040066707869/w^2 := by
  have hg : 0 ≤ rowGap 101 := by norm_num [rowGap,Next431RowsValues51.gap_101,Next431Gap51.S]
  have hm := PlainTop45Tails.inputs_168_169.1
  have hc := PlainTop45Tails.inputs_168_169.2
  exact Next431Scaled51.row_window_bound_coeffs hlo hhi w hw hs (a:=168) (b:=169)
    (by omega) (by omega) 101 (by omega) hg ((5982754426340441:ℝ)/1000000000000000000) 8425189
    ((481455070490280183:ℝ)/100000000000000000000) 300105310925 143040066707869 hm hc
    (by norm_num [rowGap,Next431RowsValues51.gap_101,Next431Gap51.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues51.row_101,Next431RowsValues51.gap_101,Next431Gap51.S])
    (by norm_num [rowMass,Next431RowsValues51.row_101])

theorem bound_168_169_102 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1107/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 51 168 169 ≤ ((479535656248914577:ℝ)/100000000000000000000)+313399453645/w+148845120700859/w^2 := by
  have hg : 0 ≤ rowGap 102 := by norm_num [rowGap,Next431RowsValues51.gap_102,Next431Gap51.S]
  have hm := PlainTop45Tails.inputs_168_169.1
  have hc := PlainTop45Tails.inputs_168_169.2
  exact Next431Scaled51.row_window_bound_coeffs hlo hhi w hw hs (a:=168) (b:=169)
    (by omega) (by omega) 102 (by omega) hg ((5982754426340441:ℝ)/1000000000000000000) 8425189
    ((479535656248914577:ℝ)/100000000000000000000) 313399453645 148845120700859 hm hc
    (by norm_num [rowGap,Next431RowsValues51.gap_102,Next431Gap51.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues51.row_102,Next431RowsValues51.gap_102,Next431Gap51.S])
    (by norm_num [rowMass,Next431RowsValues51.row_102])

theorem bound_169_170_99 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1107/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 51 169 170 ≤ ((245439580246166581:ℝ)/50000000000000000000)+247992652402/w+119032879669380/w^2 := by
  have hg : 0 ≤ rowGap 99 := by norm_num [rowGap,Next431RowsValues51.gap_99,Next431Gap51.S]
  have hm := PlainTop45Tails.inputs_169_170.1
  have hc := PlainTop45Tails.inputs_169_170.2
  exact Next431Scaled51.row_window_bound_coeffs hlo hhi w hw hs (a:=169) (b:=170)
    (by omega) (by omega) 99 (by omega) hg ((1486274721766031:ℝ)/250000000000000000) 9486972
    ((245439580246166581:ℝ)/50000000000000000000) 247992652402 119032879669380 hm hc
    (by norm_num [rowGap,Next431RowsValues51.gap_99,Next431Gap51.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues51.row_99,Next431RowsValues51.gap_99,Next431Gap51.S])
    (by norm_num [rowMass,Next431RowsValues51.row_99])

theorem bound_169_170_102 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1107/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 51 169 170 ≤ ((476517452182444019:ℝ)/100000000000000000000)+354406308985/w+167603301531357/w^2 := by
  have hg : 0 ≤ rowGap 102 := by norm_num [rowGap,Next431RowsValues51.gap_102,Next431Gap51.S]
  have hm := PlainTop45Tails.inputs_169_170.1
  have hc := PlainTop45Tails.inputs_169_170.2
  exact Next431Scaled51.row_window_bound_coeffs hlo hhi w hw hs (a:=169) (b:=170)
    (by omega) (by omega) 102 (by omega) hg ((1486274721766031:ℝ)/250000000000000000) 9486972
    ((476517452182444019:ℝ)/100000000000000000000) 354406308985 167603301531357 hm hc
    (by norm_num [rowGap,Next431RowsValues51.gap_102,Next431Gap51.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues51.row_102,Next431RowsValues51.gap_102,Next431Gap51.S])
    (by norm_num [rowMass,Next431RowsValues51.row_102])

theorem bound_170_171_99 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1107/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 51 170 171 ≤ ((487815778197444979:ℝ)/100000000000000000000)+280467518421/w+134041054172221/w^2 := by
  have hg : 0 ≤ rowGap 99 := by norm_num [rowGap,Next431RowsValues51.gap_99,Next431Gap51.S]
  have hm := Extension278Tail171.inputs_170_171.1
  have hc := Extension278Tail171.inputs_170_171.2
  exact Next431Scaled51.row_window_bound_coeffs hlo hhi w hw hs (a:=170) (b:=171)
    (by omega) (by omega) 99 (by omega) hg ((184624933783681:ℝ)/31250000000000000) 10683130
    ((487815778197444979:ℝ)/100000000000000000000) 280467518421 134041054172221 hm hc
    (by norm_num [rowGap,Next431RowsValues51.gap_99,Next431Gap51.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues51.row_99,Next431RowsValues51.gap_99,Next431Gap51.S])
    (by norm_num [rowMass,Next431RowsValues51.row_99])

theorem bound_170_171_101 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1107/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 51 170 171 ≤ ((29714945382926989:ℝ)/6250000000000000000)+383802583149/w+181374640717121/w^2 := by
  have hg : 0 ≤ rowGap 101 := by norm_num [rowGap,Next431RowsValues51.gap_101,Next431Gap51.S]
  have hm := Extension278Tail171.inputs_170_171.1
  have hc := Extension278Tail171.inputs_170_171.2
  exact Next431Scaled51.row_window_bound_coeffs hlo hhi w hw hs (a:=170) (b:=171)
    (by omega) (by omega) 101 (by omega) hg ((184624933783681:ℝ)/31250000000000000) 10683130
    ((29714945382926989:ℝ)/6250000000000000000) 383802583149 181374640717121 hm hc
    (by norm_num [rowGap,Next431RowsValues51.gap_101,Next431Gap51.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues51.row_101,Next431RowsValues51.gap_101,Next431Gap51.S])
    (by norm_num [rowMass,Next431RowsValues51.row_101])

theorem bound_171_172_98 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1107/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 51 171 172 ≤ ((97344833152266353:ℝ)/20000000000000000000)+302817619170/w+144667284648455/w^2 := by
  have hg : 0 ≤ rowGap 98 := by norm_num [rowGap,Next431RowsValues51.gap_98,Next431Gap51.S]
  have hm := (Next321Tails.inputs_171_172).1
  have hc := (Next321Tails.inputs_171_172).2
  exact Next431Scaled51.row_window_bound_coeffs hlo hhi w hw hs (a:=171) (b:=172)
    (by omega) (by omega) 98 (by omega) hg ((2935718066085963:ℝ)/500000000000000000) 12030726
    ((97344833152266353:ℝ)/20000000000000000000) 302817619170 144667284648455 hm hc
    (by norm_num [rowGap,Next431RowsValues51.gap_98,Next431Gap51.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues51.row_98,Next431RowsValues51.gap_98,Next431Gap51.S])
    (by norm_num [rowMass,Next431RowsValues51.row_98])

theorem bound_171_172_99 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1107/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 51 171 172 ≤ ((60599615208171297:ℝ)/12500000000000000000)+317205505466/w+150949318738717/w^2 := by
  have hg : 0 ≤ rowGap 99 := by norm_num [rowGap,Next431RowsValues51.gap_99,Next431Gap51.S]
  have hm := (Next321Tails.inputs_171_172).1
  have hc := (Next321Tails.inputs_171_172).2
  exact Next431Scaled51.row_window_bound_coeffs hlo hhi w hw hs (a:=171) (b:=172)
    (by omega) (by omega) 99 (by omega) hg ((2935718066085963:ℝ)/500000000000000000) 12030726
    ((60599615208171297:ℝ)/12500000000000000000) 317205505466 150949318738717 hm hc
    (by norm_num [rowGap,Next431RowsValues51.gap_99,Next431Gap51.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues51.row_99,Next431RowsValues51.gap_99,Next431Gap51.S])
    (by norm_num [rowMass,Next431RowsValues51.row_99])
end
end Section4.Next431Rows51
