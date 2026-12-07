import Section4.Next431RowsValues54
import Section4.Next431Rows54_07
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

theorem bound_165_166_121 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 165 166 ≤ ((111332262605515539:ℝ)/25000000000000000000)+1653608677833/w+955595254074786/w^2 := by
  have hg : 0 ≤ rowGap 121 := by norm_num [rowGap,Next431RowsValues54.gap_121,Next431Gap54.S]
  have hm := PlainMiddle166Inputs.inputs_165_166.1
  have hc := PlainMiddle166Inputs.inputs_165_166.2
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=165) (b:=166)
    (by omega) (by omega) 121 (by omega) hg ((2439683106777:ℝ)/400000000000000) 5903082
    ((111332262605515539:ℝ)/25000000000000000000) 1653608677833 955595254074786 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_121,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_121,Next431RowsValues54.gap_121,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_121])

theorem bound_165_166_123 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 165 166 ≤ ((441659866485180499:ℝ)/100000000000000000000)+1867334169016/w+1071031540376978/w^2 := by
  have hg : 0 ≤ rowGap 123 := by norm_num [rowGap,Next431RowsValues54.gap_123,Next431Gap54.S]
  have hm := PlainMiddle166Inputs.inputs_165_166.1
  have hc := PlainMiddle166Inputs.inputs_165_166.2
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=165) (b:=166)
    (by omega) (by omega) 123 (by omega) hg ((2439683106777:ℝ)/400000000000000) 5903082
    ((441659866485180499:ℝ)/100000000000000000000) 1867334169016 1071031540376978 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_123,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_123,Next431RowsValues54.gap_123,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_123])

theorem bound_166_167_119 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 166 167 ≤ ((225172122035008943:ℝ)/50000000000000000000)+1446500499579/w+839933357559724/w^2 := by
  have hg : 0 ≤ rowGap 119 := by norm_num [rowGap,Next431RowsValues54.gap_119,Next431Gap54.S]
  have hm := PlainMiddle167Inputs.inputs_166_167.1
  have hc := PlainMiddle167Inputs.inputs_166_167.2
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=166) (b:=167)
    (by omega) (by omega) 119 (by omega) hg ((12119584205093:ℝ)/2000000000000000) 6645914
    ((225172122035008943:ℝ)/50000000000000000000) 1446500499579 839933357559724 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_119,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_119,Next431RowsValues54.gap_119,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_119])

theorem bound_166_167_120 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 166 167 ≤ ((448472216210076613:ℝ)/100000000000000000000)+1537507729107/w+889330911885241/w^2 := by
  have hg : 0 ≤ rowGap 120 := by norm_num [rowGap,Next431RowsValues54.gap_120,Next431Gap54.S]
  have hm := PlainMiddle167Inputs.inputs_166_167.1
  have hc := PlainMiddle167Inputs.inputs_166_167.2
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=166) (b:=167)
    (by omega) (by omega) 120 (by omega) hg ((12119584205093:ℝ)/2000000000000000) 6645914
    ((448472216210076613:ℝ)/100000000000000000000) 1537507729107 889330911885241 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_120,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_120,Next431RowsValues54.gap_120,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_120])

theorem bound_166_167_122 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 166 167 ≤ ((88116059155488813:ℝ)/20000000000000000000)+1990308728486/w+1141093010631587/w^2 := by
  have hg : 0 ≤ rowGap 122 := by norm_num [rowGap,Next431RowsValues54.gap_122,Next431Gap54.S]
  have hm := PlainMiddle167Inputs.inputs_166_167.1
  have hc := PlainMiddle167Inputs.inputs_166_167.2
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=166) (b:=167)
    (by omega) (by omega) 122 (by omega) hg ((12119584205093:ℝ)/2000000000000000) 6645914
    ((88116059155488813:ℝ)/20000000000000000000) 1990308728486 1141093010631587 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_122,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_122,Next431RowsValues54.gap_122,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_122])

theorem bound_167_168_119 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 167 168 ≤ ((223729928029336837:ℝ)/50000000000000000000)+1635193575413/w+945682285126994/w^2 := by
  have hg : 0 ≤ rowGap 119 := by norm_num [rowGap,Next431RowsValues54.gap_119,Next431Gap54.S]
  have hm := PlainTop45Tails.inputs_167_168.1
  have hc := PlainTop45Tails.inputs_167_168.2
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=167) (b:=168)
    (by omega) (by omega) 119 (by omega) hg ((1505245008488089:ℝ)/250000000000000000) 7482645
    ((223729928029336837:ℝ)/50000000000000000000) 1635193575413 945682285126994 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_119,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_119,Next431RowsValues54.gap_119,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_119])

theorem bound_167_168_121 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 167 168 ≤ ((219808655778447779:ℝ)/50000000000000000000)+2112935028652/w+1211296073801182/w^2 := by
  have hg : 0 ≤ rowGap 121 := by norm_num [rowGap,Next431RowsValues54.gap_121,Next431Gap54.S]
  have hm := PlainTop45Tails.inputs_167_168.1
  have hc := PlainTop45Tails.inputs_167_168.2
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=167) (b:=168)
    (by omega) (by omega) 121 (by omega) hg ((1505245008488089:ℝ)/250000000000000000) 7482645
    ((219808655778447779:ℝ)/50000000000000000000) 2112935028652 1211296073801182 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_121,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_121,Next431RowsValues54.gap_121,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_121])

theorem bound_168_169_117 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 168 169 ≤ ((449724029283976707:ℝ)/100000000000000000000)+1583803734102/w+918957913383846/w^2 := by
  have hg : 0 ≤ rowGap 117 := by norm_num [rowGap,Next431RowsValues54.gap_117,Next431Gap54.S]
  have hm := PlainTop45Tails.inputs_168_169.1
  have hc := PlainTop45Tails.inputs_168_169.2
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=168) (b:=169)
    (by omega) (by omega) 117 (by omega) hg ((5982754426340441:ℝ)/1000000000000000000) 8425189
    ((449724029283976707:ℝ)/100000000000000000000) 1583803734102 918957913383846 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_117,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_117,Next431RowsValues54.gap_117,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_117])

theorem bound_168_169_119 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 168 169 ≤ ((55577381492481751:ℝ)/12500000000000000000)+1848573904235/w+1064804221788794/w^2 := by
  have hg : 0 ≤ rowGap 119 := by norm_num [rowGap,Next431RowsValues54.gap_119,Next431Gap54.S]
  have hm := PlainTop45Tails.inputs_168_169.1
  have hc := PlainTop45Tails.inputs_168_169.2
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=168) (b:=169)
    (by omega) (by omega) 119 (by omega) hg ((5982754426340441:ℝ)/1000000000000000000) 8425189
    ((55577381492481751:ℝ)/12500000000000000000) 1848573904235 1064804221788794 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_119,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_119,Next431RowsValues54.gap_119,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_119])

theorem bound_168_169_120 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 168 169 ≤ ((88554164605549:ℝ)/20000000000000000)+1964817491003/w+1127426719060087/w^2 := by
  have hg : 0 ≤ rowGap 120 := by norm_num [rowGap,Next431RowsValues54.gap_120,Next431Gap54.S]
  have hm := PlainTop45Tails.inputs_168_169.1
  have hc := PlainTop45Tails.inputs_168_169.2
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=168) (b:=169)
    (by omega) (by omega) 120 (by omega) hg ((5982754426340441:ℝ)/1000000000000000000) 8425189
    ((88554164605549:ℝ)/20000000000000000) 1964817491003 1127426719060087 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_120,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_120,Next431RowsValues54.gap_120,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_120])

theorem bound_169_170_116 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 169 170 ≤ ((448496819284312937:ℝ)/100000000000000000000)+1709091721116/w+990668438424489/w^2 := by
  have hg : 0 ≤ rowGap 116 := by norm_num [rowGap,Next431RowsValues54.gap_116,Next431Gap54.S]
  have hm := PlainTop45Tails.inputs_169_170.1
  have hc := PlainTop45Tails.inputs_169_170.2
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=169) (b:=170)
    (by omega) (by omega) 116 (by omega) hg ((1486274721766031:ℝ)/250000000000000000) 9486972
    ((448496819284312937:ℝ)/100000000000000000000) 1709091721116 990668438424489 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_116,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_116,Next431RowsValues54.gap_116,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_116])

theorem bound_169_170_117 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 169 170 ≤ ((55861682501349057:ℝ)/12500000000000000000)+1790597577250/w+1034769426947096/w^2 := by
  have hg : 0 ≤ rowGap 117 := by norm_num [rowGap,Next431RowsValues54.gap_117,Next431Gap54.S]
  have hm := PlainTop45Tails.inputs_169_170.1
  have hc := PlainTop45Tails.inputs_169_170.2
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=169) (b:=170)
    (by omega) (by omega) 117 (by omega) hg ((1486274721766031:ℝ)/250000000000000000) 9486972
    ((55861682501349057:ℝ)/12500000000000000000) 1790597577250 1034769426947096 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_117,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_117,Next431RowsValues54.gap_117,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_117])

theorem bound_169_170_119 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 169 170 ≤ ((441820613464825199:ℝ)/100000000000000000000)+2089878082463/w+1198995991376820/w^2 := by
  have hg : 0 ≤ rowGap 119 := by norm_num [rowGap,Next431RowsValues54.gap_119,Next431Gap54.S]
  have hm := PlainTop45Tails.inputs_169_170.1
  have hc := PlainTop45Tails.inputs_169_170.2
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=169) (b:=170)
    (by omega) (by omega) 119 (by omega) hg ((1486274721766031:ℝ)/250000000000000000) 9486972
    ((441820613464825199:ℝ)/100000000000000000000) 2089878082463 1198995991376820 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_119,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_119,Next431RowsValues54.gap_119,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_119])

theorem bound_170_171_114 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 170 171 ≤ ((14287175497517379:ℝ)/3125000000000000000)+1370046277207/w+798985484011388/w^2 := by
  have hg : 0 ≤ rowGap 114 := by norm_num [rowGap,Next431RowsValues54.gap_114,Next431Gap54.S]
  have hm := Extension278Tail171.inputs_170_171.1
  have hc := Extension278Tail171.inputs_170_171.2
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=170) (b:=171)
    (by omega) (by omega) 114 (by omega) hg ((184624933783681:ℝ)/31250000000000000) 10683130
    ((14287175497517379:ℝ)/3125000000000000000) 1370046277207 798985484011388 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_114,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_114,Next431RowsValues54.gap_114,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_114])

theorem bound_170_171_116 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 170 171 ≤ ((17827917135355601:ℝ)/4000000000000000000)+1932338217116/w+1115576151651529/w^2 := by
  have hg : 0 ≤ rowGap 116 := by norm_num [rowGap,Next431RowsValues54.gap_116,Next431Gap54.S]
  have hm := Extension278Tail171.inputs_170_171.1
  have hc := Extension278Tail171.inputs_170_171.2
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=170) (b:=171)
    (by omega) (by omega) 116 (by omega) hg ((184624933783681:ℝ)/31250000000000000) 10683130
    ((17827917135355601:ℝ)/4000000000000000000) 1932338217116 1115576151651529 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_116,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_116,Next431RowsValues54.gap_116,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_116])
end
end Section4.Next431Rows54
