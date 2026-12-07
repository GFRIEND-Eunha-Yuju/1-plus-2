import Section4.Next431RowsValues54
import Section4.Next431Rows54_05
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

theorem bound_112_120_168 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 112 120 ≤ ((477669648117374491:ℝ)/12500000000000000000)+6549352827352/w+3760802426982121/w^2 := by
  have hg : 0 ≤ rowGap 168 := by norm_num [rowGap,Next431RowsValues54.gap_168,Next431Gap54.S]
  have hm := (PlainMiddleCertificate.inputs_112_120).1
  have hc := (PlainMiddleCertificate.inputs_112_120).2
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=112) (b:=120)
    (by omega) (by omega) 168 (by omega) hg ((351915912901333:ℝ)/5000000000000000) 149379
    ((477669648117374491:ℝ)/12500000000000000000) 6549352827352 3760802426982121 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_168,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_168,Next431RowsValues54.gap_168,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_168])

theorem bound_112_120_169 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 112 120 ≤ ((380967895215454871:ℝ)/10000000000000000000)+7124684327853/w+4075760307230750/w^2 := by
  have hg : 0 ≤ rowGap 169 := by norm_num [rowGap,Next431RowsValues54.gap_169,Next431Gap54.S]
  have hm := (PlainMiddleCertificate.inputs_112_120).1
  have hc := (PlainMiddleCertificate.inputs_112_120).2
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=112) (b:=120)
    (by omega) (by omega) 169 (by omega) hg ((351915912901333:ℝ)/5000000000000000) 149379
    ((380967895215454871:ℝ)/10000000000000000000) 7124684327853 4075760307230750 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_169,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_169,Next431RowsValues54.gap_169,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_169])

theorem bound_112_120_171 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 112 120 ≤ ((3787722757228938799:ℝ)/100000000000000000000)+8431855458034/w+4787635179574221/w^2 := by
  have hg : 0 ≤ rowGap 171 := by norm_num [rowGap,Next431RowsValues54.gap_171,Next431Gap54.S]
  have hm := (PlainMiddleCertificate.inputs_112_120).1
  have hc := (PlainMiddleCertificate.inputs_112_120).2
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=112) (b:=120)
    (by omega) (by omega) 171 (by omega) hg ((351915912901333:ℝ)/5000000000000000) 149379
    ((3787722757228938799:ℝ)/100000000000000000000) 8431855458034 4787635179574221 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_171,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_171,Next431RowsValues54.gap_171,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_171])

theorem bound_120_127_161 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 120 127 ≤ ((1611328028113386497:ℝ)/50000000000000000000)+6979877750105/w+4005871304786516/w^2 := by
  have hg : 0 ≤ rowGap 161 := by norm_num [rowGap,Next431RowsValues54.gap_161,Next431Gap54.S]
  have hm := (PlainMiddleCertificate.inputs_120_127).1
  have hc := (PlainMiddleCertificate.inputs_120_127).2
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=120) (b:=127)
    (by omega) (by omega) 161 (by omega) hg ((575637399200687:ℝ)/10000000000000000) 307832
    ((1611328028113386497:ℝ)/50000000000000000000) 6979877750105 4005871304786516 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_161,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_161,Next431RowsValues54.gap_161,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_161])

theorem bound_120_127_163 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 120 127 ≤ ((3180294554696510831:ℝ)/100000000000000000000)+9047551739845/w+5151079673460739/w^2 := by
  have hg : 0 ≤ rowGap 163 := by norm_num [rowGap,Next431RowsValues54.gap_163,Next431Gap54.S]
  have hm := (PlainMiddleCertificate.inputs_120_127).1
  have hc := (PlainMiddleCertificate.inputs_120_127).2
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=120) (b:=127)
    (by omega) (by omega) 163 (by omega) hg ((575637399200687:ℝ)/10000000000000000) 307832
    ((3180294554696510831:ℝ)/100000000000000000000) 9047551739845 5151079673460739 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_163,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_163,Next431RowsValues54.gap_163,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_163])

theorem bound_127_133_154 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 127 133 ≤ ((1362460523246058739:ℝ)/50000000000000000000)+5827880079210/w+3358110913619707/w^2 := by
  have hg : 0 ≤ rowGap 154 := by norm_num [rowGap,Next431RowsValues54.gap_154,Next431Gap54.S]
  have hm := (PlainMiddleCertificate.inputs_127_133).1
  have hc := (PlainMiddleCertificate.inputs_127_133).2
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=127) (b:=133)
    (by omega) (by omega) 154 (by omega) hg ((467328672487579:ℝ)/10000000000000000) 556395
    ((1362460523246058739:ℝ)/50000000000000000000) 5827880079210 3358110913619707 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_154,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_154,Next431RowsValues54.gap_154,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_154])

theorem bound_127_133_157 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 127 133 ≤ ((1335898516821683691:ℝ)/50000000000000000000)+8471835095746/w+4822845210454699/w^2 := by
  have hg : 0 ≤ rowGap 157 := by norm_num [rowGap,Next431RowsValues54.gap_157,Next431Gap54.S]
  have hm := (PlainMiddleCertificate.inputs_127_133).1
  have hc := (PlainMiddleCertificate.inputs_127_133).2
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=127) (b:=133)
    (by omega) (by omega) 157 (by omega) hg ((467328672487579:ℝ)/10000000000000000) 556395
    ((1335898516821683691:ℝ)/50000000000000000000) 8471835095746 4822845210454699 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_157,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_157,Next431RowsValues54.gap_157,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_157])

theorem bound_133_138_149 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 133 138 ≤ ((561163044614139613:ℝ)/25000000000000000000)+5193569597269/w+2992609557546665/w^2 := by
  have hg : 0 ≤ rowGap 149 := by norm_num [rowGap,Next431RowsValues54.gap_149,Next431Gap54.S]
  have hm := (PlainMiddleCertificate.inputs_133_138).1
  have hc := (PlainMiddleCertificate.inputs_133_138).2
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=133) (b:=138)
    (by omega) (by omega) 149 (by omega) hg ((186499224799729:ℝ)/5000000000000000) 873714
    ((561163044614139613:ℝ)/25000000000000000000) 5193569597269 2992609557546665 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_149,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_149,Next431RowsValues54.gap_149,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_149])

theorem bound_133_138_151 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 133 138 ≤ ((1106356771812511357:ℝ)/50000000000000000000)+6731099475896/w+3847123288956235/w^2 := by
  have hg : 0 ≤ rowGap 151 := by norm_num [rowGap,Next431RowsValues54.gap_151,Next431Gap54.S]
  have hm := (PlainMiddleCertificate.inputs_133_138).1
  have hc := (PlainMiddleCertificate.inputs_133_138).2
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=133) (b:=138)
    (by omega) (by omega) 151 (by omega) hg ((186499224799729:ℝ)/5000000000000000) 873714
    ((1106356771812511357:ℝ)/50000000000000000000) 6731099475896 3847123288956235 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_151,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_151,Next431RowsValues54.gap_151,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_151])

theorem bound_133_138_152 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 133 138 ≤ ((2203974875685224597:ℝ)/100000000000000000000)+7284480439336/w+4147648238625695/w^2 := by
  have hg : 0 ≤ rowGap 152 := by norm_num [rowGap,Next431RowsValues54.gap_152,Next431Gap54.S]
  have hm := (PlainMiddleCertificate.inputs_133_138).1
  have hc := (PlainMiddleCertificate.inputs_133_138).2
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=133) (b:=138)
    (by omega) (by omega) 152 (by omega) hg ((186499224799729:ℝ)/5000000000000000) 873714
    ((2203974875685224597:ℝ)/100000000000000000000) 7284480439336 4147648238625695 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_152,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_152,Next431RowsValues54.gap_152,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_152])

theorem bound_138_143_145 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 138 143 ≤ ((442187887694622051:ℝ)/20000000000000000000)+6223302060135/w+3570897413990944/w^2 := by
  have hg : 0 ≤ rowGap 145 := by norm_num [rowGap,Next431RowsValues54.gap_145,Next431Gap54.S]
  have hm := (PlainMiddleCertificate.inputs_138_143).1
  have hc := (PlainMiddleCertificate.inputs_138_143).2
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=138) (b:=143)
    (by omega) (by omega) 145 (by omega) hg ((22431689871643:ℝ)/625000000000000) 1570594
    ((442187887694622051:ℝ)/20000000000000000000) 6223302060135 3570897413990944 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_145,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_145,Next431RowsValues54.gap_145,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_145])

theorem bound_138_143_146 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 138 143 ≤ ((2201996659876160157:ℝ)/100000000000000000000)+6713990480357/w+3838149951835084/w^2 := by
  have hg : 0 ≤ rowGap 146 := by norm_num [rowGap,Next431RowsValues54.gap_146,Next431Gap54.S]
  have hm := (PlainMiddleCertificate.inputs_138_143).1
  have hc := (PlainMiddleCertificate.inputs_138_143).2
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=138) (b:=143)
    (by omega) (by omega) 146 (by omega) hg ((22431689871643:ℝ)/625000000000000) 1570594
    ((2201996659876160157:ℝ)/100000000000000000000) 6713990480357 3838149951835084 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_146,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_146,Next431RowsValues54.gap_146,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_146])

theorem bound_138_143_148 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 138 143 ≤ ((2168503683660694561:ℝ)/100000000000000000000)+8816853210532/w+4998970523317811/w^2 := by
  have hg : 0 ≤ rowGap 148 := by norm_num [rowGap,Next431RowsValues54.gap_148,Next431Gap54.S]
  have hm := (PlainMiddleCertificate.inputs_138_143).1
  have hc := (PlainMiddleCertificate.inputs_138_143).2
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=138) (b:=143)
    (by omega) (by omega) 148 (by omega) hg ((22431689871643:ℝ)/625000000000000) 1570594
    ((2168503683660694561:ℝ)/100000000000000000000) 8816853210532 4998970523317811 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_148,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_148,Next431RowsValues54.gap_148,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_148])

theorem bound_143_147_140 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 143 147 ≤ ((443159229297993487:ℝ)/25000000000000000000)+4687467119533/w+2701169917419217/w^2 := by
  have hg : 0 ≤ rowGap 140 := by norm_num [rowGap,Next431RowsValues54.gap_140,Next431Gap54.S]
  have hm := (PlainMiddleCertificate.inputs_143_147).1
  have hc := (PlainMiddleCertificate.inputs_143_147).2
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=143) (b:=147)
    (by omega) (by omega) 140 (by omega) hg ((55613359783487:ℝ)/2000000000000000) 2115765
    ((443159229297993487:ℝ)/25000000000000000000) 4687467119533 2701169917419217 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_140,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_140,Next431RowsValues54.gap_140,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_140])

theorem bound_143_147_142 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 143 147 ≤ ((873503022745639581:ℝ)/50000000000000000000)+6021442127119/w+3441675121718195/w^2 := by
  have hg : 0 ≤ rowGap 142 := by norm_num [rowGap,Next431RowsValues54.gap_142,Next431Gap54.S]
  have hm := (PlainMiddleCertificate.inputs_143_147).1
  have hc := (PlainMiddleCertificate.inputs_143_147).2
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=143) (b:=147)
    (by omega) (by omega) 142 (by omega) hg ((55613359783487:ℝ)/2000000000000000) 2115765
    ((873503022745639581:ℝ)/50000000000000000000) 6021442127119 3441675121718195 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_142,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_142,Next431RowsValues54.gap_142,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_142])
end
end Section4.Next431Rows54
