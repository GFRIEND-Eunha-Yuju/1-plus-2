import Section4.Next431RowsValues54
import Section4.Next431Rows54_04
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

theorem bound_74_75_212 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 74 75 ≤ ((318231521645634783:ℝ)/50000000000000000000)+219314228738/w+127066271710376/w^2 := by
  have hg : 0 ≤ rowGap 212 := by norm_num [rowGap,Next431RowsValues54.gap_212,Next431Gap54.S]
  have hm : windowMass 74 75 ≤ (62753023808805889765694089:ℝ)/5000000000000000000000000000 := by
    rw [show 74 = 75-1 by omega, mass_eq_oddBin 75 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_75 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 74 75 ≤ 139 := by
    rw [show 74 = 75-1 by omega, count_eq_oddBin 75 (by omega) (by omega), PlainFiniteMass76.count_75 165 (by omega)]
    norm_num
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=74) (b:=75)
    (by omega) (by omega) 212 (by omega) hg ((62753023808805889765694089:ℝ)/5000000000000000000000000000) 139
    ((318231521645634783:ℝ)/50000000000000000000) 219314228738 127066271710376 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_212,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_212,Next431RowsValues54.gap_212,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_212])

theorem bound_74_75_213 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 74 75 ≤ ((159019643305649829:ℝ)/25000000000000000000)+238727528267/w+137764203867166/w^2 := by
  have hg : 0 ≤ rowGap 213 := by norm_num [rowGap,Next431RowsValues54.gap_213,Next431Gap54.S]
  have hm : windowMass 74 75 ≤ (62753023808805889765694089:ℝ)/5000000000000000000000000000 := by
    rw [show 74 = 75-1 by omega, mass_eq_oddBin 75 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_75 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 74 75 ≤ 139 := by
    rw [show 74 = 75-1 by omega, count_eq_oddBin 75 (by omega) (by omega), PlainFiniteMass76.count_75 165 (by omega)]
    norm_num
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=74) (b:=75)
    (by omega) (by omega) 213 (by omega) hg ((62753023808805889765694089:ℝ)/5000000000000000000000000000) 139
    ((159019643305649829:ℝ)/25000000000000000000) 238727528267 137764203867166 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_213,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_213,Next431RowsValues54.gap_213,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_213])

theorem bound_74_75_215 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 74 75 ≤ ((635352499077263933:ℝ)/100000000000000000000)+282971153394/w+162003549609976/w^2 := by
  have hg : 0 ≤ rowGap 215 := by norm_num [rowGap,Next431RowsValues54.gap_215,Next431Gap54.S]
  have hm : windowMass 74 75 ≤ (62753023808805889765694089:ℝ)/5000000000000000000000000000 := by
    rw [show 74 = 75-1 by omega, mass_eq_oddBin 75 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_75 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 74 75 ≤ 139 := by
    rw [show 74 = 75-1 by omega, count_eq_oddBin 75 (by omega) (by omega), PlainFiniteMass76.count_75 165 (by omega)]
    norm_num
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=74) (b:=75)
    (by omega) (by omega) 215 (by omega) hg ((62753023808805889765694089:ℝ)/5000000000000000000000000000) 139
    ((635352499077263933:ℝ)/100000000000000000000) 282971153394 162003549609976 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_215,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_215,Next431RowsValues54.gap_215,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_215])

theorem bound_75_76_211 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 75 76 ≤ ((347878639497715093:ℝ)/50000000000000000000)+250204959639/w+144958014235260/w^2 := by
  have hg : 0 ≤ rowGap 211 := by norm_num [rowGap,Next431RowsValues54.gap_211,Next431Gap54.S]
  have hm : windowMass 75 76 ≤ (137111909577597479647673393:ℝ)/10000000000000000000000000000 := by
    rw [show 75 = 76-1 by omega, mass_eq_oddBin 76 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_76 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 75 76 ≤ 172 := by
    rw [show 75 = 76-1 by omega, count_eq_oddBin 76 (by omega) (by omega), PlainFiniteMass76.count_76 165 (by omega)]
    norm_num
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=75) (b:=76)
    (by omega) (by omega) 211 (by omega) hg ((137111909577597479647673393:ℝ)/10000000000000000000000000000) 172
    ((347878639497715093:ℝ)/50000000000000000000) 250204959639 144958014235260 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_211,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_211,Next431RowsValues54.gap_211,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_211])

theorem bound_75_76_212 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 75 76 ≤ ((695318392203032523:ℝ)/100000000000000000000)+272475693263/w+157233084418595/w^2 := by
  have hg : 0 ≤ rowGap 212 := by norm_num [rowGap,Next431RowsValues54.gap_212,Next431Gap54.S]
  have hm : windowMass 75 76 ≤ (137111909577597479647673393:ℝ)/10000000000000000000000000000 := by
    rw [show 75 = 76-1 by omega, mass_eq_oddBin 76 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_76 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 75 76 ≤ 172 := by
    rw [show 75 = 76-1 by omega, count_eq_oddBin 76 (by omega) (by omega), PlainFiniteMass76.count_76 165 (by omega)]
    norm_num
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=75) (b:=76)
    (by omega) (by omega) 212 (by omega) hg ((137111909577597479647673393:ℝ)/10000000000000000000000000000) 172
    ((695318392203032523:ℝ)/100000000000000000000) 272475693263 157233084418595 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_212,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_212,Next431RowsValues54.gap_212,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_212])

theorem bound_75_76_214 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 75 76 ≤ ((173623420613464803:ℝ)/25000000000000000000)+322905542255/w+184862454292955/w^2 := by
  have hg : 0 ≤ rowGap 214 := by norm_num [rowGap,Next431RowsValues54.gap_214,Next431Gap54.S]
  have hm : windowMass 75 76 ≤ (137111909577597479647673393:ℝ)/10000000000000000000000000000 := by
    rw [show 75 = 76-1 by omega, mass_eq_oddBin 76 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_76 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 75 76 ≤ 172 := by
    rw [show 75 = 76-1 by omega, count_eq_oddBin 76 (by omega) (by omega), PlainFiniteMass76.count_76 165 (by omega)]
    norm_num
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=75) (b:=76)
    (by omega) (by omega) 214 (by omega) hg ((137111909577597479647673393:ℝ)/10000000000000000000000000000) 172
    ((173623420613464803:ℝ)/25000000000000000000) 322905542255 184862454292955 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_214,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_214,Next431RowsValues54.gap_214,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_214])

theorem bound_76_91_201 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 76 91 ≤ ((9811024527436446169:ℝ)/100000000000000000000)+5248405067837/w+2978582276555781/w^2 := by
  have hg : 0 ≤ rowGap 201 := by norm_num [rowGap,Next431RowsValues54.gap_201,Next431Gap54.S]
  have hm := (PlainMiddleCertificate.inputs_76_91).1
  have hc := (PlainMiddleCertificate.inputs_76_91).2
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=76) (b:=91)
    (by omega) (by omega) 201 (by omega) hg ((383670146024837:ℝ)/2000000000000000) 7970
    ((9811024527436446169:ℝ)/100000000000000000000) 5248405067837 2978582276555781 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_201,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_201,Next431RowsValues54.gap_201,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_201])

theorem bound_76_91_202 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 76 91 ≤ ((9802006798264868383:ℝ)/100000000000000000000)+5713865873115/w+3230273022305468/w^2 := by
  have hg : 0 ≤ rowGap 202 := by norm_num [rowGap,Next431RowsValues54.gap_202,Next431Gap54.S]
  have hm := (PlainMiddleCertificate.inputs_76_91).1
  have hc := (PlainMiddleCertificate.inputs_76_91).2
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=76) (b:=91)
    (by omega) (by omega) 202 (by omega) hg ((383670146024837:ℝ)/2000000000000000) 7970
    ((9802006798264868383:ℝ)/100000000000000000000) 5713865873115 3230273022305468 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_202,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_202,Next431RowsValues54.gap_202,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_202])

theorem bound_76_91_204 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 76 91 ≤ ((9784904044592717981:ℝ)/100000000000000000000)+6776627197312/w+3801763673698021/w^2 := by
  have hg : 0 ≤ rowGap 204 := by norm_num [rowGap,Next431RowsValues54.gap_204,Next431Gap54.S]
  have hm := (PlainMiddleCertificate.inputs_76_91).1
  have hc := (PlainMiddleCertificate.inputs_76_91).2
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=76) (b:=91)
    (by omega) (by omega) 204 (by omega) hg ((383670146024837:ℝ)/2000000000000000) 7970
    ((9784904044592717981:ℝ)/100000000000000000000) 6776627197312 3801763673698021 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_204,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_204,Next431RowsValues54.gap_204,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_204])

theorem bound_91_103_187 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 91 103 ≤ ((837393506017941591:ℝ)/12500000000000000000)+5618160015536/w+3210595738138333/w^2 := by
  have hg : 0 ≤ rowGap 187 := by norm_num [rowGap,Next431RowsValues54.gap_187,Next431Gap54.S]
  have hm := (PlainMiddleCertificate.inputs_91_103).1
  have hc := (PlainMiddleCertificate.inputs_91_103).2
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=91) (b:=103)
    (by omega) (by omega) 187 (by omega) hg ((1287556022383173:ℝ)/10000000000000000) 27164
    ((837393506017941591:ℝ)/12500000000000000000) 5618160015536 3210595738138333 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_187,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_187,Next431RowsValues54.gap_187,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_187])

theorem bound_91_103_188 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 91 103 ≤ ((6688862334723929817:ℝ)/100000000000000000000)+6125588631110/w+3486983713911879/w^2 := by
  have hg : 0 ≤ rowGap 188 := by norm_num [rowGap,Next431RowsValues54.gap_188,Next431Gap54.S]
  have hm := (PlainMiddleCertificate.inputs_91_103).1
  have hc := (PlainMiddleCertificate.inputs_91_103).2
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=91) (b:=103)
    (by omega) (by omega) 188 (by omega) hg ((1287556022383173:ℝ)/10000000000000000) 27164
    ((6688862334723929817:ℝ)/100000000000000000000) 6125588631110 3486983713911879 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_188,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_188,Next431RowsValues54.gap_188,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_188])

theorem bound_91_103_190 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 91 103 ≤ ((208421478472133349:ℝ)/3125000000000000000)+7274625156824/w+4109178658465198/w^2 := by
  have hg : 0 ≤ rowGap 190 := by norm_num [rowGap,Next431RowsValues54.gap_190,Next431Gap54.S]
  have hm := (PlainMiddleCertificate.inputs_91_103).1
  have hc := (PlainMiddleCertificate.inputs_91_103).2
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=91) (b:=103)
    (by omega) (by omega) 190 (by omega) hg ((1287556022383173:ℝ)/10000000000000000) 27164
    ((208421478472133349:ℝ)/3125000000000000000) 7274625156824 4109178658465198 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_190,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_190,Next431RowsValues54.gap_190,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_190])

theorem bound_103_112_177 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 103 112 ≤ ((4565179273499277001:ℝ)/100000000000000000000)+5822254387379/w+3336341534945491/w^2 := by
  have hg : 0 ≤ rowGap 177 := by norm_num [rowGap,Next431RowsValues54.gap_177,Next431Gap54.S]
  have hm := (PlainMiddleCertificate.inputs_103_112).1
  have hc := (PlainMiddleCertificate.inputs_103_112).2
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=103) (b:=112)
    (by omega) (by omega) 177 (by omega) hg ((43053486995003:ℝ)/500000000000000) 64072
    ((4565179273499277001:ℝ)/100000000000000000000) 5822254387379 3336341534945491 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_177,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_177,Next431RowsValues54.gap_177,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_177])

theorem bound_103_112_178 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 103 112 ≤ ((911036840913181019:ℝ)/20000000000000000000)+6338675150630/w+3618487400619174/w^2 := by
  have hg : 0 ≤ rowGap 178 := by norm_num [rowGap,Next431RowsValues54.gap_178,Next431Gap54.S]
  have hm := (PlainMiddleCertificate.inputs_103_112).1
  have hc := (PlainMiddleCertificate.inputs_103_112).2
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=103) (b:=112)
    (by omega) (by omega) 178 (by omega) hg ((43053486995003:ℝ)/500000000000000) 64072
    ((911036840913181019:ℝ)/20000000000000000000) 6338675150630 3618487400619174 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_178,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_178,Next431RowsValues54.gap_178,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_178])

theorem bound_103_112_179 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 103 112 ≤ ((4545456630951614841:ℝ)/100000000000000000000)+6908006458453/w+3928486118828154/w^2 := by
  have hg : 0 ≤ rowGap 179 := by norm_num [rowGap,Next431RowsValues54.gap_179,Next431Gap54.S]
  have hm := (PlainMiddleCertificate.inputs_103_112).1
  have hc := (PlainMiddleCertificate.inputs_103_112).2
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=103) (b:=112)
    (by omega) (by omega) 179 (by omega) hg ((43053486995003:ℝ)/500000000000000) 64072
    ((4545456630951614841:ℝ)/100000000000000000000) 6908006458453 3928486118828154 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_179,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_179,Next431RowsValues54.gap_179,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_179])
end
end Section4.Next431Rows54
