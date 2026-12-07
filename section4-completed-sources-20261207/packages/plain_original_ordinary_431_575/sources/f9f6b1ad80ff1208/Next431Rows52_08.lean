import Section4.Next431RowsValues52
import Section4.Next431Rows52_07
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
namespace Section4.Next431Rows52
open scoped BigOperators Classical
open PlainMiddleWindows PlainPsiWindowRational
open PlainFoldTableCertificate
open OrdinaryLowerParametric OrdinaryLowerNumerical
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section
open Next431MiddleSource52 Next431MiddleNumeric52

theorem bound_180_181_93 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1129/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 52 180 181 ≤ ((249041910892111783:ℝ)/50000000000000000000)+511703863299/w+266341567582555/w^2 := by
  have hg : 0 ≤ rowGap 93 := by norm_num [rowGap,Next431RowsValues52.gap_93,Next431Gap52.S]
  have hm := (Next361Tails.inputs_180_181).1
  have hc := (Next361Tails.inputs_180_181).2
  exact Next431Scaled52.row_window_bound_coeffs hlo hhi w hw hs (a:=180) (b:=181)
    (by omega) (by omega) 93 (by omega) hg ((5564473892772799:ℝ)/1000000000000000000) 35120418
    ((249041910892111783:ℝ)/50000000000000000000) 511703863299 266341567582555 hm hc
    (by norm_num [rowGap,Next431RowsValues52.gap_93,Next431Gap52.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues52.row_93,Next431RowsValues52.gap_93,Next431Gap52.S])
    (by norm_num [rowMass,Next431RowsValues52.row_93])

theorem bound_180_181_96 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1129/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 52 180 181 ≤ ((481158600392926323:ℝ)/100000000000000000000)+765323408066/w+392078606736904/w^2 := by
  have hg : 0 ≤ rowGap 96 := by norm_num [rowGap,Next431RowsValues52.gap_96,Next431Gap52.S]
  have hm := (Next361Tails.inputs_180_181).1
  have hc := (Next361Tails.inputs_180_181).2
  exact Next431Scaled52.row_window_bound_coeffs hlo hhi w hw hs (a:=180) (b:=181)
    (by omega) (by omega) 96 (by omega) hg ((5564473892772799:ℝ)/1000000000000000000) 35120418
    ((481158600392926323:ℝ)/100000000000000000000) 765323408066 392078606736904 hm hc
    (by norm_num [rowGap,Next431RowsValues52.gap_96,Next431Gap52.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues52.row_96,Next431RowsValues52.gap_96,Next431Gap52.S])
    (by norm_num [rowMass,Next431RowsValues52.row_96])

theorem bound_181_182_93 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1129/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 52 181 182 ≤ ((19809242291932793:ℝ)/4000000000000000000)+578953935697/w+300075540070679/w^2 := by
  have hg : 0 ≤ rowGap 93 := by norm_num [rowGap,Next431RowsValues52.gap_93,Next431Gap52.S]
  have hm := (Next431Tails.inputs_181_182).1
  have hc := (Next431Tails.inputs_181_182).2
  exact Next431Scaled52.row_window_bound_coeffs hlo hhi w hw hs (a:=181) (b:=182)
    (by omega) (by omega) 93 (by omega) hg ((5532603487010217:ℝ)/1000000000000000000) 39568658
    ((19809242291932793:ℝ)/4000000000000000000) 578953935697 300075540070679 hm hc
    (by norm_num [rowGap,Next431RowsValues52.gap_93,Next431Gap52.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues52.row_93,Next431RowsValues52.gap_93,Next431Gap52.S])
    (by norm_num [rowMass,Next431RowsValues52.row_93])

theorem bound_182_183_90 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1129/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 52 182 183 ≤ ((100959657075954961:ℝ)/20000000000000000000)+495023256226/w+259224419909213/w^2 := by
  have hg : 0 ≤ rowGap 90 := by norm_num [rowGap,Next431RowsValues52.gap_90,Next431Gap52.S]
  have hm := (Next431Tails.inputs_182_183).1
  have hc := (Next431Tails.inputs_182_183).2
  exact Next431Scaled52.row_window_bound_coeffs hlo hhi w hw hs (a:=182) (b:=183)
    (by omega) (by omega) 90 (by omega) hg ((5501141663926959:ℝ)/1000000000000000000) 44582104
    ((100959657075954961:ℝ)/20000000000000000000) 495023256226 259224419909213 hm hc
    (by norm_num [rowGap,Next431RowsValues52.gap_90,Next431Gap52.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues52.row_90,Next431RowsValues52.gap_90,Next431Gap52.S])
    (by norm_num [rowMass,Next431RowsValues52.row_90])

theorem bound_182_183_93 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1129/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 52 182 183 ≤ ((246207432809051701:ℝ)/50000000000000000000)+655057178743/w+338095846851495/w^2 := by
  have hg : 0 ≤ rowGap 93 := by norm_num [rowGap,Next431RowsValues52.gap_93,Next431Gap52.S]
  have hm := (Next431Tails.inputs_182_183).1
  have hc := (Next431Tails.inputs_182_183).2
  exact Next431Scaled52.row_window_bound_coeffs hlo hhi w hw hs (a:=182) (b:=183)
    (by omega) (by omega) 93 (by omega) hg ((5501141663926959:ℝ)/1000000000000000000) 44582104
    ((246207432809051701:ℝ)/50000000000000000000) 655057178743 338095846851495 hm hc
    (by norm_num [rowGap,Next431RowsValues52.gap_93,Next431Gap52.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues52.row_93,Next431RowsValues52.gap_93,Next431Gap52.S])
    (by norm_num [rowMass,Next431RowsValues52.row_93])

theorem bound_183_184_90 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1129/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 52 183 184 ≤ ((250973937660533357:ℝ)/50000000000000000000)+560134953430/w+292080395978789/w^2 := by
  have hg : 0 ≤ rowGap 90 := by norm_num [rowGap,Next431RowsValues52.gap_90,Next431Gap52.S]
  have hm := (Next431Tails.inputs_183_184).1
  have hc := (Next431Tails.inputs_183_184).2
  exact Next431Scaled52.row_window_bound_coeffs hlo hhi w hw hs (a:=183) (b:=184)
    (by omega) (by omega) 90 (by omega) hg ((5470078742385063:ℝ)/1000000000000000000) 50232762
    ((250973937660533357:ℝ)/50000000000000000000) 560134953430 292080395978789 hm hc
    (by norm_num [rowGap,Next431RowsValues52.gap_90,Next431Gap52.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues52.row_90,Next431RowsValues52.gap_90,Next431Gap52.S])
    (by norm_num [rowMass,Next431RowsValues52.row_90])

theorem bound_183_184_93 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1129/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 52 183 184 ≤ ((244817190085704021:ℝ)/50000000000000000000)+741180565484/w+380948557476776/w^2 := by
  have hg : 0 ≤ rowGap 93 := by norm_num [rowGap,Next431RowsValues52.gap_93,Next431Gap52.S]
  have hm := (Next431Tails.inputs_183_184).1
  have hc := (Next431Tails.inputs_183_184).2
  exact Next431Scaled52.row_window_bound_coeffs hlo hhi w hw hs (a:=183) (b:=184)
    (by omega) (by omega) 93 (by omega) hg ((5470078742385063:ℝ)/1000000000000000000) 50232762
    ((244817190085704021:ℝ)/50000000000000000000) 741180565484 380948557476776 hm hc
    (by norm_num [rowGap,Next431RowsValues52.gap_93,Next431Gap52.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues52.row_93,Next431RowsValues52.gap_93,Next431Gap52.S])
    (by norm_num [rowMass,Next431RowsValues52.row_93])

theorem bound_184_185_90 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1129/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 52 184 185 ≤ ((62391652884704791:ℝ)/12500000000000000000)+633824337022/w+329113607244708/w^2 := by
  have hg : 0 ≤ rowGap 90 := by norm_num [rowGap,Next431RowsValues52.gap_90,Next431Gap52.S]
  have hm := (Next431Tails.inputs_184_185).1
  have hc := (Next431Tails.inputs_184_185).2
  exact Next431Scaled52.row_window_bound_coeffs hlo hhi w hw hs (a:=184) (b:=185)
    (by omega) (by omega) 90 (by omega) hg ((1359851374721289:ℝ)/250000000000000000) 56601832
    ((62391652884704791:ℝ)/12500000000000000000) 633824337022 329113607244708 hm hc
    (by norm_num [rowGap,Next431RowsValues52.gap_90,Next431Gap52.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues52.row_90,Next431RowsValues52.gap_90,Next431Gap52.S])
    (by norm_num [rowMass,Next431RowsValues52.row_90])

theorem bound_185_186_87 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1129/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 52 185 186 ≤ ((127656415893282819:ℝ)/25000000000000000000)+536317928812/w+281634311502998/w^2 := by
  have hg : 0 ≤ rowGap 87 := by norm_num [rowGap,Next431RowsValues52.gap_87,Next431Gap52.S]
  have hm := (Next431Tails.inputs_185_186).1
  have hc := (Next431Tails.inputs_185_186).2
  exact Next431Scaled52.row_window_bound_coeffs hlo hhi w hw hs (a:=185) (b:=186)
    (by omega) (by omega) 87 (by omega) hg ((5409113235993019:ℝ)/1000000000000000000) 63780880
    ((127656415893282819:ℝ)/25000000000000000000) 536317928812 281634311502998 hm hc
    (by norm_num [rowGap,Next431RowsValues52.gap_87,Next431Gap52.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues52.row_87,Next431RowsValues52.gap_87,Next431Gap52.S])
    (by norm_num [rowMass,Next431RowsValues52.row_87])

theorem bound_185_186_90 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1129/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 52 185 186 ≤ ((496353530551540319:ℝ)/100000000000000000000)+717222712773/w+370856467862062/w^2 := by
  have hg : 0 ≤ rowGap 90 := by norm_num [rowGap,Next431RowsValues52.gap_90,Next431Gap52.S]
  have hm := (Next431Tails.inputs_185_186).1
  have hc := (Next431Tails.inputs_185_186).2
  exact Next431Scaled52.row_window_bound_coeffs hlo hhi w hw hs (a:=185) (b:=186)
    (by omega) (by omega) 90 (by omega) hg ((5409113235993019:ℝ)/1000000000000000000) 63780880
    ((496353530551540319:ℝ)/100000000000000000000) 717222712773 370856467862062 hm hc
    (by norm_num [rowGap,Next431RowsValues52.gap_90,Next431Gap52.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues52.row_90,Next431RowsValues52.gap_90,Next431Gap52.S])
    (by norm_num [rowMass,Next431RowsValues52.row_90])

theorem bound_186_187_87 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1129/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 52 186 187 ≤ ((253900603487898551:ℝ)/50000000000000000000)+606929965182/w+317367061521472/w^2 := by
  have hg : 0 ≤ rowGap 87 := by norm_num [rowGap,Next431RowsValues52.gap_87,Next431Gap52.S]
  have hm := (Next431Tails.inputs_186_187).1
  have hc := (Next431Tails.inputs_186_187).2
  exact Next431Scaled52.row_window_bound_coeffs hlo hhi w hw hs (a:=186) (b:=187)
    (by omega) (by omega) 87 (by omega) hg ((1344798364953619:ℝ)/250000000000000000) 71873169
    ((253900603487898551:ℝ)/50000000000000000000) 606929965182 317367061521472 hm hc
    (by norm_num [rowGap,Next431RowsValues52.gap_87,Next431Gap52.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues52.row_87,Next431RowsValues52.gap_87,Next431Gap52.S])
    (by norm_num [rowMass,Next431RowsValues52.row_87])

theorem bound_186_187_90 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1129/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 52 186 187 ≤ ((493608018322158169:ℝ)/100000000000000000000)+811610744304/w+417909404658466/w^2 := by
  have hg : 0 ≤ rowGap 90 := by norm_num [rowGap,Next431RowsValues52.gap_90,Next431Gap52.S]
  have hm := (Next431Tails.inputs_186_187).1
  have hc := (Next431Tails.inputs_186_187).2
  exact Next431Scaled52.row_window_bound_coeffs hlo hhi w hw hs (a:=186) (b:=187)
    (by omega) (by omega) 90 (by omega) hg ((1344798364953619:ℝ)/250000000000000000) 71873169
    ((493608018322158169:ℝ)/100000000000000000000) 811610744304 417909404658466 hm hc
    (by norm_num [rowGap,Next431RowsValues52.gap_90,Next431Gap52.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues52.row_90,Next431RowsValues52.gap_90,Next431Gap52.S])
    (by norm_num [rowMass,Next431RowsValues52.row_90])

theorem bound_187_188_87 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1129/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 52 187 188 ≤ ((505011126293945593:ℝ)/100000000000000000000)+686851826920/w+357646610683430/w^2 := by
  have hg : 0 ≤ rowGap 87 := by norm_num [rowGap,Next431RowsValues52.gap_87,Next431Gap52.S]
  have hm := (Next431Tails.inputs_187_188).1
  have hc := (Next431Tails.inputs_187_188).2
  exact Next431Scaled52.row_window_bound_coeffs hlo hhi w hw hs (a:=187) (b:=188)
    (by omega) (by omega) 87 (by omega) hg ((534963783145047:ℝ)/100000000000000000) 80995158
    ((505011126293945593:ℝ)/100000000000000000000) 686851826920 357646610683430 hm hc
    (by norm_num [rowGap,Next431RowsValues52.gap_87,Next431Gap52.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues52.row_87,Next431RowsValues52.gap_87,Next431Gap52.S])
    (by norm_num [rowMass,Next431RowsValues52.row_87])

theorem bound_187_188_90 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1129/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 52 187 188 ≤ ((61361990148951323:ℝ)/12500000000000000000)+918438208917/w+470949573129277/w^2 := by
  have hg : 0 ≤ rowGap 90 := by norm_num [rowGap,Next431RowsValues52.gap_90,Next431Gap52.S]
  have hm := (Next431Tails.inputs_187_188).1
  have hc := (Next431Tails.inputs_187_188).2
  exact Next431Scaled52.row_window_bound_coeffs hlo hhi w hw hs (a:=187) (b:=188)
    (by omega) (by omega) 90 (by omega) hg ((534963783145047:ℝ)/100000000000000000) 80995158
    ((61361990148951323:ℝ)/12500000000000000000) 918438208917 470949573129277 hm hc
    (by norm_num [rowGap,Next431RowsValues52.gap_90,Next431Gap52.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues52.row_90,Next431RowsValues52.gap_90,Next431Gap52.S])
    (by norm_num [rowMass,Next431RowsValues52.row_90])

theorem bound_188_189_84 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1129/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 52 188 189 ≤ ((517627007472313579:ℝ)/100000000000000000000)+578951901018/w+304856080853363/w^2 := by
  have hg : 0 ≤ rowGap 84 := by norm_num [rowGap,Next431RowsValues52.gap_84,Next431Gap52.S]
  have hm := (Next431Tails.inputs_188_189).1
  have hc := (Next431Tails.inputs_188_189).2
  exact Next431Scaled52.row_window_bound_coeffs hlo hhi w hw hs (a:=188) (b:=189)
    (by omega) (by omega) 84 (by omega) hg ((1064087681989361:ℝ)/200000000000000000) 91278183
    ((517627007472313579:ℝ)/100000000000000000000) 578951901018 304856080853363 hm hc
    (by norm_num [rowGap,Next431RowsValues52.gap_84,Next431Gap52.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues52.row_84,Next431RowsValues52.gap_84,Next431Gap52.S])
    (by norm_num [rowMass,Next431RowsValues52.row_84])
end
end Section4.Next431Rows52
