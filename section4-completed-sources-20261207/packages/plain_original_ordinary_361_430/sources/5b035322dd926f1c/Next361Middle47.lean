import Section4.Next361Rows47_04
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
namespace Section4.Next361Middle47
open scoped BigOperators Classical
open PlainMiddleWindows PlainPsiWindowRational
open PlainFoldTableCertificate
open OrdinaryLowerParametric OrdinaryLowerNumerical
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section
open Next361MiddleSource47 Next361MiddleNumeric47
theorem middle_window_175 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1027/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 47 47 175 ≤ ((7744015911528169693:ℝ)/10000000000000000000)+2066786706272/w+788480584494655/w^2 := by
  have h48 := Next361Rows47.bound_47_48 hlo hhi w hw hs
  have h49 := Next361Rows47.bound_48_49 hlo hhi w hw hs
  have h50 := Next361Rows47.bound_49_50 hlo hhi w hw hs
  have h51 := Next361Rows47.bound_50_51 hlo hhi w hw hs
  have h52 := Next361Rows47.bound_51_52 hlo hhi w hw hs
  have h53 := Next361Rows47.bound_52_53 hlo hhi w hw hs
  have h54 := Next361Rows47.bound_53_54 hlo hhi w hw hs
  have h55 := Next361Rows47.bound_54_55 hlo hhi w hw hs
  have h56 := Next361Rows47.bound_55_56 hlo hhi w hw hs
  have h57 := Next361Rows47.bound_56_57 hlo hhi w hw hs
  have h58 := Next361Rows47.bound_57_58 hlo hhi w hw hs
  have h59 := Next361Rows47.bound_58_59 hlo hhi w hw hs
  have h60 := Next361Rows47.bound_59_60 hlo hhi w hw hs
  have h61 := Next361Rows47.bound_60_61 hlo hhi w hw hs
  have h62 := Next361Rows47.bound_61_62 hlo hhi w hw hs
  have h63 := Next361Rows47.bound_62_63 hlo hhi w hw hs
  have h64 := Next361Rows47.bound_63_64 hlo hhi w hw hs
  have h65 := Next361Rows47.bound_64_65 hlo hhi w hw hs
  have h66 := Next361Rows47.bound_65_66 hlo hhi w hw hs
  have h67 := Next361Rows47.bound_66_67 hlo hhi w hw hs
  have h68 := Next361Rows47.bound_67_68 hlo hhi w hw hs
  have h69 := Next361Rows47.bound_68_69 hlo hhi w hw hs
  have h70 := Next361Rows47.bound_69_70 hlo hhi w hw hs
  have h71 := Next361Rows47.bound_70_71 hlo hhi w hw hs
  have h72 := Next361Rows47.bound_71_72 hlo hhi w hw hs
  have h73 := Next361Rows47.bound_72_73 hlo hhi w hw hs
  have h74 := Next361Rows47.bound_73_74 hlo hhi w hw hs
  have h75 := Next361Rows47.bound_74_75 hlo hhi w hw hs
  have h76 := Next361Rows47.bound_75_76 hlo hhi w hw hs
  have h91 := Next361Rows47.bound_76_91 hlo hhi w hw hs
  have h103 := Next361Rows47.bound_91_103 hlo hhi w hw hs
  have h112 := Next361Rows47.bound_103_112 hlo hhi w hw hs
  have h120 := Next361Rows47.bound_112_120 hlo hhi w hw hs
  have h127 := Next361Rows47.bound_120_127 hlo hhi w hw hs
  have h133 := Next361Rows47.bound_127_133 hlo hhi w hw hs
  have h138 := Next361Rows47.bound_133_138 hlo hhi w hw hs
  have h143 := Next361Rows47.bound_138_143 hlo hhi w hw hs
  have h147 := Next361Rows47.bound_143_147 hlo hhi w hw hs
  have h151 := Next361Rows47.bound_147_151 hlo hhi w hw hs
  have h155 := Next361Rows47.bound_151_155 hlo hhi w hw hs
  have h159 := Next361Rows47.bound_155_159 hlo hhi w hw hs
  have h162 := Next361Rows47.bound_159_162 hlo hhi w hw hs
  have h165 := Next361Rows47.bound_162_165 hlo hhi w hw hs
  have h166 := Next361Rows47.bound_165_166 hlo hhi w hw hs
  have h167 := Next361Rows47.bound_166_167 hlo hhi w hw hs
  have h168 := Next361Rows47.bound_167_168 hlo hhi w hw hs
  have h169 := Next361Rows47.bound_168_169 hlo hhi w hw hs
  have h170 := Next361Rows47.bound_169_170 hlo hhi w hw hs
  have h171 := Next361Rows47.bound_170_171 hlo hhi w hw hs
  have h172 := Next361Rows47.bound_171_172 hlo hhi w hw hs
  have h173 := Next361Rows47.bound_172_173 hlo hhi w hw hs
  have h174 := Next361Rows47.bound_173_174 hlo hhi w hw hs
  have h175 := Next361Rows47.bound_174_175 hlo hhi w hw hs
  rw [Next361MiddleWindows.window_sum_split N 47 47 48 175 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 47 48 49 175 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 47 49 50 175 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 47 50 51 175 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 47 51 52 175 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 47 52 53 175 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 47 53 54 175 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 47 54 55 175 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 47 55 56 175 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 47 56 57 175 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 47 57 58 175 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 47 58 59 175 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 47 59 60 175 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 47 60 61 175 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 47 61 62 175 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 47 62 63 175 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 47 63 64 175 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 47 64 65 175 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 47 65 66 175 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 47 66 67 175 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 47 67 68 175 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 47 68 69 175 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 47 69 70 175 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 47 70 71 175 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 47 71 72 175 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 47 72 73 175 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 47 73 74 175 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 47 74 75 175 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 47 75 76 175 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 47 76 91 175 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 47 91 103 175 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 47 103 112 175 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 47 112 120 175 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 47 120 127 175 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 47 127 133 175 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 47 133 138 175 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 47 138 143 175 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 47 143 147 175 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 47 147 151 175 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 47 151 155 175 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 47 155 159 175 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 47 159 162 175 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 47 162 165 175 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 47 165 166 175 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 47 166 167 175 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 47 167 168 175 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 47 168 169 175 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 47 169 170 175 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 47 170 171 175 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 47 171 172 175 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 47 172 173 175 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 47 173 174 175 (by omega) (by omega)]
  simp only [div_eq_mul_inv] at h48 h49 h50 h51 h52 h53 h54 h55 h56 h57 h58 h59 h60 h61 h62 h63 h64 h65 h66 h67 h68 h69 h70 h71 h72 h73 h74 h75 h76 h91 h103 h112 h120 h127 h133 h138 h143 h147 h151 h155 h159 h162 h165 h166 h167 h168 h169 h170 h171 h172 h173 h174 h175 ⊢
  linarith only [h48, h49, h50, h51, h52, h53, h54, h55, h56, h57, h58, h59, h60, h61, h62, h63, h64, h65, h66, h67, h68, h69, h70, h71, h72, h73, h74, h75, h76, h91, h103, h112, h120, h127, h133, h138, h143, h147, h151, h155, h159, h162, h165, h166, h167, h168, h169, h170, h171, h172, h173, h174, h175]

theorem middle_window_176 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1027/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 47 47 176 ≤ ((77984862391670080077:ℝ)/100000000000000000000)+2118234702516/w+808485721154278/w^2 := by
  have hp := middle_window_175 hlo hhi w hw hs
  have ht := Next361Rows47.bound_175_176 hlo hhi w hw hs
  rw [Next361MiddleWindows.window_sum_split N 47 47 175 176 (by omega) (by omega)]
  simp only [div_eq_mul_inv] at hp ht ⊢
  linarith only [hp, ht]

theorem middle_window_177 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1027/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 47 47 177 ≤ ((78556331783239102341:ℝ)/100000000000000000000)+2156115410741/w+823622319902161/w^2 := by
  have hp := middle_window_176 hlo hhi w hw hs
  have ht := Next361Rows47.bound_176_177 hlo hhi w hw hs
  rw [Next361MiddleWindows.window_sum_split N 47 47 176 177 (by omega) (by omega)]
  simp only [div_eq_mul_inv] at hp ht ⊢
  linarith only [hp, ht]

theorem middle_window_178 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1027/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 47 47 178 ≤ ((79124429693092616049:ℝ)/100000000000000000000)+2198986841686/w+840673157266428/w^2 := by
  have hp := middle_window_177 hlo hhi w hw hs
  have ht := Next361Rows47.bound_177_178 hlo hhi w hw hs
  rw [Next361MiddleWindows.window_sum_split N 47 47 177 178 (by omega) (by omega)]
  simp only [div_eq_mul_inv] at hp ht ⊢
  linarith only [hp, ht]

theorem middle_window_179 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1027/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 47 47 179 ≤ ((79717293354353539347:ℝ)/100000000000000000000)+2229369798507/w+853206682187036/w^2 := by
  have hp := middle_window_178 hlo hhi w hw hs
  have ht := Next361Rows47.bound_178_179 hlo hhi w hw hs
  rw [Next361MiddleWindows.window_sum_split N 47 47 178 179 (by omega) (by omega)]
  simp only [div_eq_mul_inv] at hp ht ⊢
  linarith only [hp, ht]

end
end Section4.Next361Middle47
