import Section4.Next431Rows50_05
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
namespace Section4.Next431Middle50P1
open scoped BigOperators Classical
open PlainMiddleWindows PlainPsiWindowRational
open PlainFoldTableCertificate
open OrdinaryLowerParametric OrdinaryLowerNumerical
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section
open Next431MiddleSource50 Next431MiddleNumeric50
theorem middle_window_184 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (543/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 50 50 184 ≤ ((19270561193115432803:ℝ)/25000000000000000000)+12321611204174/w+5529228157840619/w^2 := by
  have h51 := Next431Rows50.bound_50_51_217 hlo hhi w hw hs
  have h52 := Next431Rows50.bound_51_52_216 hlo hhi w hw hs
  have h53 := Next431Rows50.bound_52_53_215 hlo hhi w hw hs
  have h54 := Next431Rows50.bound_53_54_214 hlo hhi w hw hs
  have h55 := Next431Rows50.bound_54_55_213 hlo hhi w hw hs
  have h56 := Next431Rows50.bound_55_56_212 hlo hhi w hw hs
  have h57 := Next431Rows50.bound_56_57_211 hlo hhi w hw hs
  have h58 := Next431Rows50.bound_57_58_210 hlo hhi w hw hs
  have h59 := Next431Rows50.bound_58_59_209 hlo hhi w hw hs
  have h60 := Next431Rows50.bound_59_60_208 hlo hhi w hw hs
  have h61 := Next431Rows50.bound_60_61_207 hlo hhi w hw hs
  have h62 := Next431Rows50.bound_61_62_206 hlo hhi w hw hs
  have h63 := Next431Rows50.bound_62_63_205 hlo hhi w hw hs
  have h64 := Next431Rows50.bound_63_64_203 hlo hhi w hw hs
  have h65 := Next431Rows50.bound_64_65_202 hlo hhi w hw hs
  have h66 := Next431Rows50.bound_65_66_201 hlo hhi w hw hs
  have h67 := Next431Rows50.bound_66_67_200 hlo hhi w hw hs
  have h68 := Next431Rows50.bound_67_68_199 hlo hhi w hw hs
  have h69 := Next431Rows50.bound_68_69_198 hlo hhi w hw hs
  have h70 := Next431Rows50.bound_69_70_197 hlo hhi w hw hs
  have h71 := Next431Rows50.bound_70_71_196 hlo hhi w hw hs
  have h72 := Next431Rows50.bound_71_72_195 hlo hhi w hw hs
  have h73 := Next431Rows50.bound_72_73_194 hlo hhi w hw hs
  have h74 := Next431Rows50.bound_73_74_193 hlo hhi w hw hs
  have h75 := Next431Rows50.bound_74_75_192 hlo hhi w hw hs
  have h76 := Next431Rows50.bound_75_76_191 hlo hhi w hw hs
  have h91 := Next431Rows50.bound_76_91_181 hlo hhi w hw hs
  have h103 := Next431Rows50.bound_91_103_167 hlo hhi w hw hs
  have h112 := Next431Rows50.bound_103_112_157 hlo hhi w hw hs
  have h120 := Next431Rows50.bound_112_120_149 hlo hhi w hw hs
  have h127 := Next431Rows50.bound_120_127_142 hlo hhi w hw hs
  have h133 := Next431Rows50.bound_127_133_136 hlo hhi w hw hs
  have h138 := Next431Rows50.bound_133_138_130 hlo hhi w hw hs
  have h143 := Next431Rows50.bound_138_143_126 hlo hhi w hw hs
  have h147 := Next431Rows50.bound_143_147_121 hlo hhi w hw hs
  have h151 := Next431Rows50.bound_147_151_117 hlo hhi w hw hs
  have h155 := Next431Rows50.bound_151_155_114 hlo hhi w hw hs
  have h159 := Next431Rows50.bound_155_159_108 hlo hhi w hw hs
  have h162 := Next431Rows50.bound_159_162_105 hlo hhi w hw hs
  have h165 := Next431Rows50.bound_162_165_102 hlo hhi w hw hs
  have h166 := Next431Rows50.bound_165_166_99 hlo hhi w hw hs
  have h167 := Next431Rows50.bound_166_167_98 hlo hhi w hw hs
  have h168 := Next431Rows50.bound_167_168_96 hlo hhi w hw hs
  have h169 := Next431Rows50.bound_168_169_96 hlo hhi w hw hs
  have h170 := Next431Rows50.bound_169_170_95 hlo hhi w hw hs
  have h171 := Next431Rows50.bound_170_171_93 hlo hhi w hw hs
  have h172 := Next431Rows50.bound_171_172_93 hlo hhi w hw hs
  have h173 := Next431Rows50.bound_172_173_93 hlo hhi w hw hs
  have h174 := Next431Rows50.bound_173_174_90 hlo hhi w hw hs
  have h175 := Next431Rows50.bound_174_175_90 hlo hhi w hw hs
  have h176 := Next431Rows50.bound_175_176_90 hlo hhi w hw hs
  have h177 := Next431Rows50.bound_176_177_87 hlo hhi w hw hs
  have h178 := Next431Rows50.bound_177_178_87 hlo hhi w hw hs
  have h179 := Next431Rows50.bound_178_179_87 hlo hhi w hw hs
  have h180 := Next431Rows50.bound_179_180_84 hlo hhi w hw hs
  have h181 := Next431Rows50.bound_180_181_84 hlo hhi w hw hs
  have h182 := Next431Rows50.bound_181_182_84 hlo hhi w hw hs
  have h183 := Next431Rows50.bound_182_183_81 hlo hhi w hw hs
  have h184 := Next431Rows50.bound_183_184_81 hlo hhi w hw hs
  rw [Next361MiddleWindows.window_sum_split N 50 50 51 184 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 50 51 52 184 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 50 52 53 184 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 50 53 54 184 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 50 54 55 184 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 50 55 56 184 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 50 56 57 184 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 50 57 58 184 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 50 58 59 184 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 50 59 60 184 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 50 60 61 184 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 50 61 62 184 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 50 62 63 184 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 50 63 64 184 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 50 64 65 184 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 50 65 66 184 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 50 66 67 184 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 50 67 68 184 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 50 68 69 184 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 50 69 70 184 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 50 70 71 184 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 50 71 72 184 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 50 72 73 184 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 50 73 74 184 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 50 74 75 184 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 50 75 76 184 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 50 76 91 184 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 50 91 103 184 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 50 103 112 184 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 50 112 120 184 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 50 120 127 184 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 50 127 133 184 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 50 133 138 184 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 50 138 143 184 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 50 143 147 184 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 50 147 151 184 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 50 151 155 184 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 50 155 159 184 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 50 159 162 184 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 50 162 165 184 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 50 165 166 184 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 50 166 167 184 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 50 167 168 184 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 50 168 169 184 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 50 169 170 184 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 50 170 171 184 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 50 171 172 184 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 50 172 173 184 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 50 173 174 184 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 50 174 175 184 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 50 175 176 184 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 50 176 177 184 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 50 177 178 184 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 50 178 179 184 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 50 179 180 184 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 50 180 181 184 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 50 181 182 184 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 50 182 183 184 (by omega) (by omega)]
  simp only [div_eq_mul_inv] at h51 h52 h53 h54 h55 h56 h57 h58 h59 h60 h61 h62 h63 h64 h65 h66 h67 h68 h69 h70 h71 h72 h73 h74 h75 h76 h91 h103 h112 h120 h127 h133 h138 h143 h147 h151 h155 h159 h162 h165 h166 h167 h168 h169 h170 h171 h172 h173 h174 h175 h176 h177 h178 h179 h180 h181 h182 h183 h184 ⊢
  linarith only [h51, h52, h53, h54, h55, h56, h57, h58, h59, h60, h61, h62, h63, h64, h65, h66, h67, h68, h69, h70, h71, h72, h73, h74, h75, h76, h91, h103, h112, h120, h127, h133, h138, h143, h147, h151, h155, h159, h162, h165, h166, h167, h168, h169, h170, h171, h172, h173, h174, h175, h176, h177, h178, h179, h180, h181, h182, h183, h184]

theorem middle_window_185 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (543/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 50 50 185 ≤ ((77608904837034830783:ℝ)/100000000000000000000)+12563218066779/w+5640184420166916/w^2 := by
  have hp := middle_window_184 hlo hhi w hw hs
  have ht := Next431Rows50.bound_184_185_81 hlo hhi w hw hs
  rw [Next361MiddleWindows.window_sum_split N 50 50 184 185 (by omega) (by omega)]
  simp only [div_eq_mul_inv] at hp ht ⊢
  linarith only [hp, ht]

theorem middle_window_186 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (543/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 50 50 186 ≤ ((39066315955510122127:ℝ)/50000000000000000000)+12836659553249/w+5765213731103037/w^2 := by
  have hp := middle_window_185 hlo hhi w hw hs
  have ht := Next431Rows50.bound_185_186_81 hlo hhi w hw hs
  rw [Next361MiddleWindows.window_sum_split N 50 50 185 186 (by omega) (by omega)]
  simp only [div_eq_mul_inv] at hp ht ⊢
  linarith only [hp, ht]

theorem middle_window_187 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (543/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 50 50 187 ≤ ((78676071176898380417:ℝ)/100000000000000000000)+13049936457922/w+5864711346937745/w^2 := by
  have hp := middle_window_186 hlo hhi w hw hs
  have ht := Next431Rows50.bound_186_187_77 hlo hhi w hw hs
  rw [Next361MiddleWindows.window_sum_split N 50 50 186 187 (by omega) (by omega)]
  simp only [div_eq_mul_inv] at hp ht ⊢
  linarith only [hp, ht]

theorem middle_window_188 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (543/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 50 50 188 ≤ ((79216524551099503649:ℝ)/100000000000000000000)+13291340045280/w+5976836987524922/w^2 := by
  have hp := middle_window_187 hlo hhi w hw hs
  have ht := Next431Rows50.bound_187_188_77 hlo hhi w hw hs
  rw [Next361MiddleWindows.window_sum_split N 50 50 187 188 (by omega) (by omega)]
  simp only [div_eq_mul_inv] at hp ht ⊢
  linarith only [hp, ht]

end
end Section4.Next431Middle50P1
