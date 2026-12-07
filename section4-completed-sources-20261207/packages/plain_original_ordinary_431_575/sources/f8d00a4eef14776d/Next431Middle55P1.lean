import Section4.Next431Rows55_10
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
namespace Section4.Next431Middle55P1
open scoped BigOperators Classical
open PlainMiddleWindows PlainPsiWindowRational
open PlainFoldTableCertificate
open OrdinaryLowerParametric OrdinaryLowerNumerical
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section
open Next431MiddleSource55 Next431MiddleNumeric55
theorem middle_window_200 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (149/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 55 55 200 ≤ ((4811314672008436451:ℝ)/6250000000000000000)+253382477876809/w+155952703855093729/w^2 := by
  have h56 := Next431Rows55.bound_55_56_236 hlo hhi w hw hs
  have h57 := Next431Rows55.bound_56_57_235 hlo hhi w hw hs
  have h58 := Next431Rows55.bound_57_58_234 hlo hhi w hw hs
  have h59 := Next431Rows55.bound_58_59_233 hlo hhi w hw hs
  have h60 := Next431Rows55.bound_59_60_232 hlo hhi w hw hs
  have h61 := Next431Rows55.bound_60_61_231 hlo hhi w hw hs
  have h62 := Next431Rows55.bound_61_62_230 hlo hhi w hw hs
  have h63 := Next431Rows55.bound_62_63_229 hlo hhi w hw hs
  have h64 := Next431Rows55.bound_63_64_228 hlo hhi w hw hs
  have h65 := Next431Rows55.bound_64_65_227 hlo hhi w hw hs
  have h66 := Next431Rows55.bound_65_66_226 hlo hhi w hw hs
  have h67 := Next431Rows55.bound_66_67_225 hlo hhi w hw hs
  have h68 := Next431Rows55.bound_67_68_224 hlo hhi w hw hs
  have h69 := Next431Rows55.bound_68_69_223 hlo hhi w hw hs
  have h70 := Next431Rows55.bound_69_70_222 hlo hhi w hw hs
  have h71 := Next431Rows55.bound_70_71_221 hlo hhi w hw hs
  have h72 := Next431Rows55.bound_71_72_220 hlo hhi w hw hs
  have h73 := Next431Rows55.bound_72_73_219 hlo hhi w hw hs
  have h74 := Next431Rows55.bound_73_74_218 hlo hhi w hw hs
  have h75 := Next431Rows55.bound_74_75_217 hlo hhi w hw hs
  have h76 := Next431Rows55.bound_75_76_216 hlo hhi w hw hs
  have h91 := Next431Rows55.bound_76_91_206 hlo hhi w hw hs
  have h103 := Next431Rows55.bound_91_103_192 hlo hhi w hw hs
  have h112 := Next431Rows55.bound_103_112_182 hlo hhi w hw hs
  have h120 := Next431Rows55.bound_112_120_173 hlo hhi w hw hs
  have h127 := Next431Rows55.bound_120_127_166 hlo hhi w hw hs
  have h133 := Next431Rows55.bound_127_133_160 hlo hhi w hw hs
  have h138 := Next431Rows55.bound_133_138_154 hlo hhi w hw hs
  have h143 := Next431Rows55.bound_138_143_149 hlo hhi w hw hs
  have h147 := Next431Rows55.bound_143_147_145 hlo hhi w hw hs
  have h151 := Next431Rows55.bound_147_151_141 hlo hhi w hw hs
  have h155 := Next431Rows55.bound_151_155_137 hlo hhi w hw hs
  have h159 := Next431Rows55.bound_155_159_133 hlo hhi w hw hs
  have h162 := Next431Rows55.bound_159_162_130 hlo hhi w hw hs
  have h165 := Next431Rows55.bound_162_165_127 hlo hhi w hw hs
  have h166 := Next431Rows55.bound_165_166_124 hlo hhi w hw hs
  have h167 := Next431Rows55.bound_166_167_124 hlo hhi w hw hs
  have h168 := Next431Rows55.bound_167_168_123 hlo hhi w hw hs
  have h169 := Next431Rows55.bound_168_169_122 hlo hhi w hw hs
  have h170 := Next431Rows55.bound_169_170_121 hlo hhi w hw hs
  have h171 := Next431Rows55.bound_170_171_120 hlo hhi w hw hs
  have h172 := Next431Rows55.bound_171_172_119 hlo hhi w hw hs
  have h173 := Next431Rows55.bound_172_173_117 hlo hhi w hw hs
  have h174 := Next431Rows55.bound_173_174_117 hlo hhi w hw hs
  have h175 := Next431Rows55.bound_174_175_116 hlo hhi w hw hs
  have h176 := Next431Rows55.bound_175_176_114 hlo hhi w hw hs
  have h177 := Next431Rows55.bound_176_177_114 hlo hhi w hw hs
  have h178 := Next431Rows55.bound_177_178_114 hlo hhi w hw hs
  have h179 := Next431Rows55.bound_178_179_111 hlo hhi w hw hs
  have h180 := Next431Rows55.bound_179_180_111 hlo hhi w hw hs
  have h181 := Next431Rows55.bound_180_181_108 hlo hhi w hw hs
  have h182 := Next431Rows55.bound_181_182_108 hlo hhi w hw hs
  have h183 := Next431Rows55.bound_182_183_108 hlo hhi w hw hs
  have h184 := Next431Rows55.bound_183_184_105 hlo hhi w hw hs
  have h185 := Next431Rows55.bound_184_185_105 hlo hhi w hw hs
  have h186 := Next431Rows55.bound_185_186_105 hlo hhi w hw hs
  have h187 := Next431Rows55.bound_186_187_102 hlo hhi w hw hs
  have h188 := Next431Rows55.bound_187_188_102 hlo hhi w hw hs
  have h189 := Next431Rows55.bound_188_189_101 hlo hhi w hw hs
  have h190 := Next431Rows55.bound_189_190_99 hlo hhi w hw hs
  have h191 := Next431Rows55.bound_190_191_98 hlo hhi w hw hs
  have h192 := Next431Rows55.bound_191_192_98 hlo hhi w hw hs
  have h193 := Next431Rows55.bound_192_193_96 hlo hhi w hw hs
  have h194 := Next431Rows55.bound_193_194_95 hlo hhi w hw hs
  have h195 := Next431Rows55.bound_194_195_93 hlo hhi w hw hs
  have h196 := Next431Rows55.bound_195_196_93 hlo hhi w hw hs
  have h197 := Next431Rows55.bound_196_197_93 hlo hhi w hw hs
  have h198 := Next431Rows55.bound_197_198_90 hlo hhi w hw hs
  have h199 := Next431Rows55.bound_198_199_90 hlo hhi w hw hs
  have h200 := Next431Rows55.bound_199_200_90 hlo hhi w hw hs
  rw [Next361MiddleWindows.window_sum_split N 55 55 56 200 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 55 56 57 200 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 55 57 58 200 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 55 58 59 200 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 55 59 60 200 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 55 60 61 200 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 55 61 62 200 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 55 62 63 200 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 55 63 64 200 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 55 64 65 200 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 55 65 66 200 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 55 66 67 200 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 55 67 68 200 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 55 68 69 200 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 55 69 70 200 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 55 70 71 200 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 55 71 72 200 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 55 72 73 200 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 55 73 74 200 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 55 74 75 200 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 55 75 76 200 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 55 76 91 200 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 55 91 103 200 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 55 103 112 200 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 55 112 120 200 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 55 120 127 200 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 55 127 133 200 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 55 133 138 200 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 55 138 143 200 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 55 143 147 200 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 55 147 151 200 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 55 151 155 200 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 55 155 159 200 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 55 159 162 200 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 55 162 165 200 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 55 165 166 200 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 55 166 167 200 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 55 167 168 200 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 55 168 169 200 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 55 169 170 200 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 55 170 171 200 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 55 171 172 200 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 55 172 173 200 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 55 173 174 200 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 55 174 175 200 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 55 175 176 200 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 55 176 177 200 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 55 177 178 200 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 55 178 179 200 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 55 179 180 200 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 55 180 181 200 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 55 181 182 200 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 55 182 183 200 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 55 183 184 200 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 55 184 185 200 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 55 185 186 200 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 55 186 187 200 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 55 187 188 200 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 55 188 189 200 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 55 189 190 200 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 55 190 191 200 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 55 191 192 200 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 55 192 193 200 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 55 193 194 200 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 55 194 195 200 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 55 195 196 200 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 55 196 197 200 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 55 197 198 200 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 55 198 199 200 (by omega) (by omega)]
  simp only [div_eq_mul_inv] at h56 h57 h58 h59 h60 h61 h62 h63 h64 h65 h66 h67 h68 h69 h70 h71 h72 h73 h74 h75 h76 h91 h103 h112 h120 h127 h133 h138 h143 h147 h151 h155 h159 h162 h165 h166 h167 h168 h169 h170 h171 h172 h173 h174 h175 h176 h177 h178 h179 h180 h181 h182 h183 h184 h185 h186 h187 h188 h189 h190 h191 h192 h193 h194 h195 h196 h197 h198 h199 h200 ⊢
  linarith only [h56, h57, h58, h59, h60, h61, h62, h63, h64, h65, h66, h67, h68, h69, h70, h71, h72, h73, h74, h75, h76, h91, h103, h112, h120, h127, h133, h138, h143, h147, h151, h155, h159, h162, h165, h166, h167, h168, h169, h170, h171, h172, h173, h174, h175, h176, h177, h178, h179, h180, h181, h182, h183, h184, h185, h186, h187, h188, h189, h190, h191, h192, h193, h194, h195, h196, h197, h198, h199, h200]

theorem middle_window_201 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (149/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 55 55 201 ≤ ((3873895173419884713:ℝ)/5000000000000000000)+257001116014950/w+158237673789684764/w^2 := by
  have hp := middle_window_200 hlo hhi w hw hs
  have ht := Next431Rows55.bound_200_201_87 hlo hhi w hw hs
  rw [Next361MiddleWindows.window_sum_split N 55 55 200 201 (by omega) (by omega)]
  simp only [div_eq_mul_inv] at hp ht ⊢
  linarith only [hp, ht]

end
end Section4.Next431Middle55P1
