import Section4.Next431Rows55_10
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
namespace Section4.Next431Middle55P2
open scoped BigOperators Classical
open PlainMiddleWindows PlainPsiWindowRational
open PlainFoldTableCertificate
open OrdinaryLowerParametric OrdinaryLowerNumerical
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section
open Next431MiddleSource55 Next431MiddleNumeric55
theorem middle_window_202 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (149/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 55 55 202 ≤ ((19354473575034679669:ℝ)/25000000000000000000)+315231493964327/w+192713787678818300/w^2 := by
  have h56 := Next431Rows55.bound_55_56_237 hlo hhi w hw hs
  have h57 := Next431Rows55.bound_56_57_236 hlo hhi w hw hs
  have h58 := Next431Rows55.bound_57_58_236 hlo hhi w hw hs
  have h59 := Next431Rows55.bound_58_59_235 hlo hhi w hw hs
  have h60 := Next431Rows55.bound_59_60_234 hlo hhi w hw hs
  have h61 := Next431Rows55.bound_60_61_233 hlo hhi w hw hs
  have h62 := Next431Rows55.bound_61_62_232 hlo hhi w hw hs
  have h63 := Next431Rows55.bound_62_63_231 hlo hhi w hw hs
  have h64 := Next431Rows55.bound_63_64_230 hlo hhi w hw hs
  have h65 := Next431Rows55.bound_64_65_229 hlo hhi w hw hs
  have h66 := Next431Rows55.bound_65_66_228 hlo hhi w hw hs
  have h67 := Next431Rows55.bound_66_67_227 hlo hhi w hw hs
  have h68 := Next431Rows55.bound_67_68_226 hlo hhi w hw hs
  have h69 := Next431Rows55.bound_68_69_225 hlo hhi w hw hs
  have h70 := Next431Rows55.bound_69_70_224 hlo hhi w hw hs
  have h71 := Next431Rows55.bound_70_71_223 hlo hhi w hw hs
  have h72 := Next431Rows55.bound_71_72_222 hlo hhi w hw hs
  have h73 := Next431Rows55.bound_72_73_221 hlo hhi w hw hs
  have h74 := Next431Rows55.bound_73_74_220 hlo hhi w hw hs
  have h75 := Next431Rows55.bound_74_75_219 hlo hhi w hw hs
  have h76 := Next431Rows55.bound_75_76_218 hlo hhi w hw hs
  have h91 := Next431Rows55.bound_76_91_208 hlo hhi w hw hs
  have h103 := Next431Rows55.bound_91_103_194 hlo hhi w hw hs
  have h112 := Next431Rows55.bound_103_112_184 hlo hhi w hw hs
  have h120 := Next431Rows55.bound_112_120_175 hlo hhi w hw hs
  have h127 := Next431Rows55.bound_120_127_167 hlo hhi w hw hs
  have h133 := Next431Rows55.bound_127_133_161 hlo hhi w hw hs
  have h138 := Next431Rows55.bound_133_138_157 hlo hhi w hw hs
  have h143 := Next431Rows55.bound_138_143_151 hlo hhi w hw hs
  have h147 := Next431Rows55.bound_143_147_146 hlo hhi w hw hs
  have h151 := Next431Rows55.bound_147_151_142 hlo hhi w hw hs
  have h155 := Next431Rows55.bound_151_155_139 hlo hhi w hw hs
  have h159 := Next431Rows55.bound_155_159_135 hlo hhi w hw hs
  have h162 := Next431Rows55.bound_159_162_131 hlo hhi w hw hs
  have h165 := Next431Rows55.bound_162_165_128 hlo hhi w hw hs
  have h166 := Next431Rows55.bound_165_166_127 hlo hhi w hw hs
  have h167 := Next431Rows55.bound_166_167_126 hlo hhi w hw hs
  have h168 := Next431Rows55.bound_167_168_124 hlo hhi w hw hs
  have h169 := Next431Rows55.bound_168_169_124 hlo hhi w hw hs
  have h170 := Next431Rows55.bound_169_170_123 hlo hhi w hw hs
  have h171 := Next431Rows55.bound_170_171_122 hlo hhi w hw hs
  have h172 := Next431Rows55.bound_171_172_121 hlo hhi w hw hs
  have h173 := Next431Rows55.bound_172_173_120 hlo hhi w hw hs
  have h174 := Next431Rows55.bound_173_174_119 hlo hhi w hw hs
  have h175 := Next431Rows55.bound_174_175_117 hlo hhi w hw hs
  have h176 := Next431Rows55.bound_175_176_117 hlo hhi w hw hs
  have h177 := Next431Rows55.bound_176_177_116 hlo hhi w hw hs
  have h178 := Next431Rows55.bound_177_178_114 hlo hhi w hw hs
  have h179 := Next431Rows55.bound_178_179_114 hlo hhi w hw hs
  have h180 := Next431Rows55.bound_179_180_114 hlo hhi w hw hs
  have h181 := Next431Rows55.bound_180_181_111 hlo hhi w hw hs
  have h182 := Next431Rows55.bound_181_182_111 hlo hhi w hw hs
  have h183 := Next431Rows55.bound_182_183_108 hlo hhi w hw hs
  have h184 := Next431Rows55.bound_183_184_108 hlo hhi w hw hs
  have h185 := Next431Rows55.bound_184_185_108 hlo hhi w hw hs
  have h186 := Next431Rows55.bound_185_186_105 hlo hhi w hw hs
  have h187 := Next431Rows55.bound_186_187_105 hlo hhi w hw hs
  have h188 := Next431Rows55.bound_187_188_105 hlo hhi w hw hs
  have h189 := Next431Rows55.bound_188_189_102 hlo hhi w hw hs
  have h190 := Next431Rows55.bound_189_190_102 hlo hhi w hw hs
  have h191 := Next431Rows55.bound_190_191_99 hlo hhi w hw hs
  have h192 := Next431Rows55.bound_191_192_99 hlo hhi w hw hs
  have h193 := Next431Rows55.bound_192_193_98 hlo hhi w hw hs
  have h194 := Next431Rows55.bound_193_194_98 hlo hhi w hw hs
  have h195 := Next431Rows55.bound_194_195_96 hlo hhi w hw hs
  have h196 := Next431Rows55.bound_195_196_95 hlo hhi w hw hs
  have h197 := Next431Rows55.bound_196_197_93 hlo hhi w hw hs
  have h198 := Next431Rows55.bound_197_198_93 hlo hhi w hw hs
  have h199 := Next431Rows55.bound_198_199_93 hlo hhi w hw hs
  have h200 := Next431Rows55.bound_199_200_90 hlo hhi w hw hs
  have h201 := Next431Rows55.bound_200_201_90 hlo hhi w hw hs
  have h202 := Next431Rows55.bound_201_202_90 hlo hhi w hw hs
  rw [Next361MiddleWindows.window_sum_split N 55 55 56 202 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 55 56 57 202 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 55 57 58 202 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 55 58 59 202 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 55 59 60 202 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 55 60 61 202 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 55 61 62 202 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 55 62 63 202 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 55 63 64 202 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 55 64 65 202 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 55 65 66 202 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 55 66 67 202 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 55 67 68 202 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 55 68 69 202 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 55 69 70 202 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 55 70 71 202 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 55 71 72 202 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 55 72 73 202 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 55 73 74 202 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 55 74 75 202 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 55 75 76 202 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 55 76 91 202 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 55 91 103 202 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 55 103 112 202 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 55 112 120 202 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 55 120 127 202 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 55 127 133 202 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 55 133 138 202 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 55 138 143 202 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 55 143 147 202 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 55 147 151 202 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 55 151 155 202 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 55 155 159 202 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 55 159 162 202 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 55 162 165 202 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 55 165 166 202 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 55 166 167 202 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 55 167 168 202 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 55 168 169 202 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 55 169 170 202 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 55 170 171 202 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 55 171 172 202 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 55 172 173 202 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 55 173 174 202 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 55 174 175 202 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 55 175 176 202 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 55 176 177 202 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 55 177 178 202 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 55 178 179 202 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 55 179 180 202 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 55 180 181 202 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 55 181 182 202 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 55 182 183 202 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 55 183 184 202 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 55 184 185 202 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 55 185 186 202 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 55 186 187 202 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 55 187 188 202 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 55 188 189 202 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 55 189 190 202 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 55 190 191 202 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 55 191 192 202 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 55 192 193 202 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 55 193 194 202 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 55 194 195 202 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 55 195 196 202 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 55 196 197 202 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 55 197 198 202 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 55 198 199 202 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 55 199 200 202 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 55 200 201 202 (by omega) (by omega)]
  simp only [div_eq_mul_inv] at h56 h57 h58 h59 h60 h61 h62 h63 h64 h65 h66 h67 h68 h69 h70 h71 h72 h73 h74 h75 h76 h91 h103 h112 h120 h127 h133 h138 h143 h147 h151 h155 h159 h162 h165 h166 h167 h168 h169 h170 h171 h172 h173 h174 h175 h176 h177 h178 h179 h180 h181 h182 h183 h184 h185 h186 h187 h188 h189 h190 h191 h192 h193 h194 h195 h196 h197 h198 h199 h200 h201 h202 ⊢
  linarith only [h56, h57, h58, h59, h60, h61, h62, h63, h64, h65, h66, h67, h68, h69, h70, h71, h72, h73, h74, h75, h76, h91, h103, h112, h120, h127, h133, h138, h143, h147, h151, h155, h159, h162, h165, h166, h167, h168, h169, h170, h171, h172, h173, h174, h175, h176, h177, h178, h179, h180, h181, h182, h183, h184, h185, h186, h187, h188, h189, h190, h191, h192, h193, h194, h195, h196, h197, h198, h199, h200, h201, h202]

theorem middle_window_203 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (149/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 55 55 203 ≤ ((389548898288902411:ℝ)/500000000000000000)+319867967098485/w+195618277644507390/w^2 := by
  have hp := middle_window_202 hlo hhi w hw hs
  have ht := Next431Rows55.bound_202_203_87 hlo hhi w hw hs
  rw [Next361MiddleWindows.window_sum_split N 55 55 202 203 (by omega) (by omega)]
  simp only [div_eq_mul_inv] at hp ht ⊢
  linarith only [hp, ht]

end
end Section4.Next431Middle55P2
