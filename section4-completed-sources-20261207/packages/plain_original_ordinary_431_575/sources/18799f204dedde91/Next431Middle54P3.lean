import Section4.Next431Rows54_13
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
namespace Section4.Next431Middle54P3
open scoped BigOperators Classical
open PlainMiddleWindows PlainPsiWindowRational
open PlainFoldTableCertificate
open OrdinaryLowerParametric OrdinaryLowerNumerical
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section
open Next431MiddleSource54 Next431MiddleNumeric54
theorem middle_window_199 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 54 199 ≤ ((7725083658482901837:ℝ)/10000000000000000000)+190686670311145/w+109117859536290110/w^2 := by
  have h55 := Next431Rows54.bound_54_55_235 hlo hhi w hw hs
  have h56 := Next431Rows54.bound_55_56_234 hlo hhi w hw hs
  have h57 := Next431Rows54.bound_56_57_233 hlo hhi w hw hs
  have h58 := Next431Rows54.bound_57_58_232 hlo hhi w hw hs
  have h59 := Next431Rows54.bound_58_59_231 hlo hhi w hw hs
  have h60 := Next431Rows54.bound_59_60_230 hlo hhi w hw hs
  have h61 := Next431Rows54.bound_60_61_229 hlo hhi w hw hs
  have h62 := Next431Rows54.bound_61_62_228 hlo hhi w hw hs
  have h63 := Next431Rows54.bound_62_63_227 hlo hhi w hw hs
  have h64 := Next431Rows54.bound_63_64_226 hlo hhi w hw hs
  have h65 := Next431Rows54.bound_64_65_225 hlo hhi w hw hs
  have h66 := Next431Rows54.bound_65_66_224 hlo hhi w hw hs
  have h67 := Next431Rows54.bound_66_67_223 hlo hhi w hw hs
  have h68 := Next431Rows54.bound_67_68_222 hlo hhi w hw hs
  have h69 := Next431Rows54.bound_68_69_221 hlo hhi w hw hs
  have h70 := Next431Rows54.bound_69_70_220 hlo hhi w hw hs
  have h71 := Next431Rows54.bound_70_71_219 hlo hhi w hw hs
  have h72 := Next431Rows54.bound_71_72_218 hlo hhi w hw hs
  have h73 := Next431Rows54.bound_72_73_217 hlo hhi w hw hs
  have h74 := Next431Rows54.bound_73_74_216 hlo hhi w hw hs
  have h75 := Next431Rows54.bound_74_75_215 hlo hhi w hw hs
  have h76 := Next431Rows54.bound_75_76_214 hlo hhi w hw hs
  have h91 := Next431Rows54.bound_76_91_204 hlo hhi w hw hs
  have h103 := Next431Rows54.bound_91_103_190 hlo hhi w hw hs
  have h112 := Next431Rows54.bound_103_112_179 hlo hhi w hw hs
  have h120 := Next431Rows54.bound_112_120_171 hlo hhi w hw hs
  have h127 := Next431Rows54.bound_120_127_163 hlo hhi w hw hs
  have h133 := Next431Rows54.bound_127_133_157 hlo hhi w hw hs
  have h138 := Next431Rows54.bound_133_138_152 hlo hhi w hw hs
  have h143 := Next431Rows54.bound_138_143_148 hlo hhi w hw hs
  have h147 := Next431Rows54.bound_143_147_143 hlo hhi w hw hs
  have h151 := Next431Rows54.bound_147_151_139 hlo hhi w hw hs
  have h155 := Next431Rows54.bound_151_155_135 hlo hhi w hw hs
  have h159 := Next431Rows54.bound_155_159_131 hlo hhi w hw hs
  have h162 := Next431Rows54.bound_159_162_128 hlo hhi w hw hs
  have h165 := Next431Rows54.bound_162_165_124 hlo hhi w hw hs
  have h166 := Next431Rows54.bound_165_166_123 hlo hhi w hw hs
  have h167 := Next431Rows54.bound_166_167_122 hlo hhi w hw hs
  have h168 := Next431Rows54.bound_167_168_121 hlo hhi w hw hs
  have h169 := Next431Rows54.bound_168_169_120 hlo hhi w hw hs
  have h170 := Next431Rows54.bound_169_170_119 hlo hhi w hw hs
  have h171 := Next431Rows54.bound_170_171_117 hlo hhi w hw hs
  have h172 := Next431Rows54.bound_171_172_117 hlo hhi w hw hs
  have h173 := Next431Rows54.bound_172_173_116 hlo hhi w hw hs
  have h174 := Next431Rows54.bound_173_174_114 hlo hhi w hw hs
  have h175 := Next431Rows54.bound_174_175_114 hlo hhi w hw hs
  have h176 := Next431Rows54.bound_175_176_114 hlo hhi w hw hs
  have h177 := Next431Rows54.bound_176_177_111 hlo hhi w hw hs
  have h178 := Next431Rows54.bound_177_178_111 hlo hhi w hw hs
  have h179 := Next431Rows54.bound_178_179_108 hlo hhi w hw hs
  have h180 := Next431Rows54.bound_179_180_108 hlo hhi w hw hs
  have h181 := Next431Rows54.bound_180_181_108 hlo hhi w hw hs
  have h182 := Next431Rows54.bound_181_182_105 hlo hhi w hw hs
  have h183 := Next431Rows54.bound_182_183_105 hlo hhi w hw hs
  have h184 := Next431Rows54.bound_183_184_105 hlo hhi w hw hs
  have h185 := Next431Rows54.bound_184_185_102 hlo hhi w hw hs
  have h186 := Next431Rows54.bound_185_186_102 hlo hhi w hw hs
  have h187 := Next431Rows54.bound_186_187_101 hlo hhi w hw hs
  have h188 := Next431Rows54.bound_187_188_99 hlo hhi w hw hs
  have h189 := Next431Rows54.bound_188_189_98 hlo hhi w hw hs
  have h190 := Next431Rows54.bound_189_190_98 hlo hhi w hw hs
  have h191 := Next431Rows54.bound_190_191_96 hlo hhi w hw hs
  have h192 := Next431Rows54.bound_191_192_95 hlo hhi w hw hs
  have h193 := Next431Rows54.bound_192_193_93 hlo hhi w hw hs
  have h194 := Next431Rows54.bound_193_194_93 hlo hhi w hw hs
  have h195 := Next431Rows54.bound_194_195_93 hlo hhi w hw hs
  have h196 := Next431Rows54.bound_195_196_90 hlo hhi w hw hs
  have h197 := Next431Rows54.bound_196_197_90 hlo hhi w hw hs
  have h198 := Next431Rows54.bound_197_198_90 hlo hhi w hw hs
  have h199 := Next431Rows54.bound_198_199_87 hlo hhi w hw hs
  rw [Next361MiddleWindows.window_sum_split N 54 54 55 199 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 54 55 56 199 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 54 56 57 199 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 54 57 58 199 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 54 58 59 199 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 54 59 60 199 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 54 60 61 199 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 54 61 62 199 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 54 62 63 199 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 54 63 64 199 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 54 64 65 199 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 54 65 66 199 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 54 66 67 199 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 54 67 68 199 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 54 68 69 199 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 54 69 70 199 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 54 70 71 199 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 54 71 72 199 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 54 72 73 199 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 54 73 74 199 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 54 74 75 199 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 54 75 76 199 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 54 76 91 199 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 54 91 103 199 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 54 103 112 199 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 54 112 120 199 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 54 120 127 199 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 54 127 133 199 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 54 133 138 199 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 54 138 143 199 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 54 143 147 199 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 54 147 151 199 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 54 151 155 199 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 54 155 159 199 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 54 159 162 199 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 54 162 165 199 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 54 165 166 199 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 54 166 167 199 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 54 167 168 199 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 54 168 169 199 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 54 169 170 199 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 54 170 171 199 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 54 171 172 199 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 54 172 173 199 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 54 173 174 199 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 54 174 175 199 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 54 175 176 199 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 54 176 177 199 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 54 177 178 199 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 54 178 179 199 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 54 179 180 199 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 54 180 181 199 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 54 181 182 199 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 54 182 183 199 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 54 183 184 199 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 54 184 185 199 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 54 185 186 199 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 54 186 187 199 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 54 187 188 199 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 54 188 189 199 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 54 189 190 199 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 54 190 191 199 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 54 191 192 199 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 54 192 193 199 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 54 193 194 199 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 54 194 195 199 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 54 195 196 199 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 54 196 197 199 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 54 197 198 199 (by omega) (by omega)]
  simp only [div_eq_mul_inv] at h55 h56 h57 h58 h59 h60 h61 h62 h63 h64 h65 h66 h67 h68 h69 h70 h71 h72 h73 h74 h75 h76 h91 h103 h112 h120 h127 h133 h138 h143 h147 h151 h155 h159 h162 h165 h166 h167 h168 h169 h170 h171 h172 h173 h174 h175 h176 h177 h178 h179 h180 h181 h182 h183 h184 h185 h186 h187 h188 h189 h190 h191 h192 h193 h194 h195 h196 h197 h198 h199 ⊢
  linarith only [h55, h56, h57, h58, h59, h60, h61, h62, h63, h64, h65, h66, h67, h68, h69, h70, h71, h72, h73, h74, h75, h76, h91, h103, h112, h120, h127, h133, h138, h143, h147, h151, h155, h159, h162, h165, h166, h167, h168, h169, h170, h171, h172, h173, h174, h175, h176, h177, h178, h179, h180, h181, h182, h183, h184, h185, h186, h187, h188, h189, h190, h191, h192, h193, h194, h195, h196, h197, h198, h199]

theorem middle_window_200 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 54 200 ≤ ((15548288999273971119:ℝ)/20000000000000000000)+193827542573858/w+110951960604219699/w^2 := by
  have hp := middle_window_199 hlo hhi w hw hs
  have ht := Next431Rows54.bound_199_200_87 hlo hhi w hw hs
  rw [Next361MiddleWindows.window_sum_split N 54 54 199 200 (by omega) (by omega)]
  simp only [div_eq_mul_inv] at hp ht ⊢
  linarith only [hp, ht]

end
end Section4.Next431Middle54P3
