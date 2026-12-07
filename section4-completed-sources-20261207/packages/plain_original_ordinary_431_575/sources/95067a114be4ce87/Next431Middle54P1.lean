import Section4.Next431Rows54_13
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
namespace Section4.Next431Middle54P1
open scoped BigOperators Classical
open PlainMiddleWindows PlainPsiWindowRational
open PlainFoldTableCertificate
open OrdinaryLowerParametric OrdinaryLowerNumerical
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section
open Next431MiddleSource54 Next431MiddleNumeric54
theorem middle_window_197 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 54 197 ≤ ((15424151009354029507:ℝ)/20000000000000000000)+138055275877338/w+79849356827733356/w^2 := by
  have h55 := Next431Rows54.bound_54_55_232 hlo hhi w hw hs
  have h56 := Next431Rows54.bound_55_56_231 hlo hhi w hw hs
  have h57 := Next431Rows54.bound_56_57_230 hlo hhi w hw hs
  have h58 := Next431Rows54.bound_57_58_229 hlo hhi w hw hs
  have h59 := Next431Rows54.bound_58_59_228 hlo hhi w hw hs
  have h60 := Next431Rows54.bound_59_60_227 hlo hhi w hw hs
  have h61 := Next431Rows54.bound_60_61_226 hlo hhi w hw hs
  have h62 := Next431Rows54.bound_61_62_225 hlo hhi w hw hs
  have h63 := Next431Rows54.bound_62_63_224 hlo hhi w hw hs
  have h64 := Next431Rows54.bound_63_64_223 hlo hhi w hw hs
  have h65 := Next431Rows54.bound_64_65_222 hlo hhi w hw hs
  have h66 := Next431Rows54.bound_65_66_221 hlo hhi w hw hs
  have h67 := Next431Rows54.bound_66_67_220 hlo hhi w hw hs
  have h68 := Next431Rows54.bound_67_68_219 hlo hhi w hw hs
  have h69 := Next431Rows54.bound_68_69_218 hlo hhi w hw hs
  have h70 := Next431Rows54.bound_69_70_217 hlo hhi w hw hs
  have h71 := Next431Rows54.bound_70_71_216 hlo hhi w hw hs
  have h72 := Next431Rows54.bound_71_72_215 hlo hhi w hw hs
  have h73 := Next431Rows54.bound_72_73_214 hlo hhi w hw hs
  have h74 := Next431Rows54.bound_73_74_213 hlo hhi w hw hs
  have h75 := Next431Rows54.bound_74_75_212 hlo hhi w hw hs
  have h76 := Next431Rows54.bound_75_76_211 hlo hhi w hw hs
  have h91 := Next431Rows54.bound_76_91_201 hlo hhi w hw hs
  have h103 := Next431Rows54.bound_91_103_187 hlo hhi w hw hs
  have h112 := Next431Rows54.bound_103_112_177 hlo hhi w hw hs
  have h120 := Next431Rows54.bound_112_120_168 hlo hhi w hw hs
  have h127 := Next431Rows54.bound_120_127_161 hlo hhi w hw hs
  have h133 := Next431Rows54.bound_127_133_154 hlo hhi w hw hs
  have h138 := Next431Rows54.bound_133_138_149 hlo hhi w hw hs
  have h143 := Next431Rows54.bound_138_143_145 hlo hhi w hw hs
  have h147 := Next431Rows54.bound_143_147_140 hlo hhi w hw hs
  have h151 := Next431Rows54.bound_147_151_136 hlo hhi w hw hs
  have h155 := Next431Rows54.bound_151_155_133 hlo hhi w hw hs
  have h159 := Next431Rows54.bound_155_159_128 hlo hhi w hw hs
  have h162 := Next431Rows54.bound_159_162_126 hlo hhi w hw hs
  have h165 := Next431Rows54.bound_162_165_122 hlo hhi w hw hs
  have h166 := Next431Rows54.bound_165_166_120 hlo hhi w hw hs
  have h167 := Next431Rows54.bound_166_167_119 hlo hhi w hw hs
  have h168 := Next431Rows54.bound_167_168_119 hlo hhi w hw hs
  have h169 := Next431Rows54.bound_168_169_117 hlo hhi w hw hs
  have h170 := Next431Rows54.bound_169_170_116 hlo hhi w hw hs
  have h171 := Next431Rows54.bound_170_171_114 hlo hhi w hw hs
  have h172 := Next431Rows54.bound_171_172_114 hlo hhi w hw hs
  have h173 := Next431Rows54.bound_172_173_114 hlo hhi w hw hs
  have h174 := Next431Rows54.bound_173_174_111 hlo hhi w hw hs
  have h175 := Next431Rows54.bound_174_175_111 hlo hhi w hw hs
  have h176 := Next431Rows54.bound_175_176_111 hlo hhi w hw hs
  have h177 := Next431Rows54.bound_176_177_108 hlo hhi w hw hs
  have h178 := Next431Rows54.bound_177_178_108 hlo hhi w hw hs
  have h179 := Next431Rows54.bound_178_179_105 hlo hhi w hw hs
  have h180 := Next431Rows54.bound_179_180_105 hlo hhi w hw hs
  have h181 := Next431Rows54.bound_180_181_105 hlo hhi w hw hs
  have h182 := Next431Rows54.bound_181_182_102 hlo hhi w hw hs
  have h183 := Next431Rows54.bound_182_183_102 hlo hhi w hw hs
  have h184 := Next431Rows54.bound_183_184_101 hlo hhi w hw hs
  have h185 := Next431Rows54.bound_184_185_99 hlo hhi w hw hs
  have h186 := Next431Rows54.bound_185_186_99 hlo hhi w hw hs
  have h187 := Next431Rows54.bound_186_187_98 hlo hhi w hw hs
  have h188 := Next431Rows54.bound_187_188_96 hlo hhi w hw hs
  have h189 := Next431Rows54.bound_188_189_96 hlo hhi w hw hs
  have h190 := Next431Rows54.bound_189_190_93 hlo hhi w hw hs
  have h191 := Next431Rows54.bound_190_191_93 hlo hhi w hw hs
  have h192 := Next431Rows54.bound_191_192_93 hlo hhi w hw hs
  have h193 := Next431Rows54.bound_192_193_90 hlo hhi w hw hs
  have h194 := Next431Rows54.bound_193_194_90 hlo hhi w hw hs
  have h195 := Next431Rows54.bound_194_195_90 hlo hhi w hw hs
  have h196 := Next431Rows54.bound_195_196_90 hlo hhi w hw hs
  have h197 := Next431Rows54.bound_196_197_87 hlo hhi w hw hs
  rw [Next361MiddleWindows.window_sum_split N 54 54 55 197 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 54 55 56 197 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 54 56 57 197 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 54 57 58 197 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 54 58 59 197 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 54 59 60 197 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 54 60 61 197 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 54 61 62 197 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 54 62 63 197 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 54 63 64 197 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 54 64 65 197 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 54 65 66 197 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 54 66 67 197 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 54 67 68 197 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 54 68 69 197 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 54 69 70 197 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 54 70 71 197 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 54 71 72 197 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 54 72 73 197 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 54 73 74 197 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 54 74 75 197 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 54 75 76 197 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 54 76 91 197 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 54 91 103 197 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 54 103 112 197 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 54 112 120 197 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 54 120 127 197 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 54 127 133 197 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 54 133 138 197 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 54 138 143 197 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 54 143 147 197 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 54 147 151 197 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 54 151 155 197 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 54 155 159 197 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 54 159 162 197 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 54 162 165 197 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 54 165 166 197 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 54 166 167 197 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 54 167 168 197 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 54 168 169 197 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 54 169 170 197 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 54 170 171 197 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 54 171 172 197 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 54 172 173 197 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 54 173 174 197 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 54 174 175 197 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 54 175 176 197 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 54 176 177 197 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 54 177 178 197 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 54 178 179 197 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 54 179 180 197 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 54 180 181 197 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 54 181 182 197 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 54 182 183 197 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 54 183 184 197 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 54 184 185 197 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 54 185 186 197 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 54 186 187 197 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 54 187 188 197 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 54 188 189 197 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 54 189 190 197 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 54 190 191 197 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 54 191 192 197 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 54 192 193 197 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 54 193 194 197 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 54 194 195 197 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 54 195 196 197 (by omega) (by omega)]
  simp only [div_eq_mul_inv] at h55 h56 h57 h58 h59 h60 h61 h62 h63 h64 h65 h66 h67 h68 h69 h70 h71 h72 h73 h74 h75 h76 h91 h103 h112 h120 h127 h133 h138 h143 h147 h151 h155 h159 h162 h165 h166 h167 h168 h169 h170 h171 h172 h173 h174 h175 h176 h177 h178 h179 h180 h181 h182 h183 h184 h185 h186 h187 h188 h189 h190 h191 h192 h193 h194 h195 h196 h197 ⊢
  linarith only [h55, h56, h57, h58, h59, h60, h61, h62, h63, h64, h65, h66, h67, h68, h69, h70, h71, h72, h73, h74, h75, h76, h91, h103, h112, h120, h127, h133, h138, h143, h147, h151, h155, h159, h162, h165, h166, h167, h168, h169, h170, h171, h172, h173, h174, h175, h176, h177, h178, h179, h180, h181, h182, h183, h184, h185, h186, h187, h188, h189, h190, h191, h192, h193, h194, h195, h196, h197]

theorem middle_window_198 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 54 198 ≤ ((77616421017581585281:ℝ)/100000000000000000000)+140506832722295/w+81292501405381139/w^2 := by
  have hp := middle_window_197 hlo hhi w hw hs
  have ht := Next431Rows54.bound_197_198_87 hlo hhi w hw hs
  rw [Next361MiddleWindows.window_sum_split N 54 54 197 198 (by omega) (by omega)]
  simp only [div_eq_mul_inv] at hp ht ⊢
  linarith only [hp, ht]

end
end Section4.Next431Middle54P1
