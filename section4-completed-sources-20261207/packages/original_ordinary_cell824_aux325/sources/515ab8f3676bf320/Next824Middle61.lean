import Section4.Next785Rows61_17
import Section4.Next824Rows61
import Section4.Next824Sqrt61
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
namespace Section4.Next824Middle61
open scoped BigOperators Classical
open OrdinaryLowerParametric OrdinaryLowerNumerical
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section
open PlainMiddleWindows PlainPsiWindowRational PlainFoldTableCertificate
open Next785MiddleSource61 Next785MiddleNumeric61

/-- 88 windows, exactly 74 inherited and 14 new. Original selector remains 320. -/
theorem middle_window_224 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (2639/32)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 61 61 224 ≤ ((38904322708172786143:ℝ)/50000000000000000000)+16300625667713090/w+15532928078742060244/w^2 := by
  have h62 := Next785Rows61.bound_61_62_263 hlo hhi w hw hs
  have h63 := Next785Rows61.bound_62_63_262 hlo hhi w hw hs
  have h64 := Next785Rows61.bound_63_64_261 hlo hhi w hw hs
  have h65 := Next785Rows61.bound_64_65_260 hlo hhi w hw hs
  have h66 := Next785Rows61.bound_65_66_259 hlo hhi w hw hs
  have h67 := Next785Rows61.bound_66_67_258 hlo hhi w hw hs
  have h68 := Next785Rows61.bound_67_68_257 hlo hhi w hw hs
  have h69 := Next785Rows61.bound_68_69_256 hlo hhi w hw hs
  have h70 := Next785Rows61.bound_69_70_255 hlo hhi w hw hs
  have h71 := Next785Rows61.bound_70_71_254 hlo hhi w hw hs
  have h72 := Next785Rows61.bound_71_72_253 hlo hhi w hw hs
  have h73 := Next785Rows61.bound_72_73_252 hlo hhi w hw hs
  have h74 := Next785Rows61.bound_73_74_251 hlo hhi w hw hs
  have h75 := Next785Rows61.bound_74_75_250 hlo hhi w hw hs
  have h76 := Next785Rows61.bound_75_76_249 hlo hhi w hw hs
  have h91 := Next785Rows61.bound_76_91_239 hlo hhi w hw hs
  have h103 := Next785Rows61.bound_91_103_226 hlo hhi w hw hs
  have h112 := Next785Rows61.bound_103_112_216 hlo hhi w hw hs
  have h120 := Next785Rows61.bound_112_120_207 hlo hhi w hw hs
  have h127 := Next785Rows61.bound_120_127_199 hlo hhi w hw hs
  have h133 := Next785Rows61.bound_127_133_193 hlo hhi w hw hs
  have h138 := Next785Rows61.bound_133_138_187 hlo hhi w hw hs
  have h143 := Next824Rows61.bound_138_143_184 hlo hhi w hw hs
  have h147 := Next785Rows61.bound_143_147_178 hlo hhi w hw hs
  have h151 := Next785Rows61.bound_147_151_175 hlo hhi w hw hs
  have h155 := Next785Rows61.bound_151_155_169 hlo hhi w hw hs
  have h159 := Next785Rows61.bound_155_159_166 hlo hhi w hw hs
  have h162 := Next785Rows61.bound_159_162_163 hlo hhi w hw hs
  have h165 := Next785Rows61.bound_162_165_160 hlo hhi w hw hs
  have h166 := Next785Rows61.bound_165_166_157 hlo hhi w hw hs
  have h167 := Next785Rows61.bound_166_167_157 hlo hhi w hw hs
  have h168 := Next785Rows61.bound_167_168_157 hlo hhi w hw hs
  have h169 := Next785Rows61.bound_168_169_154 hlo hhi w hw hs
  have h170 := Next785Rows61.bound_169_170_154 hlo hhi w hw hs
  have h171 := Next824Rows61.bound_170_171_154 hlo hhi w hw hs
  have h172 := Next785Rows61.bound_171_172_151 hlo hhi w hw hs
  have h173 := Next785Rows61.bound_172_173_151 hlo hhi w hw hs
  have h174 := Next824Rows61.bound_173_174_151 hlo hhi w hw hs
  have h175 := Next785Rows61.bound_174_175_148 hlo hhi w hw hs
  have h176 := Next785Rows61.bound_175_176_148 hlo hhi w hw hs
  have h177 := Next785Rows61.bound_176_177_146 hlo hhi w hw hs
  have h178 := Next824Rows61.bound_177_178_146 hlo hhi w hw hs
  have h179 := Next785Rows61.bound_178_179_145 hlo hhi w hw hs
  have h180 := Next824Rows61.bound_179_180_144 hlo hhi w hw hs
  have h181 := Next824Rows61.bound_180_181_143 hlo hhi w hw hs
  have h182 := Next785Rows61.bound_181_182_142 hlo hhi w hw hs
  have h183 := Next785Rows61.bound_182_183_141 hlo hhi w hw hs
  have h184 := Next824Rows61.bound_183_184_140 hlo hhi w hw hs
  have h185 := Next785Rows61.bound_184_185_139 hlo hhi w hw hs
  have h186 := Next785Rows61.bound_185_186_138 hlo hhi w hw hs
  have h187 := Next824Rows61.bound_186_187_137 hlo hhi w hw hs
  have h188 := Next785Rows61.bound_187_188_136 hlo hhi w hw hs
  have h189 := Next785Rows61.bound_188_189_135 hlo hhi w hw hs
  have h190 := Next824Rows61.bound_189_190_134 hlo hhi w hw hs
  have h191 := Next785Rows61.bound_190_191_133 hlo hhi w hw hs
  have h192 := Next824Rows61.bound_191_192_132 hlo hhi w hw hs
  have h193 := Next785Rows61.bound_192_193_131 hlo hhi w hw hs
  have h194 := Next785Rows61.bound_193_194_130 hlo hhi w hw hs
  have h195 := Next785Rows61.bound_194_195_129 hlo hhi w hw hs
  have h196 := Next785Rows61.bound_195_196_128 hlo hhi w hw hs
  have h197 := Next785Rows61.bound_196_197_127 hlo hhi w hw hs
  have h198 := Next785Rows61.bound_197_198_126 hlo hhi w hw hs
  have h199 := Next824Rows61.bound_198_199_126 hlo hhi w hw hs
  have h200 := Next785Rows61.bound_199_200_124 hlo hhi w hw hs
  have h201 := Next785Rows61.bound_200_201_123 hlo hhi w hw hs
  have h202 := Next824Rows61.bound_201_202_123 hlo hhi w hw hs
  have h203 := Next785Rows61.bound_202_203_121 hlo hhi w hw hs
  have h204 := Next785Rows61.bound_203_204_120 hlo hhi w hw hs
  have h205 := Next785Rows61.bound_204_205_119 hlo hhi w hw hs
  have h206 := Next824Rows61.bound_205_206_119 hlo hhi w hw hs
  have h207 := Next785Rows61.bound_206_207_117 hlo hhi w hw hs
  have h208 := Next785Rows61.bound_207_208_116 hlo hhi w hw hs
  have h209 := Next785Rows61.bound_208_209_114 hlo hhi w hw hs
  have h210 := Next785Rows61.bound_209_210_114 hlo hhi w hw hs
  have h211 := Next785Rows61.bound_210_211_114 hlo hhi w hw hs
  have h212 := Next785Rows61.bound_211_212_111 hlo hhi w hw hs
  have h213 := Next785Rows61.bound_212_213_111 hlo hhi w hw hs
  have h214 := Next824Rows61.bound_213_214_111 hlo hhi w hw hs
  have h215 := Next785Rows61.bound_214_215_108 hlo hhi w hw hs
  have h216 := Next785Rows61.bound_215_216_108 hlo hhi w hw hs
  have h217 := Next785Rows61.bound_216_217_105 hlo hhi w hw hs
  have h218 := Next785Rows61.bound_217_218_105 hlo hhi w hw hs
  have h219 := Next785Rows61.bound_218_219_105 hlo hhi w hw hs
  have h220 := Next785Rows61.bound_219_220_102 hlo hhi w hw hs
  have h221 := Next785Rows61.bound_220_221_102 hlo hhi w hw hs
  have h222 := Next785Rows61.bound_221_222_101 hlo hhi w hw hs
  have h223 := Next785Rows61.bound_222_223_99 hlo hhi w hw hs
  have h224 := Next785Rows61.bound_223_224_99 hlo hhi w hw hs
  rw [Next361MiddleWindows.window_sum_split N 61 61 62 224 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 61 62 63 224 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 61 63 64 224 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 61 64 65 224 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 61 65 66 224 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 61 66 67 224 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 61 67 68 224 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 61 68 69 224 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 61 69 70 224 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 61 70 71 224 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 61 71 72 224 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 61 72 73 224 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 61 73 74 224 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 61 74 75 224 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 61 75 76 224 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 61 76 91 224 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 61 91 103 224 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 61 103 112 224 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 61 112 120 224 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 61 120 127 224 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 61 127 133 224 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 61 133 138 224 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 61 138 143 224 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 61 143 147 224 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 61 147 151 224 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 61 151 155 224 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 61 155 159 224 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 61 159 162 224 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 61 162 165 224 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 61 165 166 224 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 61 166 167 224 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 61 167 168 224 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 61 168 169 224 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 61 169 170 224 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 61 170 171 224 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 61 171 172 224 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 61 172 173 224 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 61 173 174 224 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 61 174 175 224 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 61 175 176 224 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 61 176 177 224 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 61 177 178 224 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 61 178 179 224 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 61 179 180 224 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 61 180 181 224 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 61 181 182 224 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 61 182 183 224 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 61 183 184 224 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 61 184 185 224 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 61 185 186 224 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 61 186 187 224 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 61 187 188 224 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 61 188 189 224 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 61 189 190 224 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 61 190 191 224 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 61 191 192 224 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 61 192 193 224 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 61 193 194 224 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 61 194 195 224 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 61 195 196 224 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 61 196 197 224 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 61 197 198 224 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 61 198 199 224 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 61 199 200 224 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 61 200 201 224 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 61 201 202 224 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 61 202 203 224 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 61 203 204 224 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 61 204 205 224 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 61 205 206 224 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 61 206 207 224 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 61 207 208 224 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 61 208 209 224 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 61 209 210 224 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 61 210 211 224 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 61 211 212 224 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 61 212 213 224 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 61 213 214 224 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 61 214 215 224 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 61 215 216 224 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 61 216 217 224 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 61 217 218 224 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 61 218 219 224 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 61 219 220 224 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 61 220 221 224 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 61 221 222 224 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 61 222 223 224 (by omega) (by omega)]
  simp only [div_eq_mul_inv] at h62 h63 h64 h65 h66 h67 h68 h69 h70 h71 h72 h73 h74 h75 h76 h91 h103 h112 h120 h127 h133 h138 h143 h147 h151 h155 h159 h162 h165 h166 h167 h168 h169 h170 h171 h172 h173 h174 h175 h176 h177 h178 h179 h180 h181 h182 h183 h184 h185 h186 h187 h188 h189 h190 h191 h192 h193 h194 h195 h196 h197 h198 h199 h200 h201 h202 h203 h204 h205 h206 h207 h208 h209 h210 h211 h212 h213 h214 h215 h216 h217 h218 h219 h220 h221 h222 h223 h224 ⊢
  linarith only [h62, h63, h64, h65, h66, h67, h68, h69, h70, h71, h72, h73, h74, h75, h76, h91, h103, h112, h120, h127, h133, h138, h143, h147, h151, h155, h159, h162, h165, h166, h167, h168, h169, h170, h171, h172, h173, h174, h175, h176, h177, h178, h179, h180, h181, h182, h183, h184, h185, h186, h187, h188, h189, h190, h191, h192, h193, h194, h195, h196, h197, h198, h199, h200, h201, h202, h203, h204, h205, h206, h207, h208, h209, h210, h211, h212, h213, h214, h215, h216, h217, h218, h219, h220, h221, h222, h223, h224]

/-- The actual middle object on the original824 interval, no free numerical hypothesis. -/
theorem original_cell_middle {N : ℕ}
    (hlo : (1311:ℝ)/16 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (2623/32)) :
    Next361MiddleWindows.windowSum N 61 61 224 ≤ ((9666287857993123344204772154642774858807:ℝ)/12017175885785559482450000000000000000000) := by
  have hs := Next824Sqrt61.sqrt_lower hlo
  have hm := middle_window_224 (N:=N) (by linarith) (by linarith)
    620120656280000000 (by norm_num) hs
  norm_num at hm ⊢
  exact hm

end
end Section4.Next824Middle61
