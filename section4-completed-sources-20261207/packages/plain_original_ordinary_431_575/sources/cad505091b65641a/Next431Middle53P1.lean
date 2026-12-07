import Section4.Next431Rows53_09
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
namespace Section4.Next431Middle53P1
open scoped BigOperators Classical
open PlainMiddleWindows PlainPsiWindowRational
open PlainFoldTableCertificate
open OrdinaryLowerParametric OrdinaryLowerNumerical
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section
open Next431MiddleSource53 Next431MiddleNumeric53
theorem middle_window_193 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (575/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 53 53 193 ≤ ((3839701200827141517:ℝ)/5000000000000000000)+73005520900015/w+39621604050749044/w^2 := by
  have h54 := Next431Rows53.bound_53_54_228 hlo hhi w hw hs
  have h55 := Next431Rows53.bound_54_55_227 hlo hhi w hw hs
  have h56 := Next431Rows53.bound_55_56_226 hlo hhi w hw hs
  have h57 := Next431Rows53.bound_56_57_225 hlo hhi w hw hs
  have h58 := Next431Rows53.bound_57_58_224 hlo hhi w hw hs
  have h59 := Next431Rows53.bound_58_59_223 hlo hhi w hw hs
  have h60 := Next431Rows53.bound_59_60_222 hlo hhi w hw hs
  have h61 := Next431Rows53.bound_60_61_221 hlo hhi w hw hs
  have h62 := Next431Rows53.bound_61_62_220 hlo hhi w hw hs
  have h63 := Next431Rows53.bound_62_63_219 hlo hhi w hw hs
  have h64 := Next431Rows53.bound_63_64_218 hlo hhi w hw hs
  have h65 := Next431Rows53.bound_64_65_217 hlo hhi w hw hs
  have h66 := Next431Rows53.bound_65_66_216 hlo hhi w hw hs
  have h67 := Next431Rows53.bound_66_67_215 hlo hhi w hw hs
  have h68 := Next431Rows53.bound_67_68_214 hlo hhi w hw hs
  have h69 := Next431Rows53.bound_68_69_213 hlo hhi w hw hs
  have h70 := Next431Rows53.bound_69_70_212 hlo hhi w hw hs
  have h71 := Next431Rows53.bound_70_71_211 hlo hhi w hw hs
  have h72 := Next431Rows53.bound_71_72_210 hlo hhi w hw hs
  have h73 := Next431Rows53.bound_72_73_209 hlo hhi w hw hs
  have h74 := Next431Rows53.bound_73_74_208 hlo hhi w hw hs
  have h75 := Next431Rows53.bound_74_75_207 hlo hhi w hw hs
  have h76 := Next431Rows53.bound_75_76_206 hlo hhi w hw hs
  have h91 := Next431Rows53.bound_76_91_195 hlo hhi w hw hs
  have h103 := Next431Rows53.bound_91_103_182 hlo hhi w hw hs
  have h112 := Next431Rows53.bound_103_112_171 hlo hhi w hw hs
  have h120 := Next431Rows53.bound_112_120_163 hlo hhi w hw hs
  have h127 := Next431Rows53.bound_120_127_157 hlo hhi w hw hs
  have h133 := Next431Rows53.bound_127_133_151 hlo hhi w hw hs
  have h138 := Next431Rows53.bound_133_138_145 hlo hhi w hw hs
  have h143 := Next431Rows53.bound_138_143_139 hlo hhi w hw hs
  have h147 := Next431Rows53.bound_143_147_135 hlo hhi w hw hs
  have h151 := Next431Rows53.bound_147_151_131 hlo hhi w hw hs
  have h155 := Next431Rows53.bound_151_155_127 hlo hhi w hw hs
  have h159 := Next431Rows53.bound_155_159_123 hlo hhi w hw hs
  have h162 := Next431Rows53.bound_159_162_120 hlo hhi w hw hs
  have h165 := Next431Rows53.bound_162_165_117 hlo hhi w hw hs
  have h166 := Next431Rows53.bound_165_166_114 hlo hhi w hw hs
  have h167 := Next431Rows53.bound_166_167_114 hlo hhi w hw hs
  have h168 := Next431Rows53.bound_167_168_114 hlo hhi w hw hs
  have h169 := Next431Rows53.bound_168_169_111 hlo hhi w hw hs
  have h170 := Next431Rows53.bound_169_170_111 hlo hhi w hw hs
  have h171 := Next431Rows53.bound_170_171_108 hlo hhi w hw hs
  have h172 := Next431Rows53.bound_171_172_108 hlo hhi w hw hs
  have h173 := Next431Rows53.bound_172_173_108 hlo hhi w hw hs
  have h174 := Next431Rows53.bound_173_174_105 hlo hhi w hw hs
  have h175 := Next431Rows53.bound_174_175_105 hlo hhi w hw hs
  have h176 := Next431Rows53.bound_175_176_105 hlo hhi w hw hs
  have h177 := Next431Rows53.bound_176_177_102 hlo hhi w hw hs
  have h178 := Next431Rows53.bound_177_178_102 hlo hhi w hw hs
  have h179 := Next431Rows53.bound_178_179_101 hlo hhi w hw hs
  have h180 := Next431Rows53.bound_179_180_99 hlo hhi w hw hs
  have h181 := Next431Rows53.bound_180_181_99 hlo hhi w hw hs
  have h182 := Next431Rows53.bound_181_182_98 hlo hhi w hw hs
  have h183 := Next431Rows53.bound_182_183_96 hlo hhi w hw hs
  have h184 := Next431Rows53.bound_183_184_96 hlo hhi w hw hs
  have h185 := Next431Rows53.bound_184_185_93 hlo hhi w hw hs
  have h186 := Next431Rows53.bound_185_186_93 hlo hhi w hw hs
  have h187 := Next431Rows53.bound_186_187_93 hlo hhi w hw hs
  have h188 := Next431Rows53.bound_187_188_90 hlo hhi w hw hs
  have h189 := Next431Rows53.bound_188_189_90 hlo hhi w hw hs
  have h190 := Next431Rows53.bound_189_190_90 hlo hhi w hw hs
  have h191 := Next431Rows53.bound_190_191_90 hlo hhi w hw hs
  have h192 := Next431Rows53.bound_191_192_87 hlo hhi w hw hs
  have h193 := Next431Rows53.bound_192_193_87 hlo hhi w hw hs
  rw [Next361MiddleWindows.window_sum_split N 53 53 54 193 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 53 54 55 193 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 53 55 56 193 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 53 56 57 193 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 53 57 58 193 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 53 58 59 193 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 53 59 60 193 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 53 60 61 193 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 53 61 62 193 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 53 62 63 193 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 53 63 64 193 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 53 64 65 193 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 53 65 66 193 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 53 66 67 193 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 53 67 68 193 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 53 68 69 193 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 53 69 70 193 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 53 70 71 193 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 53 71 72 193 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 53 72 73 193 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 53 73 74 193 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 53 74 75 193 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 53 75 76 193 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 53 76 91 193 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 53 91 103 193 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 53 103 112 193 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 53 112 120 193 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 53 120 127 193 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 53 127 133 193 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 53 133 138 193 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 53 138 143 193 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 53 143 147 193 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 53 147 151 193 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 53 151 155 193 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 53 155 159 193 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 53 159 162 193 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 53 162 165 193 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 53 165 166 193 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 53 166 167 193 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 53 167 168 193 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 53 168 169 193 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 53 169 170 193 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 53 170 171 193 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 53 171 172 193 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 53 172 173 193 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 53 173 174 193 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 53 174 175 193 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 53 175 176 193 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 53 176 177 193 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 53 177 178 193 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 53 178 179 193 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 53 179 180 193 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 53 180 181 193 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 53 181 182 193 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 53 182 183 193 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 53 183 184 193 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 53 184 185 193 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 53 185 186 193 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 53 186 187 193 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 53 187 188 193 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 53 188 189 193 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 53 189 190 193 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 53 190 191 193 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 53 191 192 193 (by omega) (by omega)]
  simp only [div_eq_mul_inv] at h54 h55 h56 h57 h58 h59 h60 h61 h62 h63 h64 h65 h66 h67 h68 h69 h70 h71 h72 h73 h74 h75 h76 h91 h103 h112 h120 h127 h133 h138 h143 h147 h151 h155 h159 h162 h165 h166 h167 h168 h169 h170 h171 h172 h173 h174 h175 h176 h177 h178 h179 h180 h181 h182 h183 h184 h185 h186 h187 h188 h189 h190 h191 h192 h193 ⊢
  linarith only [h54, h55, h56, h57, h58, h59, h60, h61, h62, h63, h64, h65, h66, h67, h68, h69, h70, h71, h72, h73, h74, h75, h76, h91, h103, h112, h120, h127, h133, h138, h143, h147, h151, h155, h159, h162, h165, h166, h167, h168, h169, h170, h171, h172, h173, h174, h175, h176, h177, h178, h179, h180, h181, h182, h183, h184, h185, h186, h187, h188, h189, h190, h191, h192, h193]

theorem middle_window_194 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (575/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 53 53 194 ≤ ((38653284287964322991:ℝ)/50000000000000000000)+74099125603307/w+40232210904636824/w^2 := by
  have hp := middle_window_193 hlo hhi w hw hs
  have ht := Next431Rows53.bound_193_194_84 hlo hhi w hw hs
  rw [Next361MiddleWindows.window_sum_split N 53 53 193 194 (by omega) (by omega)]
  simp only [div_eq_mul_inv] at hp ht ⊢
  linarith only [hp, ht]

end
end Section4.Next431Middle53P1
