import Section4.Next431Rows52_09
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
namespace Section4.Next431Middle52P1
open scoped BigOperators Classical
open PlainMiddleWindows PlainPsiWindowRational
open PlainFoldTableCertificate
open OrdinaryLowerParametric OrdinaryLowerNumerical
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section
open Next431MiddleSource52 Next431MiddleNumeric52
theorem middle_window_189 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1129/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 52 52 189 ≤ ((19139477168625476747:ℝ)/25000000000000000000)+37336848913242/w+19147131945828523/w^2 := by
  have h53 := Next431Rows52.bound_52_53_224 hlo hhi w hw hs
  have h54 := Next431Rows52.bound_53_54_223 hlo hhi w hw hs
  have h55 := Next431Rows52.bound_54_55_222 hlo hhi w hw hs
  have h56 := Next431Rows52.bound_55_56_221 hlo hhi w hw hs
  have h57 := Next431Rows52.bound_56_57_220 hlo hhi w hw hs
  have h58 := Next431Rows52.bound_57_58_219 hlo hhi w hw hs
  have h59 := Next431Rows52.bound_58_59_218 hlo hhi w hw hs
  have h60 := Next431Rows52.bound_59_60_217 hlo hhi w hw hs
  have h61 := Next431Rows52.bound_60_61_216 hlo hhi w hw hs
  have h62 := Next431Rows52.bound_61_62_215 hlo hhi w hw hs
  have h63 := Next431Rows52.bound_62_63_214 hlo hhi w hw hs
  have h64 := Next431Rows52.bound_63_64_213 hlo hhi w hw hs
  have h65 := Next431Rows52.bound_64_65_211 hlo hhi w hw hs
  have h66 := Next431Rows52.bound_65_66_211 hlo hhi w hw hs
  have h67 := Next431Rows52.bound_66_67_209 hlo hhi w hw hs
  have h68 := Next431Rows52.bound_67_68_208 hlo hhi w hw hs
  have h69 := Next431Rows52.bound_68_69_207 hlo hhi w hw hs
  have h70 := Next431Rows52.bound_69_70_206 hlo hhi w hw hs
  have h71 := Next431Rows52.bound_70_71_205 hlo hhi w hw hs
  have h72 := Next431Rows52.bound_71_72_204 hlo hhi w hw hs
  have h73 := Next431Rows52.bound_72_73_203 hlo hhi w hw hs
  have h74 := Next431Rows52.bound_73_74_202 hlo hhi w hw hs
  have h75 := Next431Rows52.bound_74_75_201 hlo hhi w hw hs
  have h76 := Next431Rows52.bound_75_76_200 hlo hhi w hw hs
  have h91 := Next431Rows52.bound_76_91_190 hlo hhi w hw hs
  have h103 := Next431Rows52.bound_91_103_176 hlo hhi w hw hs
  have h112 := Next431Rows52.bound_103_112_166 hlo hhi w hw hs
  have h120 := Next431Rows52.bound_112_120_158 hlo hhi w hw hs
  have h127 := Next431Rows52.bound_120_127_151 hlo hhi w hw hs
  have h133 := Next431Rows52.bound_127_133_145 hlo hhi w hw hs
  have h138 := Next431Rows52.bound_133_138_139 hlo hhi w hw hs
  have h143 := Next431Rows52.bound_138_143_134 hlo hhi w hw hs
  have h147 := Next431Rows52.bound_143_147_130 hlo hhi w hw hs
  have h151 := Next431Rows52.bound_147_151_126 hlo hhi w hw hs
  have h155 := Next431Rows52.bound_151_155_122 hlo hhi w hw hs
  have h159 := Next431Rows52.bound_155_159_119 hlo hhi w hw hs
  have h162 := Next431Rows52.bound_159_162_114 hlo hhi w hw hs
  have h165 := Next431Rows52.bound_162_165_111 hlo hhi w hw hs
  have h166 := Next431Rows52.bound_165_166_108 hlo hhi w hw hs
  have h167 := Next431Rows52.bound_166_167_108 hlo hhi w hw hs
  have h168 := Next431Rows52.bound_167_168_108 hlo hhi w hw hs
  have h169 := Next431Rows52.bound_168_169_105 hlo hhi w hw hs
  have h170 := Next431Rows52.bound_169_170_105 hlo hhi w hw hs
  have h171 := Next431Rows52.bound_170_171_105 hlo hhi w hw hs
  have h172 := Next431Rows52.bound_171_172_102 hlo hhi w hw hs
  have h173 := Next431Rows52.bound_172_173_102 hlo hhi w hw hs
  have h174 := Next431Rows52.bound_173_174_99 hlo hhi w hw hs
  have h175 := Next431Rows52.bound_174_175_99 hlo hhi w hw hs
  have h176 := Next431Rows52.bound_175_176_98 hlo hhi w hw hs
  have h177 := Next431Rows52.bound_176_177_96 hlo hhi w hw hs
  have h178 := Next431Rows52.bound_177_178_96 hlo hhi w hw hs
  have h179 := Next431Rows52.bound_178_179_95 hlo hhi w hw hs
  have h180 := Next431Rows52.bound_179_180_93 hlo hhi w hw hs
  have h181 := Next431Rows52.bound_180_181_93 hlo hhi w hw hs
  have h182 := Next431Rows52.bound_181_182_93 hlo hhi w hw hs
  have h183 := Next431Rows52.bound_182_183_90 hlo hhi w hw hs
  have h184 := Next431Rows52.bound_183_184_90 hlo hhi w hw hs
  have h185 := Next431Rows52.bound_184_185_90 hlo hhi w hw hs
  have h186 := Next431Rows52.bound_185_186_87 hlo hhi w hw hs
  have h187 := Next431Rows52.bound_186_187_87 hlo hhi w hw hs
  have h188 := Next431Rows52.bound_187_188_87 hlo hhi w hw hs
  have h189 := Next431Rows52.bound_188_189_84 hlo hhi w hw hs
  rw [Next361MiddleWindows.window_sum_split N 52 52 53 189 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 52 53 54 189 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 52 54 55 189 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 52 55 56 189 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 52 56 57 189 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 52 57 58 189 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 52 58 59 189 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 52 59 60 189 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 52 60 61 189 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 52 61 62 189 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 52 62 63 189 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 52 63 64 189 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 52 64 65 189 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 52 65 66 189 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 52 66 67 189 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 52 67 68 189 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 52 68 69 189 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 52 69 70 189 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 52 70 71 189 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 52 71 72 189 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 52 72 73 189 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 52 73 74 189 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 52 74 75 189 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 52 75 76 189 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 52 76 91 189 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 52 91 103 189 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 52 103 112 189 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 52 112 120 189 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 52 120 127 189 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 52 127 133 189 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 52 133 138 189 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 52 138 143 189 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 52 143 147 189 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 52 147 151 189 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 52 151 155 189 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 52 155 159 189 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 52 159 162 189 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 52 162 165 189 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 52 165 166 189 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 52 166 167 189 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 52 167 168 189 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 52 168 169 189 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 52 169 170 189 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 52 170 171 189 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 52 171 172 189 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 52 172 173 189 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 52 173 174 189 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 52 174 175 189 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 52 175 176 189 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 52 176 177 189 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 52 177 178 189 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 52 178 179 189 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 52 179 180 189 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 52 180 181 189 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 52 181 182 189 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 52 182 183 189 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 52 183 184 189 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 52 184 185 189 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 52 185 186 189 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 52 186 187 189 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 52 187 188 189 (by omega) (by omega)]
  simp only [div_eq_mul_inv] at h53 h54 h55 h56 h57 h58 h59 h60 h61 h62 h63 h64 h65 h66 h67 h68 h69 h70 h71 h72 h73 h74 h75 h76 h91 h103 h112 h120 h127 h133 h138 h143 h147 h151 h155 h159 h162 h165 h166 h167 h168 h169 h170 h171 h172 h173 h174 h175 h176 h177 h178 h179 h180 h181 h182 h183 h184 h185 h186 h187 h188 h189 ⊢
  linarith only [h53, h54, h55, h56, h57, h58, h59, h60, h61, h62, h63, h64, h65, h66, h67, h68, h69, h70, h71, h72, h73, h74, h75, h76, h91, h103, h112, h120, h127, h133, h138, h143, h147, h151, h155, h159, h162, h165, h166, h167, h168, h169, h170, h171, h172, h173, h174, h175, h176, h177, h178, h179, h180, h181, h182, h183, h184, h185, h186, h187, h188, h189]

theorem middle_window_190 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1129/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 52 52 190 ≤ ((77072728776032432109:ℝ)/100000000000000000000)+37992092999097/w+19490704270545803/w^2 := by
  have hp := middle_window_189 hlo hhi w hw hs
  have ht := Next431Rows52.bound_189_190_84 hlo hhi w hw hs
  rw [Next361MiddleWindows.window_sum_split N 52 52 189 190 (by omega) (by omega)]
  simp only [div_eq_mul_inv] at hp ht ⊢
  linarith only [hp, ht]

theorem middle_window_191 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1129/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 52 52 191 ≤ ((77584775161818475777:ℝ)/100000000000000000000)+38733695348778/w+19877923206206430/w^2 := by
  have hp := middle_window_190 hlo hhi w hw hs
  have ht := Next431Rows52.bound_190_191_84 hlo hhi w hw hs
  rw [Next361MiddleWindows.window_sum_split N 52 52 190 191 (by omega) (by omega)]
  simp only [div_eq_mul_inv] at hp ht ⊢
  linarith only [hp, ht]

end
end Section4.Next431Middle52P1
