import Section4.Next431Rows51_08
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
namespace Section4.Next431Middle51P1
open scoped BigOperators Classical
open PlainMiddleWindows PlainPsiWindowRational
open PlainFoldTableCertificate
open OrdinaryLowerParametric OrdinaryLowerNumerical
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section
open Next431MiddleSource51 Next431MiddleNumeric51
theorem middle_window_186 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1107/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 51 51 186 ≤ ((76601177196619804961:ℝ)/100000000000000000000)+20931937755109/w+9915798614900079/w^2 := by
  have h52 := Next431Rows51.bound_51_52_220 hlo hhi w hw hs
  have h53 := Next431Rows51.bound_52_53_219 hlo hhi w hw hs
  have h54 := Next431Rows51.bound_53_54_218 hlo hhi w hw hs
  have h55 := Next431Rows51.bound_54_55_217 hlo hhi w hw hs
  have h56 := Next431Rows51.bound_55_56_216 hlo hhi w hw hs
  have h57 := Next431Rows51.bound_56_57_215 hlo hhi w hw hs
  have h58 := Next431Rows51.bound_57_58_214 hlo hhi w hw hs
  have h59 := Next431Rows51.bound_58_59_213 hlo hhi w hw hs
  have h60 := Next431Rows51.bound_59_60_212 hlo hhi w hw hs
  have h61 := Next431Rows51.bound_60_61_211 hlo hhi w hw hs
  have h62 := Next431Rows51.bound_61_62_210 hlo hhi w hw hs
  have h63 := Next431Rows51.bound_62_63_209 hlo hhi w hw hs
  have h64 := Next431Rows51.bound_63_64_208 hlo hhi w hw hs
  have h65 := Next431Rows51.bound_64_65_207 hlo hhi w hw hs
  have h66 := Next431Rows51.bound_65_66_206 hlo hhi w hw hs
  have h67 := Next431Rows51.bound_66_67_205 hlo hhi w hw hs
  have h68 := Next431Rows51.bound_67_68_204 hlo hhi w hw hs
  have h69 := Next431Rows51.bound_68_69_203 hlo hhi w hw hs
  have h70 := Next431Rows51.bound_69_70_202 hlo hhi w hw hs
  have h71 := Next431Rows51.bound_70_71_201 hlo hhi w hw hs
  have h72 := Next431Rows51.bound_71_72_200 hlo hhi w hw hs
  have h73 := Next431Rows51.bound_72_73_199 hlo hhi w hw hs
  have h74 := Next431Rows51.bound_73_74_198 hlo hhi w hw hs
  have h75 := Next431Rows51.bound_74_75_197 hlo hhi w hw hs
  have h76 := Next431Rows51.bound_75_76_195 hlo hhi w hw hs
  have h91 := Next431Rows51.bound_76_91_185 hlo hhi w hw hs
  have h103 := Next431Rows51.bound_91_103_172 hlo hhi w hw hs
  have h112 := Next431Rows51.bound_103_112_161 hlo hhi w hw hs
  have h120 := Next431Rows51.bound_112_120_154 hlo hhi w hw hs
  have h127 := Next431Rows51.bound_120_127_146 hlo hhi w hw hs
  have h133 := Next431Rows51.bound_127_133_140 hlo hhi w hw hs
  have h138 := Next431Rows51.bound_133_138_135 hlo hhi w hw hs
  have h143 := Next431Rows51.bound_138_143_130 hlo hhi w hw hs
  have h147 := Next431Rows51.bound_143_147_126 hlo hhi w hw hs
  have h151 := Next431Rows51.bound_147_151_121 hlo hhi w hw hs
  have h155 := Next431Rows51.bound_151_155_117 hlo hhi w hw hs
  have h159 := Next431Rows51.bound_155_159_114 hlo hhi w hw hs
  have h162 := Next431Rows51.bound_159_162_111 hlo hhi w hw hs
  have h165 := Next431Rows51.bound_162_165_105 hlo hhi w hw hs
  have h166 := Next431Rows51.bound_165_166_105 hlo hhi w hw hs
  have h167 := Next431Rows51.bound_166_167_102 hlo hhi w hw hs
  have h168 := Next431Rows51.bound_167_168_102 hlo hhi w hw hs
  have h169 := Next431Rows51.bound_168_169_101 hlo hhi w hw hs
  have h170 := Next431Rows51.bound_169_170_99 hlo hhi w hw hs
  have h171 := Next431Rows51.bound_170_171_99 hlo hhi w hw hs
  have h172 := Next431Rows51.bound_171_172_98 hlo hhi w hw hs
  have h173 := Next431Rows51.bound_172_173_96 hlo hhi w hw hs
  have h174 := Next431Rows51.bound_173_174_96 hlo hhi w hw hs
  have h175 := Next431Rows51.bound_174_175_93 hlo hhi w hw hs
  have h176 := Next431Rows51.bound_175_176_93 hlo hhi w hw hs
  have h177 := Next431Rows51.bound_176_177_93 hlo hhi w hw hs
  have h178 := Next431Rows51.bound_177_178_90 hlo hhi w hw hs
  have h179 := Next431Rows51.bound_178_179_90 hlo hhi w hw hs
  have h180 := Next431Rows51.bound_179_180_90 hlo hhi w hw hs
  have h181 := Next431Rows51.bound_180_181_90 hlo hhi w hw hs
  have h182 := Next431Rows51.bound_181_182_87 hlo hhi w hw hs
  have h183 := Next431Rows51.bound_182_183_87 hlo hhi w hw hs
  have h184 := Next431Rows51.bound_183_184_87 hlo hhi w hw hs
  have h185 := Next431Rows51.bound_184_185_84 hlo hhi w hw hs
  have h186 := Next431Rows51.bound_185_186_84 hlo hhi w hw hs
  rw [Next361MiddleWindows.window_sum_split N 51 51 52 186 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 51 52 53 186 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 51 53 54 186 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 51 54 55 186 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 51 55 56 186 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 51 56 57 186 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 51 57 58 186 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 51 58 59 186 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 51 59 60 186 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 51 60 61 186 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 51 61 62 186 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 51 62 63 186 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 51 63 64 186 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 51 64 65 186 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 51 65 66 186 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 51 66 67 186 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 51 67 68 186 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 51 68 69 186 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 51 69 70 186 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 51 70 71 186 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 51 71 72 186 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 51 72 73 186 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 51 73 74 186 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 51 74 75 186 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 51 75 76 186 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 51 76 91 186 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 51 91 103 186 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 51 103 112 186 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 51 112 120 186 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 51 120 127 186 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 51 127 133 186 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 51 133 138 186 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 51 138 143 186 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 51 143 147 186 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 51 147 151 186 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 51 151 155 186 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 51 155 159 186 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 51 159 162 186 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 51 162 165 186 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 51 165 166 186 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 51 166 167 186 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 51 167 168 186 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 51 168 169 186 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 51 169 170 186 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 51 170 171 186 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 51 171 172 186 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 51 172 173 186 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 51 173 174 186 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 51 174 175 186 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 51 175 176 186 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 51 176 177 186 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 51 177 178 186 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 51 178 179 186 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 51 179 180 186 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 51 180 181 186 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 51 181 182 186 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 51 182 183 186 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 51 183 184 186 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 51 184 185 186 (by omega) (by omega)]
  simp only [div_eq_mul_inv] at h52 h53 h54 h55 h56 h57 h58 h59 h60 h61 h62 h63 h64 h65 h66 h67 h68 h69 h70 h71 h72 h73 h74 h75 h76 h91 h103 h112 h120 h127 h133 h138 h143 h147 h151 h155 h159 h162 h165 h166 h167 h168 h169 h170 h171 h172 h173 h174 h175 h176 h177 h178 h179 h180 h181 h182 h183 h184 h185 h186 ⊢
  linarith only [h52, h53, h54, h55, h56, h57, h58, h59, h60, h61, h62, h63, h64, h65, h66, h67, h68, h69, h70, h71, h72, h73, h74, h75, h76, h91, h103, h112, h120, h127, h133, h138, h143, h147, h151, h155, h159, h162, h165, h166, h167, h168, h169, h170, h171, h172, h173, h174, h175, h176, h177, h178, h179, h180, h181, h182, h183, h184, h185, h186]

theorem middle_window_187 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1107/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 51 51 187 ≤ ((77130633734817890061:ℝ)/100000000000000000000)+21246520776878/w+10070104773124775/w^2 := by
  have hp := middle_window_186 hlo hhi w hw hs
  have ht := Next431Rows51.bound_186_187_81 hlo hhi w hw hs
  rw [Next361MiddleWindows.window_sum_split N 51 51 186 187 (by omega) (by omega)]
  simp only [div_eq_mul_inv] at hp ht ⊢
  linarith only [hp, ht]

theorem middle_window_188 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1107/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 51 51 188 ≤ ((77657181208526144477:ℝ)/100000000000000000000)+21602566905402/w+10243995139163626/w^2 := by
  have hp := middle_window_187 hlo hhi w hw hs
  have ht := Next431Rows51.bound_187_188_81 hlo hhi w hw hs
  rw [Next361MiddleWindows.window_sum_split N 51 51 187 188 (by omega) (by omega)]
  simp only [div_eq_mul_inv] at hp ht ⊢
  linarith only [hp, ht]

end
end Section4.Next431Middle51P1
