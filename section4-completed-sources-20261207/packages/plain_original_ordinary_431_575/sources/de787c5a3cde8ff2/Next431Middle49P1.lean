import Section4.Next431Rows49_04
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
namespace Section4.Next431Middle49P1
open scoped BigOperators Classical
open PlainMiddleWindows PlainPsiWindowRational
open PlainFoldTableCertificate
open OrdinaryLowerParametric OrdinaryLowerNumerical
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section
open Next431MiddleSource49 Next431MiddleNumeric49
theorem middle_window_181 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (133/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 49 49 181 ≤ ((38627190513707486179:ℝ)/50000000000000000000)+6682837496535/w+2836093104718605/w^2 := by
  have h50 := Next431Rows49.bound_49_50_213 hlo hhi w hw hs
  have h51 := Next431Rows49.bound_50_51_212 hlo hhi w hw hs
  have h52 := Next431Rows49.bound_51_52_211 hlo hhi w hw hs
  have h53 := Next431Rows49.bound_52_53_210 hlo hhi w hw hs
  have h54 := Next431Rows49.bound_53_54_209 hlo hhi w hw hs
  have h55 := Next431Rows49.bound_54_55_208 hlo hhi w hw hs
  have h56 := Next431Rows49.bound_55_56_207 hlo hhi w hw hs
  have h57 := Next431Rows49.bound_56_57_206 hlo hhi w hw hs
  have h58 := Next431Rows49.bound_57_58_205 hlo hhi w hw hs
  have h59 := Next431Rows49.bound_58_59_204 hlo hhi w hw hs
  have h60 := Next431Rows49.bound_59_60_203 hlo hhi w hw hs
  have h61 := Next431Rows49.bound_60_61_201 hlo hhi w hw hs
  have h62 := Next431Rows49.bound_61_62_200 hlo hhi w hw hs
  have h63 := Next431Rows49.bound_62_63_199 hlo hhi w hw hs
  have h64 := Next431Rows49.bound_63_64_198 hlo hhi w hw hs
  have h65 := Next431Rows49.bound_64_65_197 hlo hhi w hw hs
  have h66 := Next431Rows49.bound_65_66_196 hlo hhi w hw hs
  have h67 := Next431Rows49.bound_66_67_195 hlo hhi w hw hs
  have h68 := Next431Rows49.bound_67_68_194 hlo hhi w hw hs
  have h69 := Next431Rows49.bound_68_69_193 hlo hhi w hw hs
  have h70 := Next431Rows49.bound_69_70_192 hlo hhi w hw hs
  have h71 := Next431Rows49.bound_70_71_191 hlo hhi w hw hs
  have h72 := Next431Rows49.bound_71_72_190 hlo hhi w hw hs
  have h73 := Next431Rows49.bound_72_73_189 hlo hhi w hw hs
  have h74 := Next431Rows49.bound_73_74_188 hlo hhi w hw hs
  have h75 := Next431Rows49.bound_74_75_187 hlo hhi w hw hs
  have h76 := Next431Rows49.bound_75_76_186 hlo hhi w hw hs
  have h91 := Next431Rows49.bound_76_91_175 hlo hhi w hw hs
  have h103 := Next431Rows49.bound_91_103_162 hlo hhi w hw hs
  have h112 := Next431Rows49.bound_103_112_152 hlo hhi w hw hs
  have h120 := Next431Rows49.bound_112_120_145 hlo hhi w hw hs
  have h127 := Next431Rows49.bound_120_127_137 hlo hhi w hw hs
  have h133 := Next431Rows49.bound_127_133_131 hlo hhi w hw hs
  have h138 := Next431Rows49.bound_133_138_126 hlo hhi w hw hs
  have h143 := Next431Rows49.bound_138_143_121 hlo hhi w hw hs
  have h147 := Next431Rows49.bound_143_147_116 hlo hhi w hw hs
  have h151 := Next431Rows49.bound_147_151_111 hlo hhi w hw hs
  have h155 := Next431Rows49.bound_151_155_108 hlo hhi w hw hs
  have h159 := Next431Rows49.bound_155_159_102 hlo hhi w hw hs
  have h162 := Next431Rows49.bound_159_162_99 hlo hhi w hw hs
  have h165 := Next431Rows49.bound_162_165_96 hlo hhi w hw hs
  have h166 := Next431Rows49.bound_165_166_93 hlo hhi w hw hs
  have h167 := Next431Rows49.bound_166_167_93 hlo hhi w hw hs
  have h168 := Next431Rows49.bound_167_168_93 hlo hhi w hw hs
  have h169 := Next431Rows49.bound_168_169_90 hlo hhi w hw hs
  have h170 := Next431Rows49.bound_169_170_90 hlo hhi w hw hs
  have h171 := Next431Rows49.bound_170_171_90 hlo hhi w hw hs
  have h172 := Next431Rows49.bound_171_172_87 hlo hhi w hw hs
  have h173 := Next431Rows49.bound_172_173_87 hlo hhi w hw hs
  have h174 := Next431Rows49.bound_173_174_87 hlo hhi w hw hs
  have h175 := Next431Rows49.bound_174_175_84 hlo hhi w hw hs
  have h176 := Next431Rows49.bound_175_176_84 hlo hhi w hw hs
  have h177 := Next431Rows49.bound_176_177_84 hlo hhi w hw hs
  have h178 := Next431Rows49.bound_177_178_81 hlo hhi w hw hs
  have h179 := Next431Rows49.bound_178_179_81 hlo hhi w hw hs
  have h180 := Next431Rows49.bound_179_180_81 hlo hhi w hw hs
  have h181 := Next431Rows49.bound_180_181_81 hlo hhi w hw hs
  rw [Next361MiddleWindows.window_sum_split N 49 49 50 181 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 49 50 51 181 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 49 51 52 181 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 49 52 53 181 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 49 53 54 181 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 49 54 55 181 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 49 55 56 181 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 49 56 57 181 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 49 57 58 181 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 49 58 59 181 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 49 59 60 181 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 49 60 61 181 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 49 61 62 181 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 49 62 63 181 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 49 63 64 181 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 49 64 65 181 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 49 65 66 181 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 49 66 67 181 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 49 67 68 181 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 49 68 69 181 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 49 69 70 181 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 49 70 71 181 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 49 71 72 181 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 49 72 73 181 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 49 73 74 181 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 49 74 75 181 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 49 75 76 181 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 49 76 91 181 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 49 91 103 181 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 49 103 112 181 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 49 112 120 181 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 49 120 127 181 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 49 127 133 181 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 49 133 138 181 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 49 138 143 181 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 49 143 147 181 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 49 147 151 181 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 49 151 155 181 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 49 155 159 181 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 49 159 162 181 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 49 162 165 181 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 49 165 166 181 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 49 166 167 181 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 49 167 168 181 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 49 168 169 181 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 49 169 170 181 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 49 170 171 181 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 49 171 172 181 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 49 172 173 181 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 49 173 174 181 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 49 174 175 181 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 49 175 176 181 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 49 176 177 181 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 49 177 178 181 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 49 178 179 181 (by omega) (by omega),
    Next361MiddleWindows.window_sum_split N 49 179 180 181 (by omega) (by omega)]
  simp only [div_eq_mul_inv] at h50 h51 h52 h53 h54 h55 h56 h57 h58 h59 h60 h61 h62 h63 h64 h65 h66 h67 h68 h69 h70 h71 h72 h73 h74 h75 h76 h91 h103 h112 h120 h127 h133 h138 h143 h147 h151 h155 h159 h162 h165 h166 h167 h168 h169 h170 h171 h172 h173 h174 h175 h176 h177 h178 h179 h180 h181 ⊢
  linarith only [h50, h51, h52, h53, h54, h55, h56, h57, h58, h59, h60, h61, h62, h63, h64, h65, h66, h67, h68, h69, h70, h71, h72, h73, h74, h75, h76, h91, h103, h112, h120, h127, h133, h138, h143, h147, h151, h155, h159, h162, h165, h166, h167, h168, h169, h170, h171, h172, h173, h174, h175, h176, h177, h178, h179, h180, h181]

theorem middle_window_182 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (133/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 49 49 182 ≤ ((4862683851385169071:ℝ)/6250000000000000000)+6795546174329/w+2885759737740563/w^2 := by
  have hp := middle_window_181 hlo hhi w hw hs
  have ht := Next431Rows49.bound_181_182_77 hlo hhi w hw hs
  rw [Next361MiddleWindows.window_sum_split N 49 49 181 182 (by omega) (by omega)]
  simp only [div_eq_mul_inv] at hp ht ⊢
  linarith only [hp, ht]

theorem middle_window_183 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (133/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 49 49 183 ≤ ((78348382760324958579:ℝ)/100000000000000000000)+6923106922853/w+2941719254960347/w^2 := by
  have hp := middle_window_182 hlo hhi w hw hs
  have ht := Next431Rows49.bound_182_183_77 hlo hhi w hw hs
  rw [Next361MiddleWindows.window_sum_split N 49 49 182 183 (by omega) (by omega)]
  simp only [div_eq_mul_inv] at hp ht ⊢
  linarith only [hp, ht]

theorem middle_window_184 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (133/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 49 49 184 ≤ ((39445371996601451921:ℝ)/50000000000000000000)+7067479696565/w+3004771485741925/w^2 := by
  have hp := middle_window_183 hlo hhi w hw hs
  have ht := Next431Rows49.bound_183_184_77 hlo hhi w hw hs
  rw [Next361MiddleWindows.window_sum_split N 49 49 183 184 (by omega) (by omega)]
  simp only [div_eq_mul_inv] at hp ht ⊢
  linarith only [hp, ht]

end
end Section4.Next431Middle49P1
