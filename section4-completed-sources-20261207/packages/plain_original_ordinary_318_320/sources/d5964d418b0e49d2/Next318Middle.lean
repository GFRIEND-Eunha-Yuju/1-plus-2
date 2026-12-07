import Section4.Next318Rows04
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
namespace Section4.Next318Middle
open scoped BigOperators Classical
open PlainMiddleWindows PlainPsiWindowRational Next318MiddleWindows Next318MiddleSource
open PlainFoldTableCertificate Next318MiddleNumeric
open OrdinaryLowerParametric OrdinaryLowerNumerical
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section

theorem middle_window_171 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1971/32)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next318MiddleWindows.windowSum N 46 171 ≤ ((780210328035822549:ℝ)/1000000000000000000)+844475985921/w+301396458446802/w^2 := by
  have h47 := Next318Rows.bound_46_47 hlo hhi w hw hs
  have h48 := Next318Rows.bound_47_48 hlo hhi w hw hs
  have h49 := Next318Rows.bound_48_49 hlo hhi w hw hs
  have h50 := Next318Rows.bound_49_50 hlo hhi w hw hs
  have h51 := Next318Rows.bound_50_51 hlo hhi w hw hs
  have h52 := Next318Rows.bound_51_52 hlo hhi w hw hs
  have h53 := Next318Rows.bound_52_53 hlo hhi w hw hs
  have h54 := Next318Rows.bound_53_54 hlo hhi w hw hs
  have h55 := Next318Rows.bound_54_55 hlo hhi w hw hs
  have h56 := Next318Rows.bound_55_56 hlo hhi w hw hs
  have h57 := Next318Rows.bound_56_57 hlo hhi w hw hs
  have h58 := Next318Rows.bound_57_58 hlo hhi w hw hs
  have h59 := Next318Rows.bound_58_59 hlo hhi w hw hs
  have h60 := Next318Rows.bound_59_60 hlo hhi w hw hs
  have h61 := Next318Rows.bound_60_61 hlo hhi w hw hs
  have h62 := Next318Rows.bound_61_62 hlo hhi w hw hs
  have h63 := Next318Rows.bound_62_63 hlo hhi w hw hs
  have h64 := Next318Rows.bound_63_64 hlo hhi w hw hs
  have h65 := Next318Rows.bound_64_65 hlo hhi w hw hs
  have h66 := Next318Rows.bound_65_66 hlo hhi w hw hs
  have h67 := Next318Rows.bound_66_67 hlo hhi w hw hs
  have h68 := Next318Rows.bound_67_68 hlo hhi w hw hs
  have h69 := Next318Rows.bound_68_69 hlo hhi w hw hs
  have h70 := Next318Rows.bound_69_70 hlo hhi w hw hs
  have h71 := Next318Rows.bound_70_71 hlo hhi w hw hs
  have h72 := Next318Rows.bound_71_72 hlo hhi w hw hs
  have h73 := Next318Rows.bound_72_73 hlo hhi w hw hs
  have h74 := Next318Rows.bound_73_74 hlo hhi w hw hs
  have h75 := Next318Rows.bound_74_75 hlo hhi w hw hs
  have h76 := Next318Rows.bound_75_76 hlo hhi w hw hs
  have h91 := Next318Rows.bound_76_91 hlo hhi w hw hs
  have h103 := Next318Rows.bound_91_103 hlo hhi w hw hs
  have h112 := Next318Rows.bound_103_112 hlo hhi w hw hs
  have h120 := Next318Rows.bound_112_120 hlo hhi w hw hs
  have h127 := Next318Rows.bound_120_127 hlo hhi w hw hs
  have h133 := Next318Rows.bound_127_133 hlo hhi w hw hs
  have h138 := Next318Rows.bound_133_138 hlo hhi w hw hs
  have h143 := Next318Rows.bound_138_143 hlo hhi w hw hs
  have h147 := Next318Rows.bound_143_147 hlo hhi w hw hs
  have h151 := Next318Rows.bound_147_151 hlo hhi w hw hs
  have h155 := Next318Rows.bound_151_155 hlo hhi w hw hs
  have h159 := Next318Rows.bound_155_159 hlo hhi w hw hs
  have h162 := Next318Rows.bound_159_162 hlo hhi w hw hs
  have h165 := Next318Rows.bound_162_165 hlo hhi w hw hs
  have h166 := Next318Rows.bound_165_166 hlo hhi w hw hs
  have h167 := Next318Rows.bound_166_167 hlo hhi w hw hs
  have h168 := Next318Rows.bound_167_168 hlo hhi w hw hs
  have h169 := Next318Rows.bound_168_169 hlo hhi w hw hs
  have h170 := Next318Rows.bound_169_170 hlo hhi w hw hs
  have h171 := Next318Rows.bound_170_171 hlo hhi w hw hs
  rw [Next318MiddleWindows.window_sum_split N 46 47 171 (by omega) (by omega),
    Next318MiddleWindows.window_sum_split N 47 48 171 (by omega) (by omega),
    Next318MiddleWindows.window_sum_split N 48 49 171 (by omega) (by omega),
    Next318MiddleWindows.window_sum_split N 49 50 171 (by omega) (by omega),
    Next318MiddleWindows.window_sum_split N 50 51 171 (by omega) (by omega),
    Next318MiddleWindows.window_sum_split N 51 52 171 (by omega) (by omega),
    Next318MiddleWindows.window_sum_split N 52 53 171 (by omega) (by omega),
    Next318MiddleWindows.window_sum_split N 53 54 171 (by omega) (by omega),
    Next318MiddleWindows.window_sum_split N 54 55 171 (by omega) (by omega),
    Next318MiddleWindows.window_sum_split N 55 56 171 (by omega) (by omega),
    Next318MiddleWindows.window_sum_split N 56 57 171 (by omega) (by omega),
    Next318MiddleWindows.window_sum_split N 57 58 171 (by omega) (by omega),
    Next318MiddleWindows.window_sum_split N 58 59 171 (by omega) (by omega),
    Next318MiddleWindows.window_sum_split N 59 60 171 (by omega) (by omega),
    Next318MiddleWindows.window_sum_split N 60 61 171 (by omega) (by omega),
    Next318MiddleWindows.window_sum_split N 61 62 171 (by omega) (by omega),
    Next318MiddleWindows.window_sum_split N 62 63 171 (by omega) (by omega),
    Next318MiddleWindows.window_sum_split N 63 64 171 (by omega) (by omega),
    Next318MiddleWindows.window_sum_split N 64 65 171 (by omega) (by omega),
    Next318MiddleWindows.window_sum_split N 65 66 171 (by omega) (by omega),
    Next318MiddleWindows.window_sum_split N 66 67 171 (by omega) (by omega),
    Next318MiddleWindows.window_sum_split N 67 68 171 (by omega) (by omega),
    Next318MiddleWindows.window_sum_split N 68 69 171 (by omega) (by omega),
    Next318MiddleWindows.window_sum_split N 69 70 171 (by omega) (by omega),
    Next318MiddleWindows.window_sum_split N 70 71 171 (by omega) (by omega),
    Next318MiddleWindows.window_sum_split N 71 72 171 (by omega) (by omega),
    Next318MiddleWindows.window_sum_split N 72 73 171 (by omega) (by omega),
    Next318MiddleWindows.window_sum_split N 73 74 171 (by omega) (by omega),
    Next318MiddleWindows.window_sum_split N 74 75 171 (by omega) (by omega),
    Next318MiddleWindows.window_sum_split N 75 76 171 (by omega) (by omega),
    Next318MiddleWindows.window_sum_split N 76 91 171 (by omega) (by omega),
    Next318MiddleWindows.window_sum_split N 91 103 171 (by omega) (by omega),
    Next318MiddleWindows.window_sum_split N 103 112 171 (by omega) (by omega),
    Next318MiddleWindows.window_sum_split N 112 120 171 (by omega) (by omega),
    Next318MiddleWindows.window_sum_split N 120 127 171 (by omega) (by omega),
    Next318MiddleWindows.window_sum_split N 127 133 171 (by omega) (by omega),
    Next318MiddleWindows.window_sum_split N 133 138 171 (by omega) (by omega),
    Next318MiddleWindows.window_sum_split N 138 143 171 (by omega) (by omega),
    Next318MiddleWindows.window_sum_split N 143 147 171 (by omega) (by omega),
    Next318MiddleWindows.window_sum_split N 147 151 171 (by omega) (by omega),
    Next318MiddleWindows.window_sum_split N 151 155 171 (by omega) (by omega),
    Next318MiddleWindows.window_sum_split N 155 159 171 (by omega) (by omega),
    Next318MiddleWindows.window_sum_split N 159 162 171 (by omega) (by omega),
    Next318MiddleWindows.window_sum_split N 162 165 171 (by omega) (by omega),
    Next318MiddleWindows.window_sum_split N 165 166 171 (by omega) (by omega),
    Next318MiddleWindows.window_sum_split N 166 167 171 (by omega) (by omega),
    Next318MiddleWindows.window_sum_split N 167 168 171 (by omega) (by omega),
    Next318MiddleWindows.window_sum_split N 168 169 171 (by omega) (by omega),
    Next318MiddleWindows.window_sum_split N 169 170 171 (by omega) (by omega)]
  simp only [div_eq_mul_inv] at h47 h48 h49 h50 h51 h52 h53 h54 h55 h56 h57 h58 h59 h60 h61 h62 h63 h64 h65 h66 h67 h68 h69 h70 h71 h72 h73 h74 h75 h76 h91 h103 h112 h120 h127 h133 h138 h143 h147 h151 h155 h159 h162 h165 h166 h167 h168 h169 h170 h171 ⊢
  linarith only [h47, h48, h49, h50, h51, h52, h53, h54, h55, h56, h57, h58, h59, h60, h61, h62, h63, h64, h65, h66, h67, h68, h69, h70, h71, h72, h73, h74, h75, h76, h91, h103, h112, h120, h127, h133, h138, h143, h147, h151, h155, h159, h162, h165, h166, h167, h168, h169, h170, h171]
end
end Section4.Next318Middle
