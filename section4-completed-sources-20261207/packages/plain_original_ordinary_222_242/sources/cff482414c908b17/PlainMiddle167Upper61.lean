import Section4.PlainMiddleRows61_04
import Section4.PlainSifted61Sharp
import Section4.PlainCorrections61
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
namespace Section4.PlainMiddle167Upper61
open scoped BigOperators Classical
open PlainMiddleWindows PlainMiddleNumeric PlainMiddleSource PlainMiddleCertificate
open PlainPsiWindowRational PlainFoldTableCertificate
noncomputable section
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
open OrdinaryLowerParametric OrdinaryLowerNumerical

/-- All48 actual windows with the common61-domain signed-character and deletion bounds. -/
theorem middle_window_le {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 61)
    (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    windowSum N 44 167 ≤ ((396201736690002139:ℝ)/500000000000000000)+287564856319/w+(11/10)*94597123294005/w^2 := by
  have h45 := PlainMiddleScaledRows61.bound_44_45 hlo hhi w hw hs
  have h46 := PlainMiddleScaledRows61.bound_45_46 hlo hhi w hw hs
  have h47 := PlainMiddleScaledRows61.bound_46_47 hlo hhi w hw hs
  have h48 := PlainMiddleScaledRows61.bound_47_48 hlo hhi w hw hs
  have h49 := PlainMiddleScaledRows61.bound_48_49 hlo hhi w hw hs
  have h50 := PlainMiddleScaledRows61.bound_49_50 hlo hhi w hw hs
  have h51 := PlainMiddleScaledRows61.bound_50_51 hlo hhi w hw hs
  have h52 := PlainMiddleScaledRows61.bound_51_52 hlo hhi w hw hs
  have h53 := PlainMiddleScaledRows61.bound_52_53 hlo hhi w hw hs
  have h54 := PlainMiddleScaledRows61.bound_53_54 hlo hhi w hw hs
  have h55 := PlainMiddleScaledRows61.bound_54_55 hlo hhi w hw hs
  have h56 := PlainMiddleScaledRows61.bound_55_56 hlo hhi w hw hs
  have h57 := PlainMiddleScaledRows61.bound_56_57 hlo hhi w hw hs
  have h58 := PlainMiddleScaledRows61.bound_57_58 hlo hhi w hw hs
  have h59 := PlainMiddleScaledRows61.bound_58_59 hlo hhi w hw hs
  have h60 := PlainMiddleScaledRows61.bound_59_60 hlo hhi w hw hs
  have h61 := PlainMiddleScaledRows61.bound_60_61 hlo hhi w hw hs
  have h62 := PlainMiddleScaledRows61.bound_61_62 hlo hhi w hw hs
  have h63 := PlainMiddleScaledRows61.bound_62_63 hlo hhi w hw hs
  have h64 := PlainMiddleScaledRows61.bound_63_64 hlo hhi w hw hs
  have h65 := PlainMiddleScaledRows61.bound_64_65 hlo hhi w hw hs
  have h66 := PlainMiddleScaledRows61.bound_65_66 hlo hhi w hw hs
  have h67 := PlainMiddleScaledRows61.bound_66_67 hlo hhi w hw hs
  have h68 := PlainMiddleScaledRows61.bound_67_68 hlo hhi w hw hs
  have h69 := PlainMiddleScaledRows61.bound_68_69 hlo hhi w hw hs
  have h70 := PlainMiddleScaledRows61.bound_69_70 hlo hhi w hw hs
  have h71 := PlainMiddleScaledRows61.bound_70_71 hlo hhi w hw hs
  have h72 := PlainMiddleScaledRows61.bound_71_72 hlo hhi w hw hs
  have h73 := PlainMiddleScaledRows61.bound_72_73 hlo hhi w hw hs
  have h74 := PlainMiddleScaledRows61.bound_73_74 hlo hhi w hw hs
  have h75 := PlainMiddleScaledRows61.bound_74_75 hlo hhi w hw hs
  have h76 := PlainMiddleScaledRows61.bound_75_76 hlo hhi w hw hs
  have h91 := PlainMiddleScaledRows61.bound_76_91 hlo hhi w hw hs
  have h103 := PlainMiddleScaledRows61.bound_91_103 hlo hhi w hw hs
  have h112 := PlainMiddleScaledRows61.bound_103_112 hlo hhi w hw hs
  have h120 := PlainMiddleScaledRows61.bound_112_120 hlo hhi w hw hs
  have h127 := PlainMiddleScaledRows61.bound_120_127 hlo hhi w hw hs
  have h133 := PlainMiddleScaledRows61.bound_127_133 hlo hhi w hw hs
  have h138 := PlainMiddleScaledRows61.bound_133_138 hlo hhi w hw hs
  have h143 := PlainMiddleScaledRows61.bound_138_143 hlo hhi w hw hs
  have h147 := PlainMiddleScaledRows61.bound_143_147 hlo hhi w hw hs
  have h151 := PlainMiddleScaledRows61.bound_147_151 hlo hhi w hw hs
  have h155 := PlainMiddleScaledRows61.bound_151_155 hlo hhi w hw hs
  have h159 := PlainMiddleScaledRows61.bound_155_159 hlo hhi w hw hs
  have h162 := PlainMiddleScaledRows61.bound_159_162 hlo hhi w hw hs
  have h165 := PlainMiddleScaledRows61.bound_162_165 hlo hhi w hw hs
  have h166 := PlainMiddleScaledRows61.bound_165_166 hlo hhi w hw hs
  have h167 := PlainMiddleScaledRows61.bound_166_167 hlo hhi w hw hs
  rw [window_sum_split N 44 45 167 (by omega) (by omega),
    window_sum_split N 45 46 167 (by omega) (by omega),
    window_sum_split N 46 47 167 (by omega) (by omega),
    window_sum_split N 47 48 167 (by omega) (by omega),
    window_sum_split N 48 49 167 (by omega) (by omega),
    window_sum_split N 49 50 167 (by omega) (by omega),
    window_sum_split N 50 51 167 (by omega) (by omega),
    window_sum_split N 51 52 167 (by omega) (by omega),
    window_sum_split N 52 53 167 (by omega) (by omega),
    window_sum_split N 53 54 167 (by omega) (by omega),
    window_sum_split N 54 55 167 (by omega) (by omega),
    window_sum_split N 55 56 167 (by omega) (by omega),
    window_sum_split N 56 57 167 (by omega) (by omega),
    window_sum_split N 57 58 167 (by omega) (by omega),
    window_sum_split N 58 59 167 (by omega) (by omega),
    window_sum_split N 59 60 167 (by omega) (by omega),
    window_sum_split N 60 61 167 (by omega) (by omega),
    window_sum_split N 61 62 167 (by omega) (by omega),
    window_sum_split N 62 63 167 (by omega) (by omega),
    window_sum_split N 63 64 167 (by omega) (by omega),
    window_sum_split N 64 65 167 (by omega) (by omega),
    window_sum_split N 65 66 167 (by omega) (by omega),
    window_sum_split N 66 67 167 (by omega) (by omega),
    window_sum_split N 67 68 167 (by omega) (by omega),
    window_sum_split N 68 69 167 (by omega) (by omega),
    window_sum_split N 69 70 167 (by omega) (by omega),
    window_sum_split N 70 71 167 (by omega) (by omega),
    window_sum_split N 71 72 167 (by omega) (by omega),
    window_sum_split N 72 73 167 (by omega) (by omega),
    window_sum_split N 73 74 167 (by omega) (by omega),
    window_sum_split N 74 75 167 (by omega) (by omega),
    window_sum_split N 75 76 167 (by omega) (by omega),
    window_sum_split N 76 91 167 (by omega) (by omega),
    window_sum_split N 91 103 167 (by omega) (by omega),
    window_sum_split N 103 112 167 (by omega) (by omega),
    window_sum_split N 112 120 167 (by omega) (by omega),
    window_sum_split N 120 127 167 (by omega) (by omega),
    window_sum_split N 127 133 167 (by omega) (by omega),
    window_sum_split N 133 138 167 (by omega) (by omega),
    window_sum_split N 138 143 167 (by omega) (by omega),
    window_sum_split N 143 147 167 (by omega) (by omega),
    window_sum_split N 147 151 167 (by omega) (by omega),
    window_sum_split N 151 155 167 (by omega) (by omega),
    window_sum_split N 155 159 167 (by omega) (by omega),
    window_sum_split N 159 162 167 (by omega) (by omega),
    window_sum_split N 162 165 167 (by omega) (by omega),
    window_sum_split N 165 166 167 (by omega) (by omega)]
  simp only [div_eq_mul_inv] at h45 h46 h47 h48 h49 h50 h51 h52 h53 h54 h55 h56 h57 h58 h59 h60 h61 h62 h63 h64 h65 h66 h67 h68 h69 h70 h71 h72 h73 h74 h75 h76 h91 h103 h112 h120 h127 h133 h138 h143 h147 h151 h155 h159 h162 h165 h166 h167 ⊢
  linarith only [h45, h46, h47, h48, h49, h50, h51, h52, h53, h54, h55, h56, h57, h58, h59, h60, h61, h62, h63, h64, h65, h66, h67, h68, h69, h70, h71, h72, h73, h74, h75, h76, h91, h103, h112, h120, h127, h133, h138, h143, h147, h151, h155, h159, h162, h165, h166, h167]

theorem source_middle_le {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 61)
    (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    middleDebit true N sourceZ (Real.exp (167/8)) / normalizingMass true N sourceZ ≤
      ((396201736690002139:ℝ)/500000000000000000)+287564856319/w+(11/10)*94597123294005/w^2 := by
  exact (PlainMiddle166.source_middle_le_window (positive_N N (by linarith)) 167).trans
    (middle_window_le hlo hhi w hw hs)

/-- No discarded square or deletion term; real ordinary source. -/
theorem ordinary_lower_of_sqrt {N : ℕ} (he : Even N)
    (hlo : 60 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ 61)
    (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    (99562:ℝ)/100000-(((396201736690002139:ℝ)/500000000000000000)+287564856319/w+(11/10)*94597123294005/w^2) <
      ordinaryPrimeSum true N (Real.exp (11/2)) (Real.exp (167/8)) /
        normalizingMass true N (Real.exp (11/2)) := by
  have hN := positive_N N (by linarith)
  have hm := normalizingMass_pos true hN (Real.exp (11/2))
  have hl := PlainSifted61Sharp.normalized_sifted_lower_99952 N hlo hhi
  have hb := div_le_div_of_nonneg_right
    (ordinaryPrimeSum_ge_raw_sub_deletion true hN he (Real.exp (11/2)) (Real.exp (167/8))) hm.le
  rw [sub_div, rawScore_eq_siftedA true he, sub_div, sub_div] at hb
  have hmid := source_middle_le (by linarith) hhi w hw hs
  have hc := PlainCorrections61.all_square_deletion_lt he (by linarith) hhi
  rw [add_div] at hc
  change (∑ q ∈ ChenSections.LowerCounting.sievePrimes N (Real.exp (11/2))
      (fun q => (q:ℝ) ≤ Real.exp (167/8)), siftedA true N (Real.exp (11/2)) q) / 2 /
      normalizingMass true N (Real.exp (11/2)) ≤ _ at hmid
  change (∑ q ∈ ChenSections.LowerCounting.sievePrimes N (Real.exp (11/2)) (fun _ => True),
      siftedA true N (Real.exp (11/2)) (q*q)) / normalizingMass true N (Real.exp (11/2)) +
      deletionLoss true N / normalizingMass true N (Real.exp (11/2)) < (39:ℝ)/10000 at hc
  linarith
end
end Section4.PlainMiddle167Upper61
