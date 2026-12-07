import Section4.PlainMiddleScaledRows04
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
namespace Section4.PlainMiddleScaledCertificate
open scoped BigOperators Classical
open PlainMiddleWindows PlainMiddleNumeric PlainMiddleSource PlainMiddleCertificate
open PlainPsiWindowRational PlainFoldTableCertificate
noncomputable section

open PlainMiddleScaledRows

/-- One common inverse-sqrt / inverse-N envelope for the full actual middle.
The coefficients include all 46 original windows and all signed row costs. -/
theorem middle_window_le {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 60)
    (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    windowSum N 44 165 ≤ ((390178999296057161:ℝ)/500000000000000000)+275355970144/w+90382336982583/w^2 := by
  have h45 := PlainMiddleScaledRows.bound_44_45 hlo hhi w hw hs
  have h46 := PlainMiddleScaledRows.bound_45_46 hlo hhi w hw hs
  have h47 := PlainMiddleScaledRows.bound_46_47 hlo hhi w hw hs
  have h48 := PlainMiddleScaledRows.bound_47_48 hlo hhi w hw hs
  have h49 := PlainMiddleScaledRows.bound_48_49 hlo hhi w hw hs
  have h50 := PlainMiddleScaledRows.bound_49_50 hlo hhi w hw hs
  have h51 := PlainMiddleScaledRows.bound_50_51 hlo hhi w hw hs
  have h52 := PlainMiddleScaledRows.bound_51_52 hlo hhi w hw hs
  have h53 := PlainMiddleScaledRows.bound_52_53 hlo hhi w hw hs
  have h54 := PlainMiddleScaledRows.bound_53_54 hlo hhi w hw hs
  have h55 := PlainMiddleScaledRows.bound_54_55 hlo hhi w hw hs
  have h56 := PlainMiddleScaledRows.bound_55_56 hlo hhi w hw hs
  have h57 := PlainMiddleScaledRows.bound_56_57 hlo hhi w hw hs
  have h58 := PlainMiddleScaledRows.bound_57_58 hlo hhi w hw hs
  have h59 := PlainMiddleScaledRows.bound_58_59 hlo hhi w hw hs
  have h60 := PlainMiddleScaledRows.bound_59_60 hlo hhi w hw hs
  have h61 := PlainMiddleScaledRows.bound_60_61 hlo hhi w hw hs
  have h62 := PlainMiddleScaledRows.bound_61_62 hlo hhi w hw hs
  have h63 := PlainMiddleScaledRows.bound_62_63 hlo hhi w hw hs
  have h64 := PlainMiddleScaledRows.bound_63_64 hlo hhi w hw hs
  have h65 := PlainMiddleScaledRows.bound_64_65 hlo hhi w hw hs
  have h66 := PlainMiddleScaledRows.bound_65_66 hlo hhi w hw hs
  have h67 := PlainMiddleScaledRows.bound_66_67 hlo hhi w hw hs
  have h68 := PlainMiddleScaledRows.bound_67_68 hlo hhi w hw hs
  have h69 := PlainMiddleScaledRows.bound_68_69 hlo hhi w hw hs
  have h70 := PlainMiddleScaledRows.bound_69_70 hlo hhi w hw hs
  have h71 := PlainMiddleScaledRows.bound_70_71 hlo hhi w hw hs
  have h72 := PlainMiddleScaledRows.bound_71_72 hlo hhi w hw hs
  have h73 := PlainMiddleScaledRows.bound_72_73 hlo hhi w hw hs
  have h74 := PlainMiddleScaledRows.bound_73_74 hlo hhi w hw hs
  have h75 := PlainMiddleScaledRows.bound_74_75 hlo hhi w hw hs
  have h76 := PlainMiddleScaledRows.bound_75_76 hlo hhi w hw hs
  have h91 := PlainMiddleScaledRows.bound_76_91 hlo hhi w hw hs
  have h103 := PlainMiddleScaledRows.bound_91_103 hlo hhi w hw hs
  have h112 := PlainMiddleScaledRows.bound_103_112 hlo hhi w hw hs
  have h120 := PlainMiddleScaledRows.bound_112_120 hlo hhi w hw hs
  have h127 := PlainMiddleScaledRows.bound_120_127 hlo hhi w hw hs
  have h133 := PlainMiddleScaledRows.bound_127_133 hlo hhi w hw hs
  have h138 := PlainMiddleScaledRows.bound_133_138 hlo hhi w hw hs
  have h143 := PlainMiddleScaledRows.bound_138_143 hlo hhi w hw hs
  have h147 := PlainMiddleScaledRows.bound_143_147 hlo hhi w hw hs
  have h151 := PlainMiddleScaledRows.bound_147_151 hlo hhi w hw hs
  have h155 := PlainMiddleScaledRows.bound_151_155 hlo hhi w hw hs
  have h159 := PlainMiddleScaledRows.bound_155_159 hlo hhi w hw hs
  have h162 := PlainMiddleScaledRows.bound_159_162 hlo hhi w hw hs
  have h165 := PlainMiddleScaledRows.bound_162_165 hlo hhi w hw hs
  rw [window_sum_split N 44 45 165 (by omega) (by omega),
    window_sum_split N 45 46 165 (by omega) (by omega),
    window_sum_split N 46 47 165 (by omega) (by omega),
    window_sum_split N 47 48 165 (by omega) (by omega),
    window_sum_split N 48 49 165 (by omega) (by omega),
    window_sum_split N 49 50 165 (by omega) (by omega),
    window_sum_split N 50 51 165 (by omega) (by omega),
    window_sum_split N 51 52 165 (by omega) (by omega),
    window_sum_split N 52 53 165 (by omega) (by omega),
    window_sum_split N 53 54 165 (by omega) (by omega),
    window_sum_split N 54 55 165 (by omega) (by omega),
    window_sum_split N 55 56 165 (by omega) (by omega),
    window_sum_split N 56 57 165 (by omega) (by omega),
    window_sum_split N 57 58 165 (by omega) (by omega),
    window_sum_split N 58 59 165 (by omega) (by omega),
    window_sum_split N 59 60 165 (by omega) (by omega),
    window_sum_split N 60 61 165 (by omega) (by omega),
    window_sum_split N 61 62 165 (by omega) (by omega),
    window_sum_split N 62 63 165 (by omega) (by omega),
    window_sum_split N 63 64 165 (by omega) (by omega),
    window_sum_split N 64 65 165 (by omega) (by omega),
    window_sum_split N 65 66 165 (by omega) (by omega),
    window_sum_split N 66 67 165 (by omega) (by omega),
    window_sum_split N 67 68 165 (by omega) (by omega),
    window_sum_split N 68 69 165 (by omega) (by omega),
    window_sum_split N 69 70 165 (by omega) (by omega),
    window_sum_split N 70 71 165 (by omega) (by omega),
    window_sum_split N 71 72 165 (by omega) (by omega),
    window_sum_split N 72 73 165 (by omega) (by omega),
    window_sum_split N 73 74 165 (by omega) (by omega),
    window_sum_split N 74 75 165 (by omega) (by omega),
    window_sum_split N 75 76 165 (by omega) (by omega),
    window_sum_split N 76 91 165 (by omega) (by omega),
    window_sum_split N 91 103 165 (by omega) (by omega),
    window_sum_split N 103 112 165 (by omega) (by omega),
    window_sum_split N 112 120 165 (by omega) (by omega),
    window_sum_split N 120 127 165 (by omega) (by omega),
    window_sum_split N 127 133 165 (by omega) (by omega),
    window_sum_split N 133 138 165 (by omega) (by omega),
    window_sum_split N 138 143 165 (by omega) (by omega),
    window_sum_split N 143 147 165 (by omega) (by omega),
    window_sum_split N 147 151 165 (by omega) (by omega),
    window_sum_split N 151 155 165 (by omega) (by omega),
    window_sum_split N 155 159 165 (by omega) (by omega),
    window_sum_split N 159 162 165 (by omega) (by omega)]
  simp only [div_eq_mul_inv] at h45 h46 h47 h48 h49 h50 h51 h52 h53 h54 h55 h56 h57 h58 h59 h60 h61 h62 h63 h64 h65 h66 h67 h68 h69 h70 h71 h72 h73 h74 h75 h76 h91 h103 h112 h120 h127 h133 h138 h143 h147 h151 h155 h159 h162 h165 ⊢
  linarith only [h45, h46, h47, h48, h49, h50, h51, h52, h53, h54, h55, h56, h57, h58, h59, h60, h61, h62, h63, h64, h65, h66, h67, h68, h69, h70, h71, h72, h73, h74, h75, h76, h91, h103, h112, h120, h127, h133, h138, h143, h147, h151, h155, h159, h162, h165]

/-- The actual N lower endpoint is used; this is not a floating-point log. -/
theorem sqrt_lower_77e11 (N : ℕ) (hlo : 7599/128 ≤ Real.log (N:ℝ)) :
    (7700000000000:ℝ) ≤ Real.sqrt N := by
  have hn : (0:ℝ) < N := Nat.cast_pos.mpr (OrdinaryLowerNumerical.positive_N N (by linarith))
  have h3 := (PrunedFirstCellLogs.table_log_enclosure (0 : Fin 19)).2
  norm_num [PrunedFirstCellLogs.tablePrime, PrunedFirstCellLogs.tableUpper,
    PrunedFirstCellLogs.tableLogHi, PrunedConductorRounding.sourceScale] at h3
  have hc : Real.log ((3:ℝ)^25*2^46) ≤ Real.log (N:ℝ) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith [Real.log_two_lt_d9]
  have hN := (Real.log_le_log_iff (by positivity) hn).mp hc
  have hs := Real.sq_sqrt hn.le
  have hs0 := Real.sqrt_nonneg (N:ℝ)
  have hw2 : (7700000000000:ℝ)^2 ≤ (N:ℝ) :=
    (by norm_num : (7700000000000:ℝ)^2 ≤ (3:ℝ)^25*2^46).trans hN
  nlinarith only [hw2, hs, hs0]

/-- New shared strict middle bound; no AP, character, GRH or budget premise. -/
theorem source_middle_lt {N : ℕ} (hlo : 7599/128 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 60) :
    OrdinaryLowerParametric.middleDebit true N sourceZ (Real.exp (165/8)) /
      Section4.normalizingMass true N sourceZ < (8162:ℝ)/10000 := by
  have hN := OrdinaryLowerNumerical.positive_N N (by linarith)
  have h := middle_window_le (N:=N) (by linarith) hhi 7700000000000
    (by norm_num) (sqrt_lower_77e11 N hlo)
  apply (source_middle_le_window hN).trans_lt
  apply lt_of_le_of_lt h
  norm_num

end
end Section4.PlainMiddleScaledCertificate
