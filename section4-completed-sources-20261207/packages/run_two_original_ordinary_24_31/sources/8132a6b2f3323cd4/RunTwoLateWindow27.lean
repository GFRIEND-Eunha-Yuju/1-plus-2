import Section4.RunOneLateWindow
import Section4.RunTwoPrunedWindow
import Section4.PrunedFirstCellLogs

/-! Late source fee for (191/4) ≤ log N ≤ 49. These are actual source
rates, not a paid numerical budget. Bin and valid selector stay independent.
The old 17-prime input is not asserted to be a changed z67/z68 source. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
namespace Section4.RunTwoLateWindow27
open scoped BigOperators
open Section4.PrunedFirstCellLogs Section4.PrunedFirstCellCertificate
open Section4.PrunedFirstCellMoment Section4.RunOnePrunedSource
open Section4.PrunedFirstCellSource (firstZ)
open Section4.PrunedSourceUpper Section4.PrunedMixedSource Section4.PrunedConductorRounding
noncomputable section
/-- An integer strictly below exp((191/4)/2), with a directed logarithm certificate. -/
def expDen : ℚ := 23376565894

theorem log_expDen_lt : Real.log (23376565894 : ℝ) < (191/4)/2 := by
  have h := (log_nat_bounds 23376565894 34 (by norm_num)
    ((23376565894 - 2^34) / (23376565894 + 2^34))
    (by norm_num) (by norm_num) (by norm_num)).2
  have hc : (34 : ℚ) * logUpper (1/3) +
      logUpper ((23376565894 - 2^34) / (23376565894 + 2^34)) < (191/4)/2 := by
    decide +kernel
  have hr := (Rat.cast_lt (K := ℝ)).mpr hc
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at hr
  norm_num at h hr ⊢
  exact h.trans_lt hr

theorem exp_half_le : Real.exp (-((191/4) : ℝ)/2) ≤ (1 / expDen : ℚ) := by
  have h := (Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 23376565894)).mp log_expDen_lt
  norm_num at h
  rw [neg_div, Real.exp_neg]
  norm_num only [expDen, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
  simpa only [one_div] using (one_div_le_one_div_of_le (by norm_num) h.le)

theorem exp_full_le : Real.exp (-((191/4) : ℝ)) ≤ (1 / expDen^2 : ℚ) := by
  have h := exp_half_le
  have he : Real.exp (-((191/4) : ℝ)) = Real.exp (-((191/4) : ℝ)/2)^2 := by
    rw [pow_two, ← Real.exp_add]
    congr 1; ring
  rw [he]
  have hh := pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) h 2
  convert hh using 1; push_cast; ring

open Section4.RunOneLateWindow (late_pole_le)

def baseUpper (j : ℕ) : ℚ :=
  (50/193) * (j : ℚ) * (1/16) - 1/16 + 1/500000 +
    (3*(49)^2 + 30*(49) + 50) / expDen

theorem late_base_le {j : ℕ} (hj : 208 ≤ j) :
    primitiveBinBase ((191/4)) (49) (1/16) j 1 ≤ (baseUpper j : ℝ) := by
  have hjR : (208 : ℝ) ≤ j := by exact_mod_cast hj
  have hnon : 0 ≤ (50/193 : ℝ) * j * (1/16) - 1/16 + 1/500000 := by linarith
  have hp := late_pole_le hj
  have he := exp_half_le
  norm_num only [expDen, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] at he
  unfold primitiveBinBase quadraticSourceExtra baseUpper expDen
  norm_num only [one_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_div,
    Rat.cast_pow, Rat.cast_natCast, Rat.cast_ofNat]
  apply add_le_add
  · exact max_le (by linarith) hnon
  · nlinarith

def rate (c : Fin 532) (j : ℕ) : ℚ :=
  6 / ((1075901049 : ℚ)/6174015488) *
    ((1/expDen) * (baseUpper j * (massLiteral c : ℚ) +
      (50/193)*(degreeLiteral c : ℚ)) / sourceScale +
      (1/expDen^2) * ((1/4)*(49*17)))

theorem literalFee_le_rate (c : Fin 532) (j count : ℕ) (hj : 208 ≤ j) :
    literalFee c j count ((191/4)) 49 ≤ (count : ℝ) * (rate c j : ℝ) := by
  obtain ⟨hm, hd⟩ := literal_nonneg c
  have hmR : (0 : ℝ) ≤ massLiteral c := by exact_mod_cast hm
  have hdR : (0 : ℝ) ≤ degreeLiteral c := by exact_mod_cast hd
  have hbase := late_base_le hj
  have he : literalEnergy c j ((191/4)) 49 ≤
      (baseUpper j : ℝ) * massLiteral c + (50/193)*degreeLiteral c := by
    unfold literalEnergy
    exact add_le_add (mul_le_mul_of_nonneg_right hbase hmR) le_rfl
  have he0 : 0 ≤ literalEnergy c j ((191/4)) 49 := by
    unfold literalEnergy primitiveBinBase
    apply add_nonneg
    · apply mul_nonneg _ hmR
      apply add_nonneg (le_max_right _ _)
      unfold quadraticSourceExtra
      positivity
    · positivity
  have hex := exp_half_le
  have hexf := exp_full_le
  have hmul := mul_le_mul hex he he0 (by norm_num [expDen] :
      (0 : ℝ) ≤ (1 / expDen : ℚ))
  push_cast at hmul hexf
  unfold literalFee rate
  push_cast
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg count)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply add_le_add
  · exact div_le_div_of_nonneg_right hmul (by norm_num [sourceScale])
  · exact mul_le_mul_of_nonneg_right hexf (by norm_num)

theorem rate_nonneg (c : Fin 532) (j : ℕ) (hj : 208 ≤ j) : 0 ≤ rate c j := by
  have hb : (0 : ℝ) ≤ (baseUpper j : ℝ) := by
    have h := late_base_le hj
    exact le_trans (add_nonneg (le_max_right _ _) (by
      unfold quadraticSourceExtra; positivity)) h
  have hbr : 0 ≤ baseUpper j := by exact_mod_cast hb
  obtain ⟨hm, hd⟩ := literal_nonneg c
  unfold rate expDen
  have hs : (0 : ℚ) < sourceScale := by norm_num [sourceScale]
  positivity

/-- Actual complete mathematical prime bin. No counting or fee budget is assumed. -/
theorem actual_bin_upper_rate (c : Fin 532) (N top j : ℕ)
    (hj : 208 ≤ j) (hu : j ≤ 276)
    (hlo : ((191/4):ℝ) ≤ Real.log (N : ℝ)) (hhi : Real.log (N : ℝ) ≤ 49) :
    (∑ q ∈ primeBin top j,
      Section4Integration.OrdinaryProgressions.siftedA true N firstZ q) /
      (Section4Integration.OrdinaryAPBridge.mainMass true N * Section4.eulerProduct N firstZ) ≤
    (1 + ((capturedCall c).pythonGap : ℝ) / sourceScale) *
      (∑ q ∈ primeBin top j, 1 / (q.totient : ℝ)) +
      ((primeBin top j).card : ℝ) * (rate c j : ℝ) := by
  have h := RunTwoPrunedWindow.actual_bin_upper_literals c N top j ((191/4)) 49 (by omega) hu (by linarith) hlo hhi
  exact h.trans (add_le_add le_rfl (literalFee_le_rate c j _ hj))

end
end Section4.RunTwoLateWindow27
