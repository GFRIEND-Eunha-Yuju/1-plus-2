import Section4Integration.Run2CharacterIntervalReuse

/-! A smaller source prefactor on the unchanged original cells 8..15.
The endpoint exponential certificate is imported, not recomputed. The only
new analytic estimate is exp(3/8) >= 1 + 3/8. No integral bound is assumed
or asserted here. The final rational candidate-fit lemma is not a proof
that the actual conductor integral satisfies that candidate. -/
namespace Section4Integration.Run8Prefactor
open Section4 Section4.Strategy
open Run1CharacterParameters Run1OwnedGroups Run1GroupedCharacters
open Run1MeanEulerNormalization Run1CharacterPrefactors Run2CharacterIntervalReuse
open scoped BigOperators Classical
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000

def refinedPrefactor : ℚ := (3/4) * sharedPrefactor

/-- Shift an already certified endpoint by 3/4 in log N; no new exponential
numerics or frozen numerical replay are required. -/
theorem real_prefactor_refined {x : ℝ} (hx : 44 ≤ x) :
    (6 * x / Real.exp (x / 2)) / (2 * Real.pi) ≤ (refinedPrefactor : ℝ) := by
  have hbase : (6 * ((173:ℝ)/4) / Real.exp (((173:ℝ)/4)/2)) /
      (2 * Real.pi) ≤ (sharedPrefactor:ℝ) := by
    simpa [lowerLog, prefactorNumerator, sharedPrefactor] using
      (real_prefactor_le (1:Fin 2) (x := (173:ℝ)/4) (by norm_num [lowerLog]))
  have he := Real.add_one_le_exp ((3:ℝ)/8)
  have hnum : (44:ℝ) ≤ ((3:ℝ)/4) * ((173:ℝ)/4) * Real.exp ((3:ℝ)/8) := by
    nlinarith
  have hsplit : Real.exp ((44:ℝ)/2) =
      Real.exp (((173:ℝ)/4)/2) * Real.exp ((3:ℝ)/8) := by
    rw [← Real.exp_add]
    congr 1
    norm_num
  have hratio : (44:ℝ) / Real.exp ((44:ℝ)/2) ≤
      ((3:ℝ)/4) * (((173:ℝ)/4) / Real.exp (((173:ℝ)/4)/2)) := by
    rw [← mul_div_assoc]
    apply (div_le_div_iff₀ (Real.exp_pos _) (Real.exp_pos _)).2
    rw [hsplit]
    calc
      _ ≤ ((((3:ℝ)/4) * ((173:ℝ)/4)) * Real.exp ((3:ℝ)/8)) *
          Real.exp (((173:ℝ)/4)/2) :=
        mul_le_mul_of_nonneg_right hnum (Real.exp_nonneg _)
      _ = _ := by ring
  have hxratio := (ratio_le_endpoint (by norm_num : (2:ℝ) ≤ 44) hx).trans hratio
  calc
    _ = (6 * (x / Real.exp (x/2))) / (2 * Real.pi) := by ring
    _ ≤ (6 * (((3:ℝ)/4) * (((173:ℝ)/4) / Real.exp (((173:ℝ)/4)/2)))) /
        (2 * Real.pi) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hxratio (by norm_num))
        (by positivity)
    _ = ((3:ℝ)/4) * ((6 * ((173:ℝ)/4) / Real.exp (((173:ℝ)/4)/2)) /
        (2 * Real.pi)) := by ring
    _ ≤ ((3:ℝ)/4) * (sharedPrefactor:ℝ) :=
      mul_le_mul_of_nonneg_left hbase (by norm_num)
    _ = _ := by norm_num [refinedPrefactor]

/-- All-N prefactor on the actual unchanged original cell interval. -/
theorem source_prefactor_refined {N : ℕ} (i : Fin 16) (hi : 8 ≤ i.val)
    (hc : InCell (cell i) N) :
    ((6 * Real.log (N:ℝ) / Real.sqrt (N:ℝ)) / (2 * Real.pi)) ≤
      (refinedPrefactor:ℝ) := by
  have hNr : (0:ℝ) < N := by exact_mod_cast original_cell_pos i hc
  have hlo : (44:ℝ) ≤ Real.log (N:ℝ) := by
    have hh := ((cell_contains_iff i N).mp hc).1
    have hi' : (8:ℝ) ≤ i.val := by exact_mod_cast hi
    norm_num [logLeft] at hh
    linarith
  have heq : (Real.exp (Real.log (N:ℝ)/2))^2 = (N:ℝ) := by
    rw [← Real.exp_nat_mul]
    convert Real.exp_log hNr using 1
    congr 1
    ring
  have hsqrt : Real.sqrt (N:ℝ) = Real.exp (Real.log (N:ℝ)/2) := by
    calc
      _ = Real.sqrt ((Real.exp (Real.log (N:ℝ)/2))^2) := by rw [heq]
      _ = _ := Real.sqrt_sq (Real.exp_nonneg _)
  rw [hsqrt]
  exact real_prefactor_refined hlo

/-- This binds to the real source sum; actualIntegralTotal is not replaced
by an unproved numerical fee. -/
theorem normalized_sum_le_refined_prefactor {N : ℕ} (i : Fin 16) (hi : 8 ≤ i.val)
    (hc : InCell (cell i) N) :
    (Real.log (N:ℝ) / sourceMass N i) * (∑ j : Fin 5, ‖groupNonprincipal N i j‖) ≤
      (refinedPrefactor:ℝ) * actualIntegralTotal N i :=
  (normalized_sum_le_actualIntegral i hc).trans
    (mul_le_mul_of_nonneg_right (source_prefactor_refined i hi hc)
      (actualIntegralTotal_nonneg N i))

/-- Exact cost check only. Paying this integral candidate is a separate obligation. -/
theorem candidate_cost_le_original :
    refinedPrefactor * ((73174910557:ℚ)/100000) ≤ characterAllowance (8:Fin 16) := by
  norm_num [refinedPrefactor, sharedPrefactor, characterAllowance, cell, entry,
    strategyRun001, valueScale]

end
end Section4Integration.Run8Prefactor
