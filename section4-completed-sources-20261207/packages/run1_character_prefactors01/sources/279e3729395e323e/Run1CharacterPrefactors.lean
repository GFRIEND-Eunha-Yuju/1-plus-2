import Section4Integration.Run1MeanEulerNormalization
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Rational, all-N source prefactors for original Run1 indices 1 and 2.
These are scalar certificates only. The actual conductor integrals and the
original joint principal-plus-character budgets remain to be discharged. -/
namespace Section4Integration.Run1CharacterPrefactors
open Section4 Section4.Strategy
open Section4Integration.Run1CharacterParameters
open Section4Integration.Run1ConductorLiterals.Normalized
open Section4Integration.Run1MeanEulerNormalization
open Section4Integration.Run1MeanLedger
open Section4Integration.Run1GroupedCharacters
open FirstCellVariableIntegral (VariableConfig)
open scoped BigOperators Classical
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 65536

def lowerLog (i : Fin 2) : ℚ := (345 + i.val) / 8

def lowerExp (i : Fin 2) : ℕ := if i.val = 0 then 2314593696 else 2463872164

def prefactorNumerator (i : Fin 2) : ℕ := if i.val = 0 then 177920392 else 167625206

theorem source_left (i : Fin 2) : logLeft (sourceIndex i) = lowerLog i := by
  fin_cases i <;> norm_num [logLeft, sourceIndex, lowerLog]

theorem lowerLog_ge_two (i : Fin 2) : (2 : ℝ) ≤ (lowerLog i : ℝ) := by
  fin_cases i <;> norm_num [lowerLog]

theorem lowerExp_pos (i : Fin 2) : (0 : ℝ) < (lowerExp i : ℝ) := by
  fin_cases i <;> norm_num [lowerExp]

/-- Exact rational powers certify the exponential at the original left endpoint. -/
theorem exp_lower_endpoint (i : Fin 2) :
    (lowerExp i : ℝ) ≤ Real.exp ((lowerLog i : ℝ) / 2) := by
  have hb : (2718281828459 : ℝ) / 10^12 ≤ Real.exp 1 := by
    have h := (abs_le.mp Real.exp_one_near_20).1
    linarith
  have hp : ((2718281828459 : ℝ) / 10^12)^(345 + i.val) ≤
      (Real.exp 1)^(345 + i.val) := by gcongr
  have heq : (Real.exp ((lowerLog i : ℝ) / 2))^16 =
      (Real.exp 1)^(345 + i.val) := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    congr 1
    fin_cases i <;> norm_num [lowerLog]
  have hr : (lowerExp i : ℝ)^16 ≤
      ((2718281828459 : ℝ) / 10^12)^(345 + i.val) := by
    have hnum : (lowerExp i)^16 * (10^12)^(345 + i.val) ≤
        2718281828459^(345 + i.val) := by
      fin_cases i <;> decide +kernel
    have hreal : (lowerExp i : ℝ)^16 * (10^12 : ℝ)^(345 + i.val) ≤
        (2718281828459 : ℝ)^(345 + i.val) := by exact_mod_cast hnum
    rw [div_pow]
    exact (le_div_iff₀ (by positivity)).mpr hreal
  have hh : (lowerExp i : ℝ)^16 ≤ (Real.exp ((lowerLog i : ℝ) / 2))^16 := by
    rw [heq]
    exact hr.trans hp
  by_contra hn
  have hl : Real.exp ((lowerLog i : ℝ) / 2) < (lowerExp i : ℝ) := lt_of_not_ge hn
  have hc : (Real.exp ((lowerLog i : ℝ) / 2))^16 < (lowerExp i : ℝ)^16 := by
    gcongr
  exact (not_lt_of_ge hh) hc

/-- Valid on the whole half-line; no sampling or floating-point monotonicity. -/
theorem ratio_le_endpoint {a x : ℝ} (ha : 2 ≤ a) (hx : a ≤ x) :
    x / Real.exp (x / 2) ≤ a / Real.exp (a / 2) := by
  have he := Real.add_one_le_exp ((x - a) / 2)
  have haux : x ≤ a * ((x - a) / 2 + 1) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hx)]
  have hm : x ≤ a * Real.exp ((x - a) / 2) :=
    haux.trans (mul_le_mul_of_nonneg_left he (by linarith))
  have hsplit : Real.exp (x / 2) =
      Real.exp (a / 2) * Real.exp ((x - a) / 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  apply (div_le_div_iff₀ (Real.exp_pos _) (Real.exp_pos _)).2
  rw [hsplit]
  calc
    x * Real.exp (a / 2) ≤
        (a * Real.exp ((x - a) / 2)) * Real.exp (a / 2) :=
      mul_le_mul_of_nonneg_right hm (Real.exp_nonneg _)
    _ = a * (Real.exp (a / 2) * Real.exp ((x - a) / 2)) := by ring

theorem real_prefactor_le (i : Fin 2) {x : ℝ} (hx : (lowerLog i : ℝ) ≤ x) :
    (6 * x / Real.exp (x / 2)) / (2 * Real.pi) ≤
      (prefactorNumerator i : ℝ) / 10^16 := by
  have ha := lowerLog_ge_two i
  have hpi : (314159265 : ℝ) / 10^8 ≤ Real.pi := by
    linarith [Real.pi_gt_d20]
  have hden : ((314159265 : ℝ) / 10^8) * (lowerExp i : ℝ) ≤
      Real.pi * Real.exp ((lowerLog i : ℝ) / 2) :=
    mul_le_mul hpi (exp_lower_endpoint i) (lowerExp_pos i).le Real.pi_pos.le
  calc
    (6 * x / Real.exp (x / 2)) / (2 * Real.pi) =
        (6 * (x / Real.exp (x / 2))) / (2 * Real.pi) := by ring
    _ ≤ (6 * ((lowerLog i : ℝ) / Real.exp ((lowerLog i : ℝ) / 2))) / (2 * Real.pi) :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (ratio_le_endpoint ha hx) (by norm_num))
        (by positivity)
    _ = (3 * (lowerLog i : ℝ)) / (Real.pi * Real.exp ((lowerLog i : ℝ) / 2)) := by ring
    _ ≤ (3 * (lowerLog i : ℝ)) / (((314159265 : ℝ) / 10^8) * (lowerExp i : ℝ)) :=
      div_le_div_of_nonneg_left (by positivity)
        (mul_pos (by norm_num) (lowerExp_pos i)) hden
    _ ≤ (prefactorNumerator i : ℝ) / 10^16 := by
      fin_cases i <;> norm_num [lowerLog, lowerExp, prefactorNumerator]

/-- An exact upper bound uniform over the original source cell. -/
theorem character_prefactor_le {N : ℕ} (i : Fin 2)
    (hc : InCell (cell (sourceIndex i)) N) :
    ((6 * Real.log (N : ℝ) / Real.sqrt (N : ℝ)) / (2 * Real.pi)) ≤
      (prefactorNumerator i : ℝ) / 10^16 := by
  have hN := original_cell_pos (sourceIndex i) hc
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hlo : (lowerLog i : ℝ) ≤ Real.log (N : ℝ) := by
    rw [← source_left]
    exact ((cell_contains_iff (sourceIndex i) N).mp hc).1
  have heq : (Real.exp (Real.log (N : ℝ) / 2))^2 = (N : ℝ) := by
    rw [← Real.exp_nat_mul]
    convert Real.exp_log hNr using 1
    congr 1
    ring
  have hsqrt : Real.sqrt (N : ℝ) = Real.exp (Real.log (N : ℝ) / 2) := by
    calc
      Real.sqrt (N : ℝ) = Real.sqrt ((Real.exp (Real.log (N : ℝ) / 2))^2) := by rw [heq]
      _ = Real.exp (Real.log (N : ℝ) / 2) := Real.sqrt_sq (Real.exp_nonneg _)
  rw [hsqrt]
  exact real_prefactor_le i hlo

/-- The genuine normalized character sum now has a certified rational prefactor.
The actual N-dependent ledger integrals are still explicit and unaltered. -/
theorem normalized_character_sum_le_rational {N : ℕ} (i : Fin 2)
    (hc : InCell (cell (sourceIndex i)) N) (C : VariableConfig) :
    (Real.log (N : ℝ) / sourceMass N (sourceIndex i)) *
        ∑ j : Fin 5, ‖groupNonprincipal N (sourceIndex i) j‖ ≤
      ((prefactorNumerator i : ℝ) / 10^16) *
        ∑ j : Fin 5, meanLedgerIntegral N i j C := by
  apply (normalized_character_sum_le i hc C).trans
  apply mul_le_mul_of_nonneg_right (character_prefactor_le i hc)
  apply Finset.sum_nonneg
  intro j _
  unfold meanLedgerIntegral
  exact Finset.sum_nonneg (fun f _ => combinedFee_nonneg N i j f C)

end
end Section4Integration.Run1CharacterPrefactors
