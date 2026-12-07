import Section4Integration.HighRange10Cell1968Certificate
import Section4Integration.HighRange10Cell1968Data
import Section4Integration.HighRange10QuarterBin
import Section4Integration.HighRange10QuarterLedger
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
namespace Section4Integration.HighRange10.Cell1968
open Real Section4 Section4.Strategy Section4.RosserLogBins Section4.RosserDensityGap
open Section4.OrdinaryLowerGapComparison
open Section4Integration.Linear80Upper Section4Integration.HighRange10.Tight
open Section4Integration.LinearSharpCountInput Section4Integration.HighRange01
open Section4Integration.HighRange10 Section4Integration.HighRange10.Quarter
open scoped BigOperators
noncomputable section

/-- Eight paid quarter-bin coefficients, using the same original spacing and cutoff. -/
theorem cell_error_numeric (o p : ℕ) (ho : o = 2 ∨ o = 3)
    (hp : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3)
    (state : Bool) (k : ℕ) (hk : k ≤ 2173) (t C : ℝ)
    (hlevel : t+(k:ℝ) = 1220-(o:ℝ)-(3-(p:ℝ))/4)
    (hc : (countRatio:ℝ)^k*rosserCount (logCost 1) state k (completeOddPrimes 1 234) ≤ C) :
    exp t * cellError state 2440 2475 1 234 k t ≤ (errorCoefficient o p:ℝ)*C := by
  rcases ho with rfl | rfl <;> rcases hp with rfl | rfl | rfl | rfl
  · change exp t * cellError state 2440 2475 1 234 k t ≤ 27340*C
    apply exp_cellError_quarters state 234 k 3 hk 2440 2475 t C
      (1000000000000000000000000/3059750550521803783643) ((43/80)*(4869/4:ℝ)+2475/1000000) 27340 (by norm_num)
      (by norm_num at hlevel ⊢; linarith only [hlevel])
    · exact Section4Integration.HighRange03.euler_prefix_inverse 234 (by norm_num) 3059750550521803783643 _ euler_row_integer (by norm_num) (by norm_num)
    · have hl : t+1*(k:ℝ) = (4869/4:ℝ) := by norm_num at hlevel ⊢; linarith only [hlevel]
      rw [hl]
      norm_num
    · norm_num
    · exact hc
  · change exp t * cellError state 2440 2475 1 234 k t ≤ 35113*C
    apply exp_cellError_quarters state 234 k 2 hk 2440 2475 t C
      (1000000000000000000000000/3059750550521803783643) ((43/80)*(2435/2:ℝ)+2475/1000000) 35113 (by norm_num)
      (by norm_num at hlevel ⊢; linarith only [hlevel])
    · exact Section4Integration.HighRange03.euler_prefix_inverse 234 (by norm_num) 3059750550521803783643 _ euler_row_integer (by norm_num) (by norm_num)
    · have hl : t+1*(k:ℝ) = (2435/2:ℝ) := by norm_num at hlevel ⊢; linarith only [hlevel]
      rw [hl]
      norm_num
    · norm_num
    · exact hc
  · change exp t * cellError state 2440 2475 1 234 k t ≤ 45095*C
    apply exp_cellError_quarters state 234 k 1 hk 2440 2475 t C
      (1000000000000000000000000/3059750550521803783643) ((43/80)*(4871/4:ℝ)+2475/1000000) 45095 (by norm_num)
      (by norm_num at hlevel ⊢; linarith only [hlevel])
    · exact Section4Integration.HighRange03.euler_prefix_inverse 234 (by norm_num) 3059750550521803783643 _ euler_row_integer (by norm_num) (by norm_num)
    · have hl : t+1*(k:ℝ) = (4871/4:ℝ) := by norm_num at hlevel ⊢; linarith only [hlevel]
      rw [hl]
      norm_num
    · norm_num
    · exact hc
  · change exp t * cellError state 2440 2475 1 234 k t ≤ 57915*C
    apply exp_cellError_quarters state 234 k 0 hk 2440 2475 t C
      (1000000000000000000000000/3059750550521803783643) ((43/80)*(1218/1:ℝ)+2475/1000000) 57915 (by norm_num)
      (by norm_num at hlevel ⊢; linarith only [hlevel])
    · exact Section4Integration.HighRange03.euler_prefix_inverse 234 (by norm_num) 3059750550521803783643 _ euler_row_integer (by norm_num) (by norm_num)
    · have hl : t+1*(k:ℝ) = (1218/1:ℝ) := by norm_num at hlevel ⊢; linarith only [hlevel]
      rw [hl]
      norm_num
    · norm_num
    · exact hc
  · change exp t * cellError state 2440 2475 1 234 k t ≤ 10050*C
    apply exp_cellError_quarters state 234 k 7 hk 2440 2475 t C
      (1000000000000000000000000/3059750550521803783643) ((43/80)*(4865/4:ℝ)+2475/1000000) 10050 (by norm_num)
      (by norm_num at hlevel ⊢; linarith only [hlevel])
    · exact Section4Integration.HighRange03.euler_prefix_inverse 234 (by norm_num) 3059750550521803783643 _ euler_row_integer (by norm_num) (by norm_num)
    · have hl : t+1*(k:ℝ) = (4865/4:ℝ) := by norm_num at hlevel ⊢; linarith only [hlevel]
      rw [hl]
      norm_num
    · norm_num
    · exact hc
  · change exp t * cellError state 2440 2475 1 234 k t ≤ 12907*C
    apply exp_cellError_quarters state 234 k 6 hk 2440 2475 t C
      (1000000000000000000000000/3059750550521803783643) ((43/80)*(2433/2:ℝ)+2475/1000000) 12907 (by norm_num)
      (by norm_num at hlevel ⊢; linarith only [hlevel])
    · exact Section4Integration.HighRange03.euler_prefix_inverse 234 (by norm_num) 3059750550521803783643 _ euler_row_integer (by norm_num) (by norm_num)
    · have hl : t+1*(k:ℝ) = (2433/2:ℝ) := by norm_num at hlevel ⊢; linarith only [hlevel]
      rw [hl]
      norm_num
    · norm_num
    · exact hc
  · change exp t * cellError state 2440 2475 1 234 k t ≤ 16576*C
    apply exp_cellError_quarters state 234 k 5 hk 2440 2475 t C
      (1000000000000000000000000/3059750550521803783643) ((43/80)*(4867/4:ℝ)+2475/1000000) 16576 (by norm_num)
      (by norm_num at hlevel ⊢; linarith only [hlevel])
    · exact Section4Integration.HighRange03.euler_prefix_inverse 234 (by norm_num) 3059750550521803783643 _ euler_row_integer (by norm_num) (by norm_num)
    · have hl : t+1*(k:ℝ) = (4867/4:ℝ) := by norm_num at hlevel ⊢; linarith only [hlevel]
      rw [hl]
      norm_num
    · norm_num
    · exact hc
  · change exp t * cellError state 2440 2475 1 234 k t ≤ 21288*C
    apply exp_cellError_quarters state 234 k 4 hk 2440 2475 t C
      (1000000000000000000000000/3059750550521803783643) ((43/80)*(1217/1:ℝ)+2475/1000000) 21288 (by norm_num)
      (by norm_num at hlevel ⊢; linarith only [hlevel])
    · exact Section4Integration.HighRange03.euler_prefix_inverse 234 (by norm_num) 3059750550521803783643 _ euler_row_integer (by norm_num) (by norm_num)
    · have hl : t+1*(k:ℝ) = (1217/1:ℝ) := by norm_num at hlevel ⊢; linarith only [hlevel]
      rw [hl]
      norm_num
    · norm_num
    · exact hc

theorem fee_rounding (o p : ℕ) (ho : o = 2 ∨ o = 3)
    (hp : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3) :
    (errorCoefficient o p:ℝ)*221200 ≤ (feeCoefficient o p:ℝ)*1000000 := by
  rcases ho with rfl | rfl <;> rcases hp with rfl | rfl | rfl | rfl <;> norm_num [errorCoefficient, feeCoefficient]

theorem middleK_le_cap (i : ℕ) : middleK i ≤ 2173 := by unfold middleK; omega

theorem middle_level (i : ℕ) (hi : i < 2280) :
    (234:ℝ)+(i:ℝ)/4+1/4+(middleK i:ℝ) =
      1220-(middleOffset i:ℝ)-(3-((i%4:ℕ):ℝ))/4 := by
  have ho := middle_offset_cases i
  have hn : 234+i/4+1+middleK i+middleOffset i = 1220 := by unfold middleK; omega
  have hr : (234:ℝ)+((i/4:ℕ):ℝ)+1+(middleK i:ℝ)+(middleOffset i:ℝ) = 1220 := by exact_mod_cast hn
  have hd : ((i%4:ℕ):ℝ)+4*((i/4:ℕ):ℝ) = (i:ℝ) := by exact_mod_cast Nat.mod_add_div i 4
  linarith only [hr,hd]

/-- Every quarter-bin pays its actual frozen gap and scaled-count bounds. -/
theorem middle_bin_numeric (i : ℕ) (hi : i < 2280) :
    cellBinUpper 2440 2475 1 234 (middleK i) (234+(i:ℝ)/4) (234+(i:ℝ)/4+1/4) ≤
      (middleUnits i:ℝ)/1000000000000 := by
  have hg := actual_gap234 true ⟨middleK i, by
    change middleK i < 2301; have := middleK_le_cap i; omega⟩
  change normalizedGap (logCost 1) fullDensity true (middleK i) (completeOddPrimes 1 234) ≤
    (middleGapInt i:ℝ)/1000000000000 at hg
  have hc := actual_count234 true ⟨middleK i, by
    change middleK i < 2174; have := middleK_le_cap i; omega⟩
  change (countRatio:ℝ)^(middleK i)*rosserCount (logCost 1) true (middleK i)
    (completeOddPrimes 1 234) ≤ (middleCountInt i:ℝ)/1000000000000000000000000 at hc
  have hp : i%4 = 0 ∨ i%4 = 1 ∨ i%4 = 2 ∨ i%4 = 3 := by omega
  have herr := cell_error_numeric (middleOffset i) (i%4) (middle_offset_cases i) hp true (middleK i)
    (middleK_le_cap i) (234+(i:ℝ)/4+1/4) ((middleCountInt i:ℝ)/1000000000000000000000000)
    (middle_level i hi) hc
  have heq : ((936+i:ℕ):ℝ)/4 = 234+(i:ℝ)/4 := by push_cast; ring
  have hb := certified_quarter_bin_upper 2440 2475 (errorCoefficient (middleOffset i) (i%4))
    (936+i) 234 (middleK i) (feeCoefficient (middleOffset i) (i%4)) (middleGapInt i) (middleCountInt i)
    (middleUnits i) (by norm_num) (by omega) (by omega)
    (fee_rounding _ _ (middle_offset_cases i) hp) (middleCert_all i hi) hg
    (by simpa only [heq] using herr)
  simpa only [heq] using hb

theorem middle_numeric :
    (∑ i ∈ Finset.range 2280, cellBinUpper 2440 2475 1 234 (middleK i)
      (234+(i:ℝ)/4) (234+(i:ℝ)/4+1/4)) ≤ (761971993927:ℝ)/1000000000000 := by
  calc
    _ ≤ ∑ i ∈ Finset.range 2280, (middleUnits i:ℝ)/1000000000000 := by
      apply Finset.sum_le_sum
      intro i hi
      exact middle_bin_numeric i (Finset.mem_range.mp hi)
    _ = _ := by
      have hs : (∑ i ∈ Finset.range 2280, (middleUnits i:ℝ)) = 761971993927 := by
        exact_mod_cast middleUnits_sum
      rw [← Finset.sum_div, hs]

theorem main_gap_numeric : normalizedGap (logCost 1) fullDensity false 1218
    (completeOddPrimes 1 234) ≤ (1187207787:ℝ)/1000000000000 := by
  have hg := actual_gap234 false ⟨1218, by decide⟩
  change normalizedGap (logCost 1) fullDensity false 1218 (completeOddPrimes 1 234) ≤
    (Section4Integration.LinearProductionGap.lower_234.get 1218:ℝ)/1000000000000 at hg
  rw [main_gap_integer] at hg
  exact hg

theorem main_error_numeric : cellError false 2440 2475 1 234 1218 0 ≤
    57915*((335604632378927:ℝ)/1000000000000000000000000) := by
  have hc := actual_count234 false ⟨1218, by decide⟩
  change (countRatio:ℝ)^1218*rosserCount (logCost 1) false 1218 (completeOddPrimes 1 234) ≤
    (Section4Integration.CountRecovery416.Stage234.lower.get 1218:ℝ)/1000000000000000000000000 at hc
  rw [main_count_integer] at hc
  have he := cell_error_numeric 2 3 (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl))) false 1218 (by norm_num) 0
    ((335604632378927:ℝ)/1000000000000000000000000) (by norm_num) hc
  change exp 0 * cellError false 2440 2475 1 234 1218 0 ≤ 57915*((335604632378927:ℝ)/1000000000000000000000000) at he
  simpa only [Real.exp_zero, one_mul] using he

/-- The original source, with main, adaptive quarter-middle, and full square/deletion debit paid. -/
theorem actual_ordinary_2440_2475 {N : ℕ} (hN : 0 < N) (he : Even N)
    (hlo : (2440:ℝ) ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ 2475) :
    (236820773:ℝ)/1000000000 ≤ ordinaryPrimeSum false N (Real.exp 234) (Real.exp 804) /
      normalizingMass false N (Real.exp 234) := by
  have H := ordinary_from_paid_quarter_ledger hN he 2440 2475 ((236820773:ℝ)/1000000000)
    ((1187207787:ℝ)/1000000000000) (57915*((335604632378927:ℝ)/1000000000000000000000000))
    ((761971993927:ℝ)/1000000000000) 234 1218 2280 middleK
    (by norm_num) hlo hhi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by
      intro i hi
      have hl := middle_level i (Finset.mem_range.mp hi)
      have ho : (0:ℝ) ≤ middleOffset i := Nat.cast_nonneg _
      have hp : ((i%4:ℕ):ℝ) ≤ 3 := by exact_mod_cast (show i%4 ≤ 3 by omega)
      norm_num only [Nat.cast_ofNat]
      linarith only [hl, ho, hp]) main_gap_numeric main_error_numeric middle_numeric (by norm_num)
  convert H using 1 <;> norm_num

/-- The exact six-field original ordinary obligation: no free budget premise. -/
theorem original_cell1968_ordinary {N : ℕ} (he : Even N) (h : InCell originalCell1968 N) :
    (originalCell1968.ordinary:ℝ)/valueScale ≤
      ordinaryPrimeSum (quadraticCell originalCell1968) N
        (paperZ originalCell1968) (paperY originalCell1968) /
      normalizingMass (quadraticCell originalCell1968) N (paperZ originalCell1968) := by
  obtain ⟨hlo,hhi⟩ := original_cell_log_bounds h
  have hN := nat_pos_of_log_ge_43 (N := N) (by linarith)
  rw [original_cell_linear, original_cell_z, original_cell_y]
  exact actual_ordinary_2440_2475 hN he hlo hhi
end
end Section4Integration.HighRange10.Cell1968
