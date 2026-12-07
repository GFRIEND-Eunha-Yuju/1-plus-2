import Section4Integration.RunTwoPrime89Scalar49
import Section4Integration.RunTwoZ72ActualAlgebra
import Section4Integration.RunTwoPrime83Scalar49
import Section4Integration.RunTwoSequentialPrimeCaps49
import Section4Integration.RunTwoZ72Middle
import Section4Integration.RunTwoActualEarly25
import Section4.RunTwoLateMoment25
import Section4Integration.RunTwoCorrections49
import Section4.RunTwoLowerSharp21
import Section4Integration.RunTwoPrime67Scalar49

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
namespace Section4Integration.RunTwoCell25
open Section4 ChenSections OrdinaryProgressions OrdinaryCorrections
open Section4.RunOneMiddlePartition
open Section4.RunOnePrunedSource (primeBin)
open RunTwoZ72ActualAlgebra
open scoped BigOperators Classical
noncomputable section


theorem rational_budget (N : ℕ) :
    ((186412457:ℝ)/10^9 + 571149199/10^9) * factor N ≤
      99971/100000 - RunTwoZ70ActualAlgebra.primeCost N 67 (15232252/10^9) -
      RunTwoZ70ActualAlgebra.factor68 N * RunTwoZ70ActualAlgebra.primeCost N 71 (14367140/10^9) -
      RunTwoZ70ActualAlgebra.factor68 N * RunTwoZ70ActualAlgebra.primeCost N 73 (13969031/10^9) -
      RunTwoZ69ActualAlgebra.factor N * RunTwoZ70ActualAlgebra.primeCost N 79 (12930406/10^9) -
      RunTwoZ71ActualAlgebra.factorPrev N * RunTwoZ70ActualAlgebra.primeCost N 83 (12307566/10^9) -
      RunTwoZ71ActualAlgebra.factor N * RunTwoZ70ActualAlgebra.primeCost N 89 (11471966/10^9) -
      109074640213/500000000000 - 4002/1000000 := by
  by_cases h0 : 67 ∣ N <;> by_cases h1 : 71 ∣ N <;> by_cases h2 : 73 ∣ N <;>
    by_cases h3 : 79 ∣ N <;> by_cases h4 : 83 ∣ N <;>
    by_cases h5 : 89 ∣ N <;>
    norm_num [factor, RunTwoZ71ActualAlgebra.factor, RunTwoZ71ActualAlgebra.factorPrev, RunTwoZ72ActualAlgebra.factor, RunTwoZ72ActualAlgebra.factorPrev, RunTwoZ71ActualAlgebra.factorPrev, RunTwoZ70ActualAlgebra.factor,
      RunTwoZ70ActualAlgebra.factor69, RunTwoZ69ActualAlgebra.factor,
      RunTwoZ70ActualAlgebra.factor68, RunTwoZ70ActualAlgebra.primeCost,h0,h1,h2,h3,h4,h5]

/-- The original ordinary bound for global paper cell 25, including every
square and prime-power correction. No analytic or numerical budget premise. -/
theorem ordinary_lower_printed {N : ℕ} (he : Even N)
    (hlo : (189/4:ℝ) ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ 49) :
    (186412457:ℝ)/10^9 ≤ ordinaryPrimeSum true N newZ (Real.exp (268/16)) /
      normalizingMass true N newZ := by
  have hcut : cutoff 268 = Real.exp (268/16) := by norm_num [cutoff]
  rw [← hcut]
  have hlo45 : (45:ℝ) ≤ Real.log (N:ℝ) := by linarith
  have hlo43 : (43:ℝ) ≤ Real.log (N:ℝ) := by linarith
  have hhi49 : Real.log (N:ℝ) ≤ 49 := by linarith
  have hN := Section4.nat_pos_of_log_ge_43 hlo43
  have hm := normalizingMass_pos true hN oldZ
  have hmm := normalizingMass_pos true hN RunTwoZ70ActualAlgebra.midZ
  have hms := normalizingMass_pos true hN RunTwoZ70ActualAlgebra.prevZ
  have hmPrev := normalizingMass_pos true hN RunTwoZ71ActualAlgebra.prevZ
  have hmn := normalizingMass_pos true hN newZ
  have hmass := mass_new N
  have hMain := RunTwoLowerSharp21.normalized_sifted_lower_99971 N (by linarith) hhi49
  change (99971/100000:ℝ) ≤ siftedA true N oldZ 1 / normalizingMass true N oldZ at hMain
  have hMain' := (le_div_iff₀ hm).mp hMain
  have h67 := RunTwoZ70ActualAlgebra.primeCost_bound oldZ N 67 (by decide) (15232252/10^9)
    (by convert (RunTwoPrime67Scalar49.prime67_le hlo45 hhi49) using 1 <;>
        norm_num [oldZ, FirstCellPrimePowerNumerics.firstZ])
  have h71 := RunTwoZ70ActualAlgebra.primeCost_bound RunTwoZ70ActualAlgebra.midZ N 71 (by decide) (14367140/10^9)
    (by convert RunTwoSequentialPrimeCaps49Eighteen.prime71_le (by linarith) hhi49 using 1; norm_num)
  have h73 := RunTwoZ70ActualAlgebra.primeCost_bound RunTwoZ70ActualAlgebra.midZ N 73 (by decide) (13969031/10^9)
    (by convert RunTwoSequentialPrimeCaps49Eighteen.prime73_le (by linarith) hhi49 using 1; norm_num)
  have h79 := RunTwoZ70ActualAlgebra.primeCost_bound RunTwoZ70ActualAlgebra.prevZ N 79 (by decide) (12930406/10^9)
    (by convert RunTwoSequentialPrimeCaps49Twenty.prime79_le (by linarith) hhi49 using 1; norm_num)
  have h83 := RunTwoZ70ActualAlgebra.primeCost_bound RunTwoZ71ActualAlgebra.prevZ N 83 (by decide) (12307566/10^9)
    (by convert RunTwoPrime83Scalar49.prime83_le (by linarith) hhi49 using 1; norm_num)
  have h83' := (div_le_iff₀ hmPrev).mp h83
  rw [RunTwoZ71ActualAlgebra.mass_prev N] at h83'
  have h67' := (div_le_iff₀ hm).mp h67
  have h71' := (div_le_iff₀ hmm).mp h71
  have h73' := (div_le_iff₀ hmm).mp h73
  have h79' := (div_le_iff₀ hms).mp h79
  rw [RunTwoZ70ActualAlgebra.mass_mid N] at h71' h73'
  rw [RunTwoZ70ActualAlgebra.mass_prev N] at h79'
  have hm89 := normalizingMass_pos true hN RunTwoZ72ActualAlgebra.prevZ
  have h89 := RunTwoZ70ActualAlgebra.primeCost_bound RunTwoZ72ActualAlgebra.prevZ N 89 (by decide) (11471966/10^9)
    (by convert RunTwoPrime89Scalar49.prime89_le (by linarith) hhi49 using 1; norm_num)
  have h89' := (div_le_iff₀ hm89).mp h89
  rw [RunTwoZ72ActualAlgebra.mass_prev N] at h89'
  have hEarly := RunTwoActualEarly25.actual_early_middle_lt hlo (by linarith)
  -- The shared partition names the same exact genuine23-prime source set.
  -- Expose this definitional equality before polynomial arithmetic; the
  -- actual cell21 bound is retained without changing its cutoff or value.
  change ((∑ q ∈ RunTwoZ72Middle.earlyPrimes N, siftedA true N newZ q)/2) /
    normalizingMass true N newZ < (571149199:ℝ)/10^9 at hEarly
  have hEarly' := (div_lt_iff₀ hmn).mp hEarly
  have hLate : (∑ j ∈ lateBins 268, ∑ q ∈ primeBin 268 j, siftedA true N oldZ q) /
      normalizingMass true N oldZ / 2 ≤ (109074640213:ℝ)/500000000000 := by
    convert RunTwoLateMoment25.late_bin_debit_le N hlo hhi49 using 1 <;>
      norm_num [RunTwoLateMoment25.lateBound, oldZ, PrunedFirstCellSource.firstZ]
  have hLate' : (∑ j ∈ lateBins 268, ∑ q ∈ primeBin 268 j, siftedA true N oldZ q) ≤
      (2*((109074640213:ℝ)/500000000000))*normalizingMass true N oldZ := by
    apply (div_le_iff₀ hm).mp
    linarith only [hLate]
  have hCorrection := RunTwoZ72ActualAlgebra.normalized_all_square_and_deletion_lt he hlo43 hhi49
  change ((∑ q ∈ LowerCounting.sievePrimes N newZ (fun _ => True),
    siftedA true N newZ (q*q)) + deletionLoss true N) / normalizingMass true N oldZ <
    (4002/1000000:ℝ) at hCorrection
  have hCorrection' := (div_lt_iff₀ hm).mp hCorrection
  have hMiddle := RunTwoZ72Middle.middle_sum_le N 268 (by norm_num)
  have hMainUnion := main_sequential_lower true N
  have hSource := ordinaryPrimeSum_ge_raw_sub_deletion true hN he newZ (cutoff 268)
  rw [rawScore_eq_siftedA true he] at hSource
  change siftedA true N newZ 1 -
    (∑ q ∈ RunTwoZ72Middle.middlePrimes N 268, siftedA true N newZ q)/2 -
    (∑ q ∈ LowerCounting.sievePrimes N newZ (fun _ => True), siftedA true N newZ (q*q)) -
    deletionLoss true N ≤ ordinaryPrimeSum true N newZ (cutoff 268) at hSource
  have hBudget := mul_le_mul_of_nonneg_right (rational_budget N) hm.le
  change (186412457:ℝ)/10^9 ≤ ordinaryPrimeSum true N newZ (cutoff 268) /
    normalizingMass true N newZ
  apply (le_div_iff₀ hmn).mpr
  rw [hmass] at hEarly' ⊢
  nlinarith only [hMain', h67', h71', h73', h79', h83', hEarly', hLate', hCorrection',
    hMiddle, hMainUnion, hSource, hBudget,h89']

end
end Section4Integration.RunTwoCell25
