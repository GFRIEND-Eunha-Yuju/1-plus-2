import Section4Integration.RunTwoPrime101Scalar49
import Section4Integration.RunTwoPrime97Scalar49
import Section4Integration.RunTwoPrime89Scalar48
import Section4Integration.RunTwoZ74ActualAlgebra
import Section4Integration.RunTwoPrime83Scalar48
import Section4Integration.RunTwoSequentialPrimeCaps48
import Section4Integration.RunTwoZ74Middle
import Section4Integration.RunTwoActualEarly29
import Section4.RunTwoLateMoment29
import Section4Integration.RunTwoCorrections101
import Section4.RunTwoLowerSharp28
import Section4Integration.RunTwoPrime67Scalar48

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
namespace Section4Integration.RunTwoCell29
open Section4 ChenSections OrdinaryProgressions OrdinaryCorrections
open Section4.RunOneMiddlePartition
open Section4.RunOnePrunedSource (primeBin)
open RunTwoZ74ActualAlgebra
open scoped BigOperators Classical
noncomputable section


theorem rational_budget (N : ℕ) :
    ((184306103:ℝ)/10^9 + 557218162/10^9) * factor N ≤
      99976218/100000000 - RunTwoZ70ActualAlgebra.primeCost N 67 (15188687/10^9) -
      RunTwoZ70ActualAlgebra.factor68 N * RunTwoZ70ActualAlgebra.primeCost N 71 (14331361/10^9) -
      RunTwoZ70ActualAlgebra.factor68 N * RunTwoZ70ActualAlgebra.primeCost N 73 (13933821/10^9) -
      RunTwoZ69ActualAlgebra.factor N * RunTwoZ70ActualAlgebra.primeCost N 79 (12885056/10^9) -
      RunTwoZ71ActualAlgebra.factorPrev N * RunTwoZ70ActualAlgebra.primeCost N 83 (12269864/10^9) -
      RunTwoZ71ActualAlgebra.factor N * RunTwoZ70ActualAlgebra.primeCost N 89 (11448108/10^9) -
      RunTwoZ72ActualAlgebra.factor N * RunTwoZ70ActualAlgebra.primeCost N 97 (10504776/10^9) -
      RunTwoZ72ActualAlgebra.factor N * RunTwoZ70ActualAlgebra.primeCost N 101 (10086301/10^9) -
      228960231253/1000000000000 - 360765/100000000 := by
  by_cases h0 : 67 ∣ N <;> by_cases h1 : 71 ∣ N <;> by_cases h2 : 73 ∣ N <;>
    by_cases h3 : 79 ∣ N <;> by_cases h4 : 83 ∣ N <;>
    by_cases h5 : 89 ∣ N <;>
    by_cases h6 : 97 ∣ N <;>
    by_cases h7 : 101 ∣ N <;>
    norm_num [factor, RunTwoZ71ActualAlgebra.factor, RunTwoZ71ActualAlgebra.factorPrev, RunTwoZ72ActualAlgebra.factor, RunTwoZ72ActualAlgebra.factorPrev, RunTwoZ74ActualAlgebra.factor, RunTwoZ74ActualAlgebra.factorPrev, RunTwoZ71ActualAlgebra.factorPrev, RunTwoZ70ActualAlgebra.factor,
      RunTwoZ70ActualAlgebra.factor69, RunTwoZ69ActualAlgebra.factor,
      RunTwoZ70ActualAlgebra.factor68, RunTwoZ70ActualAlgebra.primeCost,h0,h1,h2,h3,h4,h5,h6,h7]

/-- The original ordinary bound for global paper cell 29, including every
square and prime-power correction. No analytic or numerical budget premise. -/
theorem ordinary_lower_printed {N : ℕ} (he : Even N)
    (hlo : (193/4:ℝ) ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ 49) :
    (184306103:ℝ)/10^9 ≤ ordinaryPrimeSum true N newZ (Real.exp (274/16)) /
      normalizingMass true N newZ := by
  have hcut : cutoff 274 = Real.exp (274/16) := by norm_num [cutoff]
  rw [← hcut]
  have hlo43 : (43:ℝ) ≤ Real.log (N:ℝ) := by linarith
  have hhi49 : Real.log (N:ℝ) ≤ 49 := by linarith
  have hN := Section4.nat_pos_of_log_ge_43 hlo43
  have hm := normalizingMass_pos true hN oldZ
  have hmm := normalizingMass_pos true hN RunTwoZ70ActualAlgebra.midZ
  have hms := normalizingMass_pos true hN RunTwoZ70ActualAlgebra.prevZ
  have hmPrev := normalizingMass_pos true hN RunTwoZ71ActualAlgebra.prevZ
  have hmn := normalizingMass_pos true hN newZ
  have hmass := mass_new N
  have hMain := RunTwoLowerSharp28.normalized_sifted_lower N (by linarith) hhi49
  change (99976218/100000000:ℝ) ≤ siftedA true N oldZ 1 / normalizingMass true N oldZ at hMain
  have hMain' := (le_div_iff₀ hm).mp hMain
  have h67 := RunTwoZ70ActualAlgebra.primeCost_bound oldZ N 67 (by decide) (15188687/10^9)
    (by convert (RunTwoPrime67Scalar48.prime67_le (by linarith) hhi49) using 1 <;>
        norm_num [oldZ, FirstCellPrimePowerNumerics.firstZ])
  have h71 := RunTwoZ70ActualAlgebra.primeCost_bound RunTwoZ70ActualAlgebra.midZ N 71 (by decide) (14331361/10^9)
    (by convert RunTwoSequentialPrimeCaps48Eighteen.prime71_le (by linarith) hhi49 using 1; norm_num)
  have h73 := RunTwoZ70ActualAlgebra.primeCost_bound RunTwoZ70ActualAlgebra.midZ N 73 (by decide) (13933821/10^9)
    (by convert RunTwoSequentialPrimeCaps48Eighteen.prime73_le (by linarith) hhi49 using 1; norm_num)
  have h79 := RunTwoZ70ActualAlgebra.primeCost_bound RunTwoZ70ActualAlgebra.prevZ N 79 (by decide) (12885056/10^9)
    (by convert RunTwoSequentialPrimeCaps48Twenty.prime79_le (by linarith) hhi49 using 1; norm_num)
  have h83 := RunTwoZ70ActualAlgebra.primeCost_bound RunTwoZ71ActualAlgebra.prevZ N 83 (by decide) (12269864/10^9)
    (by convert RunTwoPrime83Scalar48.prime83_le (by linarith) hhi49 using 1; norm_num)
  have h83' := (div_le_iff₀ hmPrev).mp h83
  rw [RunTwoZ71ActualAlgebra.mass_prev N] at h83'
  have h67' := (div_le_iff₀ hm).mp h67
  have h71' := (div_le_iff₀ hmm).mp h71
  have h73' := (div_le_iff₀ hmm).mp h73
  have h79' := (div_le_iff₀ hms).mp h79
  rw [RunTwoZ70ActualAlgebra.mass_mid N] at h71' h73'
  rw [RunTwoZ70ActualAlgebra.mass_prev N] at h79'
  have hm89 := normalizingMass_pos true hN RunTwoZ72ActualAlgebra.prevZ
  have h89 := RunTwoZ70ActualAlgebra.primeCost_bound RunTwoZ72ActualAlgebra.prevZ N 89 (by decide) (11448108/10^9)
    (by convert RunTwoPrime89Scalar48.prime89_le (by linarith) hhi49 using 1; norm_num)
  have h89' := (div_le_iff₀ hm89).mp h89
  rw [RunTwoZ72ActualAlgebra.mass_prev N] at h89'
  have hm97 := normalizingMass_pos true hN RunTwoZ74ActualAlgebra.prevZ
  have h97 := RunTwoZ70ActualAlgebra.primeCost_bound RunTwoZ74ActualAlgebra.prevZ N 97 (by decide) (10504776/10^9)
    (by convert RunTwoPrime97Scalar49.prime97_le (by linarith) hhi49 using 1; norm_num)
  have h97' := (div_le_iff₀ hm97).mp h97
  rw [RunTwoZ74ActualAlgebra.mass_prev N] at h97'
  have hm101 := normalizingMass_pos true hN RunTwoZ74ActualAlgebra.prevZ
  have h101 := RunTwoZ70ActualAlgebra.primeCost_bound RunTwoZ74ActualAlgebra.prevZ N 101 (by decide) (10086301/10^9)
    (by convert RunTwoPrime101Scalar49.prime101_le (by linarith) hhi49 using 1; norm_num)
  have h101' := (div_le_iff₀ hm101).mp h101
  rw [RunTwoZ74ActualAlgebra.mass_prev N] at h101'
  have hEarly := RunTwoActualEarly29.actual_early_middle_lt hlo (by linarith)
  -- The shared partition names the same exact genuine25-prime source set.
  -- Expose this definitional equality before polynomial arithmetic; the
  -- source bound uses this original cell cutoff and printed value.
  change ((∑ q ∈ RunTwoZ74Middle.earlyPrimes N, siftedA true N newZ q)/2) /
    normalizingMass true N newZ < (557218162:ℝ)/10^9 at hEarly
  have hEarly' := (div_lt_iff₀ hmn).mp hEarly
  have hLate : (∑ j ∈ lateBins 274, ∑ q ∈ primeBin 274 j, siftedA true N oldZ q) /
      normalizingMass true N oldZ / 2 ≤ (228960231253:ℝ)/1000000000000 := by
    convert RunTwoLateMoment29.late_bin_debit_le N hlo hhi49 using 1 <;>
      norm_num [RunTwoLateMoment29.lateBound, oldZ, PrunedFirstCellSource.firstZ]
  have hLate' : (∑ j ∈ lateBins 274, ∑ q ∈ primeBin 274 j, siftedA true N oldZ q) ≤
      (2*((228960231253:ℝ)/1000000000000))*normalizingMass true N oldZ := by
    apply (div_le_iff₀ hm).mp
    linarith only [hLate]
  have hCorrection := RunTwoCorrections101.normalized_all_square_and_deletion_lt he (by linarith) hhi49
  change ((∑ q ∈ LowerCounting.sievePrimes N newZ (fun _ => True),
    siftedA true N newZ (q*q)) + deletionLoss true N) / normalizingMass true N oldZ <
    (360765/100000000:ℝ) at hCorrection
  have hCorrection' := (div_lt_iff₀ hm).mp hCorrection
  have hMiddle := RunTwoZ74Middle.middle_sum_le N 274 (by norm_num)
  have hMainUnion := main_sequential_lower true N
  have hSource := ordinaryPrimeSum_ge_raw_sub_deletion true hN he newZ (cutoff 274)
  rw [rawScore_eq_siftedA true he] at hSource
  change siftedA true N newZ 1 -
    (∑ q ∈ RunTwoZ74Middle.middlePrimes N 274, siftedA true N newZ q)/2 -
    (∑ q ∈ LowerCounting.sievePrimes N newZ (fun _ => True), siftedA true N newZ (q*q)) -
    deletionLoss true N ≤ ordinaryPrimeSum true N newZ (cutoff 274) at hSource
  have hBudget := mul_le_mul_of_nonneg_right (rational_budget N) hm.le
  change (184306103:ℝ)/10^9 ≤ ordinaryPrimeSum true N newZ (cutoff 274) /
    normalizingMass true N newZ
  apply (le_div_iff₀ hmn).mpr
  rw [hmass] at hEarly' ⊢
  nlinarith only [hMain', h67', h71', h73', h79', h83', hEarly', hLate', hCorrection',
    hMiddle, hMainUnion, hSource, hBudget,h89',h97',h101']

end
end Section4Integration.RunTwoCell29
