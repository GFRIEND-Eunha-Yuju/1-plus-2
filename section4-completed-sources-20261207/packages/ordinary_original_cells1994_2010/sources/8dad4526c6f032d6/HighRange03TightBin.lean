import Section4Integration.HighRange03TightError
import Section4Integration.HighRange03TailBounds
import Section4Integration.HighRange03TightRational
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 5000000
namespace Section4Integration.HighRange03
open Section4Integration.HighRange01
open Real Section4 Section4.RosserLogBins Section4.RosserDensityGap
open Section4.OrdinaryLowerGapComparison
open Section4Integration.Linear80ReservedCell Section4Integration.Linear80MiddleBins
open Section4Integration.LinearHighPrimeBins Section4Integration.WeightedCompanionHarmonic
open Section4Integration.Linear80Upper
open Section4Integration.LinearSharpCountInput
noncomputable section

/-- Shared bin estimate; all numerical inputs are later discharged by frozen rows. -/
theorem cell_bin_tight_upper (lo hi a g c M : ℝ) (top k : ℕ)
    (hhi0 : 0 ≤ hi) (ha : 201 ≤ a) (hb : a+1 ≤ 1500)
    (hg0 : 0 ≤ g) (hc0 : 0 ≤ c)
    (hg : normalizedGap (logCost 1) fullDensity true k (completeOddPrimes 1 top) ≤ g/1000000000000)
    (he : exp (a+1)*cellError true lo hi 1 top k (a+1) ≤ M*(c/1000000000000000000000000)) :
    cellBinUpper lo hi 1 top k a (a+1) ≤ tightRationalBin (M*16/25) a g c := by
  have herr0 := cellError_nonneg true (lo := lo) hhi0 1 top k (a+1)
  have hprime := mul_le_mul_of_nonneg_right (prime_count_unit_upper (by linarith) hb) herr0
  have hfee : highPrimeCount a (a+1)*cellError true lo hi 1 top k (a+1) ≤
      (M*16/25)*(c/1000000000000000000000000)/a := by
    calc
      _ ≤ ((64/100:ℝ)/a)*(exp (a+1)*cellError true lo hi 1 top k (a+1)) := by
        convert hprime using 1 <;> ring
      _ ≤ ((64/100:ℝ)/a)*(M*(c/1000000000000000000000000)) :=
        mul_le_mul_of_nonneg_left he (by positivity)
      _ = _ := by ring
  have hh0 : 0 ≤ sourceHarmonics a (a+1) := by
    simpa using (finite_prime_reciprocal (D := ∅) (by linarith : 200 < a)
      (by linarith : a ≤ a+1) (by linarith : a+1 ≤ a+2) (by simp))
  have hru : reciprocalInflation a ≤ 1+1/1000000000000 := by
    convert reciprocal_unit_upper (by linarith : (200:ℝ) ≤ a) using 1 <;> norm_num
  have hhu : sourceHarmonics a (a+1) ≤ (1/a+1/(a+1))/2+1/1000000000000 := by
    convert harmonic_unit_upper (by linarith) hb using 1 <;> norm_num
  have hr0 := reciprocalInflation_nonneg (by linarith : 0 < a)
  have hmain :
      (1+normalizedGap (logCost 1) fullDensity true k (completeOddPrimes 1 top))*
        reciprocalInflation a*sourceHarmonics a (a+1) ≤
      (1+g/1000000000000)*(1+1/1000000000000)*((1/a+1/(a+1))/2+1/1000000000000) := by
    calc
      _ ≤ (1+g/1000000000000)*reciprocalInflation a*sourceHarmonics a (a+1) := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (add_le_add (le_refl (1:ℝ)) hg) hr0) hh0
      _ ≤ (1+g/1000000000000)*(1+1/1000000000000)*sourceHarmonics a (a+1) := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hru (by positivity)) hh0
      _ ≤ _ := mul_le_mul_of_nonneg_left hhu (by positivity)
  unfold cellBinUpper tightRationalBin
  linarith only [hmain,hfee]
end
end Section4Integration.HighRange03
