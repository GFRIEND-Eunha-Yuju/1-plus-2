import Section4Integration.RunTwoTwentyThreeBlockSource
import Section4Integration.RunTwoTwentyThreeFiniteCell027

/-! The actual twenty-three-prime early source sum for original paper cell 27.
All row choices, finite sums and restoration are discharged, not assumed. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
namespace Section4Integration.RunTwoActualEarly27
open Section4 ChenSections OrdinaryProgressions OrdinaryCorrections
open RunTwoTwentyThreeBlockSource RunTwoCutoffFamily
open scoped BigOperators Classical
noncomputable section

def earlyPrimes (N : ℕ) : Finset ℕ :=
  LowerCounting.sievePrimes N z72 (fun q => (q:ℝ) ≤ Real.exp (207/16))

theorem early_prime {N q : ℕ} (hq : q ∈ earlyPrimes N) : q.Prime :=
  (Finset.mem_filter.mp hq).2.1

theorem early_gt_cutoff {N q : ℕ} (hq : q ∈ earlyPrimes N) : z72 < (q:ℝ) :=
  (Finset.mem_filter.mp hq).2.2.1

theorem early_gt89 {N q : ℕ} (hq : q ∈ earlyPrimes N) : 89 < q := by
  exact_mod_cast exp_72_bounds.1.trans (early_gt_cutoff hq)

theorem early_log_bounds {N q : ℕ} (hq : q ∈ earlyPrimes N) :
    (33/8:ℝ) < Real.log q ∧ Real.log q ≤ (207/16:ℝ) := by
  have hqp : (0:ℝ) < q := by exact_mod_cast (early_prime hq).pos
  have hl := (Real.lt_log_iff_exp_lt hqp).mpr (early_gt_cutoff hq)
  have hu := (Real.log_le_iff_le_exp hqp).mpr (Finset.mem_filter.mp hq).2.2.2
  exact ⟨by change (72/16:ℝ) < Real.log q at hl; linarith, hu⟩

theorem adjusted_sum_le {N : ℕ}
    (hlo : (191/4:ℝ) ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ 49) :
    (∑ q ∈ earlyPrimes N, adjusted N q) ≤ (1132065995225:ℝ)/10^12 := by
  have he : (RunTwoTwentyThreeFiniteCell027.endpoint:ℝ) ≤ Real.log (N:ℝ) := by
    simpa [RunTwoTwentyThreeFiniteCell027.endpoint] using hlo
  have hf : RunTwoTwentyThreeFiniteCell027.RowBound (adjusted N) (earlyPrimes N) := by
    intro r a hfees hb hd q hq
    apply adjusted_le_rowWeight hfees hb hd
      (by norm_num [RunTwoTwentyThreeFiniteCell027.endpoint]) he hhi
      (early_prime hq) (early_gt_cutoff hq)
    have hh := (early_log_bounds hq).2
    linarith
  exact RunTwoTwentyThreeFiniteCell027.finite_sum_le (adjusted N) (earlyPrimes N)
    (fun q hq => ⟨early_prime hq, early_gt89 hq⟩) hf
    (fun q hq => (window_nat_bounds (early_prime hq)
      (early_log_bounds hq).1 (early_log_bounds hq).2).2)

/-- Half-weighted actual early debit, including all twenty-three-prime restoration. -/
theorem actual_early_middle_lt {N : ℕ}
    (hlo : (191/4:ℝ) ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ 49) :
    ((∑ q ∈ earlyPrimes N, siftedA true N z72 q)/2) /
      normalizingMass true N z72 < (566033001:ℝ)/10^9 := by
  have h := normalized_lt_of_adjusted_sum_le (earlyPrimes N)
    (fun _ h => early_prime h) (fun _ h => early_log_bounds h)
    (by linarith) hhi _ (adjusted_sum_le hlo hhi)
  exact h.trans_le (by norm_num)

end
end Section4Integration.RunTwoActualEarly27
