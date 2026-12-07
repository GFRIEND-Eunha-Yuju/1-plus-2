import Section4Integration.TripleSixMomentBounds
import Section4Integration.SixMomentUnboundedScalar

/-! Genuine prime-power decomposition without an upper bound on the logarithm.
The exponent tail is retained exactly, then discharged by the separately
proved scalar tail theorem. No estimated-moment or free budget hypothesis is used. -/
namespace Section4Integration.SixMomentUnbounded
noncomputable section
open Real Finset
open scoped BigOperators
open Section4Integration.TripleActualMoment
open Section4Integration.TripleSixMomentCore
open Section4Integration.TripleSixMomentScalar
open Section4Integration.TripleVonMangoldtMoment
open Section4Integration.TriplePrimePowerTail
open Section4Integration.TriplePsiMomentEstimate
open Section4Integration.TriplePsiMomentBounds
open Section4Integration.TripleMomentFormula
open Section4Integration.TripleSixMomentBounds
set_option autoImplicit false

def exponentCutoff (t : ℝ) : ℕ := ⌊t / log 2⌋₊
def paddedCutoff (t : ℝ) : ℕ := max 34 (exponentCutoff t)

theorem exponentCutoff_le_three_halves {t : ℝ} (ht : firstLog ≤ t) :
    (exponentCutoff t : ℝ) ≤ 3*t/2 := by
  have ht0 : 0 ≤ t := by unfold firstLog at ht; linarith
  have hl : 0 < log (2 : ℝ) := log_pos (by norm_num)
  have hl23 : (2 : ℝ)/3 ≤ log 2 := by linarith [log_two_gt_d9]
  have hf := Nat.floor_le (div_nonneg ht0 hl.le)
  have hd : t / log 2 ≤ 3*t/2 := by
    apply (div_le_iff₀ hl).mpr
    have hp := mul_le_mul_of_nonneg_left hl23 ht0
    nlinarith
  exact hf.trans hd

theorem paddedCutoff_le_three_halves_of_tail {t : ℝ} (ht : firstLog ≤ t)
    (h : 35 ≤ paddedCutoff t) : (paddedCutoff t : ℝ) ≤ 3*t/2 := by
  have hm : 34 ≤ exponentCutoff t := by unfold paddedCutoff at h; omega
  rw [paddedCutoff, max_eq_right hm]
  exact exponentCutoff_le_three_halves ht

/-- The genuine loss splits at exponent 34; no exponent is dropped. -/
theorem primePowerLoss_eq_square_small_tail (k : ℕ) (t : ℝ) :
    primePowerLoss k (exp t) =
      (primePowerMoment (2*k) ((exp t)^(1/(2 : ℝ)))/2 +
        ∑ m ∈ Icc 3 34, primePowerMoment (m*k) ((exp t)^(1/(m : ℝ)))/(m : ℝ)) +
        ∑ m ∈ Icc 35 (paddedCutoff t),
          primePowerMoment (m*k) ((exp t)^(1/(m : ℝ)))/(m : ℝ) := by
  have hm : 34 ≤ paddedCutoff t := le_max_left _ _
  have hc : ⌊log (exp t) / log 2⌋₊ ≤ paddedCutoff t := by
    simpa only [log_exp, exponentCutoff, paddedCutoff] using
      (le_max_right 34 (exponentCutoff t))
  rw [primePowerLoss_eq_sum k (exp_pos _).le hc (by omega)]
  have hs : Icc 2 (paddedCutoff t) = insert 2 (Icc 3 (paddedCutoff t)) := by
    ext m
    simp only [mem_Icc, mem_insert]
    omega
  have hu : Icc 3 (paddedCutoff t) = Icc 3 34 ∪ Icc 35 (paddedCutoff t) := by
    ext m
    simp only [mem_Icc, mem_union]
    omega
  have hdis : Disjoint (Icc 3 34) (Icc 35 (paddedCutoff t)) := by
    apply disjoint_left.mpr
    intro m ha hb
    simp only [mem_Icc] at ha hb
    omega
  rw [hs, sum_insert (by simp), hu, sum_union hdis]
  norm_num
  ring

/-- The existing square and first 32 power bounds leave the exact high tail. -/
theorem actual_primePowerLoss_le_explicit_tail {k : ℕ} (hk : 1 ≤ k)
    {t : ℝ} (ht : firstLog ≤ t) :
    primePowerLoss k (exp t)/exp (((k : ℝ)+1/2)*t) ≤
      (squareEnvelope k t + higherPowerEnvelope k t) +
        ∑ m ∈ Icc 35 (paddedCutoff t), higherPowerTerm k m t := by
  rw [primePowerLoss_eq_square_small_tail, add_div, add_div, sum_div, sum_div]
  apply add_le_add
  · apply add_le_add (actual_square_le hk ht)
    rw [sum_Icc_eq_range32]
    unfold higherPowerEnvelope
    apply sum_le_sum
    intro j hj
    exact actual_higher_term_le k (by omega) t
  · apply sum_le_sum
    intro m hm
    exact actual_higher_term_le k (by have := (mem_Icc.mp hm).1; omega) t


/-- The retained high-exponent tail is the only input to this algebraic bridge.
The public unconditional theorem below will discharge it by the scalar bound. -/
theorem actual_primePowerLoss_le_of_tail {k : ℕ} (hk : 1 ≤ k) (hk6 : k ≤ 6)
    {t : ℝ} (ht : firstLog ≤ t)
    (hTail : ∑ m ∈ Icc 35 (paddedCutoff t), higherPowerTerm k m t ≤ 1/1000) :
    primePowerLoss k (exp t)/exp (((k : ℝ)+1/2)*t) ≤ lossAllowance k t := by
  have hL := actual_primePowerLoss_le_explicit_tail hk ht
  have hS := six_scalar_loss_room (mem_Icc.mpr ⟨hk,hk6⟩) ht
  linarith only [hL,hS,hTail]

/-- Exact prime-power subtraction from the genuine von Mangoldt moment.
No upper restriction on t is used in this bridge. -/
theorem actual_prime_moment_lower_of_tail {k : ℕ} {t : ℝ}
    (hk : 1 ≤ k) (hk6 : k ≤ 6) (ht : 381/25 ≤ t)
    (hTail : ∑ m ∈ Icc 35 (paddedCutoff t), higherPowerTerm k m t ≤ 1/1000) :
    momentLower k t ≤ actualNormalizedMoment k t := by
  have hkr : (1:ℝ) ≤ k := by exact_mod_cast hk
  have ht8 : 8 ≤ t := by linarith
  have hQ := (mangoldtMoment_normalized_brackets hk (by norm_num : (6:ℝ)≤8)
    ht8 (by nlinarith : 16 ≤ ((k:ℝ)+1)*8)).1
  have hbudget := actual_primePowerLoss_le_of_tail hk hk6 ht hTail
  have hn : (primePowerLoss k (exp t)/exp (((k:ℝ)+1/2)*t))*exp (-t/2) =
      primePowerLoss k (exp t)/exp (((k:ℝ)+1)*t) := by
    rw [show -t/2 = -(t/2) by ring, exp_neg]
    have he : exp (((k:ℝ)+1/2)*t)*exp (t/2) = exp (((k:ℝ)+1)*t) := by
      rw [← exp_add]; congr 1; ring
    rw [← he]
    field_simp
  have hB := mul_le_mul_of_nonneg_right hbudget (exp_pos (-t/2)).le
  rw [hn] at hB
  have herr : psiCoefficient*((1+refinedAlpha k)*t-refinedDelta k) + lossAllowance k t =
      ((1+2*(k:ℝ)/(2*(k:ℝ)+1))/25)*t := by
    unfold lossAllowance refinedAlpha refinedDelta
    ring
  rw [mainTerm_eq] at hQ
  unfold primePowerLoss at hB
  rw [sub_div] at hB
  unfold momentLower momentError actualNormalizedMoment
  have hh := congrArg (fun z : ℝ => z*exp (-t/2)) herr
  linarith only [hQ,hB,hh]


/-- The true finite exponent cutoff obeys the scalar certificate's range. -/
theorem actual_highPowerTail_le {k : ℕ} (hk : 1 ≤ k) {t : ℝ}
    (ht : 381/25 ≤ t) :
    ∑ m ∈ Icc 35 (paddedCutoff t), higherPowerTerm k m t ≤ 1/1000 := by
  by_cases h : 35 ≤ paddedCutoff t
  · exact SixMomentUnboundedScalar.higherPowerTail_le hk ht
      (paddedCutoff_le_three_halves_of_tail ht h)
  · rw [Icc_eq_empty_of_lt (by omega : paddedCutoff t < 35)]
    norm_num

/-- Actual finite primes, lower side, for every t >= 381/25. -/
theorem actual_prime_moment_lower_unbounded {k : ℕ} {t : ℝ}
    (hk : 1 ≤ k) (hk6 : k ≤ 6) (ht : 381/25 ≤ t) :
    momentLower k t ≤ actualNormalizedMoment k t :=
  actual_prime_moment_lower_of_tail hk hk6 ht (actual_highPowerTail_le hk ht)

/-- All six genuine moments without the old artificial upper-t restriction. -/
theorem six_actual_moment_bounds_unbounded {k : ℕ} {t : ℝ}
    (hk : 1 ≤ k) (hk6 : k ≤ 6) (ht : 381/25 ≤ t) :
    momentLower k t ≤ actualNormalizedMoment k t ∧
      actualNormalizedMoment k t ≤ momentUpper k t :=
  ⟨actual_prime_moment_lower_unbounded hk hk6 ht,
    SixMomentUnboundedScalar.six_actual_upper_unbounded hk ht⟩

end
end Section4Integration.SixMomentUnbounded
