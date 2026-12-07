import Section4.PlainCorrections60
import Section4.Next318Square
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 65536
namespace Section4.Next318Corrections
open scoped BigOperators Classical
open ChenSections LowerArithmetic LowerOrdinaryProof LowerRowProof Manuscript
open Section4Integration OrdinaryCorrections OrdinaryProgressions OrdinarySquareTail
open FirstCellPrimePowerNumerics PlainSquare60 PlainNumeric60 OrdinaryLowerParametric
open PlainCorrections60
noncomputable section
theorem normalized_head_lt {N : ℕ} (he : Even N)
    (hlo : 237/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (1971/32)) :
    (∑ q ∈ headPrimes N, siftedA true N newZ (q*q)) /
      normalizingMass true N newZ < (73/20000:ℝ) := by
  have hn := OrdinaryLowerNumerical.positive_N N (by linarith)
  have hmpos := normalizingMass_pos true hn newZ
  have hs := Next318Square.head_sum_le he (by linarith) hhi
  have hp := mul_le_mul_of_nonneg_left (oldProduct_le_new N) (show 0 ≤ (N:ℝ)/6 by positivity)
  have hscale : ((N:ℝ)/6)*lowerProduct N ≤ (7/5)*normalizingMass true N newZ := by
    simpa only [normalizingMass, ite_true, mul_left_comm] using hp
  have hmain := mul_le_mul_of_nonneg_right hscale
    (show 0 ≤ ((1971/32)/43:ℝ)*(1802337151/10^12) by norm_num)
  have hroot := sqrt_upper N hlo
  have hend : Real.sqrt N*(4*Real.log N) ≤ (N:ℝ)*((1971/8)/7300000000000) := by
    have hh := mul_le_mul_of_nonneg_left (show 4*Real.log (N:ℝ) ≤ (1971/8) by linarith)
      (Real.sqrt_nonneg (N:ℝ))
    linarith
  have hm := mul_le_mul_of_nonneg_right (mass_lower N)
    (show 0 ≤ ((45333/4)/7300000000000:ℝ) by norm_num)
  apply (div_lt_iff₀ hmpos).mpr
  nlinarith [mul_pos (by norm_num : (0:ℝ) < 73/20000-((1971/32)/43)*(7/5)*(1802337151/10^12)-(45333/4)/7300000000000) hmpos]

theorem normalized_tail_deletion_lt {N : ℕ} (he : Even N)
    (hlo : 237/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (1971/32)) :
    (squareTail true N newZ squareCutoff + deletionLoss true N) /
      normalizingMass true N newZ < (3/10000:ℝ) := by
  have hn := OrdinaryLowerNumerical.positive_N N (by linarith)
  have hnr : (0:ℝ) < N := Nat.cast_pos.mpr hn
  have hs := QuadraticOddTail.tail_add_deletion_le hn he newZ squareCutoff
  have ht := square_reciprocal_le N newZ
  have hl : 0 ≤ Real.log (N:ℝ) := by linarith
  have hlr : Real.log N*squareTailReciprocal N newZ squareCutoff ≤ (1971/32)*wheelBound :=
    (mul_le_mul_of_nonneg_left ht hl).trans
      (mul_le_mul_of_nonneg_right hhi (by norm_num [wheelBound]))
  have hroot := sqrt_upper N hlo
  have hend : (3/4:ℝ)*Real.log N*Real.sqrt N ≤ (N:ℝ)*((5913/128)/7300000000000) := by
    have h := mul_le_mul_of_nonneg_right hhi (Real.sqrt_nonneg (N:ℝ))
    nlinarith
  have h1 := mul_le_mul_of_nonneg_left hlr (show 0 ≤ (N:ℝ)/12 by positivity)
  have hm := mul_le_mul_of_nonneg_right (mass_lower N) (by norm_num : (0:ℝ) ≤ 3/10000)
  apply (div_lt_iff₀ (normalizingMass_pos true hn newZ)).mpr
  have hnum : ((1971/32)/12:ℝ)*wheelBound+(5913/128)/7300000000000 < (3/10000)/46 := by norm_num [wheelBound]
  nlinarith [mul_lt_mul_of_pos_left hnum hnr]

/-- All actual square primes, including the infinite-form tail, and both unit
and proper-prime-power deletion are paid together. -/
theorem all_square_deletion_lt {N : ℕ} (he : Even N)
    (hlo : 237/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (1971/32)) :
    (squareDebit true N newZ + deletionLoss true N) /
      normalizingMass true N newZ < (79/20000:ℝ) := by
  have hh := normalized_head_lt he hlo hhi
  have ht := normalized_tail_deletion_lt he hlo hhi
  have hs := square_charge_split true N newZ squareCutoff
  change squareDebit true N newZ = _ at hs
  rw [hs, add_assoc, add_div]
  change (∑ q ∈ headPrimes N, siftedA true N newZ (q*q)) / normalizingMass true N newZ +
    (squareTail true N newZ squareCutoff + deletionLoss true N) / normalizingMass true N newZ < _
  linarith
end
end Section4.Next318Corrections
