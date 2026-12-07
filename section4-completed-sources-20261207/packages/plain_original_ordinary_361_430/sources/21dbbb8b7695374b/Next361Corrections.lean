import Section4.Next361SquareCutoff
import Section4.Next361TailHeight
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 65536
namespace Section4.Next361Corrections
open scoped BigOperators Classical
open ChenSections LowerArithmetic LowerOrdinaryProof LowerRowProof Manuscript
open Section4Integration OrdinaryCorrections OrdinaryProgressions OrdinarySquareTail
open FirstCellPrimePowerNumerics PlainSquare60 PlainNumeric60 OrdinaryLowerParametric
open PlainCorrections60 Next361SquareCutoff
noncomputable section

/-- The square payment is linear in the interval height and drops whenever the
actual sieve cutoff eliminates an entire checked row. -/
def payment (H t : ℝ) : ℝ :=
  (H/43)*(7/5)*rowBudget t + 184*H/7300000000000 + (H/63)*(3/10000)

lemma payment_nonneg {H : ℝ} (t : ℝ) (hH : 0 ≤ H) : 0 ≤ payment H t := by
  have := rowBudget_nonneg t
  unfold payment
  positivity

theorem normalized_head_le {N : ℕ} {H t : ℝ}
    (hmax : H ≤ 100) (ht : 11/2 ≤ t) (he : Even N)
    (hlo : 237/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ H) :
    (∑ q ∈ headAbove N t, siftedA true N (Real.exp t) (q*q)) /
      normalizingMass true N newZ ≤
        (H/43)*(7/5)*rowBudget t + 184*H/7300000000000 := by
  have hn := OrdinaryLowerNumerical.positive_N N (by linarith)
  have hH : 0 ≤ H := by linarith
  have hb := rowBudget_nonneg t
  have hs := Next361SquareCutoff.head_sum_le (by linarith) hmax ht he (by linarith) hhi
  have hp := mul_le_mul_of_nonneg_left (oldProduct_le_new N) (show 0 ≤ (N:ℝ)/6 by positivity)
  have hscale : ((N:ℝ)/6)*lowerProduct N ≤ (7/5)*normalizingMass true N newZ := by
    simpa only [normalizingMass, ite_true, mul_left_comm] using hp
  have hmain := mul_le_mul_of_nonneg_right hscale
    (show 0 ≤ (H/43)*rowBudget t by positivity)
  have hroot := sqrt_upper N hlo
  have hend : Real.sqrt N*(4*Real.log N) ≤ ((N:ℝ)/7300000000000)*(4*H) :=
    mul_le_mul hroot (by linarith) (by linarith) (by positivity)
  have hm := mul_le_mul_of_nonneg_right (mass_lower N)
    (show 0 ≤ 184*H/7300000000000 by positivity)
  apply (div_le_iff₀ (normalizingMass_pos true hn newZ)).mpr
  nlinarith only [hs,hmain,hend,hm]

theorem reference_payment_lt {N : ℕ} {H t : ℝ}
    (hmax : H ≤ 100) (ht : 11/2 ≤ t) (he : Even N)
    (hlo : 237/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ H) :
    (squareDebit true N (Real.exp t) + deletionLoss true N) /
      normalizingMass true N newZ < payment H t := by
  have hh := normalized_head_le hmax ht he hlo hhi
  have ht := Next361TailHeight.tail_deletion_lt (Real.exp t) he hlo hhi
  have hs := square_charge_split true N (Real.exp t) squareCutoff
  change squareDebit true N (Real.exp t) = _ at hs
  rw [hs, add_assoc, add_div]
  change (∑ q ∈ headAbove N t, siftedA true N (Real.exp t) (q*q)) /
    normalizingMass true N newZ +
    (squareTail true N (Real.exp t) squareCutoff + deletionLoss true N) /
    normalizingMass true N newZ < _
  unfold payment
  linarith

/-- Transport to the actual cell normalization. The survival premise is only
an exact Euler-product relation, to be discharged by the finite prime table. -/
theorem all_square_deletion_lt {N : ℕ} {H t rho : ℝ}
    (hmax : H ≤ 100) (ht : 11/2 ≤ t) (he : Even N)
    (hlo : 237/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ H)
    (hrho : 0 < rho)
    (hprod : rho * eulerProduct N newZ ≤ eulerProduct N (Real.exp t)) :
    (squareDebit true N (Real.exp t) + deletionLoss true N) /
      normalizingMass true N (Real.exp t) < payment H t / rho := by
  have hn := OrdinaryLowerNumerical.positive_N N (by linarith)
  have hm0 := normalizingMass_pos true hn newZ
  have hm1 := normalizingMass_pos true hn (Real.exp t)
  have hp := mul_le_mul_of_nonneg_left hprod (show 0 ≤ (N:ℝ)/6 by positivity)
  have hmass : rho * normalizingMass true N newZ ≤
      normalizingMass true N (Real.exp t) := by
    simpa only [normalizingMass, ite_true, mul_left_comm, mul_assoc] using hp
  have hs := (div_lt_iff₀ hm0).mp (reference_payment_lt hmax ht he hlo hhi)
  have hpay := payment_nonneg t (show 0 ≤ H by linarith)
  have hinc := mul_le_mul_of_nonneg_left hmass (div_nonneg hpay hrho.le)
  have hid : (payment H t / rho)*(rho*normalizingMass true N newZ) =
      payment H t * normalizingMass true N newZ := by
    field_simp
  rw [hid] at hinc
  exact (div_lt_iff₀ hm1).mpr (hs.trans_le hinc)

#print axioms all_square_deletion_lt
end
end Section4.Next361Corrections
