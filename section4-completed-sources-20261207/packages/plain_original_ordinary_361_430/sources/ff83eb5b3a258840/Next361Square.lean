import Section4.PlainSquare60
import Section4.Next361SquareRows
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 65536
namespace Section4.Next361Square
open ChenSections LowerArithmetic LowerOrdinaryProof LowerRowProof Manuscript
open Section4Integration OrdinaryCorrections OrdinaryProgressions OrdinarySquareTail
open FirstCellPrimePowerNumerics FirstCellSquareRows PlainSquare60 Next361SquareRows
open scoped BigOperators Classical
noncomputable section
/-- The actual head progression, with the closed upstream analytic input,
not a supplied character estimate.  All p|N cases are included. -/
theorem head_row_bound {N : ℕ} {H : ℝ} (hH : 43 ≤ H) (hmax : H ≤ 100) (he : Even N)
    (hlo : 43 ≤ Real.log (N : ℝ)) (hhi : Real.log (N : ℝ) ≤ H)
    (q : ℕ) (hq : q ∈ headPrimes N) :
    siftedA true N newZ (q*q) ≤
      ((H/43)*(((N : ℝ)/6)*lowerProduct N))*rowChargeAt squareRows q + 4*Real.log N := by
  have hN := nat_pos_of_log_ge_43 hlo
  have hlog : 0 ≤ Real.log (N : ℝ) := by linarith
  have hscale : 0 ≤ (N : ℝ)/6*lowerProduct N :=
    mul_nonneg (by positivity) (lowerProduct_pos N).le
  have hp := head_prime hq
  have hwindow := head_log_bounds hq
  have hqcut : ordinaryCutoff < (q : ℝ) :=
    (Real.lt_log_iff_exp_lt (by exact_mod_cast hp.pos)).mp hwindow.1
  have hlarge := large_of_prime_above_cutoff hp hqcut
  have hodd := hp.odd_of_ne_two (show q ≠ 2 by omega)
  have hposlog : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  obtain ⟨r,hr,hu,hw,hval⟩ := select_column_row squareRows
    (u := 65/16) (w := 43/2) (by decide +kernel) q (by norm_num; exact hwindow.1) (by norm_num; linarith [hwindow.2])
  have hall : r ∈ firstRows++squareRows := List.mem_append_right _ hr
  have hj := (square_row_metadata hr).1
  have hsift := FirstCellSquareHead.siftedA_le_old N (q*q) oldCutoff_le_newZ
  rw [hval]
  by_cases hsamp : r.sampled=true
  · have hrw : r.coeff = oddMultiples := by simp [Row.coeff,hsamp]
    rw [hj,hrw]
    have hs := sampled_square_row_height (by linarith : 0 ≤ H) hN he hhi hp hodd
    exact hsift.trans (hs.trans (by linarith))
  · have hf : r.sampled=false := Bool.eq_false_iff.mpr hsamp
    have hcharge : 0 ≤ weight r.j r.coeff (Real.log q)/q :=
      div_nonneg (table_weight_nonnegative hall hposlog) (Nat.cast_nonneg q)
    by_cases hdiv : q ∣ N
    · rw [(outer_prime_divisor_zero hp hdiv).2] at hsift
      exact hsift.trans (add_nonneg (mul_nonneg (by positivity) hcharge) (by positivity))
    · have hUpper := FirstCellMediumSquareClosed.outerPrimitiveEstimates_closed N (by linarith)
      have h := regular_row_bound_100 hN (by linarith) (by linarith) hp hlarge hall hf (Or.inr hj) hdiv
        (hUpper r hall hf q hp hdiv hu hw)
      have hinc := mul_nonneg hscale hcharge
      rw [hj, pow_two] at h
      rw [hj] at hinc ⊢
      exact hsift.trans (by nlinarith)

/-- Finite aggregation against the *direct* checked row certificate.
No prime-counting or progression budget is a premise. -/
theorem head_sum_le {N : ℕ} {H : ℝ} (hH : 43 ≤ H) (hmax : H ≤ 100) (he : Even N)
    (hlo : 43 ≤ Real.log (N : ℝ)) (hhi : Real.log (N : ℝ) ≤ H) :
    (∑ q ∈ headPrimes N, siftedA true N newZ (q*q)) ≤
      ((H/43)*(((N : ℝ)/6)*lowerProduct N))*((1802337151:ℝ)/10^12) +
        Real.sqrt N*(4*Real.log N) := by
  have hsum := Finset.sum_le_sum (fun q hq => head_row_bound hH hmax he hlo hhi q hq)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, charge_sum_over_rows,
    Finset.sum_const, nsmul_eq_mul] at hsum
  have hc := mul_le_mul_of_nonneg_left
    (partial_square_bounds (headPrimes N) (fun q hq => head_prime hq) (fun q hq => head_log_above hq))
    (show 0 ≤ (H/43)*(((N : ℝ)/6)*lowerProduct N) by
      have := (lowerProduct_pos N).le; positivity)
  have hcard := mul_le_mul_of_nonneg_right (head_card_le hlo)
    (show 0 ≤ 4*Real.log (N : ℝ) by linarith)
  exact hsum.trans (add_le_add hc hcard)


end
end Section4.Next361Square
