import Section4.Next361Square
import Section4.PlainCutoffTransport
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 65536
namespace Section4.Next361SquareCutoff
open scoped BigOperators Classical
open ChenSections LowerArithmetic LowerOrdinaryProof LowerRowProof Manuscript
open Section4Integration OrdinaryCorrections OrdinaryProgressions OrdinarySquareTail
open FirstCellPrimePowerNumerics FirstCellSquareRows PlainSquare60
noncomputable section

lemma row_zero_below (P : Finset ℕ) (r : Row) (t : ℝ)
    (hl : ∀ p ∈ P, t < Real.log p) (hw : (r.w : ℝ) ≤ t) :
    primeRowSum P r = 0 := by
  apply Finset.sum_eq_zero
  intro p hp
  apply if_neg
  intro h
  exact (not_le_of_gt (hl p hp)) (h.2.trans hw)

lemma row_zero_above (P : Finset ℕ) (r : Row) (t : ℝ)
    (hh : ∀ p ∈ P, Real.log p ≤ t) (hu : t ≤ (r.u : ℝ)) :
    primeRowSum P r = 0 := by
  apply Finset.sum_eq_zero
  intro p hp
  apply if_neg
  intro h
  exact (not_lt_of_ge ((hh p hp).trans hu)) h.1

/-- The final square row lies beyond the actual head cutoff and vanishes. -/
theorem rows_above_44 (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime)
    (hl : ∀ p ∈ P, (11/2:ℝ) < Real.log p)
    (hh : ∀ p ∈ P, Real.log p ≤ (199/16:ℝ)) :
    (squareRows.map (primeRowSum P)).sum ≤ (1702553681:ℝ)/10^12 := by
  have hz0 := row_zero_below P squareRows[0]! (11/2) hl (by norm_num [squareRows])
  have hz1 := row_zero_below P squareRows[1]! (11/2) hl (by norm_num [squareRows])
  have hz7 := row_zero_above P squareRows[7]! (199/16) hh (by norm_num [squareRows])
  change (primeRowSum P squareRows[0]! + (primeRowSum P squareRows[1]! + (primeRowSum P squareRows[2]! + (primeRowSum P squareRows[3]! + (primeRowSum P squareRows[4]! + (primeRowSum P squareRows[5]! + (primeRowSum P squareRows[6]! + (primeRowSum P squareRows[7]! + (0))))))))) ≤ _
  linarith only [hz0, hz1, hz7, direct2_2_cost P hp, direct2_3_cost P hp, direct2_4_cost P hp, direct2_5_cost P hp, direct2_6_cost P hp]

theorem rows_above_50 (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime)
    (hl : ∀ p ∈ P, (25/4:ℝ) < Real.log p)
    (hh : ∀ p ∈ P, Real.log p ≤ (199/16:ℝ)) :
    (squareRows.map (primeRowSum P)).sum ≤ (1180297440:ℝ)/10^12 := by
  have hz0 := row_zero_below P squareRows[0]! (25/4) hl (by norm_num [squareRows])
  have hz1 := row_zero_below P squareRows[1]! (25/4) hl (by norm_num [squareRows])
  have hz2 := row_zero_below P squareRows[2]! (25/4) hl (by norm_num [squareRows])
  have hz7 := row_zero_above P squareRows[7]! (199/16) hh (by norm_num [squareRows])
  change (primeRowSum P squareRows[0]! + (primeRowSum P squareRows[1]! + (primeRowSum P squareRows[2]! + (primeRowSum P squareRows[3]! + (primeRowSum P squareRows[4]! + (primeRowSum P squareRows[5]! + (primeRowSum P squareRows[6]! + (primeRowSum P squareRows[7]! + (0))))))))) ≤ _
  linarith only [hz0, hz1, hz2, hz7, direct2_3_cost P hp, direct2_4_cost P hp, direct2_5_cost P hp, direct2_6_cost P hp]

theorem rows_above_60 (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime)
    (hl : ∀ p ∈ P, (15/2:ℝ) < Real.log p)
    (hh : ∀ p ∈ P, Real.log p ≤ (199/16:ℝ)) :
    (squareRows.map (primeRowSum P)).sum ≤ (793496975:ℝ)/10^12 := by
  have hz0 := row_zero_below P squareRows[0]! (15/2) hl (by norm_num [squareRows])
  have hz1 := row_zero_below P squareRows[1]! (15/2) hl (by norm_num [squareRows])
  have hz2 := row_zero_below P squareRows[2]! (15/2) hl (by norm_num [squareRows])
  have hz3 := row_zero_below P squareRows[3]! (15/2) hl (by norm_num [squareRows])
  have hz7 := row_zero_above P squareRows[7]! (199/16) hh (by norm_num [squareRows])
  change (primeRowSum P squareRows[0]! + (primeRowSum P squareRows[1]! + (primeRowSum P squareRows[2]! + (primeRowSum P squareRows[3]! + (primeRowSum P squareRows[4]! + (primeRowSum P squareRows[5]! + (primeRowSum P squareRows[6]! + (primeRowSum P squareRows[7]! + (0))))))))) ≤ _
  linarith only [hz0, hz1, hz2, hz3, hz7, direct2_4_cost P hp, direct2_5_cost P hp, direct2_6_cost P hp]

theorem rows_above_68 (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime)
    (hl : ∀ p ∈ P, (17/2:ℝ) < Real.log p)
    (hh : ∀ p ∈ P, Real.log p ≤ (199/16:ℝ)) :
    (squareRows.map (primeRowSum P)).sum ≤ (656943303:ℝ)/10^12 := by
  have hz0 := row_zero_below P squareRows[0]! (17/2) hl (by norm_num [squareRows])
  have hz1 := row_zero_below P squareRows[1]! (17/2) hl (by norm_num [squareRows])
  have hz2 := row_zero_below P squareRows[2]! (17/2) hl (by norm_num [squareRows])
  have hz3 := row_zero_below P squareRows[3]! (17/2) hl (by norm_num [squareRows])
  have hz4 := row_zero_below P squareRows[4]! (17/2) hl (by norm_num [squareRows])
  have hz7 := row_zero_above P squareRows[7]! (199/16) hh (by norm_num [squareRows])
  change (primeRowSum P squareRows[0]! + (primeRowSum P squareRows[1]! + (primeRowSum P squareRows[2]! + (primeRowSum P squareRows[3]! + (primeRowSum P squareRows[4]! + (primeRowSum P squareRows[5]! + (primeRowSum P squareRows[6]! + (primeRowSum P squareRows[7]! + (0))))))))) ≤ _
  linarith only [hz0, hz1, hz2, hz3, hz4, hz7, direct2_5_cost P hp, direct2_6_cost P hp]

def rowBudget (t : ℝ) : ℝ :=
  if 17/2 ≤ t then 656943303/10^12
  else if 15/2 ≤ t then 793496975/10^12
  else if 25/4 ≤ t then 1180297440/10^12
  else 1702553681/10^12

lemma rowBudget_nonneg (t : ℝ) : 0 ≤ rowBudget t := by
  unfold rowBudget
  split_ifs <;> norm_num

lemma rows_above (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) (t : ℝ)
    (ht : 11/2 ≤ t) (hl : ∀ p ∈ P, t < Real.log p)
    (hh : ∀ p ∈ P, Real.log p ≤ (199/16:ℝ)) :
    (squareRows.map (primeRowSum P)).sum ≤ rowBudget t := by
  unfold rowBudget
  split_ifs with h68 h60 h50
  · exact rows_above_68 P hp (fun p h => lt_of_le_of_lt h68 (hl p h)) hh
  · exact rows_above_60 P hp (fun p h => lt_of_le_of_lt h60 (hl p h)) hh
  · exact rows_above_50 P hp (fun p h => lt_of_le_of_lt h50 (hl p h)) hh
  · exact rows_above_44 P hp (fun p h => lt_of_le_of_lt ht (hl p h)) hh

def headAbove (N : ℕ) (t : ℝ) : Finset ℕ :=
  LowerCounting.sievePrimes N (Real.exp t) (fun q => (q:ℝ) ≤ squareCutoff)

lemma head_subset (N : ℕ) {t : ℝ} (ht : 11/2 ≤ t) :
    headAbove N t ⊆ headPrimes N :=
  PlainCutoffTransport.sieve_subset N (Real.exp_le_exp.mpr ht) _

lemma head_log_above {N q : ℕ} {t : ℝ} (hq : q ∈ headAbove N t) :
    t < Real.log q := by
  have hm := Finset.mem_filter.mp hq
  exact (Real.lt_log_iff_exp_lt (by exact_mod_cast hm.2.1.pos)).mpr hm.2.2.1

/-- Actual square head at its unchanged cutoff, uniformly for every height ≤100. -/
theorem head_sum_le {N : ℕ} {H t : ℝ}
    (hH : 43 ≤ H) (hmax : H ≤ 100) (ht : 11/2 ≤ t) (he : Even N)
    (hlo : 43 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ H) :
    (∑ q ∈ headAbove N t, siftedA true N (Real.exp t) (q*q)) ≤
      ((H/43)*(((N:ℝ)/6)*lowerProduct N))*rowBudget t +
        Real.sqrt N*(4*Real.log N) := by
  have hn := nat_pos_of_log_ge_43 hlo
  have hsub := head_subset N ht
  have hsum := Finset.sum_le_sum (fun q hq =>
    (PlainCutoffTransport.siftedA_antitone true hn
      (Real.exp_le_exp.mpr ht) (q*q)).trans
        (Next361Square.head_row_bound hH hmax he hlo hhi q (hsub hq)))
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, charge_sum_over_rows,
    Finset.sum_const, nsmul_eq_mul] at hsum
  have hc := mul_le_mul_of_nonneg_left
    (rows_above (headAbove N t) (fun q hq => head_prime (hsub hq)) t ht
      (fun q hq => head_log_above hq) (fun q hq => (head_log_bounds (hsub hq)).2))
    (show 0 ≤ (H/43)*(((N:ℝ)/6)*lowerProduct N) by
      have := (lowerProduct_pos N).le; positivity)
  have hcard : ((headAbove N t).card : ℝ) ≤ Real.sqrt N :=
    (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (head_card_le hlo)
  exact hsum.trans (add_le_add hc (mul_le_mul_of_nonneg_right hcard (by linarith)))

#print axioms head_sum_le
end
end Section4.Next361SquareCutoff
