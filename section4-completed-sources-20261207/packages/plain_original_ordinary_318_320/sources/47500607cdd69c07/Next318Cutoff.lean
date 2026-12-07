import Section4.Next318Corrections
import Section4.PlainCutoffTransport
import Section4.Next318PrimeTable
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 65536
namespace Section4.Next318Cutoff
open scoped BigOperators Classical
open ChenSections LowerArithmetic LowerOrdinaryProof LowerRowProof Manuscript
open Section4Integration OrdinaryCorrections OrdinaryProgressions OrdinarySquareTail
open OrdinaryLowerParametric RosserLogBins RosserDensityGap PlainCutoffTransport
noncomputable section
lemma product_46_lower (N : ℕ) :
    (9799287837453337162948492170/10000000000000000000000000000:ℝ) *
      eulerProduct N (Real.exp (45/8)) ≤ eulerProduct N (Real.exp (46/8)) := by
  have h := RosserLogBins.oddBin_density (1/8) 46 46
  have hf := RosserLogBins.eulerVolume_le_filter
    (fun p : ℕ => 1/((p:ℝ)-1)) PlainPrimeBinData.primes_46
    (fun p => decide (¬p ∣ N)) (by
      intro p hp
      have hh := h p (by simpa only [PlainPrimeBinData.actual_bin_46 46 le_rfl] using hp)
      exact ⟨hh.1,hh.2.le⟩)
  have hv := PlainPrimeBinData.survival_lower_46 46 le_rfl
  rw [PlainPrimeBinData.actual_bin_46 46 le_rfl] at hv
  have hm := mul_le_mul_of_nonneg_right (hv.trans hf)
    (le_of_lt (eulerProduct_pos N (Real.exp (45/8))))
  have he : eulerProduct N (Real.exp (46/8)) =
      eulerVolume (fun p : ℕ => 1/((p:ℝ)-1))
        (PlainPrimeBinData.primes_46.filter (fun p => decide (¬p ∣ N))) *
      eulerProduct N (Real.exp (45/8)) := by
    have hNEW := Next318PrimeTable.volume_eq_product N 46
    have hOLD := Next318PrimeTable.volume_eq_product N 45
    simp only [Nat.cast_ofNat, show (1/8:ℝ)*46=46/8 by norm_num,
      show (1/8:ℝ)*45=45/8 by norm_num] at hNEW hOLD
    rw [← hNEW, Next318PrimeTable.complete_append]
    simp only [eulerVolume, List.map_append, List.prod_append] at hOLD ⊢
    rw [hOLD]
  rw [he]
  exact hm


/-- Both actual extra prime bins are paid using their certified survival factors. -/
theorem all_square_deletion_lt {N : ℕ} (he : Even N)
    (hlo : 237/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (1971/32)) :
    (squareDebit true N (Real.exp (46/8)) + deletionLoss true N) /
      normalizingMass true N (Real.exp (46/8)) < (412397/100000000:ℝ) := by
  have hN := OrdinaryLowerNumerical.positive_N N (by linarith)
  have hold := Next318Corrections.all_square_deletion_lt he hlo hhi
  have hm0 := normalizingMass_pos true hN (Real.exp (11/2))
  have hm1 := normalizingMass_pos true hN (Real.exp (46/8))
  have hraw := square_antitone true hN
    (Real.exp_le_exp.mpr (by norm_num : (11/2:ℝ) ≤ 46/8))
  let rho : ℝ := (9799287837453337162948492170/10000000000000000000000000000:ℝ) * (9774338258886457038158031609/10000000000000000000000000000:ℝ)
  have hprod : rho * eulerProduct N (Real.exp (11/2)) ≤
      eulerProduct N (Real.exp (46/8)) := by
    have h := mul_le_mul_of_nonneg_left (product_45_lower N)
      (by norm_num : 0 ≤ (9799287837453337162948492170/10000000000000000000000000000:ℝ))
    apply le_trans ?_ (product_46_lower N)
    simpa only [rho, mul_assoc] using h
  have hmass := mul_le_mul_of_nonneg_left hprod (show 0 ≤ (N:ℝ)/6 by positivity)
  have hmass' : rho * normalizingMass true N (Real.exp (11/2)) ≤
      normalizingMass true N (Real.exp (46/8)) := by
    simpa only [normalizingMass, ite_true, mul_left_comm, mul_assoc] using hmass
  have hold' := (div_lt_iff₀ hm0).mp hold
  change squareDebit true N (Real.exp (11/2)) + deletionLoss true N <
    (79/20000)*normalizingMass true N (Real.exp (11/2)) at hold'
  have hnum : (79/20000:ℝ) < (412397/100000000) * rho := by norm_num [rho]
  have hpay := mul_lt_mul_of_pos_right hnum hm0
  have hpay' := mul_le_mul_of_nonneg_left hmass' (by norm_num : (0:ℝ) ≤ 412397/100000000)
  apply (div_lt_iff₀ hm1).mpr
  nlinarith only [hraw, hold', hpay, hpay']
end
end Section4.Next318Cutoff
