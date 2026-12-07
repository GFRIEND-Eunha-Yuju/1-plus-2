import Section4.PlainCorrections61
import Section4.PlainPrimeTable45

/-! Actual source antitonicity in the sieve cutoff. No replacement of the
source support by an abstract survivor set; all square primes are retained. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 65536
namespace Section4.PlainCutoffTransport
open scoped BigOperators Classical
open ChenSections LowerArithmetic LowerOrdinaryProof LowerRowProof Manuscript
open Section4Integration OrdinaryCorrections OrdinaryProgressions OrdinarySquareTail
open OrdinaryLowerParametric RosserLogBins RosserDensityGap
noncomputable section

lemma raw_subset (N : ℕ) {z w : ℝ} (hzw : z ≤ w) :
    rawComplements N w ⊆ rawComplements N z := by
  intro m hm
  obtain ⟨hr,h1,hc,hs⟩ := Finset.mem_filter.mp hm
  exact Finset.mem_filter.mpr ⟨hr,h1,hc,fun p hp h2 => hzw.trans_lt (hs p hp h2)⟩

lemma siftedA_antitone (quadratic : Bool) {N : ℕ} (hN : 0 < N)
    {z w : ℝ} (hzw : z ≤ w) (d : ℕ) :
    siftedA quadratic N w d ≤ siftedA quadratic N z d := by
  unfold siftedA LowerCounting.divisibilityWeight
  apply Finset.sum_le_sum_of_subset_of_nonneg (raw_subset N hzw)
  intro m hm _
  have hp := (sourceWeight_complement_bounds quadratic hN
    (Finset.mem_range.mp (Finset.mem_filter.mp hm).1)).1
  split_ifs <;> positivity

lemma sieve_subset (N : ℕ) {z w : ℝ} (hzw : z ≤ w) (P : ℕ → Prop) :
    LowerCounting.sievePrimes N w P ⊆ LowerCounting.sievePrimes N z P := by
  intro p hp
  obtain ⟨hr,hp,hw,hP⟩ := Finset.mem_filter.mp hp
  exact Finset.mem_filter.mpr ⟨hr,hp,hzw.trans_lt hw,hP⟩

lemma square_antitone (quadratic : Bool) {N : ℕ} (hN : 0 < N)
    {z w : ℝ} (hzw : z ≤ w) :
    squareDebit quadratic N w ≤ squareDebit quadratic N z := by
  unfold squareDebit
  apply (Finset.sum_le_sum (fun q _ => siftedA_antitone quadratic hN hzw (q*q))).trans
  exact Finset.sum_le_sum_of_subset_of_nonneg (sieve_subset N hzw _)
    (fun q _ _ => siftedA_nonneg quadratic hN z (q*q))

/-- A single literal survival factor pays for all six newly sieved primes,
including arbitrary deletion of those dividing N. -/
lemma product_45_lower (N : ℕ) :
    (9774338258886457038158031609/10000000000000000000000000000:ℝ) *
      eulerProduct N (Real.exp (11/2)) ≤ eulerProduct N (Real.exp (45/8)) := by
  have h := RosserLogBins.oddBin_density (1/8) 45 45
  have hf := RosserLogBins.eulerVolume_le_filter
    (fun p : ℕ => 1/((p:ℝ)-1)) PlainPrimeBinData.primes_45
    (fun p => decide (¬p ∣ N)) (by
      intro p hp
      have hh := h p (by simpa only [PlainPrimeBinData.actual_bin_45 45 le_rfl] using hp)
      exact ⟨hh.1,hh.2.le⟩)
  have hv := PlainPrimeBinData.survival_lower_45 45 le_rfl
  rw [PlainPrimeBinData.actual_bin_45 45 le_rfl] at hv
  have hm := mul_le_mul_of_nonneg_right (hv.trans hf)
    (le_of_lt (eulerProduct_pos N (Real.exp (11/2))))
  have he : eulerProduct N (Real.exp (45/8)) =
      eulerVolume (fun p : ℕ => 1/((p:ℝ)-1))
        (PlainPrimeBinData.primes_45.filter (fun p => decide (¬p ∣ N))) *
      eulerProduct N (Real.exp (11/2)) := by
    have h45 := PlainPrimeTable45.volume_eq_product N 45
    have h44 := PlainPrimeTable45.volume_eq_product N 44
    norm_num only [Nat.cast_ofNat, show (1/8:ℝ)*45=45/8 by norm_num,
      show (1/8:ℝ)*44=11/2 by norm_num] at h45 h44
    rw [← h45, PlainPrimeTable45.complete_append]
    simp only [eulerVolume, List.map_append, List.prod_append] at h44 ⊢
    rw [h44]
  rw [he]
  exact hm

/-- The new Euler normalization, rather than the old mass, pays for all squares
and the unchanged unit/proper-prime-power deletion. -/
theorem all_square_deletion_lt {N : ℕ} (he : Even N)
    (hlo : 237/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ 61) :
    (squareDebit true N (Real.exp (45/8)) + deletionLoss true N) /
      normalizingMass true N (Real.exp (45/8)) < (1/250:ℝ) := by
  have hN := OrdinaryLowerNumerical.positive_N N (by linarith)
  have hold := PlainCorrections61.all_square_deletion_lt he hlo hhi
  have hm0 := normalizingMass_pos true hN (Real.exp (11/2))
  have hm1 := normalizingMass_pos true hN (Real.exp (45/8))
  have hraw := square_antitone true hN
    (Real.exp_le_exp.mpr (by norm_num : (11/2:ℝ) ≤ 45/8))
  have hprod := product_45_lower N
  have hprod' : (39/40:ℝ)*eulerProduct N (Real.exp (11/2)) ≤
      eulerProduct N (Real.exp (45/8)) := by
    exact (mul_le_mul_of_nonneg_right (by norm_num)
      (eulerProduct_pos N _).le).trans hprod
  have hmass := mul_le_mul_of_nonneg_left hprod'
    (show 0 ≤ (N:ℝ)/6 by positivity)
  change (N:ℝ)/6*((39/40)*eulerProduct N (Real.exp (11/2))) ≤
    normalizingMass true N (Real.exp (45/8)) at hmass
  have heq : (N:ℝ)/6*((39/40)*eulerProduct N (Real.exp (11/2))) =
      (39/40)*normalizingMass true N (Real.exp (11/2)) := by
    simp only [normalizingMass,ite_true]; ring
  rw [heq] at hmass
  apply (div_lt_iff₀ hm1).mpr
  have hold' := (div_lt_iff₀ hm0).mp hold
  change squareDebit true N (Real.exp (11/2)) + deletionLoss true N <
    (39/10000)*normalizingMass true N (Real.exp (11/2)) at hold'
  linarith

end
end Section4.PlainCutoffTransport
