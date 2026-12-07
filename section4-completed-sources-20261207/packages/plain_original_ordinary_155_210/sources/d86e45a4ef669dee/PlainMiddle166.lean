import Section4.PlainMiddle166Inputs
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
namespace Section4.PlainMiddle166
open scoped BigOperators Classical
open PlainMiddleWindows PlainMiddleNumeric PlainMiddleSource PlainMiddleCertificate
open PlainPsiWindowRational PlainFoldTableCertificate
noncomputable section
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
open OrdinaryLowerParametric OrdinaryLowerNumerical

/-- Uniform exact support inclusion for any upper endpoint; no primes dropped. -/
theorem source_middle_le_window {N : ℕ} (hN : 0 < N) (t : ℕ) :
    OrdinaryLowerParametric.middleDebit true N sourceZ (Real.exp ((t:ℝ)/8)) /
      normalizingMass true N sourceZ ≤ windowSum N 44 t := by
  let S := ChenSections.LowerCounting.sievePrimes N sourceZ (fun q => (q:ℝ) ≤ Real.exp ((t:ℝ)/8))
  have hs : S ⊆ primeWindow 44 t := by
    intro r hr
    obtain ⟨_,hp,hl,hu⟩ := Finset.mem_filter.mp hr
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Ioc.mpr ⟨?_,?_⟩,hp⟩
    · apply (Nat.floor_lt (Real.exp_pos _).le).mpr
      convert hl using 1 <;> norm_num [sourceZ]
    · exact (Nat.le_floor_iff (Real.exp_pos _).le).mpr hu
  have hm := normalizingMass_pos true hN sourceZ
  have hn (r : ℕ) : 0 ≤ siftedA true N sourceZ r := by
    rw [siftedA_eq_source_sum]
    apply Finset.sum_nonneg
    intro t ht
    split
    · exact sourceWeight_nonneg true (Finset.mem_filter.mp ht).1
    · exact le_rfl
  have hh := Finset.sum_le_sum_of_subset_of_nonneg (f := fun r => siftedA true N sourceZ r/(2*normalizingMass true N sourceZ)) hs
    (fun r _ _ => div_nonneg (hn r) (by positivity))
  convert hh using 1 <;> simp only [OrdinaryLowerParametric.middleDebit,windowSum,← Finset.sum_div,S] <;> ring

/-- All 46 frozen windows plus the new 165..166 window, not a reused 165 bound. -/
theorem middle_window_le {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 60)
    (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    windowSum N 44 166 ≤ ((393200129905950657:ℝ)/500000000000000000)+281083750858/w+92364983977514/w^2 := by
  have h1 := PlainMiddleScaledCertificate.middle_window_le hlo hhi w hw hs
  have h2 := PlainMiddle166Inputs.bound_165_166 hlo hhi w hw hs
  rw [window_sum_split N 44 165 166 (by omega) (by omega)]
  simp only [div_eq_mul_inv] at h1 h2 ⊢
  linarith only [h1,h2]

theorem source_middle_le {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 60)
    (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    middleDebit true N sourceZ (Real.exp (166/8)) / normalizingMass true N sourceZ ≤
      ((393200129905950657:ℝ)/500000000000000000)+281083750858/w+92364983977514/w^2 := by
  exact (source_middle_le_window (positive_N N (by linarith)) 166).trans
    (middle_window_le hlo hhi w hw hs)

/-- Actual ordinary sum, with all square primes and both deletion terms paid. -/
theorem ordinary_lower_of_sqrt {N : ℕ} (he : Even N)
    (hlo : 237/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ 60)
    (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    (9954:ℝ)/10000-(((393200129905950657:ℝ)/500000000000000000)+281083750858/w+92364983977514/w^2) <
      ordinaryPrimeSum true N (Real.exp (11/2)) (Real.exp (166/8)) /
        normalizingMass true N (Real.exp (11/2)) := by
  have hN := positive_N N (by linarith)
  have hm := normalizingMass_pos true hN (Real.exp (11/2))
  have hl := PlainSifted44.normalized_sifted_lower_9993 N hlo hhi
  have hb := div_le_div_of_nonneg_right
    (ordinaryPrimeSum_ge_raw_sub_deletion true hN he (Real.exp (11/2)) (Real.exp (166/8))) hm.le
  rw [sub_div, rawScore_eq_siftedA true he, sub_div, sub_div] at hb
  have hmid := source_middle_le hlo hhi w hw hs
  have hc := PlainCorrections60.all_square_deletion_lt he hlo hhi
  rw [add_div] at hc
  change (∑ q ∈ ChenSections.LowerCounting.sievePrimes N (Real.exp (11/2))
      (fun q => (q:ℝ) ≤ Real.exp (166/8)), siftedA true N (Real.exp (11/2)) q) / 2 /
      normalizingMass true N (Real.exp (11/2)) ≤ _ at hmid
  change (∑ q ∈ ChenSections.LowerCounting.sievePrimes N (Real.exp (11/2)) (fun _ => True),
      siftedA true N (Real.exp (11/2)) (q*q)) / normalizingMass true N (Real.exp (11/2)) +
      deletionLoss true N / normalizingMass true N (Real.exp (11/2)) < (39:ℝ)/10000 at hc
  linarith
end
end Section4.PlainMiddle166
