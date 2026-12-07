import Section4.PlainTop45Tails
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
namespace Section4.PlainTop45OrdinaryWindows
open scoped BigOperators Classical
open PlainMiddleWindows PlainPsiWindowRational PlainMiddleWindows45 PlainMiddleSource45
open PlainMiddleScaled45 PlainRows45Values PlainFoldTableCertificate
open OrdinaryLowerParametric OrdinaryLowerNumerical
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section
lemma source_middle_le_window {N : ℕ} (hN : 0 < N) (y : ℕ) :
    OrdinaryLowerParametric.middleDebit true N sourceZ (Real.exp ((y:ℝ)/8)) /
      normalizingMass true N sourceZ ≤ PlainMiddleWindows45.windowSum N 45 y := by
  let S := ChenSections.LowerCounting.sievePrimes N sourceZ (fun q => (q:ℝ) ≤ Real.exp ((y:ℝ)/8))
  have hs : S ⊆ primeWindow 45 y := by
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
  convert hh using 1 <;> simp only [OrdinaryLowerParametric.middleDebit,PlainMiddleWindows45.windowSum,← Finset.sum_div,S] <;> ring


theorem middle_window_167 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 61) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    PlainMiddleWindows45.windowSum N 45 167 ≤ ((389038205859273247:ℝ)/500000000000000000)+428662746448/w+148512159414300/w^2 := by
  exact PlainOrdinaryTop45.middle_window_le hlo hhi w hw hs

/-- Lower bound on the actual source with all middle, square and deletion costs. -/
theorem ordinary_lower_167 {N : ℕ} (he : Even N)
    (hlo : 7701/128 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ 61)
    (w : ℝ) (hw : (11598310000000:ℝ) ≤ w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    (9995/10000:ℝ)-1/250-(((389038205859273247:ℝ)/500000000000000000)+428662746448/w+148512159414300/w^2) <
      ordinaryPrimeSum true N (Real.exp (45/8)) (Real.exp (167/8)) /
        normalizingMass true N (Real.exp (45/8)) := by
  have hN := positive_N N (by linarith)
  have hm := normalizingMass_pos true hN (Real.exp (45/8))
  have hl := PlainSifted45.normalized_sifted_lower N (by linarith) hhi (hw.trans hs)
  have hb := div_le_div_of_nonneg_right
    (ordinaryPrimeSum_ge_raw_sub_deletion true hN he (Real.exp (45/8)) (Real.exp (167/8))) hm.le
  rw [sub_div,rawScore_eq_siftedA true he,sub_div,sub_div] at hb
  have hmid := (source_middle_le_window hN 167).trans
    (middle_window_167 (by linarith) hhi w (by linarith) hs)
  have hc := PlainCutoffTransport.all_square_deletion_lt he (by linarith) hhi
  rw [add_div] at hc
  change (∑ q ∈ ChenSections.LowerCounting.sievePrimes N (Real.exp (45/8))
      (fun q => (q:ℝ) ≤ Real.exp (167/8)), siftedA true N (Real.exp (45/8)) q) / 2 /
      normalizingMass true N (Real.exp (45/8)) ≤ _ at hmid
  change (∑ q ∈ ChenSections.LowerCounting.sievePrimes N (Real.exp (45/8)) (fun _ => True),
      siftedA true N (Real.exp (45/8)) (q*q)) / normalizingMass true N (Real.exp (45/8)) +
      deletionLoss true N / normalizingMass true N (Real.exp (45/8)) < (1:ℝ)/250 at hc
  norm_num only [one_div] at hc
  linarith

theorem middle_window_168 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 61) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    PlainMiddleWindows45.windowSum N 45 168 ≤ ((156835909518787577:ℝ)/200000000000000000)+436159553599/w+151280965809727/w^2 := by
  have h1 := middle_window_167 hlo hhi w hw hs
  have h2 := PlainTop45Tails.bound_167_168 hlo hhi w hw hs
  rw [PlainMiddleWindows45.window_sum_split N 45 167 168 (by omega) (by omega)]
  simp only [div_eq_mul_inv] at h1 h2 ⊢
  linarith only [h1,h2]

/-- Lower bound on the actual source with all middle, square and deletion costs. -/
theorem ordinary_lower_168 {N : ℕ} (he : Even N)
    (hlo : 7701/128 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ 61)
    (w : ℝ) (hw : (11598310000000:ℝ) ≤ w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    (9995/10000:ℝ)-1/250-(((156835909518787577:ℝ)/200000000000000000)+436159553599/w+151280965809727/w^2) <
      ordinaryPrimeSum true N (Real.exp (45/8)) (Real.exp (168/8)) /
        normalizingMass true N (Real.exp (45/8)) := by
  have hN := positive_N N (by linarith)
  have hm := normalizingMass_pos true hN (Real.exp (45/8))
  have hl := PlainSifted45.normalized_sifted_lower N (by linarith) hhi (hw.trans hs)
  have hb := div_le_div_of_nonneg_right
    (ordinaryPrimeSum_ge_raw_sub_deletion true hN he (Real.exp (45/8)) (Real.exp (168/8))) hm.le
  rw [sub_div,rawScore_eq_siftedA true he,sub_div,sub_div] at hb
  have hmid := (source_middle_le_window hN 168).trans
    (middle_window_168 (by linarith) hhi w (by linarith) hs)
  have hc := PlainCutoffTransport.all_square_deletion_lt he (by linarith) hhi
  rw [add_div] at hc
  change (∑ q ∈ ChenSections.LowerCounting.sievePrimes N (Real.exp (45/8))
      (fun q => (q:ℝ) ≤ Real.exp (168/8)), siftedA true N (Real.exp (45/8)) q) / 2 /
      normalizingMass true N (Real.exp (45/8)) ≤ _ at hmid
  change (∑ q ∈ ChenSections.LowerCounting.sievePrimes N (Real.exp (45/8)) (fun _ => True),
      siftedA true N (Real.exp (45/8)) (q*q)) / normalizingMass true N (Real.exp (45/8)) +
      deletionLoss true N / normalizingMass true N (Real.exp (45/8)) < (1:ℝ)/250 at hc
  norm_num only [one_div] at hc
  linarith

theorem middle_window_169 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 61) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    PlainMiddleWindows45.windowSum N 45 169 ≤ ((79024393627603859:ℝ)/100000000000000000)+444642873638/w+154398542172882/w^2 := by
  have h1 := middle_window_168 hlo hhi w hw hs
  have h2 := PlainTop45Tails.bound_168_169 hlo hhi w hw hs
  rw [PlainMiddleWindows45.window_sum_split N 45 168 169 (by omega) (by omega)]
  simp only [div_eq_mul_inv] at h1 h2 ⊢
  linarith only [h1,h2]

/-- Lower bound on the actual source with all middle, square and deletion costs. -/
theorem ordinary_lower_169 {N : ℕ} (he : Even N)
    (hlo : 7701/128 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ 61)
    (w : ℝ) (hw : (11598310000000:ℝ) ≤ w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    (9995/10000:ℝ)-1/250-(((79024393627603859:ℝ)/100000000000000000)+444642873638/w+154398542172882/w^2) <
      ordinaryPrimeSum true N (Real.exp (45/8)) (Real.exp (169/8)) /
        normalizingMass true N (Real.exp (45/8)) := by
  have hN := positive_N N (by linarith)
  have hm := normalizingMass_pos true hN (Real.exp (45/8))
  have hl := PlainSifted45.normalized_sifted_lower N (by linarith) hhi (hw.trans hs)
  have hb := div_le_div_of_nonneg_right
    (ordinaryPrimeSum_ge_raw_sub_deletion true hN he (Real.exp (45/8)) (Real.exp (169/8))) hm.le
  rw [sub_div,rawScore_eq_siftedA true he,sub_div,sub_div] at hb
  have hmid := (source_middle_le_window hN 169).trans
    (middle_window_169 (by linarith) hhi w (by linarith) hs)
  have hc := PlainCutoffTransport.all_square_deletion_lt he (by linarith) hhi
  rw [add_div] at hc
  change (∑ q ∈ ChenSections.LowerCounting.sievePrimes N (Real.exp (45/8))
      (fun q => (q:ℝ) ≤ Real.exp (169/8)), siftedA true N (Real.exp (45/8)) q) / 2 /
      normalizingMass true N (Real.exp (45/8)) ≤ _ at hmid
  change (∑ q ∈ ChenSections.LowerCounting.sievePrimes N (Real.exp (45/8)) (fun _ => True),
      siftedA true N (Real.exp (45/8)) (q*q)) / normalizingMass true N (Real.exp (45/8)) +
      deletionLoss true N / normalizingMass true N (Real.exp (45/8)) < (1:ℝ)/250 at hc
  norm_num only [one_div] at hc
  linarith

theorem middle_window_170 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 61) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    PlainMiddleWindows45.windowSum N 45 170 ≤ ((199067538902931457:ℝ)/250000000000000000)+454242803952/w+157909010562981/w^2 := by
  have h1 := middle_window_169 hlo hhi w hw hs
  have h2 := PlainTop45Tails.bound_169_170 hlo hhi w hw hs
  rw [PlainMiddleWindows45.window_sum_split N 45 169 170 (by omega) (by omega)]
  simp only [div_eq_mul_inv] at h1 h2 ⊢
  linarith only [h1,h2]

/-- Lower bound on the actual source with all middle, square and deletion costs. -/
theorem ordinary_lower_170 {N : ℕ} (he : Even N)
    (hlo : 7701/128 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ 61)
    (w : ℝ) (hw : (11598310000000:ℝ) ≤ w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    (9995/10000:ℝ)-1/250-(((199067538902931457:ℝ)/250000000000000000)+454242803952/w+157909010562981/w^2) <
      ordinaryPrimeSum true N (Real.exp (45/8)) (Real.exp (170/8)) /
        normalizingMass true N (Real.exp (45/8)) := by
  have hN := positive_N N (by linarith)
  have hm := normalizingMass_pos true hN (Real.exp (45/8))
  have hl := PlainSifted45.normalized_sifted_lower N (by linarith) hhi (hw.trans hs)
  have hb := div_le_div_of_nonneg_right
    (ordinaryPrimeSum_ge_raw_sub_deletion true hN he (Real.exp (45/8)) (Real.exp (170/8))) hm.le
  rw [sub_div,rawScore_eq_siftedA true he,sub_div,sub_div] at hb
  have hmid := (source_middle_le_window hN 170).trans
    (middle_window_170 (by linarith) hhi w (by linarith) hs)
  have hc := PlainCutoffTransport.all_square_deletion_lt he (by linarith) hhi
  rw [add_div] at hc
  change (∑ q ∈ ChenSections.LowerCounting.sievePrimes N (Real.exp (45/8))
      (fun q => (q:ℝ) ≤ Real.exp (170/8)), siftedA true N (Real.exp (45/8)) q) / 2 /
      normalizingMass true N (Real.exp (45/8)) ≤ _ at hmid
  change (∑ q ∈ ChenSections.LowerCounting.sievePrimes N (Real.exp (45/8)) (fun _ => True),
      siftedA true N (Real.exp (45/8)) (q*q)) / normalizingMass true N (Real.exp (45/8)) +
      deletionLoss true N / normalizingMass true N (Real.exp (45/8)) < (1:ℝ)/250 at hc
  norm_num only [one_div] at hc
  linarith

end
end Section4.PlainTop45OrdinaryWindows
