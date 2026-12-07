import Section4Integration.RunOneCutoffWindows

/-! Exact crossing of the actual prime 67, for the original run-one z68 cutoff.
The lost ordinary slice is paid with the actual sifted progression, not an
unconstrained error budget. No numerical cell coverage is asserted here. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
namespace Section4Integration.RunOneZ68SourceCrossing
open Section4 Section4Integration
open OrdinaryCorrections OrdinaryProgressions RunOneCutoffWindows
open scoped BigOperators Classical
noncomputable section

abbrev oldZ : ℝ := _root_.Section4Integration.RunOneZ67Transport.z66

theorem z66_le_z68 : oldZ ≤ z68 := by
  apply Real.exp_le_exp.mpr
  norm_num [oldZ, z68]

theorem prime_gt_iff_of_ne67 {p : ℕ} (hp : p.Prime) (hne : p ≠ 67) :
    z68 < (p : ℝ) ↔ oldZ < (p : ℝ) := by
  constructor
  · exact fun h => z66_le_z68.trans_lt h
  · intro h
    by_contra hn
    have hp67 : p ≤ 67 := by
      exact_mod_cast (z68_same_67 p hp).mp (le_of_not_gt hn)
    have hp61 : p ≤ 61 := _root_.Section4Integration.RunOneZ67Transport.prime_lt_67_le_61 hp (by omega)
    have hp61r : (p : ℝ) ≤ 61 := by exact_mod_cast hp61
    exact (not_lt_of_ge (hp61r.trans _root_.Section4Integration.RunOneZ67Transport.sixty_one_lt_z66.le)) h

theorem sifted_iff_of_not_mem {m : ℕ} (hm : 67 ∉ m.primeFactors) :
    SiftedComplement z68 m ↔ SiftedComplement oldZ m := by
  constructor <;> intro h p hp
  · exact (prime_gt_iff_of_ne67 (Nat.prime_of_mem_primeFactors hp)
      (fun he => hm (he ▸ hp))).mp (h p hp)
  · exact (prime_gt_iff_of_ne67 (Nat.prime_of_mem_primeFactors hp)
      (fun he => hm (he ▸ hp))).mpr (h p hp)

theorem medium_eq_of_not_mem {m : ℕ} (hm : 67 ∉ m.primeFactors) (y : ℝ) :
    mediumPrimeFactors z68 y m = mediumPrimeFactors oldZ y m := by
  ext p
  simp only [mediumPrimeFactors, mediumFactors, Finset.mem_filter]
  constructor <;> rintro ⟨hp, hl, hu⟩
  · exact ⟨hp, (prime_gt_iff_of_ne67 (Nat.prime_of_mem_primeFactors hp)
      (fun he => hm (he ▸ hp))).mp hl, hu⟩
  · exact ⟨hp, (prime_gt_iff_of_ne67 (Nat.prime_of_mem_primeFactors hp)
      (fun he => hm (he ▸ hp))).mpr hl, hu⟩

theorem repeated_eq_of_not_mem {m : ℕ} (hm : 67 ∉ m.primeFactors) :
    repeatedPrimeFactors z68 m = repeatedPrimeFactors oldZ m := by
  ext p
  simp only [repeatedPrimeFactors, Finset.mem_filter]
  constructor <;> rintro ⟨hp, hl, hd⟩
  · exact ⟨hp, (prime_gt_iff_of_ne67 (Nat.prime_of_mem_primeFactors hp)
      (fun he => hm (he ▸ hp))).mp hl, hd⟩
  · exact ⟨hp, (prime_gt_iff_of_ne67 (Nat.prime_of_mem_primeFactors hp)
      (fun he => hm (he ▸ hp))).mpr hl, hd⟩

theorem coefficient_eq_of_not_mem {m : ℕ} (hm : 67 ∉ m.primeFactors) (y : ℝ) :
    arithSieveCoefficient z68 y m = arithSieveCoefficient oldZ y m := by
  simp only [arithSieveCoefficient, sifted_iff_of_not_mem hm,
    medium_eq_of_not_mem hm, repeated_eq_of_not_mem hm]

theorem coefficient_zero_of_mem {m : ℕ} (hm : 67 ∈ m.primeFactors) (y : ℝ) :
    arithSieveCoefficient z68 y m = 0 := by
  have hn : ¬SiftedComplement z68 m := by
    intro h
    have hz : (67 : ℝ) ≤ z68 := (z68_same_67 67 (by decide)).mpr le_rfl
    exact (not_lt_of_ge hz) (h 67 hm)
  simp [arithSieveCoefficient, hn]

theorem old_coefficient_le_half {m : ℕ} (hm : 67 ∈ m.primeFactors)
    {y : ℝ} (hy : 67 ≤ y) : arithSieveCoefficient oldZ y m ≤ 1/2 := by
  have hcut : oldZ < (67 : ℝ) :=
    _root_.Section4Integration.RunOneZ67Transport.z66_lt_z67.trans _root_.Section4Integration.RunOneZ67Transport.z67_lt_sixty_seven
  have hmed : 67 ∈ mediumPrimeFactors oldZ y m := by
    exact Finset.mem_filter.mpr ⟨hm, hcut, hy⟩
  have hc : 1 ≤ (mediumPrimeFactors oldZ y m).card :=
    Finset.one_le_card.mpr ⟨67, hmed⟩
  have hcr : (1 : ℝ) ≤ ((mediumPrimeFactors oldZ y m).card : ℝ) := by exact_mod_cast hc
  have hr : (0 : ℝ) ≤ ((repeatedPrimeFactors oldZ m).card : ℝ) := Nat.cast_nonneg _
  unfold arithSieveCoefficient
  split_ifs
  · simp only [sieveCoefficient]
    linarith
  · norm_num

/-- Actual prime-weight slice removed when 67 enters the sieve. -/
def removedPrime67Weight (quadratic : Bool) (N : ℕ) : ℝ :=
  ∑ p ∈ primeCandidates N,
    if 67 ∈ (N-p).primeFactors ∧ SiftedComplement oldZ (N-p)
    then primeWeight quadratic N p else 0

theorem ordinary_sub_removed_le (quadratic : Bool) (N : ℕ) {y : ℝ} (hy : 67 ≤ y) :
    ordinaryPrimeSum quadratic N oldZ y - (1/2) * removedPrime67Weight quadratic N ≤
      ordinaryPrimeSum quadratic N z68 y := by
  unfold ordinaryPrimeSum removedPrime67Weight
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro p hp
  obtain ⟨hpr, hprime, hcop⟩ := Finset.mem_filter.mp hp
  have hw := (primeWeight_pos quadratic hprime (Finset.mem_range.mp hpr)).le
  by_cases hm : 67 ∈ (N-p).primeFactors
  · rw [coefficient_zero_of_mem hm]
    by_cases hs : SiftedComplement oldZ (N-p)
    · simp only [hm, hs, and_self, ite_true, zero_mul]
      have h := mul_le_mul_of_nonneg_right (old_coefficient_le_half hm hy) hw
      linarith
    · simp [arithSieveCoefficient, hm, hs]
  · rw [coefficient_eq_of_not_mem hm]
    simp [hm]

theorem removed_le_siftedA (quadratic : Bool) (N : ℕ) :
    removedPrime67Weight quadratic N ≤ siftedA quadratic N oldZ 67 := by
  let f : ℕ → ℝ := fun t => if 67 ∣ N-t then
    (if survives oldZ (N-t) then sourceWeight quadratic N t else 0) else 0
  have hsub : primeCandidates N ⊆ sourceIndices N := by
    intro p hp
    obtain ⟨hpr, hprime, hcop⟩ := Finset.mem_filter.mp hp
    exact mem_sourceIndices.mpr ⟨Finset.mem_range.mp hpr, hprime.one_lt.le, hcop⟩
  have hnonneg : ∀ t ∈ sourceIndices N, 0 ≤ f t := by
    intro t ht
    dsimp [f]
    split_ifs <;> try exact le_rfl
    exact sourceWeight_nonneg quadratic ht
  calc
    removedPrime67Weight quadratic N ≤ ∑ t ∈ primeCandidates N, f t := by
      apply Finset.sum_le_sum
      intro p hp
      have hprime := (Finset.mem_filter.mp hp).2.1
      by_cases hact : 67 ∈ (N-p).primeFactors ∧ SiftedComplement oldZ (N-p)
      · have hd : 67 ∣ N-p := Nat.dvd_of_mem_primeFactors hact.1
        have hs : survives oldZ (N-p) := fun q hq _ => hact.2 q hq
        simp [hact, f, hd, hs, sourceWeight_at_prime quadratic N hprime]
      · simp only [hact, ite_false]
        exact hnonneg p (hsub hp)
    _ ≤ ∑ t ∈ sourceIndices N, f t :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun t ht _ => hnonneg t ht)
    _ = siftedA quadratic N oldZ 67 := by
      rw [siftedA_eq_source_sum, Finset.sum_filter]

/-- Unconditional finite-source crossing inequality. The only cutoff condition
is that the prime entering the sieve belonged to the former middle interval. -/
theorem ordinary_sub_half_siftedA_le (quadratic : Bool) (N : ℕ)
    {y : ℝ} (hy : 67 ≤ y) :
    ordinaryPrimeSum quadratic N oldZ y - (1/2) * siftedA quadratic N oldZ 67 ≤
      ordinaryPrimeSum quadratic N z68 y := by
  have hs := removed_le_siftedA quadratic N
  have ho := ordinary_sub_removed_le quadratic N hy
  linarith

/-- The actual positive triple sum cannot increase before renormalization. -/
theorem positiveTripleSum_le (quadratic : Bool) (N : ℕ) (y : ℝ) :
    positiveTripleSum quadratic N z68 y ≤ positiveTripleSum quadratic N oldZ y := by
  unfold positiveTripleSum
  apply Finset.sum_le_sum
  intro p hp
  obtain ⟨hpr, hprime, hcop⟩ := Finset.mem_filter.mp hp
  have hw := (primeWeight_pos quadratic hprime (Finset.mem_range.mp hpr)).le
  by_cases ht : TripleComplement (N-p)
  · simp only [ht, ite_true]
    by_cases hm : 67 ∈ (N-p).primeFactors
    · rw [coefficient_zero_of_mem hm]
      simp only [max_self, zero_mul]
      exact mul_nonneg (le_max_right _ _) hw
    · rw [coefficient_eq_of_not_mem hm]
  · simp [ht]

/-- A prime dividing N cannot divide the complement of a source index. -/
theorem prime67_not_mem_of_dvd {N p : ℕ} (hp : p ∈ primeCandidates N)
    (hdiv : 67 ∣ N) : 67 ∉ (N-p).primeFactors := by
  intro hmem
  obtain ⟨hpr, hprime, hcop⟩ := Finset.mem_filter.mp hp
  have hs : p ∈ sourceIndices N :=
    mem_sourceIndices.mpr ⟨Finset.mem_range.mp hpr, hprime.one_lt.le, hcop⟩
  have hcop67 := divisor_coprime hs (Nat.dvd_of_mem_primeFactors hmem)
  exact ((show Nat.Prime 67 by decide).coprime_iff_not_dvd.mp hcop67) hdiv

theorem ordinary_eq_of_dvd (quadratic : Bool) {N : ℕ} (hdiv : 67 ∣ N) (y : ℝ) :
    ordinaryPrimeSum quadratic N z68 y = ordinaryPrimeSum quadratic N oldZ y := by
  unfold ordinaryPrimeSum
  apply Finset.sum_congr rfl
  intro p hp
  rw [coefficient_eq_of_not_mem (prime67_not_mem_of_dvd hp hdiv)]

theorem triples_eq_of_dvd (quadratic : Bool) {N : ℕ} (hdiv : 67 ∣ N) (y : ℝ) :
    positiveTripleSum quadratic N z68 y = positiveTripleSum quadratic N oldZ y := by
  unfold positiveTripleSum
  apply Finset.sum_congr rfl
  intro p hp
  rw [coefficient_eq_of_not_mem (prime67_not_mem_of_dvd hp hdiv)]

theorem normalized_ordinary_eq_of_dvd (quadratic : Bool) {N : ℕ}
    (hdiv : 67 ∣ N) (y : ℝ) :
    ordinaryPrimeSum quadratic N z68 y / normalizingMass quadratic N z68 =
      ordinaryPrimeSum quadratic N oldZ y / normalizingMass quadratic N oldZ := by
  rw [ordinary_eq_of_dvd quadratic hdiv, normalizingMass_z68]
  simp only [hdiv, ite_true, one_mul, oldZ]

/-- The genuine source correction divided by the exact new Euler factor.
No analytic estimate for the progression at 67 is silently inserted. -/
theorem normalized_ordinary_crossing (quadratic : Bool) {N : ℕ} (hN : 0 < N)
    {y : ℝ} (hy : 67 ≤ y) :
    (ordinaryPrimeSum quadratic N oldZ y / normalizingMass quadratic N oldZ -
      (1/2) * (siftedA quadratic N oldZ 67 / normalizingMass quadratic N oldZ)) /
      (if 67 ∣ N then (1 : ℝ) else 65/66) ≤
      ordinaryPrimeSum quadratic N z68 y / normalizingMass quadratic N z68 := by
  have hm := normalizingMass_pos quadratic hN oldZ
  have hf : 0 < (if 67 ∣ N then (1 : ℝ) else 65/66) := by split_ifs <;> norm_num
  have h := div_le_div_of_nonneg_right (ordinary_sub_half_siftedA_le quadratic N hy)
    (normalizingMass_pos quadratic hN z68).le
  convert h using 1
  rw [normalizingMass_z68]
  field_simp

/-- Normalized triple transport also retains the factor 65/66. -/
theorem normalized_triples_crossing (quadratic : Bool) {N : ℕ} (hN : 0 < N) (y : ℝ) :
    positiveTripleSum quadratic N z68 y / normalizingMass quadratic N z68 ≤
      (positiveTripleSum quadratic N oldZ y / normalizingMass quadratic N oldZ) /
      (if 67 ∣ N then (1 : ℝ) else 65/66) := by
  have hm := normalizingMass_pos quadratic hN oldZ
  have hf : 0 < (if 67 ∣ N then (1 : ℝ) else 65/66) := by split_ifs <;> norm_num
  have h := div_le_div_of_nonneg_right (positiveTripleSum_le quadratic N y)
    (normalizingMass_pos quadratic hN z68).le
  convert h using 1
  rw [normalizingMass_z68]
  field_simp

end
end Section4Integration.RunOneZ68SourceCrossing
