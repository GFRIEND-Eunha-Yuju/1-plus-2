import Section4Integration.RunTwoZ71ActualAlgebra
import Section4Integration.RunTwoCorrections83

/-! Actual new prime 89 at z72: source deletion, Euler factor and full square
monotonicity. No equality of the z71 and z72 sieves is asserted. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
namespace Section4Integration.RunTwoZ72ActualAlgebra
open Section4 ChenSections OrdinaryProgressions OrdinaryCorrections
open scoped BigOperators Classical
noncomputable section

abbrev oldZ : ℝ := Real.exp (33/8)
abbrev prevZ : ℝ := RunTwoCutoffFamily.z71
abbrev newZ : ℝ := RunTwoCutoffFamily.z72

theorem oldZ_le_newZ : oldZ ≤ newZ := by
  apply Real.exp_le_exp.mpr
  norm_num

theorem prevZ_le_newZ : prevZ ≤ newZ := by
  apply Real.exp_le_exp.mpr
  norm_num

theorem oddPrimes_new : oddPrimesUpTo newZ = insert 89 (oddPrimesUpTo prevZ) := by
  rw [RunTwoCutoffFamily.oddPrimesUpTo_z72, RunTwoCutoffFamily.oddPrimesUpTo_z71]
  exact RunTwoCutoffFamily.support72_eq_insert89

theorem prime89_not_prev : 89 ∉ oddPrimesUpTo prevZ := by
  rw [RunTwoCutoffFamily.oddPrimesUpTo_z71]
  decide +kernel

theorem survives_new_iff {N t : ℕ} (ht : t ∈ sourceIndices N) :
    survives newZ (N-t) ↔ survives prevZ (N-t) ∧ ¬89 ∣ N-t := by
  have h83 : 89 ∣ N → ¬89 ∣ N-t := by
    intro hd h
    exact ((show Nat.Prime 89 by decide).coprime_iff_not_dvd.mp
      (divisor_coprime ht h)) hd
  rw [survives_iff_no_sievingPrime ht newZ, survives_iff_no_sievingPrime ht prevZ]
  simp only [sievingPrimes, oddPrimes_new, Finset.filter_insert]
  by_cases hd : 89 ∣ N <;> simp_all [and_comm]

theorem main_new_eq (quadratic : Bool) (N : ℕ) :
    siftedA quadratic N newZ 1 =
      siftedA quadratic N prevZ 1 - siftedA quadratic N prevZ 89 := by
  simp only [siftedA_eq_source_sum, Finset.sum_filter, one_dvd, ite_true]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro t ht
  rw [survives_new_iff ht]
  by_cases h83 : 89 ∣ N-t <;> by_cases hs : survives prevZ (N-t) <;> simp [h83,hs]

/-- Every new prime debit remains evaluated at its actual preceding sieve. -/
theorem main_sequential_lower (quadratic : Bool) (N : ℕ) :
    siftedA quadratic N oldZ 1 - siftedA quadratic N oldZ 67 -
      siftedA quadratic N RunTwoZ70ActualAlgebra.midZ 71 -
      siftedA quadratic N RunTwoZ70ActualAlgebra.midZ 73 -
      siftedA quadratic N RunTwoZ70ActualAlgebra.prevZ 79 -
      siftedA quadratic N RunTwoZ71ActualAlgebra.prevZ 83 -
      siftedA quadratic N prevZ 89 ≤ siftedA quadratic N newZ 1 := by
  have h := RunTwoZ71ActualAlgebra.main_sequential_lower quadratic N
  rw [main_new_eq]
  exact sub_le_sub_right h _

abbrev factorPrev (N : ℕ) : ℝ := RunTwoZ71ActualAlgebra.factor N
def factor (N : ℕ) : ℝ := (if 89 ∣ N then 1 else 87/88) * factorPrev N

theorem mass_prev (N : ℕ) : normalizingMass true N prevZ =
    factorPrev N * normalizingMass true N oldZ := RunTwoZ71ActualAlgebra.mass_new N

theorem euler_new (N : ℕ) : eulerProduct N newZ =
    (if 89 ∣ N then 1 else 87/88) * eulerProduct N prevZ := by
  have hn : 89 ∉ sievingPrimes N prevZ := fun h => prime89_not_prev (sievingPrimes_subset N _ h)
  unfold eulerProduct
  conv_lhs => rw [sievingPrimes, oddPrimes_new]
  simp only [Finset.filter_insert]
  change (∏ p ∈ (if ¬89 ∣ N then insert 89 (sievingPrimes N prevZ)
    else sievingPrimes N prevZ), sieveFactor p) = _
  by_cases hd : 89 ∣ N <;> norm_num [hd, hn, Finset.prod_insert, sieveFactor]

theorem mass_new (N : ℕ) : normalizingMass true N newZ =
    factor N * normalizingMass true N oldZ := by
  have h : normalizingMass true N newZ =
      (if 89 ∣ N then 1 else 87/88) * normalizingMass true N prevZ := by
    simp only [normalizingMass, euler_new, ite_true]
    ring
  rw [h, mass_prev]
  unfold factor
  ring

theorem square_sum_le (N : ℕ) :
    (∑ q ∈ LowerCounting.sievePrimes N newZ (fun _ => True), siftedA true N newZ (q*q)) ≤
      ∑ q ∈ LowerCounting.sievePrimes N prevZ (fun _ => True), siftedA true N prevZ (q*q) := by
  have hsub : LowerCounting.sievePrimes N newZ (fun _ => True) ⊆
      LowerCounting.sievePrimes N prevZ (fun _ => True) := by
    intro q hq
    simp only [LowerCounting.sievePrimes, Finset.mem_filter] at hq ⊢
    obtain ⟨hr,hp,hz,htrue⟩ := hq
    exact ⟨hr,hp,prevZ_le_newZ.trans_lt hz,htrue⟩
  exact (Finset.sum_le_sum (fun q _ =>
    RunTwoZ69ActualAlgebra.siftedA_antitone true N (q*q) prevZ_le_newZ)).trans
    (Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun q _ _ => PrunedLatePartition.siftedA_nonneg true N prevZ (q*q)))

/-- No finite square head or genuine prime-power deletion is discarded. -/
theorem normalized_all_square_and_deletion_lt {N : ℕ} (he : Even N)
    (hlo : 43 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ 49) :
    ((∑ q ∈ LowerCounting.sievePrimes N newZ (fun _ => True),
      siftedA true N newZ (q*q)) + deletionLoss true N) /
      normalizingMass true N oldZ < (4002/1000000:ℝ) := by
  have h := RunTwoZ71ActualAlgebra.normalized_all_square_and_deletion_lt he hlo hhi
  have hm := normalizingMass_pos true (Section4.nat_pos_of_log_ge_43 hlo) oldZ
  apply lt_of_le_of_lt _ h
  exact (div_le_div_iff_of_pos_right hm).mpr (add_le_add (square_sum_le N) (le_refl (deletionLoss true N)))

end
end Section4Integration.RunTwoZ72ActualAlgebra
