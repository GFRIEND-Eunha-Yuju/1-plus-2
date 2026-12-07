import Section4Integration.Run1MeanLedger
import Section4.PrunedFirstCellLogs

/-! Exact exceptional-prime support for original Run1 cells 1 and 2.
The source selected tables and strict real q ownership are kept unchanged.
No integral or numerical character budget is assumed. -/
namespace Section4Integration.Run1ExceptionalSupport
open Section4 Section4.Strategy Section4.RosserLogBins
open Section4Integration.Run1CharacterParameters
open Section4Integration.Run1OwnedGroups
open Section4Integration.Run1ConductorLiterals.Normalized
open Section4Integration.Run1LedgerConsumer
open Section4Integration.Run1LedgerIntegral
open Section4Integration.Run1MeanLedger
open FirstCellVariableIntegral (VariableConfig)
open scoped BigOperators Classical
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 65536

theorem logZ_eq (i : Fin 2) : logZ (sourceIndex i) = 33/8 := by
  fin_cases i <;> norm_num [logZ, sourceIndex, strategy, entry, strategyRun001]

theorem first_right_gt (i : Fin 2) : (68:ℚ)/16 < qRight (sourceIndex i) 0 := by
  fin_cases i <;> norm_num [qRight, cut64, base64, top64, sourceIndex,
    strategy, entry, strategyRun001]

theorem selected_ne67_le61 (N : ℕ) (i : Fin 2) (j : Fin 5) {p : ℕ}
    (hp : p ∈ selected N i j) (hne : p ≠ 67) : p ≤ 61 := by
  have hm := (selected_sublist N i j).subset hp
  rw [fullPrimes_eq_tablePrimes] at hm
  unfold FirstCellConductorLedger.tablePrimes at hm
  split_ifs at hm
  · have he : PrunedSelectedPrimeBindings.primes68 = 67 :: PrunedSelectedPrimeBindings.primes66 := rfl
    rw [he, List.mem_cons] at hm
    exact PrunedSelectedPrimeBindings.primes66_max p (hm.resolve_left hne)
  · exact PrunedSelectedPrimeBindings.primes66_max p hm

theorem selected_zero_67 (N : ℕ) (i : Fin 2) (hN : ¬67 ∣ N) :
    67 ∈ selected N i 0 := by
  change 67 ∈ selectedPrimes N (sourceIndex i) 0
  unfold selectedPrimes completePrimes
  change 67 ∈ (fullPrimes i 0).filter _
  rw [fullPrimes_eq_tablePrimes]
  simp [FirstCellConductorLedger.tablePrimes,
    PrunedSelectedPrimeBindings.primes68, hN]

theorem mem_ownedQ_zero_67_iff (N : ℕ) (i : Fin 2) :
    67 ∈ ownedQ N (sourceIndex i) 0 ↔ ¬67 ∣ N := by
  rw [mem_ownedQ]
  have hp : Nat.Prime 67 := by norm_num
  have hl : (qLeft (sourceIndex i) 0:ℝ) < Real.log (67:ℝ) := by
    rw [left_zero, logZ_eq]
    norm_num
    linarith [PrunedFirstCellLogs.log_67_grid.1]
  have hu : Real.log (67:ℝ) ≤ (qRight (sourceIndex i) 0:ℝ) := by
    have hr : (68:ℝ)/16 < (qRight (sourceIndex i) 0:ℝ) := by
      have h := (Rat.cast_lt (K := ℝ)).mpr (first_right_gt i)
      simpa only [Rat.cast_div, Rat.cast_ofNat] using h
    linarith [PrunedFirstCellLogs.log_67_grid.2]
  simp only [hp, hl, hu, true_and, and_true, Nat.Prime.coprime_iff_not_dvd hp, Nat.cast_ofNat]

theorem exceptional_prime_eq67 (N : ℕ) (i : Fin 2) (j : Fin 5) {q : ℕ}
    (hq : q ∈ exceptionalQ N i j) : q = 67 := by
  by_contra hne
  obtain ⟨ho, hs⟩ := Finset.mem_filter.mp hq
  have hq' := mem_ownedQ.mp ho
  have hsmall := selected_ne67_le61 N i j hs hne
  have hlog : Real.log (q:ℝ) ≤ Real.log (61:ℝ) :=
    Real.log_le_log (by exact_mod_cast hq'.1.pos) (by exact_mod_cast hsmall)
  have hleft : (33:ℝ)/8 ≤ (qLeft (sourceIndex i) j:ℝ) := by
    have h := (rational_geometry (sourceIndex i) j).2.2.2.1
    rw [logZ_eq] at h
    have hc := (Rat.cast_le (K := ℝ)).mpr h
    simpa only [Rat.cast_div, Rat.cast_ofNat] using hc
  linarith [hq'.2.2.1, PrunedFirstCellLogs.log_61_grid.2]

theorem exceptional_group_eq_zero (N : ℕ) (i : Fin 2) (j : Fin 5) {q : ℕ}
    (hq : q ∈ exceptionalQ N i j) : j = 0 := by
  have he := exceptional_prime_eq67 N i j hq
  subst q
  by_contra hj
  have hj' : (0:Fin 5) < j := by omega
  have hr : (68:ℝ)/16 < (qRight (sourceIndex i) 0:ℝ) := by
    have h := (Rat.cast_lt (K := ℝ)).mpr (first_right_gt i)
    simpa only [Rat.cast_div, Rat.cast_ofNat] using h
  have hleft : (qRight (sourceIndex i) 0:ℝ) ≤ (qLeft (sourceIndex i) j:ℝ) := by
    exact_mod_cast right_le_left (sourceIndex i) hj'
  have ho := mem_ownedQ.mp (Finset.mem_filter.mp hq).1
  norm_num only [Nat.cast_ofNat] at ho
  linarith [ho.2.2.1, PrunedFirstCellLogs.log_67_grid.2]

/-- Only the first group can contain a selected prime, and it is exactly 67
when the actual N-deletion gate admits it. -/
theorem exceptionalQ_eq (N : ℕ) (i : Fin 2) (j : Fin 5) :
    exceptionalQ N i j = if j = 0 ∧ ¬67 ∣ N then {67} else ∅ := by
  ext q
  by_cases h : j = 0 ∧ ¬67 ∣ N
  · rcases h with ⟨rfl,hN⟩
    simp only [hN, not_false_eq_true, and_self, ↓reduceIte, Finset.mem_singleton]
    constructor
    · exact exceptional_prime_eq67 N i 0
    · rintro rfl
      exact Finset.mem_filter.mpr
        ⟨(mem_ownedQ_zero_67_iff N i).mpr hN, selected_zero_67 N i hN⟩
  · simp only [if_neg h]
    apply iff_of_false ?_ (Finset.notMem_empty q)
    intro hq
    have he := exceptional_prime_eq67 N i j hq
    have hj := exceptional_group_eq_zero N i j hq
    apply h
    refine ⟨hj, ?_⟩
    have hc := (mem_ownedQ.mp (Finset.mem_filter.mp hq).1).2.1
    rw [he] at hc
    exact (Nat.Prime.coprime_iff_not_dvd (by norm_num : Nat.Prime 67)).mp hc

/-- Exact replacement inside the already-defined real mean fee; the exceptional
LCM coefficient and singleton column are preserved rather than discarded. -/
theorem meanLedgerFee_eq (N : ℕ) (i : Fin 2) (j : Fin 5) (f : ℕ)
    (C : VariableConfig) :
    meanLedgerFee N i j f C =
      coefficientLedger i j f * meanFee N i j (ownedQ N (sourceIndex i) j) f C +
      if j = 0 ∧ ¬67 ∣ N then gateLedger i j 67 f * meanFee N i j {67} f C else 0 := by
  rw [meanLedgerFee, exceptionalQ_eq]
  split_ifs <;> simp

end
end Section4Integration.Run1ExceptionalSupport
