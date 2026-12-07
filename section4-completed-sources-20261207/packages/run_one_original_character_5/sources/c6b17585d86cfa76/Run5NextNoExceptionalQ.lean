import Section4Integration.Run5NextMeanLedger
import Section4Integration.Run5NextQMomentRational
import ChenSections.LowerRowProofTrans

/-! Exact removal of empty exceptional prime gates for original cell 5.
The original cutoff is 67: all selected primes are at most 61, whereas the actual
strict-left Q interval starts at log-coordinate at least 33/8. -/
namespace Section4Integration.Run5NextNoExceptionalQ
open Section4.Strategy ChenSections.LowerRowProof
open Run1CharacterParameters Run1OwnedGroups
open Run5NextConductorLiterals.Normalized Run5NextLedgerConsumer Run5NextLedgerIntegral
open Run5NextMeanLedger
open scoped BigOperators Classical
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 65536

theorem selected_le_61 (N : ℕ) (i : Fin 1) (j : Fin 5) {q : ℕ}
    (hq : q ∈ selected N i j) : q ≤ 61 := by
  have hp := (selected_sublist N i j).subset hq
  rw [fullPrimes_eq_tablePrimes] at hp
  have ht : ∀ q ∈ tablePrimes j, q ≤ 61 := by
    change ∀ q ∈ FirstCellConductorLedger.tablePrimes 2, q ≤ 61
    decide +kernel
  exact ht q hp

theorem q_left_ge (i : Fin 1) (j : Fin 5) :
    (33/8:ℚ) ≤ qLeft (sourceIndex i) j := by
  change (33/8:ℚ) ≤ qLeft (Run5NextParameterBridge.sourceIndex i) j
  have hz : (33/8:ℚ) ≤ logZ (Run5NextParameterBridge.sourceIndex i) := by
    fin_cases i <;> norm_num [Run5NextParameterBridge.sourceIndex, logZ, strategy, entry, strategyRun001]
  exact hz.trans (rational_geometry (Run5NextParameterBridge.sourceIndex i) j).2.2.2.1

theorem log_61_lt : Real.log (61:ℝ) < 33/8 := by
  have hc : (Bound.logarithm 61).valid = true ∧
      (Bound.logarithm 61).hi < (33/8:ℚ) := by decide +kernel
  have hr : ((Bound.logarithm 61).hi:ℝ) < 33/8 := by
    have h : ((Bound.logarithm 61).hi:ℝ) < (((33:ℚ)/8:ℚ):ℝ) := Rat.cast_lt.mpr hc.2
    norm_num only [Rat.cast_div, Rat.cast_ofNat] at h
    exact h
  exact ((Bound.logarithm 61).sound hc.1).2.trans_lt hr

theorem exceptionalQ_eq_empty (N : ℕ) (i : Fin 1) (j : Fin 5) :
    exceptionalQ N i j = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro q hq
  obtain ⟨ho,hs⟩ := Finset.mem_filter.mp hq
  have ho' := mem_ownedQ.mp ho
  have hp : (0:ℝ) < (q:ℝ) := by exact_mod_cast ho'.1.pos
  have hq61 : (q:ℝ) ≤ 61 := by exact_mod_cast selected_le_61 N i j hs
  have hl : (33/8:ℝ) ≤ (qLeft (sourceIndex i) j:ℝ) := by
    have h : (((33:ℚ)/8:ℚ):ℝ) ≤ (qLeft (sourceIndex i) j:ℝ) := Rat.cast_le.mpr (q_left_ge i j)
    norm_num only [Rat.cast_div, Rat.cast_ofNat] at h
    exact h
  exact (not_lt_of_ge ((Real.log_le_log hp hq61).trans log_61_lt.le))
    (hl.trans_lt ho'.2.2.1)

theorem meanLedgerFee_eq (N : ℕ) (i : Fin 1) (j : Fin 5) (f : ℕ)
    (C : FirstCellVariableIntegral.VariableConfig) :
    meanLedgerFee N i j f C = coefficientLedger i j f *
      meanFee N i j (ownedQ N (sourceIndex i) j) f C := by
  simp only [meanLedgerFee, exceptionalQ_eq_empty, Finset.sum_empty, add_zero]

end
end Section4Integration.Run5NextNoExceptionalQ
