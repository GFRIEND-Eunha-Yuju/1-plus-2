import TripleRun1AllMassTable435

/-! Original index 2 only. The index1 mass theorem is transported by an exact
carrier/sieve identity, never by substituting its different log-N/y window. -/
namespace PrincipalCell2Contract
noncomputable section
open Real Section4 Section4.Strategy
open Section4Integration.Run1CharacterParameters
open Section4Integration.Run1OwnedGroups Section4Integration.Run1GroupedCharacters
open Section4Integration.RosserCharacterFoldCoprime
open scoped BigOperators Classical
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

def originalBudget : ℚ := 172678250/1000000000

theorem original_cell_fields :
    cell 2 = ⟨11072,11104,189490493,172678250,7968326,1⟩ := by decide +kernel

theorem original_budget_exact :
    (((cell 2).principal:ℚ)/valueScale) = originalBudget := by decide +kernel

theorem original_log_bounds : logLeft 2 = (346/8:ℚ) ∧ logRight 2 = (347/8:ℚ) := by
  decide +kernel

theorem original_strategy_indices :
    (strategy 2).zIndex = 66 ∧ (strategy 2).yIndex = 245 ∧
    (strategy 2).refinement = 4 ∧ quadraticCell (cell 2) = true ∧
    (strategy 2).mixed = true := by decide +kernel

theorem original_switches (j : Fin 5) :
    (selectedSwitch 2 j).capacity = (if j.val < 2 then 207 else 200) ∧
    (selectedSwitch 2 j).cutoffIndex = (if j.val < 2 then 68 else 66) := by
  fin_cases j <;> decide +kernel

theorem qLeft_same (j : Fin 5) : qLeft 2 j = qLeft 1 j := by
  fin_cases j <;> decide +kernel

theorem qRight_same (j : Fin 5) : qRight 2 j = qRight 1 j := by
  fin_cases j <;> decide +kernel

theorem switches_same (j : Fin 5) : selectedSwitch 2 j = selectedSwitch 1 j := by
  fin_cases j <;> decide +kernel

theorem cost_same : cost 2 = cost 1 := by
  unfold cost
  rw [source_step,source_step]

theorem selectedPrimes_same (N : ℕ) (j : Fin 5) :
    selectedPrimes N 2 j = selectedPrimes N 1 j := by
  unfold selectedPrimes
  rw [source_step, source_step, switches_same]

theorem ownedQ_same (N : ℕ) (j : Fin 5) : ownedQ N 2 j = ownedQ N 1 j := by
  ext q
  simp only [mem_ownedQ, qLeft_same, qRight_same]

theorem z_same : paperZ (cell 2) = paperZ (cell 1) := by
  rw [source_z,source_z]
  rfl

/-- Kept at index2, including its real selected sieve. -/
def retainedMass (N : ℕ) (j : Fin 5) : ℝ :=
  ∑ q ∈ ownedQ N 2 j,
    max 0 (retainedCoefficient (cost 2) true (capacity 2 j) []
      (selectedPrimes N 2 j) 1 q 1) / (q:ℝ)

theorem retainedMass_same (N : ℕ) (j : Fin 5) :
    retainedMass N j = TripleRun1FiveGroupPrincipal435.retainedMass N j := by
  unfold retainedMass TripleRun1FiveGroupPrincipal435.retainedMass capacity
  rw [ownedQ_same, cost_same, switches_same, selectedPrimes_same]

theorem retainedMass_nonneg (N : ℕ) (j : Fin 5) : 0 ≤ retainedMass N j := by
  rw [retainedMass_same]
  exact TripleRun1FiveGroupPrincipal435.retainedMass_nonneg N j

/-- Same N and same 67-divisibility case; no interval or budget is borrowed. -/
theorem retained_group_ratio_le {N : ℕ} (d : Bool) (j : Fin 5)
    (hd : d = true ↔ 67 ∣ N) :
    retainedMass N j / eulerProduct N (paperZ (cell 2)) ≤
      (TripleRun1AllMassTable435.groupMassCap d j:ℝ) := by
  rw [retainedMass_same, z_same]
  exact TripleRun1AllMassTable435.retained_group_ratio_le d j hd

def sourceMass (N : ℕ) : ℝ :=
  normalizingMass (quadraticCell (cell 2)) N (paperZ (cell 2))

theorem sourceMass_eq (N : ℕ) :
    sourceMass N = (N:ℝ)/6 * eulerProduct N (paperZ (cell 2)) := by
  unfold sourceMass
  rw [source_quadratic]
  simp only [normalizingMass, ↓reduceIte]

def normalizedGroup (N : ℕ) (j : Fin 5) : ℝ :=
  (log (N:ℝ)/sourceMass N) * groupPrincipal N 2 j

def normalizedPrincipal (N : ℕ) : ℝ :=
  (log (N:ℝ)/sourceMass N) * ∑ j : Fin 5, groupPrincipal N 2 j

end
end PrincipalCell2Contract
