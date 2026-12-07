import PrincipalCell2G4Actual
namespace PrincipalCell2API
noncomputable section
open Real Section4 Section4.Strategy
open Section4Integration.Run1CharacterParameters
open Section4Integration.Run1OwnedGroups Section4Integration.Run1GroupedCharacters
open TripleRun1ColumnAbel435
open PrincipalCell2Contract PrincipalCell2G4Actual
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 65536

theorem fullCellCap_exact : fullCellCap = (2450362575654515129778286550950352691549/1600000000000000000000000000000000000000000:ℚ) := by decide +kernel
theorem original_allowance_exact : originalBudget = (690713/4000000:ℚ) := by decide +kernel
def remainingAllowance : ℚ := originalBudget - fullCellCap
theorem remainingAllowance_exact : remainingAllowance = (273834837424345484870221713449049647308451/1600000000000000000000000000000000000000000:ℚ) := by decide +kernel
theorem remainingAllowance_pos : 0 < remainingAllowance := by decide +kernel

-- Explicit, kernel-checked consumer signatures: no unproved numerical hypothesis.
theorem expected_case {N : ℕ} (d : Bool)
    (hd : d = true ↔ 67 ∣ N) (hc : InCell (cell 2) N) :
    normalizedGroup N 4 ≤ (caseCap d:ℝ) := normalized_group_le_case d hd hc

theorem expected_actual {N q : ℕ} (hN : 0 < N)
    (ha : (346/8:ℝ) ≤ log (N:ℝ)) (hb : log (N:ℝ) ≤ 347/8)
    (hq : q ∈ ownedQ N 2 4) :
    actualColumn N 2 4 q ≤ (PrincipalCell2G4Column.columnUpper:ℝ)/(q:ℝ) :=
  actual_column_le hN ha hb hq

theorem expected_remaining {N : ℕ} (d : Bool)
    (hd : d = true ↔ 67 ∣ N) (hc : InCell (cell 2) N) :
    normalizedPrincipal N ≤ remainingActual N + (caseCap d:ℝ) :=
  normalized_principal_le_paid_remaining d hd hc

end
end PrincipalCell2API
