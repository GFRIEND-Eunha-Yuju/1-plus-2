import PrincipalCell2G2Actual
import PrincipalCell2G3Actual
import PrincipalCell2G4Actual
namespace PrincipalCell2Continuation
noncomputable section
open Real Section4 Section4.Strategy
open Section4Integration.Run1CharacterParameters
open Section4Integration.Run1GroupedCharacters
open PrincipalCell2Contract
open scoped BigOperators Classical
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

def paidCap : ℚ := PrincipalCell2G2Actual.fullCellCap +
  PrincipalCell2G3Actual.fullCellCap + PrincipalCell2G4Actual.fullCellCap

def remainingAllowance : ℚ := originalBudget - paidCap

def remainingActual (N : ℕ) : ℝ := normalizedGroup N 0 + normalizedGroup N 1

theorem principal_split (N : ℕ) : normalizedPrincipal N =
    remainingActual N + normalizedGroup N 2 + normalizedGroup N 3 + normalizedGroup N 4 := by
  norm_num [normalizedPrincipal, remainingActual, normalizedGroup,
    Fin.sum_univ_succ, Fin.succ] <;> ring

theorem normalized_principal_le_unpaid_plus_paid {N : ℕ} (hc : InCell (cell 2) N) :
    normalizedPrincipal N ≤ remainingActual N + (paidCap:ℝ) := by
  rw [principal_split]
  have h2 := PrincipalCell2G2Actual.normalized_group_le hc
  have h3 := PrincipalCell2G3Actual.normalized_group_le hc
  have h4 := PrincipalCell2G4Actual.normalized_group_le hc
  simp only [paidCap, Rat.cast_add]
  linarith

theorem paidCap_exact : paidCap = (322052212450916619338183760258384228569661/8000000000000000000000000000000000000000000:ℚ) := by decide +kernel

theorem remainingAllowance_exact : remainingAllowance = (1059373787549083380661816239741615771430339/8000000000000000000000000000000000000000000:ℚ) := by decide +kernel

theorem remainingAllowance_pos : 0 < remainingAllowance := by decide +kernel
end
end PrincipalCell2Continuation
