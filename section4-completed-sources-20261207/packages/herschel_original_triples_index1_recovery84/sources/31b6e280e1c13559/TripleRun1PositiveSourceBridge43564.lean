import TripleRun1CompletePrincipal435
import Section4Integration.Run1ActualJointReduction

/-!
Static source preparation, not a compiled or accepted certificate.

Connect the existing complete original-index1 principal producer directly to
its actual character bound and to the original positiveTripleSum inequality.
All three source identities are definitional. No numerical hypothesis is added.
The principal producer's independent acceptance must finish before this module
can be accepted. No frozen input or proof is replaced by this source.
-/
namespace Section4Integration.Run1PrincipalSource64
open Section4 Section4.Strategy
open Section4Integration.Run1CharacterParameters
open Section4Integration.Run1GroupedCharacters
open scoped BigOperators Classical
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000

/-- The two names denote the same original quadratic normalizing mass. -/
theorem sourceMass_eq (N : ℕ) :
    TripleRun1FiveGroupPrincipal435.sourceMass N =
      Run1MeanEulerNormalization.sourceMass N 1 := by
  rfl

/-- Both rational constants are literally the original principal allowance. -/
theorem principalAllowance_eq :
    TripleRun1CompletePrincipal435.principalAllowance =
      Run1ActualJointReduction.principalAllowance := by
  rfl

/-- The named consumer uses the producer's actual five groups, not a proxy. -/
theorem normalizedPrincipal_eq (N : ℕ) :
    Run1ActualJointReduction.normalizedPrincipal N =
      (Real.log (N : ℝ) / TripleRun1FiveGroupPrincipal435.sourceMass N) *
        (∑ j : Fin 5, groupPrincipal N 1 j) := by
  unfold Run1ActualJointReduction.normalizedPrincipal
  rw [sourceMass_eq]

/-- Discharge the existing consumer's principal premise using the producer. -/
theorem normalizedPrincipal_le {N : ℕ} (hc : InCell (cell 1) N) :
    Run1ActualJointReduction.normalizedPrincipal N ≤
      (Run1ActualJointReduction.principalAllowance : ℝ) := by
  rw [normalizedPrincipal_eq, ← principalAllowance_eq]
  exact TripleRun1CompletePrincipal435.normalized_principal_le hc

/-- Same mass, same source index, actual character kernel, exact joint budget. -/
theorem actual_principal_characters_le_joint {N : ℕ}
    (hc : InCell (cell 1) N) :
    (Real.log (N : ℝ) / Run1MeanEulerNormalization.sourceMass N 1) *
        (∑ j : Fin 5, groupPrincipal N 1 j) +
      (Real.log (N : ℝ) / Run1MeanEulerNormalization.sourceMass N 1) *
        (∑ j : Fin 5, ‖groupNonprincipal N 1 j‖) ≤
      (jointAllowance 1 : ℝ) := by
  have hp := normalizedPrincipal_le hc
  have hch := Run1ActualJointReduction.actual_characters_le hc
  have hb : (Run1ActualJointReduction.principalAllowance : ℝ) +
      (Run1ActualJointReduction.characterCap : ℝ) = (jointAllowance 1 : ℝ) := by
    exact_mod_cast Run1ActualJointReduction.budget_exact
  change (Real.log (N : ℝ) / Run1MeanEulerNormalization.sourceMass N 1) *
    (∑ j : Fin 5, groupPrincipal N 1 j) ≤ _ at hp
  exact (add_le_add hp hch).trans_eq hb

/-- Original positiveTripleSum and original cutoffs; the endpoint is still paid.
This is direct composition, not a call with an unproved principal premise. -/
theorem triples_upper {N : ℕ} (hc : InCell (cell 1) N) :
    positiveTripleSum (quadraticCell (cell 1)) N (paperZ (cell 1)) (paperY (cell 1)) /
      normalizingMass (quadraticCell (cell 1)) N (paperZ (cell 1)) ≤
        ((cell 1).principal : ℝ) / valueScale +
        ((cell 1).character : ℝ) / valueScale +
        ((cell 1).endpoint : ℝ) / valueScale := by
  have hs := Run1SourceNormalization.actual_normalized_le_endpoint_principal_characters
    (1 : Fin 16) hc
  have hj := actual_principal_characters_le_joint hc
  rw [jointAllowance_eq] at hj
  change positiveTripleSum (quadraticCell (cell 1)) N
    (paperZ (cell 1)) (paperY (cell 1)) /
    Run1MeanEulerNormalization.sourceMass N 1 ≤ _
  linarith only [hs, hj]

/-- The unnormalized original sum follows from positivity of that same mass. -/
theorem positiveTripleSum_le {N : ℕ} (hc : InCell (cell 1) N) :
    positiveTripleSum (quadraticCell (cell 1)) N (paperZ (cell 1)) (paperY (cell 1)) ≤
      (((cell 1).principal : ℝ) / valueScale +
        ((cell 1).character : ℝ) / valueScale +
        ((cell 1).endpoint : ℝ) / valueScale) *
      normalizingMass (quadraticCell (cell 1)) N (paperZ (cell 1)) := by
  have hm : 0 < normalizingMass (quadraticCell (cell 1)) N (paperZ (cell 1)) :=
    Run1SourceNormalization.source_mass_pos (1 : Fin 16) hc
  exact (div_le_iff₀ hm).mp (triples_upper hc)

end
end Section4Integration.Run1PrincipalSource64
