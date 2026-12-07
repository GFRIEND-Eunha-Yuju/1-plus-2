import Section4Integration.FirstCellCharacterCover
import Section4Integration.FirstCellPrime67Sharp

/-! A conditional reduction, not an analytic certificate.  The frozen character
cover supplies its actual term on the same original window as the principal
estimate.  The only remaining premise is the stated sharp-principal family.
No numerical budget or source object is changed. -/
namespace Section4Integration.FirstCellPrincipalWindowReduction
open Section4 Section4.Strategy RosserProductionFirstCell
open FirstCellPrime67Sharp FirstCellTripleNormalized FirstCellCharacterCover
noncomputable section
set_option autoImplicit false
set_option Elab.async false

/-- The actual outstanding principal estimates, on the original closed windows.
This is a proposition definition, not an inhabitant or an added axiom. -/
def PrincipalWindows : Prop :=
  ∀ d : Fin 16, ∀ N : ℕ, 0 < N →
    TripleSubcells435.cellLeft d.val ≤ Real.log (N : ℝ) →
    Real.log (N : ℝ) ≤ TripleSubcells435.cellRight d.val →
    sharpPrincipal N ≤ (principalAllowance d : ℝ)

/-- A table of rigorous upper bounds may discharge PrincipalWindows only after
both its actual-object estimates and its exact rational allowances are proved. -/
theorem principalWindows_of_certificates (P : Fin 16 → ℚ)
    (hp : ∀ d : Fin 16, ∀ N : ℕ, 0 < N →
      TripleSubcells435.cellLeft d.val ≤ Real.log (N : ℝ) →
      Real.log (N : ℝ) ≤ TripleSubcells435.cellRight d.val →
      sharpPrincipal N ≤ (P d : ℝ))
    (hbudget : ∀ d, P d ≤ principalAllowance d) : PrincipalWindows := by
  intro d N hN hl hu
  exact (hp d N hN hl hu).trans (by exact_mod_cast hbudget d)

/-- Real-interval coverage, not rational sampling.  The character side has no
remaining caller-supplied estimate.  The principal premise remains explicit. -/
theorem actual_joint_upper (hp : PrincipalWindows) {N : ℕ}
    (hc : InCell firstCell N) :
    sharpPrincipal N + normalizedCharacters N ≤ (178072971 : ℝ) / 1000000000 := by
  obtain ⟨d, hl, hu, hch⟩ := firstCell_covered_and_bounded hc
  have halloc : (principalAllowance d : ℝ) + (characterUpper d : ℝ) =
      (178072971 : ℝ) / 1000000000 := by
    simp only [principalAllowance, Rat.cast_sub]
    norm_num
  exact (add_le_add (hp d N (firstCell_pos hc) hl hu) hch).trans halloc.le

/-- Original first-cell triple sum and original printed total, conditional only
on PrincipalWindows.  This does not construct SourceAnalyticBounds. -/
theorem actual_normalized_triples_upper (hp : PrincipalWindows) {N : ℕ}
    (hc : InCell firstCell N) :
    positiveTripleSum (quadraticCell firstCell) N (paperZ firstCell) (paperY firstCell) /
      normalizingMass (quadraticCell firstCell) N (paperZ firstCell) ≤
        (firstCell.principal : ℝ) / valueScale +
        (firstCell.character : ℝ) / valueScale + (firstCell.endpoint : ℝ) / valueScale :=
  firstCell_upper_of_sharp_joint_estimate hc (actual_joint_upper hp hc)

end
end Section4Integration.FirstCellPrincipalWindowReduction
