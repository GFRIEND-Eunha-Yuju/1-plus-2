import Section4.OrdinaryLowerFirstCell
import Section4Integration.RosserProductionFirstCell

/-! The exact ordinary_lower field of SourceAnalyticBounds restricted to the
first source paper cell. No numeric estimate is supplied as a premise. This is
one side of one cell only, not a triples bound or an all-cells theorem. -/
namespace Section4Integration.FirstCellOrdinarySource
open Section4 Section4.Strategy
open Section4Integration.RosserProductionFirstCell
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000

/-- The original source cell, weight, cutoffs, denominator and printed budget. -/
theorem firstCell_source_ordinary_lower (N : ℕ) (he : Even N)
    (hc : InCell firstCell N) :
    (firstCell.ordinary : ℝ) / valueScale ≤
      ordinaryPrimeSum (quadraticCell firstCell) N (paperZ firstCell) (paperY firstCell) /
        normalizingMass (quadraticCell firstCell) N (paperZ firstCell) := by
  obtain ⟨hlo, hhi⟩ := (firstCell_contains_iff N).mp hc
  rw [firstCell_quadratic, firstCell_z, firstCell_y]
  convert Section4.OrdinaryLowerFirstCell.firstCell_ordinary_lower_printed he hlo hhi
    using 1; norm_num [firstCell, valueScale]

end
end Section4Integration.FirstCellOrdinarySource
