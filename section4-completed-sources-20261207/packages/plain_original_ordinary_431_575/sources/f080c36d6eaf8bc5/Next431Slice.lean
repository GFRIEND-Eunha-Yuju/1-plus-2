import Section4.Next431Source49
import Section4.Next431Source50
import Section4.Next431Source51
import Section4.Next431Source52
import Section4.Next431Source53
import Section4.Next431Source54
import Section4.Next431Source55
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
namespace Section4.Next431Slice
open scoped BigOperators Classical
open OrdinaryLowerParametric OrdinaryLowerNumerical
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section
open Strategy
def newCells : List Cell := Next431Source49.newCells ++ Next431Source50.newCells ++ Next431Source51.newCells ++ Next431Source52.newCells ++ Next431Source53.newCells ++ Next431Source54.newCells ++ Next431Source55.newCells
theorem new_cells_exact : newCells = (paperCells.drop 431).take 145 := by decide +kernel
theorem new_cells_length : newCells.length = 145 := by decide +kernel
/-- The complete original source slice, with no free analytical or numeric budget. -/
theorem paper_slice_ordinary_lower (c : Cell)
    (hc : c ∈ (paperCells.drop 431).take 145)
    (N : ℕ) (he : Even N) (hcell : InCell c N) :
    (c.ordinary : ℝ)/valueScale ≤
      ordinaryPrimeSum (quadraticCell c) N (paperZ c) (paperY c) /
        normalizingMass (quadraticCell c) N (paperZ c) := by
  have hx : c ∈ newCells := by simpa only [new_cells_exact] using hc
  simp only [newCells, List.mem_append, or_assoc] at hx
  rcases hx with h49 | h50 | h51 | h52 | h53 | h54 | h55
  · exact Next431Source49.cells_ordinary_lower c h49 N he hcell
  · exact Next431Source50.cells_ordinary_lower c h50 N he hcell
  · exact Next431Source51.cells_ordinary_lower c h51 N he hcell
  · exact Next431Source52.cells_ordinary_lower c h52 N he hcell
  · exact Next431Source53.cells_ordinary_lower c h53 N he hcell
  · exact Next431Source54.cells_ordinary_lower c h54 N he hcell
  · exact Next431Source55.cells_ordinary_lower c h55 N he hcell
end
end Section4.Next431Slice
