import Section4Integration.HighRange10OriginalRange
import Section4Integration.HighRange10Cell1974Final
set_option autoImplicit false
set_option Elab.async false
namespace Section4Integration.HighRange10
open Section4 Section4.Strategy
/-- The original indexed paper cell, not an altered auxiliary strategy. -/
theorem original_cell1974_indexed_ordinary (c : Cell) (hc : paperCells[1974]? = some c)
    {N : ℕ} (he : Even N) (hN : InCell c N) :
    (c.ordinary:ℝ)/valueScale ≤ ordinaryPrimeSum (quadraticCell c) N (paperZ c) (paperY c) /
      normalizingMass (quadraticCell c) N (paperZ c) := by
  have hcell : c = Cell1974.originalCell1974 :=
    Option.some.inj (hc.symm.trans Cell1974.original_cell_index)
  subst c
  exact Cell1974.original_cell1974_ordinary he hN
/-- An explicit elaboration-time type check with only the original hypotheses. -/
example (c : Cell) (hc : paperCells[1974]? = some c) {N : ℕ}
    (he : Even N) (hN : InCell c N) :
    (c.ordinary:ℝ)/valueScale ≤ ordinaryPrimeSum (quadraticCell c) N (paperZ c) (paperY c) /
      normalizingMass (quadraticCell c) N (paperZ c) :=
  original_cell1974_indexed_ordinary c hc he hN
/-- Exactly these two original indices; no replacement strategy or free fee premise. -/
theorem original_cells1968_1974_ordinary (i : ℕ) (hi : i = 1968 ∨ i = 1974)
    (c : Cell) (hc : paperCells[i]? = some c) {N : ℕ} (he : Even N) (hN : InCell c N) :
    (c.ordinary:ℝ)/valueScale ≤ ordinaryPrimeSum (quadraticCell c) N (paperZ c) (paperY c) /
      normalizingMass (quadraticCell c) N (paperZ c) := by
  rcases hi with rfl | rfl
  · exact original_cell1968_indexed_ordinary c hc he hN
  · exact original_cell1974_indexed_ordinary c hc he hN
example (i : ℕ) (hi : i = 1968 ∨ i = 1974) (c : Cell) (hc : paperCells[i]? = some c)
    {N : ℕ} (he : Even N) (hN : InCell c N) :
    (c.ordinary:ℝ)/valueScale ≤ ordinaryPrimeSum (quadraticCell c) N (paperZ c) (paperY c) /
      normalizingMass (quadraticCell c) N (paperZ c) :=
  original_cells1968_1974_ordinary i hi c hc he hN
end Section4Integration.HighRange10
