import Section4Integration.HighRange10Cell1968Final
set_option autoImplicit false
set_option Elab.async false
namespace Section4Integration.HighRange10
open Section4 Section4.Strategy
/-- The original indexed paper cell, not an altered auxiliary strategy. -/
theorem original_cell1968_indexed_ordinary (c : Cell) (hc : paperCells[1968]? = some c)
    {N : ℕ} (he : Even N) (hN : InCell c N) :
    (c.ordinary:ℝ)/valueScale ≤ ordinaryPrimeSum (quadraticCell c) N (paperZ c) (paperY c) /
      normalizingMass (quadraticCell c) N (paperZ c) := by
  have hcell : c = Cell1968.originalCell1968 :=
    Option.some.inj (hc.symm.trans Cell1968.original_cell_index)
  subst c
  exact Cell1968.original_cell1968_ordinary he hN
/-- An explicit elaboration-time type check with only the original hypotheses. -/
example (c : Cell) (hc : paperCells[1968]? = some c) {N : ℕ}
    (he : Even N) (hN : InCell c N) :
    (c.ordinary:ℝ)/valueScale ≤ ordinaryPrimeSum (quadraticCell c) N (paperZ c) (paperY c) /
      normalizingMass (quadraticCell c) N (paperZ c) :=
  original_cell1968_indexed_ordinary c hc he hN
end Section4Integration.HighRange10
