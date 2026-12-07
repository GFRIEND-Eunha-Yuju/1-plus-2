import Section4Integration.Ordinary1969Final
set_option autoImplicit false
set_option Elab.async false
namespace Section4Integration.Ordinary1969
open Section4 Section4.Strategy
/-- The original indexed paper cell, not an altered auxiliary strategy. -/
theorem original_cell1969_indexed_ordinary (c : Cell) (hc : paperCells[1969]? = some c)
    {N : ℕ} (he : Even N) (hN : InCell c N) :
    (c.ordinary:ℝ)/valueScale ≤ ordinaryPrimeSum (quadraticCell c) N (paperZ c) (paperY c) /
      normalizingMass (quadraticCell c) N (paperZ c) := by
  have hcell : c = Cell1969.originalCell1969 :=
    Option.some.inj (hc.symm.trans Cell1969.original_cell_index)
  subst c
  exact Cell1969.original_cell1969_ordinary he hN
/-- An explicit elaboration-time type check with only the original hypotheses. -/
example (c : Cell) (hc : paperCells[1969]? = some c) {N : ℕ}
    (he : Even N) (hN : InCell c N) :
    (c.ordinary:ℝ)/valueScale ≤ ordinaryPrimeSum (quadraticCell c) N (paperZ c) (paperY c) /
      normalizingMass (quadraticCell c) N (paperZ c) :=
  original_cell1969_indexed_ordinary c hc he hN
end Section4Integration.Ordinary1969
