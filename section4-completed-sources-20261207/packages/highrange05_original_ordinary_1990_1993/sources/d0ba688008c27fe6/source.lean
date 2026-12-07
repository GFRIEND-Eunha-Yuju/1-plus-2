import Section4Integration.HighRange05Cell1990Final
import Section4Integration.HighRange05Cell1991Final
import Section4Integration.HighRange05Cell1992Final
import Section4Integration.HighRange05Cell1993Final
set_option autoImplicit false
set_option Elab.async false
namespace Section4Integration.HighRange05
open Section4 Section4.Strategy
/-- Exactly the four original high-range ordinary obligations, at the original cutoffs. -/
theorem original_cells1990_1993_ordinary (i : ℕ) (hlo : 1990 ≤ i) (hhi : i ≤ 1993)
    (c : Cell) (hc : paperCells[i]? = some c) {N : ℕ} (he : Even N) (hN : InCell c N) :
    (c.ordinary:ℝ)/valueScale ≤ ordinaryPrimeSum (quadraticCell c) N (paperZ c) (paperY c) /
      normalizingMass (quadraticCell c) N (paperZ c) := by
  interval_cases i
  · have hcell : c = Cell1990.originalCell1990 :=
      Option.some.inj (hc.symm.trans Cell1990.original_cell_index)
    subst c
    exact Cell1990.original_cell1990_ordinary he hN
  · have hcell : c = Cell1991.originalCell1991 :=
      Option.some.inj (hc.symm.trans Cell1991.original_cell_index)
    subst c
    exact Cell1991.original_cell1991_ordinary he hN
  · have hcell : c = Cell1992.originalCell1992 :=
      Option.some.inj (hc.symm.trans Cell1992.original_cell_index)
    subst c
    exact Cell1992.original_cell1992_ordinary he hN
  · have hcell : c = Cell1993.originalCell1993 :=
      Option.some.inj (hc.symm.trans Cell1993.original_cell_index)
    subst c
    exact Cell1993.original_cell1993_ordinary he hN
end Section4Integration.HighRange05
