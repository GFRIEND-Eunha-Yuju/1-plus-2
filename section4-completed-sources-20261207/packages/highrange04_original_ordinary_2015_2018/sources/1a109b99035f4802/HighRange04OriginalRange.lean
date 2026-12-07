import Section4Integration.HighRange04Cell2015Final
import Section4Integration.HighRange04Cell2016Final
import Section4Integration.HighRange04Cell2017Final
import Section4Integration.HighRange04Cell2018Final
set_option autoImplicit false
set_option Elab.async false
namespace Section4Integration.HighRange04
open Section4 Section4.Strategy
/-- Exactly the four original last-cell ordinary obligations, at the original cutoffs. -/
theorem original_cells2015_2018_ordinary (i : ℕ) (hlo : 2015 ≤ i) (hhi : i ≤ 2018)
    (c : Cell) (hc : paperCells[i]? = some c) {N : ℕ} (he : Even N) (hN : InCell c N) :
    (c.ordinary:ℝ)/valueScale ≤ ordinaryPrimeSum (quadraticCell c) N (paperZ c) (paperY c) /
      normalizingMass (quadraticCell c) N (paperZ c) := by
  interval_cases i
  · have hcell : c = Cell2015.originalCell2015 :=
      Option.some.inj (hc.symm.trans Cell2015.original_cell_index)
    subst c
    exact Cell2015.original_cell2015_ordinary he hN
  · have hcell : c = Cell2016.originalCell2016 :=
      Option.some.inj (hc.symm.trans Cell2016.original_cell_index)
    subst c
    exact Cell2016.original_cell2016_ordinary he hN
  · have hcell : c = Cell2017.originalCell2017 :=
      Option.some.inj (hc.symm.trans Cell2017.original_cell_index)
    subst c
    exact Cell2017.original_cell2017_ordinary he hN
  · have hcell : c = Cell2018.originalCell2018 :=
      Option.some.inj (hc.symm.trans Cell2018.original_cell_index)
    subst c
    exact Cell2018.original_cell2018_ordinary he hN
end Section4Integration.HighRange04
