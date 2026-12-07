import Section4Integration.HighRange03Cell1994Final
import Section4Integration.HighRange03Cell1995Final
import Section4Integration.HighRange03Cell1996Final
import Section4Integration.HighRange03Cell1997Final
import Section4Integration.HighRange03Cell1998Final
import Section4Integration.HighRange03Cell1999Final
import Section4Integration.HighRange03Cell2000Final
import Section4Integration.HighRange03Cell2001Final
import Section4Integration.HighRange03Cell2002Final
import Section4Integration.HighRange03Cell2003Final
import Section4Integration.HighRange03Cell2004Final
import Section4Integration.HighRange03Cell2005Final
import Section4Integration.HighRange03Cell2006Final
import Section4Integration.HighRange03Cell2007Final
import Section4Integration.HighRange03Cell2008Final
import Section4Integration.HighRange03Cell2009Final
import Section4Integration.HighRange03Cell2010Final
import Section4Integration.HighRange01OriginalRange
set_option autoImplicit false
set_option Elab.async false
namespace Section4Integration.HighRange03
open Section4 Section4.Strategy
/-- Original indexed ordinary obligations; previous accepted cells are used without alteration. -/
theorem original_cells1994_2014_ordinary (i : ℕ) (hlo : 1994 ≤ i) (hhi : i ≤ 2014)
    (c : Cell) (hc : paperCells[i]? = some c) {N : ℕ} (he : Even N) (hN : InCell c N) :
    (c.ordinary:ℝ)/valueScale ≤ ordinaryPrimeSum (quadraticCell c) N (paperZ c) (paperY c) /
      normalizingMass (quadraticCell c) N (paperZ c) := by
  by_cases hu : 2011 ≤ i
  · exact Section4Integration.HighRange01.original_cells2011_2014_ordinary i hu hhi c hc he hN
  have hd : i ≤ 2010 := by omega
  interval_cases i
  · have hcell : c = Cell1994.originalCell1994 :=
      Option.some.inj (hc.symm.trans Cell1994.original_cell_index)
    subst c
    exact Cell1994.original_cell1994_ordinary he hN
  · have hcell : c = Cell1995.originalCell1995 :=
      Option.some.inj (hc.symm.trans Cell1995.original_cell_index)
    subst c
    exact Cell1995.original_cell1995_ordinary he hN
  · have hcell : c = Cell1996.originalCell1996 :=
      Option.some.inj (hc.symm.trans Cell1996.original_cell_index)
    subst c
    exact Cell1996.original_cell1996_ordinary he hN
  · have hcell : c = Cell1997.originalCell1997 :=
      Option.some.inj (hc.symm.trans Cell1997.original_cell_index)
    subst c
    exact Cell1997.original_cell1997_ordinary he hN
  · have hcell : c = Cell1998.originalCell1998 :=
      Option.some.inj (hc.symm.trans Cell1998.original_cell_index)
    subst c
    exact Cell1998.original_cell1998_ordinary he hN
  · have hcell : c = Cell1999.originalCell1999 :=
      Option.some.inj (hc.symm.trans Cell1999.original_cell_index)
    subst c
    exact Cell1999.original_cell1999_ordinary he hN
  · have hcell : c = Cell2000.originalCell2000 :=
      Option.some.inj (hc.symm.trans Cell2000.original_cell_index)
    subst c
    exact Cell2000.original_cell2000_ordinary he hN
  · have hcell : c = Cell2001.originalCell2001 :=
      Option.some.inj (hc.symm.trans Cell2001.original_cell_index)
    subst c
    exact Cell2001.original_cell2001_ordinary he hN
  · have hcell : c = Cell2002.originalCell2002 :=
      Option.some.inj (hc.symm.trans Cell2002.original_cell_index)
    subst c
    exact Cell2002.original_cell2002_ordinary he hN
  · have hcell : c = Cell2003.originalCell2003 :=
      Option.some.inj (hc.symm.trans Cell2003.original_cell_index)
    subst c
    exact Cell2003.original_cell2003_ordinary he hN
  · have hcell : c = Cell2004.originalCell2004 :=
      Option.some.inj (hc.symm.trans Cell2004.original_cell_index)
    subst c
    exact Cell2004.original_cell2004_ordinary he hN
  · have hcell : c = Cell2005.originalCell2005 :=
      Option.some.inj (hc.symm.trans Cell2005.original_cell_index)
    subst c
    exact Cell2005.original_cell2005_ordinary he hN
  · have hcell : c = Cell2006.originalCell2006 :=
      Option.some.inj (hc.symm.trans Cell2006.original_cell_index)
    subst c
    exact Cell2006.original_cell2006_ordinary he hN
  · have hcell : c = Cell2007.originalCell2007 :=
      Option.some.inj (hc.symm.trans Cell2007.original_cell_index)
    subst c
    exact Cell2007.original_cell2007_ordinary he hN
  · have hcell : c = Cell2008.originalCell2008 :=
      Option.some.inj (hc.symm.trans Cell2008.original_cell_index)
    subst c
    exact Cell2008.original_cell2008_ordinary he hN
  · have hcell : c = Cell2009.originalCell2009 :=
      Option.some.inj (hc.symm.trans Cell2009.original_cell_index)
    subst c
    exact Cell2009.original_cell2009_ordinary he hN
  · have hcell : c = Cell2010.originalCell2010 :=
      Option.some.inj (hc.symm.trans Cell2010.original_cell_index)
    subst c
    exact Cell2010.original_cell2010_ordinary he hN
end Section4Integration.HighRange03
