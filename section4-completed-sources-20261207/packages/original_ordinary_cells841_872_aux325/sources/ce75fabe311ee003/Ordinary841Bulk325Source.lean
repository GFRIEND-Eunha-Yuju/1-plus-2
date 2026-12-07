import Section4.Ordinary841BulkSourceZ62G01
import Section4.Ordinary841BulkSourceZ62G02
import Section4.Ordinary841BulkSourceZ63G03
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 64000000
set_option maxRecDepth 65536
namespace Section4.Ordinary841Bulk325Source
open scoped BigOperators Classical
open OrdinaryLowerParametric OrdinaryLowerNumerical
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section
open Strategy

def newCells : List Cell := [Ordinary841BulkSourceZ62G01.originalCell_841,Ordinary841BulkSourceZ62G01.originalCell_842,Ordinary841BulkSourceZ62G01.originalCell_843,Ordinary841BulkSourceZ62G01.originalCell_844,Ordinary841BulkSourceZ62G01.originalCell_845,Ordinary841BulkSourceZ62G01.originalCell_846,Ordinary841BulkSourceZ62G01.originalCell_847,Ordinary841BulkSourceZ62G01.originalCell_848,Ordinary841BulkSourceZ62G01.originalCell_849,Ordinary841BulkSourceZ62G01.originalCell_850,Ordinary841BulkSourceZ62G01.originalCell_851,Ordinary841BulkSourceZ62G01.originalCell_852,Ordinary841BulkSourceZ62G01.originalCell_853,Ordinary841BulkSourceZ62G01.originalCell_854,Ordinary841BulkSourceZ62G02.originalCell_855,Ordinary841BulkSourceZ62G02.originalCell_856,Ordinary841BulkSourceZ62G02.originalCell_857,Ordinary841BulkSourceZ62G02.originalCell_858,Ordinary841BulkSourceZ62G02.originalCell_859,Ordinary841BulkSourceZ62G02.originalCell_860,Ordinary841BulkSourceZ62G02.originalCell_861,Ordinary841BulkSourceZ62G02.originalCell_862,Ordinary841BulkSourceZ63G03.originalCell_863,Ordinary841BulkSourceZ63G03.originalCell_864,Ordinary841BulkSourceZ63G03.originalCell_865,Ordinary841BulkSourceZ63G03.originalCell_866,Ordinary841BulkSourceZ63G03.originalCell_867,Ordinary841BulkSourceZ63G03.originalCell_868,Ordinary841BulkSourceZ63G03.originalCell_869,Ordinary841BulkSourceZ63G03.originalCell_870,Ordinary841BulkSourceZ63G03.originalCell_871,Ordinary841BulkSourceZ63G03.originalCell_872]
theorem new_cells_exact : newCells = (paperCells.drop 841).take 32 := by decide +kernel

theorem paper_slice_ordinary_lower (c : Cell) (hc : c ∈ (paperCells.drop 841).take 32)
    (N : ℕ) (he : Even N) (hcell : InCell c N) :
    (c.ordinary:ℝ)/valueScale ≤ ordinaryPrimeSum (quadraticCell c) N (paperZ c) (paperY c) /
      normalizingMass (quadraticCell c) N (paperZ c) := by
  have hx : c ∈ newCells := by simpa only [new_cells_exact] using hc
  simp only [newCells, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with h841 | h842 | h843 | h844 | h845 | h846 | h847 | h848 | h849 | h850 | h851 | h852 | h853 | h854 | h855 | h856 | h857 | h858 | h859 | h860 | h861 | h862 | h863 | h864 | h865 | h866 | h867 | h868 | h869 | h870 | h871 | h872
  · subst c
    exact Ordinary841BulkSourceZ62G01.original_ordinary_lower_841 N he hcell
  · subst c
    exact Ordinary841BulkSourceZ62G01.original_ordinary_lower_842 N he hcell
  · subst c
    exact Ordinary841BulkSourceZ62G01.original_ordinary_lower_843 N he hcell
  · subst c
    exact Ordinary841BulkSourceZ62G01.original_ordinary_lower_844 N he hcell
  · subst c
    exact Ordinary841BulkSourceZ62G01.original_ordinary_lower_845 N he hcell
  · subst c
    exact Ordinary841BulkSourceZ62G01.original_ordinary_lower_846 N he hcell
  · subst c
    exact Ordinary841BulkSourceZ62G01.original_ordinary_lower_847 N he hcell
  · subst c
    exact Ordinary841BulkSourceZ62G01.original_ordinary_lower_848 N he hcell
  · subst c
    exact Ordinary841BulkSourceZ62G01.original_ordinary_lower_849 N he hcell
  · subst c
    exact Ordinary841BulkSourceZ62G01.original_ordinary_lower_850 N he hcell
  · subst c
    exact Ordinary841BulkSourceZ62G01.original_ordinary_lower_851 N he hcell
  · subst c
    exact Ordinary841BulkSourceZ62G01.original_ordinary_lower_852 N he hcell
  · subst c
    exact Ordinary841BulkSourceZ62G01.original_ordinary_lower_853 N he hcell
  · subst c
    exact Ordinary841BulkSourceZ62G01.original_ordinary_lower_854 N he hcell
  · subst c
    exact Ordinary841BulkSourceZ62G02.original_ordinary_lower_855 N he hcell
  · subst c
    exact Ordinary841BulkSourceZ62G02.original_ordinary_lower_856 N he hcell
  · subst c
    exact Ordinary841BulkSourceZ62G02.original_ordinary_lower_857 N he hcell
  · subst c
    exact Ordinary841BulkSourceZ62G02.original_ordinary_lower_858 N he hcell
  · subst c
    exact Ordinary841BulkSourceZ62G02.original_ordinary_lower_859 N he hcell
  · subst c
    exact Ordinary841BulkSourceZ62G02.original_ordinary_lower_860 N he hcell
  · subst c
    exact Ordinary841BulkSourceZ62G02.original_ordinary_lower_861 N he hcell
  · subst c
    exact Ordinary841BulkSourceZ62G02.original_ordinary_lower_862 N he hcell
  · subst c
    exact Ordinary841BulkSourceZ63G03.original_ordinary_lower_863 N he hcell
  · subst c
    exact Ordinary841BulkSourceZ63G03.original_ordinary_lower_864 N he hcell
  · subst c
    exact Ordinary841BulkSourceZ63G03.original_ordinary_lower_865 N he hcell
  · subst c
    exact Ordinary841BulkSourceZ63G03.original_ordinary_lower_866 N he hcell
  · subst c
    exact Ordinary841BulkSourceZ63G03.original_ordinary_lower_867 N he hcell
  · subst c
    exact Ordinary841BulkSourceZ63G03.original_ordinary_lower_868 N he hcell
  · subst c
    exact Ordinary841BulkSourceZ63G03.original_ordinary_lower_869 N he hcell
  · subst c
    exact Ordinary841BulkSourceZ63G03.original_ordinary_lower_870 N he hcell
  · subst c
    exact Ordinary841BulkSourceZ63G03.original_ordinary_lower_871 N he hcell
  · subst c
    exact Ordinary841BulkSourceZ63G03.original_ordinary_lower_872 N he hcell

end
end Section4.Ordinary841Bulk325Source
