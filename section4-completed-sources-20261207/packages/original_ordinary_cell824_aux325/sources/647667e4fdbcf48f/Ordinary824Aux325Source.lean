import Section4.Ordinary824Aux325Sifted
import Section4.Next824Sqrt61
import Section4.Next824Middle61
import Section4.Next824Corrections61
import Section4.Next785Bridge
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
namespace Section4.Ordinary824Aux325Source
open scoped BigOperators Classical
open OrdinaryLowerParametric OrdinaryLowerNumerical
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section
open Strategy Next785Bridge

/-- Original six fields at index824, including the original ordinary target. -/
def originalCell : Cell := ⟨20976,20984,192044722,181936277,2081864,1⟩
def newCells : List Cell := [originalCell]

theorem new_cells_exact : newCells = (paperCells.drop 824).take 1 := by decide +kernel

theorem original_cell_band :
    InBand originalCell 61 224 20976 20984 320 320 192044722 := by
  unfold InBand lowerK originalCell
  decide +kernel

/-- The original824 ratio, using the independent internal325 sifted witness. -/
theorem ratio_lower (N : ℕ) (he : Even N)
    (hlo : (1311:ℝ)/16 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (2623/32)) :
    (192044722:ℝ)/1000000000 <
      ordinaryPrimeSum true N (Real.exp (61/8)) (Real.exp (224/8)) /
        normalizingMass true N (Real.exp (61/8)) := by
  have hN := positive_N N (by linarith)
  have hm := normalizingMass_pos true hN (Real.exp (61/8))
  have hs := Next824Sqrt61.sqrt_lower hlo
  have hl := Ordinary824Aux325Sifted.normalized_sifted_lower N (by linarith) (by linarith) hs
  have hb := div_le_div_of_nonneg_right
    (ordinaryPrimeSum_ge_raw_sub_deletion true hN he (Real.exp (61/8)) (Real.exp (224/8))) hm.le
  rw [sub_div,rawScore_eq_siftedA true he,sub_div,sub_div] at hb
  have hmid := (Next361MiddleWindows.source_middle_le_window 61 224 hN).trans
    (Next824Middle61.original_cell_middle hlo hhi)
  have hc := Next824Corrections61.all_square_deletion_lt he (by linarith) hhi
  rw [add_div] at hc
  change (∑ q ∈ ChenSections.LowerCounting.sievePrimes N (Real.exp (61/8))
      (fun q => (q:ℝ) ≤ Real.exp (224/8)), siftedA true N (Real.exp (61/8)) q) / 2 /
      normalizingMass true N (Real.exp (61/8)) ≤ _ at hmid
  change (∑ q ∈ ChenSections.LowerCounting.sievePrimes N (Real.exp (61/8)) (fun _ => True),
      siftedA true N (Real.exp (61/8)) (q*q)) / normalizingMass true N (Real.exp (61/8)) +
      deletionLoss true N / normalizingMass true N (Real.exp (61/8)) <
        ((1493977:ℝ)/500000000) at hc
  norm_num only [one_div] at hc
  linarith

/-- hbound retains original k=320; its result has no dependency on that binder. -/
theorem original_hbound (N k : ℕ) (_hk : 320 ≤ k ∧ k ≤ 320) (he : Even N)
    (hlo : (20976:ℝ)/256 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (2623/32)) :
    (192044722:ℝ)/1000000000 <
      ordinaryPrimeSum true N (Real.exp (61/8)) (Real.exp (224/8)) /
        normalizingMass true N (Real.exp (61/8)) := by
  exact ratio_lower N he (by norm_num at hlo ⊢; exact hlo) hhi

/-- Original theorem shape; no free numeric, analytic, or altered-cell premise. -/
theorem original_ordinary_lower (N : ℕ) (he : Even N) (hcell : InCell originalCell N) :
    (originalCell.ordinary:ℝ)/valueScale ≤
      ordinaryPrimeSum (quadraticCell originalCell) N (paperZ originalCell) (paperY originalCell) /
        normalizingMass (quadraticCell originalCell) N (paperZ originalCell) := by
  exact source_of_interval originalCell 61 224 20976 20984 320 320 192044722
    (2623/32) (by norm_num) original_cell_band original_hbound N he hcell

theorem paper_slice_ordinary_lower (c : Cell) (hc : c ∈ (paperCells.drop 824).take 1)
    (N : ℕ) (he : Even N) (hcell : InCell c N) :
    (c.ordinary:ℝ)/valueScale ≤
      ordinaryPrimeSum (quadraticCell c) N (paperZ c) (paperY c) /
        normalizingMass (quadraticCell c) N (paperZ c) := by
  have hx : c ∈ newCells := by simpa only [new_cells_exact] using hc
  have hEq : c = originalCell := by simpa only [newCells, List.mem_singleton] using hx
  subst c
  exact original_ordinary_lower N he hcell
end
end Section4.Ordinary824Aux325Source
