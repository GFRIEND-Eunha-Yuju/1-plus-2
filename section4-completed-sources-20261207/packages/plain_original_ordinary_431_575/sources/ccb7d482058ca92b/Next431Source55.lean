import Section4.Next431Bridge
import Section4.Next431Bands55P1
import Section4.Next431Bands55P2
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
namespace Section4.Next431Source55
open scoped BigOperators Classical
open OrdinaryLowerParametric OrdinaryLowerNumerical
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section
open Strategy Next431Bridge
def InDomain (c : Cell) : Prop :=
  InBand c 55 200 18752 19072 286 286 194118498 ∨
  InBand c 55 201 18816 19072 287 287 192480200 ∨
  InBand c 55 202 18880 19072 288 288 190789814 ∨
  InBand c 55 203 18944 19072 289 289 189084650

theorem source_ordinary_lower (c : Cell) (hc : InDomain c)
    (N : ℕ) (he : Even N) (hcell : InCell c N) :
    (c.ordinary : ℝ)/valueScale ≤
      ordinaryPrimeSum (quadraticCell c) N (paperZ c) (paperY c) /
        normalizingMass (quadraticCell c) N (paperZ c) := by
  rcases hc with h0 | h1 | h2 | h3
  · exact source_of_interval c 55 200 18752 19072 286 286 194118498 (149/2) (by norm_num) h0 Next431Bands55P1.band_572_572 N he hcell
  · exact source_of_interval c 55 201 18816 19072 287 287 192480200 (149/2) (by norm_num) h1 Next431Bands55P1.band_573_573 N he hcell
  · exact source_of_interval c 55 202 18880 19072 288 288 190789814 (149/2) (by norm_num) h2 Next431Bands55P2.band_574_574 N he hcell
  · exact source_of_interval c 55 203 18944 19072 289 289 189084650 (149/2) (by norm_num) h3 Next431Bands55P2.band_575_575 N he hcell

def newCells : List Cell := [
  ⟨18752, 18816, 193958138, 186225064, 6826947, 1⟩,
  ⟨18816, 18880, 192322014, 184723135, 6517782, 1⟩,
  ⟨18880, 18944, 190690375, 182674548, 6593663, 1⟩,
  ⟨18944, 19008, 189062743, 181204548, 6305000, 1⟩]

theorem new_cells_lower_selectors : newCells.map lowerK = [286, 287, 288, 289] := by decide +kernel
theorem new_cells_in_domain : ∀ c ∈ newCells, InDomain c := by
  simp only [newCells, List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, (by intro x hx; cases hx)⟩
  · exact (Or.inl (by unfold InBand lowerK; decide +kernel))
  · exact (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel)))
  · exact (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel))))
  · exact (Or.inr (Or.inr (Or.inr (by unfold InBand lowerK; decide +kernel))))
theorem cells_ordinary_lower (c : Cell) (hc : c ∈ newCells)
    (N : ℕ) (he : Even N) (hcell : InCell c N) :
    (c.ordinary : ℝ)/valueScale ≤
      ordinaryPrimeSum (quadraticCell c) N (paperZ c) (paperY c) /
        normalizingMass (quadraticCell c) N (paperZ c) :=
  source_ordinary_lower c (new_cells_in_domain c hc) N he hcell
end
end Section4.Next431Source55
