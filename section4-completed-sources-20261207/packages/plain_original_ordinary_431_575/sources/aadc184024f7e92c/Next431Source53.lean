import Section4.Next431Bridge
import Section4.Next431Bands53P1
import Section4.Next431Bands53P2
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
namespace Section4.Next431Source53
open scoped BigOperators Classical
open OrdinaryLowerParametric OrdinaryLowerNumerical
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section
open Strategy Next431Bridge
def InDomain (c : Cell) : Prop :=
  InBand c 53 193 18064 18400 276 276 192978440 ∨
  InBand c 53 194 18112 18400 276 276 190493897 ∨
  InBand c 53 194 18160 18400 277 277 193402825 ∨
  InBand c 53 195 18208 18400 278 278 190155853 ∨
  InBand c 53 195 18256 18400 278 278 193395371 ∨
  InBand c 53 196 18304 18400 279 279 190908858 ∨
  InBand c 53 196 18352 18400 280 280 193671328

theorem source_ordinary_lower (c : Cell) (hc : InDomain c)
    (N : ℕ) (he : Even N) (hcell : InCell c N) :
    (c.ordinary : ℝ)/valueScale ≤
      ordinaryPrimeSum (quadraticCell c) N (paperZ c) (paperY c) /
        normalizingMass (quadraticCell c) N (paperZ c) := by
  rcases hc with h0 | h1 | h2 | h3 | h4 | h5 | h6
  · exact source_of_interval c 53 193 18064 18400 276 276 192978440 (575/8) (by norm_num) h0 Next431Bands53P1.band_558_558 N he hcell
  · exact source_of_interval c 53 194 18112 18400 276 276 190493897 (575/8) (by norm_num) h1 Next431Bands53P1.band_559_559 N he hcell
  · exact source_of_interval c 53 194 18160 18400 277 277 193402825 (575/8) (by norm_num) h2 Next431Bands53P1.band_560_560 N he hcell
  · exact source_of_interval c 53 195 18208 18400 278 278 190155853 (575/8) (by norm_num) h3 Next431Bands53P2.band_561_561 N he hcell
  · exact source_of_interval c 53 195 18256 18400 278 278 193395371 (575/8) (by norm_num) h4 Next431Bands53P2.band_562_562 N he hcell
  · exact source_of_interval c 53 196 18304 18400 279 279 190908858 (575/8) (by norm_num) h5 Next431Bands53P2.band_563_563 N he hcell
  · exact source_of_interval c 53 196 18352 18400 280 280 193671328 (575/8) (by norm_num) h6 Next431Bands53P2.band_564_564 N he hcell

def newCells : List Cell := [
  ⟨18064, 18112, 192265263, 183764621, 8070028, 1⟩,
  ⟨18112, 18160, 189518808, 179320878, 9556331, 1⟩,
  ⟨18160, 18208, 192657578, 182761932, 9091539, 1⟩,
  ⟨18208, 18256, 189921560, 180091158, 8817025, 1⟩,
  ⟨18256, 18304, 193021657, 183515405, 8390571, 1⟩,
  ⟨18304, 18352, 190292678, 180866950, 8132881, 1⟩,
  ⟨18352, 18400, 193328962, 184274985, 7731538, 1⟩]

theorem new_cells_lower_selectors : newCells.map lowerK = [276, 276, 277, 278, 278, 279, 280] := by decide +kernel
theorem new_cells_in_domain : ∀ c ∈ newCells, InDomain c := by
  simp only [newCells, List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, (by intro x hx; cases hx)⟩
  · exact (Or.inl (by unfold InBand lowerK; decide +kernel))
  · exact (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel)))
  · exact (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel)))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel)))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by unfold InBand lowerK; decide +kernel)))))))
theorem cells_ordinary_lower (c : Cell) (hc : c ∈ newCells)
    (N : ℕ) (he : Even N) (hcell : InCell c N) :
    (c.ordinary : ℝ)/valueScale ≤
      ordinaryPrimeSum (quadraticCell c) N (paperZ c) (paperY c) /
        normalizingMass (quadraticCell c) N (paperZ c) :=
  source_ordinary_lower c (new_cells_in_domain c hc) N he hcell
end
end Section4.Next431Source53
