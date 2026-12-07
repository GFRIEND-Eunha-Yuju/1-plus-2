import Section4.Next431Bridge
import Section4.Next431Bands54P1
import Section4.Next431Bands54P2
import Section4.Next431Bands54P3
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
namespace Section4.Next431Source54
open scoped BigOperators Classical
open OrdinaryLowerParametric OrdinaryLowerNumerical
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section
open Strategy Next431Bridge
def InDomain (c : Cell) : Prop :=
  InBand c 54 197 18400 18752 281 281 190233183 ∨
  InBand c 54 197 18448 18752 281 281 193280675 ∨
  InBand c 54 198 18496 18752 282 282 190639477 ∨
  InBand c 54 198 18544 18752 283 283 193524356 ∨
  InBand c 54 199 18592 18752 284 284 190853847 ∨
  InBand c 54 199 18640 18752 284 284 193643559 ∨
  InBand c 54 200 18688 18752 285 285 190966491

theorem source_ordinary_lower (c : Cell) (hc : InDomain c)
    (N : ℕ) (he : Even N) (hcell : InCell c N) :
    (c.ordinary : ℝ)/valueScale ≤
      ordinaryPrimeSum (quadraticCell c) N (paperZ c) (paperY c) /
        normalizingMass (quadraticCell c) N (paperZ c) := by
  rcases hc with h0 | h1 | h2 | h3 | h4 | h5 | h6
  · exact source_of_interval c 54 197 18400 18752 281 281 190233183 (293/4) (by norm_num) h0 Next431Bands54P1.band_565_565 N he hcell
  · exact source_of_interval c 54 197 18448 18752 281 281 193280675 (293/4) (by norm_num) h1 Next431Bands54P1.band_566_566 N he hcell
  · exact source_of_interval c 54 198 18496 18752 282 282 190639477 (293/4) (by norm_num) h2 Next431Bands54P1.band_567_567 N he hcell
  · exact source_of_interval c 54 198 18544 18752 283 283 193524356 (293/4) (by norm_num) h3 Next431Bands54P2.band_568_568 N he hcell
  · exact source_of_interval c 54 199 18592 18752 284 284 190853847 (293/4) (by norm_num) h4 Next431Bands54P2.band_569_569 N he hcell
  · exact source_of_interval c 54 199 18640 18752 284 284 193643559 (293/4) (by norm_num) h5 Next431Bands54P3.band_570_570 N he hcell
  · exact source_of_interval c 54 200 18688 18752 285 285 190966491 (293/4) (by norm_num) h6 Next431Bands54P3.band_571_571 N he hcell

def newCells : List Cell := [
  ⟨18400, 18448, 189712548, 180107396, 7984936, 1⟩,
  ⟨18448, 18496, 192829105, 182937289, 8130258, 1⟩,
  ⟨18496, 18544, 190130494, 180870316, 7365689, 1⟩,
  ⟨18544, 18592, 193189465, 183695518, 7506661, 1⟩,
  ⟨18592, 18640, 190512847, 181637316, 6789193, 1⟩,
  ⟨18640, 18688, 193522730, 183826759, 7366809, 1⟩,
  ⟨18688, 18752, 190846251, 182699749, 7254740, 1⟩]

theorem new_cells_lower_selectors : newCells.map lowerK = [281, 281, 282, 283, 284, 284, 285] := by decide +kernel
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
end Section4.Next431Source54
