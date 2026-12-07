import Section4.Next431Bridge
import Section4.Next431Bands50P1
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
namespace Section4.Next431Source50
open scoped BigOperators Classical
open OrdinaryLowerParametric OrdinaryLowerNumerical
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section
open Strategy Next431Bridge
def InDomain (c : Cell) : Prop :=
  InBand c 50 184 17024 17376 260 260 180565088 ∨
  InBand c 50 184 17040 17376 260 260 181932384 ∨
  InBand c 50 185 17064 17376 261 261 177864128 ∨
  InBand c 50 185 17096 17376 261 261 180429587 ∨
  InBand c 50 185 17128 17376 261 261 182827251 ∨
  InBand c 50 185 17136 17376 262 262 183442054 ∨
  InBand c 50 186 17168 17376 262 262 179670209 ∨
  InBand c 50 186 17200 17376 263 263 181828518 ∨
  InBand c 50 187 17248 17376 263 263 178852715 ∨
  InBand c 50 187 17264 17376 264 264 179823198 ∨
  InBand c 50 187 17296 17376 264 264 181617114 ∨
  InBand c 50 187 17328 17376 264 264 183306379 ∨
  InBand c 50 188 17344 17376 265 265 178263496

theorem source_ordinary_lower (c : Cell) (hc : InDomain c)
    (N : ℕ) (he : Even N) (hcell : InCell c N) :
    (c.ordinary : ℝ)/valueScale ≤
      ordinaryPrimeSum (quadraticCell c) N (paperZ c) (paperY c) /
        normalizingMass (quadraticCell c) N (paperZ c) := by
  rcases hc with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12
  · exact source_of_interval c 50 184 17024 17376 260 260 180565088 (543/8) (by norm_num) h0 Next431Bands50P1.band_487_488 N he hcell
  · exact source_of_interval c 50 184 17040 17376 260 260 181932384 (543/8) (by norm_num) h1 Next431Bands50P1.band_489_491 N he hcell
  · exact source_of_interval c 50 185 17064 17376 261 261 177864128 (543/8) (by norm_num) h2 Next431Bands50P1.band_492_495 N he hcell
  · exact source_of_interval c 50 185 17096 17376 261 261 180429587 (543/8) (by norm_num) h3 Next431Bands50P1.band_496_499 N he hcell
  · exact source_of_interval c 50 185 17128 17376 261 261 182827251 (543/8) (by norm_num) h4 Next431Bands50P1.band_500_500 N he hcell
  · exact source_of_interval c 50 185 17136 17376 262 262 183442054 (543/8) (by norm_num) h5 Next431Bands50P1.band_501_503 N he hcell
  · exact source_of_interval c 50 186 17168 17376 262 262 179670209 (543/8) (by norm_num) h6 Next431Bands50P1.band_504_505 N he hcell
  · exact source_of_interval c 50 186 17200 17376 263 263 181828518 (543/8) (by norm_num) h7 Next431Bands50P1.band_506_508 N he hcell
  · exact source_of_interval c 50 187 17248 17376 263 263 178852715 (543/8) (by norm_num) h8 Next431Bands50P1.band_509_509 N he hcell
  · exact source_of_interval c 50 187 17264 17376 264 264 179823198 (543/8) (by norm_num) h9 Next431Bands50P1.band_510_511 N he hcell
  · exact source_of_interval c 50 187 17296 17376 264 264 181617114 (543/8) (by norm_num) h10 Next431Bands50P1.band_512_513 N he hcell
  · exact source_of_interval c 50 187 17328 17376 264 264 183306379 (543/8) (by norm_num) h11 Next431Bands50P1.band_514_514 N he hcell
  · exact source_of_interval c 50 188 17344 17376 265 265 178263496 (543/8) (by norm_num) h12 Next431Bands50P1.band_515_516 N he hcell

def newCells : List Cell := [
  ⟨17024, 17032, 179404427, 169510685, 8379434, 1⟩,
  ⟨17032, 17040, 179989580, 170111865, 8315627, 1⟩,
  ⟨17040, 17048, 180576551, 170724909, 8252692, 1⟩,
  ⟨17048, 17056, 181166709, 171326918, 8190616, 1⟩,
  ⟨17056, 17064, 181755772, 171941172, 8129388, 1⟩,
  ⟨17064, 17072, 175893700, 166708663, 7618725, 1⟩,
  ⟨17072, 17080, 176483541, 167316034, 7559964, 1⟩,
  ⟨17080, 17088, 177070879, 167366085, 8015990, 1⟩,
  ⟨17088, 17096, 177655449, 167972701, 7953353, 1⟩,
  ⟨17096, 17104, 178237127, 168568855, 7891566, 1⟩,
  ⟨17104, 17112, 178819311, 169176665, 7830620, 1⟩,
  ⟨17112, 17120, 179405673, 168010908, 9530614, 1⟩,
  ⟨17120, 17128, 179991098, 168613597, 9453520, 1⟩,
  ⟨17128, 17136, 180572235, 169205900, 9377468, 1⟩,
  ⟨17136, 17144, 181149093, 169809752, 9302445, 1⟩,
  ⟨17144, 17152, 181723621, 170402856, 9228436, 1⟩,
  ⟨17152, 17168, 182295717, 171244744, 9873090, 1⟩,
  ⟨17168, 17184, 177068414, 166691979, 9199477, 1⟩,
  ⟨17184, 17200, 178232098, 167878036, 9048906, 1⟩,
  ⟨17200, 17216, 179384832, 169066042, 8902367, 1⟩,
  ⟨17216, 17232, 180525174, 170256707, 8759752, 1⟩,
  ⟨17232, 17248, 181655243, 170907145, 9235390, 1⟩,
  ⟨17248, 17264, 176478026, 167458396, 7504943, 1⟩,
  ⟨17264, 17280, 177626040, 168644149, 7386848, 1⟩,
  ⟨17280, 17296, 178759662, 168747809, 8330111, 1⟩,
  ⟨17296, 17312, 179883449, 169930534, 8195562, 1⟩,
  ⟨17312, 17328, 181006639, 171115860, 8064527, 1⟩,
  ⟨17328, 17344, 182122481, 171103634, 9084045, 1⟩,
  ⟨17344, 17360, 177000171, 166623231, 8472503, 1⟩,
  ⟨17360, 17376, 178117976, 167791756, 8331801, 1⟩]

theorem new_cells_lower_selectors : newCells.map lowerK = [260, 260, 260, 260, 260, 261, 261, 261, 261, 261, 261, 261, 261, 261, 262, 262, 262, 262, 262, 263, 263, 263, 263, 264, 264, 264, 264, 264, 265, 265] := by decide +kernel
theorem new_cells_in_domain : ∀ c ∈ newCells, InDomain c := by
  simp only [newCells, List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, (by intro x hx; cases hx)⟩
  · exact (Or.inl (by unfold InBand lowerK; decide +kernel))
  · exact (Or.inl (by unfold InBand lowerK; decide +kernel))
  · exact (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel)))
  · exact (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel)))
  · exact (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel)))
  · exact (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel))))
  · exact (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel))))
  · exact (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel))))
  · exact (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel)))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel)))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel)))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel)))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel)))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel)))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel)))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel)))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel)))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel)))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel)))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel)))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel)))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by unfold InBand lowerK; decide +kernel)))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by unfold InBand lowerK; decide +kernel)))))))))))))
theorem cells_ordinary_lower (c : Cell) (hc : c ∈ newCells)
    (N : ℕ) (he : Even N) (hcell : InCell c N) :
    (c.ordinary : ℝ)/valueScale ≤
      ordinaryPrimeSum (quadraticCell c) N (paperZ c) (paperY c) /
        normalizingMass (quadraticCell c) N (paperZ c) :=
  source_ordinary_lower c (new_cells_in_domain c hc) N he hcell
end
end Section4.Next431Source50
