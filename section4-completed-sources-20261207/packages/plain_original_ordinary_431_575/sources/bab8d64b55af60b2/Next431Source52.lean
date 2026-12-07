import Section4.Next431Bridge
import Section4.Next431Bands52P1
import Section4.Next431Bands52P2
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
namespace Section4.Next431Source52
open scoped BigOperators Classical
open OrdinaryLowerParametric OrdinaryLowerNumerical
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section
open Strategy Next431Bridge
def InDomain (c : Cell) : Prop :=
  InBand c 52 189 17712 18064 270 270 194853942 ∨
  InBand c 52 190 17728 18064 271 271 190211438 ∨
  InBand c 52 190 17760 18064 271 271 192326585 ∨
  InBand c 52 190 17792 18064 271 271 194306150 ∨
  InBand c 52 190 17808 18064 272 272 195287670 ∨
  InBand c 52 191 17824 18064 272 272 190522130 ∨
  InBand c 52 191 17856 18064 272 272 192310049 ∨
  InBand c 52 191 17872 18064 273 273 193163472 ∨
  InBand c 52 191 17888 18064 273 273 194240669 ∨
  InBand c 52 191 17904 18064 273 273 195290267 ∨
  InBand c 52 192 17920 18064 273 273 190690055 ∨
  InBand c 52 192 17936 18064 274 274 191716385 ∨
  InBand c 52 192 17952 18064 274 274 192687720 ∨
  InBand c 52 192 17968 18064 274 274 193621749 ∨
  InBand c 52 192 17984 18064 274 274 194534361 ∨
  InBand c 52 192 18000 18064 275 275 195451001 ∨
  InBand c 52 193 18016 18064 275 275 190741065

theorem source_ordinary_lower (c : Cell) (hc : InDomain c)
    (N : ℕ) (he : Even N) (hcell : InCell c N) :
    (c.ordinary : ℝ)/valueScale ≤
      ordinaryPrimeSum (quadraticCell c) N (paperZ c) (paperY c) /
        normalizingMass (quadraticCell c) N (paperZ c) := by
  rcases hc with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15 | h16
  · exact source_of_interval c 52 189 17712 18064 270 270 194853942 (1129/16) (by norm_num) h0 Next431Bands52P1.band_538_538 N he hcell
  · exact source_of_interval c 52 190 17728 18064 271 271 190211438 (1129/16) (by norm_num) h1 Next431Bands52P1.band_539_540 N he hcell
  · exact source_of_interval c 52 190 17760 18064 271 271 192326585 (1129/16) (by norm_num) h2 Next431Bands52P1.band_541_542 N he hcell
  · exact source_of_interval c 52 190 17792 18064 271 271 194306150 (1129/16) (by norm_num) h3 Next431Bands52P1.band_543_543 N he hcell
  · exact source_of_interval c 52 190 17808 18064 272 272 195287670 (1129/16) (by norm_num) h4 Next431Bands52P1.band_544_544 N he hcell
  · exact source_of_interval c 52 191 17824 18064 272 272 190522130 (1129/16) (by norm_num) h5 Next431Bands52P1.band_545_546 N he hcell
  · exact source_of_interval c 52 191 17856 18064 272 272 192310049 (1129/16) (by norm_num) h6 Next431Bands52P1.band_547_547 N he hcell
  · exact source_of_interval c 52 191 17872 18064 273 273 193163472 (1129/16) (by norm_num) h7 Next431Bands52P2.band_548_548 N he hcell
  · exact source_of_interval c 52 191 17888 18064 273 273 194240669 (1129/16) (by norm_num) h8 Next431Bands52P2.band_549_549 N he hcell
  · exact source_of_interval c 52 191 17904 18064 273 273 195290267 (1129/16) (by norm_num) h9 Next431Bands52P2.band_550_550 N he hcell
  · exact source_of_interval c 52 192 17920 18064 273 273 190690055 (1129/16) (by norm_num) h10 Next431Bands52P2.band_551_551 N he hcell
  · exact source_of_interval c 52 192 17936 18064 274 274 191716385 (1129/16) (by norm_num) h11 Next431Bands52P2.band_552_552 N he hcell
  · exact source_of_interval c 52 192 17952 18064 274 274 192687720 (1129/16) (by norm_num) h12 Next431Bands52P2.band_553_553 N he hcell
  · exact source_of_interval c 52 192 17968 18064 274 274 193621749 (1129/16) (by norm_num) h13 Next431Bands52P2.band_554_554 N he hcell
  · exact source_of_interval c 52 192 17984 18064 274 274 194534361 (1129/16) (by norm_num) h14 Next431Bands52P2.band_555_555 N he hcell
  · exact source_of_interval c 52 192 18000 18064 275 275 195451001 (1129/16) (by norm_num) h15 Next431Bands52P2.band_556_556 N he hcell
  · exact source_of_interval c 52 193 18016 18064 275 275 190741065 (1129/16) (by norm_num) h16 Next431Bands52P2.band_557_557 N he hcell

def newCells : List Cell := [
  ⟨17712, 17728, 193784850, 182760621, 8664093, 1⟩,
  ⟨17728, 17744, 188787850, 177636553, 8622483, 1⟩,
  ⟨17744, 17760, 189877964, 178817505, 8485368, 1⟩,
  ⟨17760, 17776, 190962768, 180000651, 8351004, 1⟩,
  ⟨17776, 17792, 192050231, 181185569, 8220178, 1⟩,
  ⟨17792, 17808, 193124729, 182372644, 8092976, 1⟩,
  ⟨17808, 17824, 194186098, 182337142, 9085475, 1⟩,
  ⟨17824, 17840, 189240299, 177817841, 8456379, 1⟩,
  ⟨17840, 17856, 190320628, 178989051, 8320211, 1⟩,
  ⟨17856, 17872, 191390647, 180162398, 8187796, 1⟩,
  ⟨17872, 17888, 192446290, 181337468, 8059033, 1⟩,
  ⟨17888, 17904, 193496541, 181935706, 8494832, 1⟩,
  ⟨17904, 17920, 194547754, 183110825, 8360908, 1⟩,
  ⟨17920, 17936, 189661812, 176887706, 8736970, 1⟩,
  ⟨17936, 17952, 190711430, 178042058, 8588628, 1⟩,
  ⟨17952, 17968, 191755707, 178635383, 9041901, 1⟩,
  ⟨17968, 17984, 192799541, 179789829, 8890783, 1⟩,
  ⟨17984, 18000, 193840111, 180946301, 8743356, 1⟩,
  ⟨18000, 18016, 194864379, 182104401, 8600094, 1⟩,
  ⟨18016, 18064, 190019989, 180702940, 9031239, 1⟩]

theorem new_cells_lower_selectors : newCells.map lowerK = [270, 271, 271, 271, 271, 271, 272, 272, 272, 272, 273, 273, 273, 273, 274, 274, 274, 274, 275, 275] := by decide +kernel
theorem new_cells_in_domain : ∀ c ∈ newCells, InDomain c := by
  simp only [newCells, List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, (by intro x hx; cases hx)⟩
  · exact (Or.inl (by unfold InBand lowerK; decide +kernel))
  · exact (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel)))
  · exact (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel)))
  · exact (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel))))
  · exact (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel)))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel)))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel)))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel)))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel)))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel)))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel))))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel)))))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel))))))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel)))))))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by unfold InBand lowerK; decide +kernel)))))))))))))))))
theorem cells_ordinary_lower (c : Cell) (hc : c ∈ newCells)
    (N : ℕ) (he : Even N) (hcell : InCell c N) :
    (c.ordinary : ℝ)/valueScale ≤
      ordinaryPrimeSum (quadraticCell c) N (paperZ c) (paperY c) /
        normalizingMass (quadraticCell c) N (paperZ c) :=
  source_ordinary_lower c (new_cells_in_domain c hc) N he hcell
end
end Section4.Next431Source52
