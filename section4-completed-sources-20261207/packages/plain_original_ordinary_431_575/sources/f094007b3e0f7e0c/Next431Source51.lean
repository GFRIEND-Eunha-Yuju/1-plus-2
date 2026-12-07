import Section4.Next431Bridge
import Section4.Next431Bands51P1
import Section4.Next431Bands51P2
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
namespace Section4.Next431Source51
open scoped BigOperators Classical
open OrdinaryLowerParametric OrdinaryLowerNumerical
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section
open Strategy Next431Bridge
def InDomain (c : Cell) : Prop :=
  InBand c 51 188 17376 17712 265 265 180008978 ∨
  InBand c 51 186 17408 17712 266 266 194131566 ∨
  InBand c 51 186 17440 17712 266 266 196300587 ∨
  InBand c 51 187 17456 17712 266 266 191553934 ∨
  InBand c 51 187 17472 17712 267 267 192592770 ∨
  InBand c 51 187 17504 17712 267 267 194551174 ∨
  InBand c 51 187 17536 17712 268 268 196391522 ∨
  InBand c 51 188 17552 17712 268 268 191703567 ∨
  InBand c 51 188 17584 17712 268 268 193734470 ∨
  InBand c 51 188 17600 17712 269 269 194730542 ∨
  InBand c 51 188 17632 17712 269 269 196572682 ∨
  InBand c 51 189 17648 17712 269 269 191790247 ∨
  InBand c 51 189 17664 17712 270 270 192668762 ∨
  InBand c 51 189 17680 17712 270 270 193521386 ∨
  InBand c 51 189 17696 17712 270 270 194337149

theorem source_ordinary_lower (c : Cell) (hc : InDomain c)
    (N : ℕ) (he : Even N) (hcell : InCell c N) :
    (c.ordinary : ℝ)/valueScale ≤
      ordinaryPrimeSum (quadraticCell c) N (paperZ c) (paperY c) /
        normalizingMass (quadraticCell c) N (paperZ c) := by
  rcases hc with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14
  · exact source_of_interval c 51 188 17376 17712 265 265 180008978 (1107/16) (by norm_num) h0 Next431Bands51P1.band_517_518 N he hcell
  · exact source_of_interval c 51 186 17408 17712 266 266 194131566 (1107/16) (by norm_num) h1 Next431Bands51P1.band_519_520 N he hcell
  · exact source_of_interval c 51 186 17440 17712 266 266 196300587 (1107/16) (by norm_num) h2 Next431Bands51P1.band_521_521 N he hcell
  · exact source_of_interval c 51 187 17456 17712 266 266 191553934 (1107/16) (by norm_num) h3 Next431Bands51P1.band_522_522 N he hcell
  · exact source_of_interval c 51 187 17472 17712 267 267 192592770 (1107/16) (by norm_num) h4 Next431Bands51P1.band_523_524 N he hcell
  · exact source_of_interval c 51 187 17504 17712 267 267 194551174 (1107/16) (by norm_num) h5 Next431Bands51P1.band_525_526 N he hcell
  · exact source_of_interval c 51 187 17536 17712 268 268 196391522 (1107/16) (by norm_num) h6 Next431Bands51P2.band_527_527 N he hcell
  · exact source_of_interval c 51 188 17552 17712 268 268 191703567 (1107/16) (by norm_num) h7 Next431Bands51P2.band_528_529 N he hcell
  · exact source_of_interval c 51 188 17584 17712 268 268 193734470 (1107/16) (by norm_num) h8 Next431Bands51P2.band_530_530 N he hcell
  · exact source_of_interval c 51 188 17600 17712 269 269 194730542 (1107/16) (by norm_num) h9 Next431Bands51P2.band_531_532 N he hcell
  · exact source_of_interval c 51 188 17632 17712 269 269 196572682 (1107/16) (by norm_num) h10 Next431Bands51P2.band_533_533 N he hcell
  · exact source_of_interval c 51 189 17648 17712 269 269 191790247 (1107/16) (by norm_num) h11 Next431Bands51P2.band_534_534 N he hcell
  · exact source_of_interval c 51 189 17664 17712 270 270 192668762 (1107/16) (by norm_num) h12 Next431Bands51P2.band_535_535 N he hcell
  · exact source_of_interval c 51 189 17680 17712 270 270 193521386 (1107/16) (by norm_num) h13 Next431Bands51P2.band_536_536 N he hcell
  · exact source_of_interval c 51 189 17696 17712 270 270 194337149 (1107/16) (by norm_num) h14 Next431Bands51P2.band_537_537 N he hcell

def newCells : List Cell := [
  ⟨17376, 17392, 178240273, 167931272, 8229187, 1⟩,
  ⟨17392, 17408, 179390263, 169109370, 8095713, 1⟩,
  ⟨17408, 17424, 192927882, 181279705, 10461721, 1⟩,
  ⟨17424, 17440, 194010389, 182487609, 10301853, 1⟩,
  ⟨17440, 17456, 195091880, 183697832, 10146408, 1⟩,
  ⟨17456, 17472, 190056567, 179049403, 9424418, 1⟩,
  ⟨17472, 17488, 191141217, 180249400, 9279233, 1⟩,
  ⟨17488, 17504, 192217981, 180882064, 9772149, 1⟩,
  ⟨17504, 17520, 193291682, 183244490, 8431102, 1⟩,
  ⟨17520, 17536, 194366269, 183284427, 9475057, 1⟩,
  ⟨17536, 17552, 195427411, 184488743, 9331430, 1⟩,
  ⟨17552, 17568, 190431224, 179863592, 8669338, 1⟩,
  ⟨17568, 17584, 191497447, 179826519, 9739055, 1⟩,
  ⟨17584, 17600, 192565857, 181014392, 9586434, 1⟩,
  ⟨17600, 17616, 193621647, 182204508, 9436843, 1⟩,
  ⟨17616, 17632, 194669081, 183396312, 9291195, 1⟩,
  ⟨17632, 17648, 195710558, 184590321, 9149595, 1⟩,
  ⟨17648, 17664, 190771160, 179430389, 9104127, 1⟩,
  ⟨17664, 17680, 191822171, 180610787, 8959183, 1⟩,
  ⟨17680, 17696, 192863658, 181792866, 8818054, 1⟩,
  ⟨17696, 17712, 193898344, 182977136, 8680831, 1⟩]

theorem new_cells_lower_selectors : newCells.map lowerK = [265, 265, 266, 266, 266, 266, 267, 267, 267, 267, 268, 268, 268, 268, 269, 269, 269, 269, 270, 270, 270] := by decide +kernel
theorem new_cells_in_domain : ∀ c ∈ newCells, InDomain c := by
  simp only [newCells, List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, (by intro x hx; cases hx)⟩
  · exact (Or.inl (by unfold InBand lowerK; decide +kernel))
  · exact (Or.inl (by unfold InBand lowerK; decide +kernel))
  · exact (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel)))
  · exact (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel)))
  · exact (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel)))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel)))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel)))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel)))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel)))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel)))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel)))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel)))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel))))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel)))))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by unfold InBand lowerK; decide +kernel)))))))))))))))
theorem cells_ordinary_lower (c : Cell) (hc : c ∈ newCells)
    (N : ℕ) (he : Even N) (hcell : InCell c N) :
    (c.ordinary : ℝ)/valueScale ≤
      ordinaryPrimeSum (quadraticCell c) N (paperZ c) (paperY c) /
        normalizingMass (quadraticCell c) N (paperZ c) :=
  source_ordinary_lower c (new_cells_in_domain c hc) N he hcell
end
end Section4.Next431Source51
