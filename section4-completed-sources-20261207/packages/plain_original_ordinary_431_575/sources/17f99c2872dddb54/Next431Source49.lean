import Section4.Next431Bridge
import Section4.Next431Bands49P1
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
namespace Section4.Next431Source49
open scoped BigOperators Classical
open OrdinaryLowerParametric OrdinaryLowerNumerical
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section
open Strategy Next431Bridge
def InDomain (c : Cell) : Prop :=
  InBand c 49 181 16704 17024 255 255 177139719 ∨
  InBand c 49 181 16712 17024 255 255 177836173 ∨
  InBand c 49 181 16724 17024 255 255 178874469 ∨
  InBand c 49 181 16736 17024 256 256 179900551 ∨
  InBand c 49 181 16752 17024 256 256 181212384 ∨
  InBand c 49 181 16768 17024 256 256 182483782 ∨
  InBand c 49 182 16784 17024 256 256 177576351 ∨
  InBand c 49 182 16800 17024 257 257 178819158 ∨
  InBand c 49 182 16824 17024 257 257 180562342 ∨
  InBand c 49 182 16848 17024 257 257 182236927 ∨
  InBand c 49 182 16872 17024 258 258 183861536 ∨
  InBand c 49 183 16880 17024 258 258 178298477 ∨
  InBand c 49 183 16904 17024 258 258 179827965 ∨
  InBand c 49 183 16928 17024 258 258 181282199 ∨
  InBand c 49 183 16936 17024 259 259 181783310 ∨
  InBand c 49 183 16952 17024 259 259 182702783 ∨
  InBand c 49 183 16968 17024 259 259 183593918 ∨
  InBand c 49 184 16972 17024 259 259 177806478 ∨
  InBand c 49 184 16988 17024 259 259 178681360 ∨
  InBand c 49 184 17000 17024 260 260 179337613 ∨
  InBand c 49 184 17008 17024 260 260 179757107 ∨
  InBand c 49 184 17016 17024 260 260 180170056 ∨
  InBand c 49 184 17020 17024 260 260 180375142

theorem source_ordinary_lower (c : Cell) (hc : InDomain c)
    (N : ℕ) (he : Even N) (hcell : InCell c N) :
    (c.ordinary : ℝ)/valueScale ≤
      ordinaryPrimeSum (quadraticCell c) N (paperZ c) (paperY c) /
        normalizingMass (quadraticCell c) N (paperZ c) := by
  rcases hc with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15 | h16 | h17 | h18 | h19 | h20 | h21 | h22
  · exact source_of_interval c 49 181 16704 17024 255 255 177139719 (133/2) (by norm_num) h0 Next431Bands49P1.band_431_432 N he hcell
  · exact source_of_interval c 49 181 16712 17024 255 255 177836173 (133/2) (by norm_num) h1 Next431Bands49P1.band_433_435 N he hcell
  · exact source_of_interval c 49 181 16724 17024 255 255 178874469 (133/2) (by norm_num) h2 Next431Bands49P1.band_436_438 N he hcell
  · exact source_of_interval c 49 181 16736 17024 256 256 179900551 (133/2) (by norm_num) h3 Next431Bands49P1.band_439_442 N he hcell
  · exact source_of_interval c 49 181 16752 17024 256 256 181212384 (133/2) (by norm_num) h4 Next431Bands49P1.band_443_446 N he hcell
  · exact source_of_interval c 49 181 16768 17024 256 256 182483782 (133/2) (by norm_num) h5 Next431Bands49P1.band_447_448 N he hcell
  · exact source_of_interval c 49 182 16784 17024 256 256 177576351 (133/2) (by norm_num) h6 Next431Bands49P1.band_449_450 N he hcell
  · exact source_of_interval c 49 182 16800 17024 257 257 178819158 (133/2) (by norm_num) h7 Next431Bands49P1.band_451_453 N he hcell
  · exact source_of_interval c 49 182 16824 17024 257 257 180562342 (133/2) (by norm_num) h8 Next431Bands49P1.band_454_456 N he hcell
  · exact source_of_interval c 49 182 16848 17024 257 257 182236927 (133/2) (by norm_num) h9 Next431Bands49P1.band_457_459 N he hcell
  · exact source_of_interval c 49 182 16872 17024 258 258 183861536 (133/2) (by norm_num) h10 Next431Bands49P1.band_460_460 N he hcell
  · exact source_of_interval c 49 183 16880 17024 258 258 178298477 (133/2) (by norm_num) h11 Next431Bands49P1.band_461_463 N he hcell
  · exact source_of_interval c 49 183 16904 17024 258 258 179827965 (133/2) (by norm_num) h12 Next431Bands49P1.band_464_466 N he hcell
  · exact source_of_interval c 49 183 16928 17024 258 258 181282199 (133/2) (by norm_num) h13 Next431Bands49P1.band_467_467 N he hcell
  · exact source_of_interval c 49 183 16936 17024 259 259 181783310 (133/2) (by norm_num) h14 Next431Bands49P1.band_468_469 N he hcell
  · exact source_of_interval c 49 183 16952 17024 259 259 182702783 (133/2) (by norm_num) h15 Next431Bands49P1.band_470_472 N he hcell
  · exact source_of_interval c 49 183 16968 17024 259 259 183593918 (133/2) (by norm_num) h16 Next431Bands49P1.band_473_473 N he hcell
  · exact source_of_interval c 49 184 16972 17024 259 259 177806478 (133/2) (by norm_num) h17 Next431Bands49P1.band_474_477 N he hcell
  · exact source_of_interval c 49 184 16988 17024 259 259 178681360 (133/2) (by norm_num) h18 Next431Bands49P1.band_478_480 N he hcell
  · exact source_of_interval c 49 184 17000 17024 260 260 179337613 (133/2) (by norm_num) h19 Next431Bands49P1.band_481_482 N he hcell
  · exact source_of_interval c 49 184 17008 17024 260 260 179757107 (133/2) (by norm_num) h20 Next431Bands49P1.band_483_484 N he hcell
  · exact source_of_interval c 49 184 17016 17024 260 260 180170056 (133/2) (by norm_num) h21 Next431Bands49P1.band_485_485 N he hcell
  · exact source_of_interval c 49 184 17020 17024 260 260 180375142 (133/2) (by norm_num) h22 Next431Bands49P1.band_486_486 N he hcell

def newCells : List Cell := [
  ⟨16704, 16708, 176574955, 167212929, 9023425, 1⟩,
  ⟨16708, 16712, 176878500, 167523695, 8989072, 1⟩,
  ⟨16712, 16716, 177183463, 167835043, 8954958, 1⟩,
  ⟨16716, 16720, 177487559, 168134471, 8921052, 1⟩,
  ⟨16720, 16724, 177791922, 168445830, 8887377, 1⟩,
  ⟨16724, 16728, 178095422, 168757654, 8853937, 1⟩,
  ⟨16728, 16732, 178397012, 169069222, 8820730, 1⟩,
  ⟨16732, 16736, 178697470, 169369263, 8787736, 1⟩,
  ⟨16736, 16740, 178996856, 169681685, 8754931, 1⟩,
  ⟨16740, 16744, 179295610, 169993720, 8722355, 1⟩,
  ⟨16744, 16748, 179593755, 170306335, 8690004, 1⟩,
  ⟨16748, 16752, 179891167, 169348635, 9888832, 1⟩,
  ⟨16752, 16756, 180188217, 169658954, 9851062, 1⟩,
  ⟨16756, 16760, 180483800, 169969730, 9813553, 1⟩,
  ⟨16760, 16764, 180778894, 170280252, 9776303, 1⟩,
  ⟨16764, 16768, 181073105, 170579306, 9739311, 1⟩,
  ⟨16768, 16776, 181367690, 171303500, 9739580, 1⟩,
  ⟨16776, 16784, 181958660, 171914955, 9666820, 1⟩,
  ⟨16784, 16792, 176006864, 166603605, 9055196, 1⟩,
  ⟨16792, 16800, 176609779, 167207757, 8985417, 1⟩,
  ⟨16800, 16808, 177206755, 167824568, 8916511, 1⟩,
  ⟨16808, 16816, 177800195, 168430367, 8848555, 1⟩,
  ⟨16816, 16824, 178391092, 169048417, 8781534, 1⟩,
  ⟨16824, 16832, 178978925, 169655040, 8715435, 1⟩,
  ⟨16832, 16840, 179563791, 169715111, 9231557, 1⟩,
  ⟨16840, 16848, 180149960, 170321369, 9161159, 1⟩,
  ⟨16848, 16856, 180739078, 170939855, 9091727, 1⟩,
  ⟨16856, 16864, 181326941, 171546922, 9023248, 1⟩,
  ⟨16864, 16872, 181909843, 172166641, 8955708, 1⟩,
  ⟨16872, 16880, 182488799, 172775317, 8889089, 1⟩,
  ⟨16880, 16888, 176600265, 167489954, 8327260, 1⟩,
  ⟨16888, 16896, 177185235, 168091443, 8263315, 1⟩,
  ⟨16896, 16904, 177766879, 168705381, 8200242, 1⟩,
  ⟨16904, 16912, 178348251, 169308489, 8138031, 1⟩,
  ⟨16912, 16920, 178932980, 169380685, 8622526, 1⟩,
  ⟨16920, 16928, 179517283, 169982673, 8556249, 1⟩,
  ⟨16928, 16936, 180097737, 170597086, 8490877, 1⟩,
  ⟨16936, 16944, 180673812, 171200672, 8426394, 1⟩,
  ⟨16944, 16952, 181247250, 171816281, 8362793, 1⟩,
  ⟨16952, 16960, 181818252, 172420660, 8300060, 1⟩,
  ⟨16960, 16964, 182385946, 172628109, 8206601, 1⟩,
  ⟨16964, 16968, 182668674, 172936164, 8176002, 1⟩,
  ⟨16968, 16972, 182952332, 171472080, 9909261, 1⟩,
  ⟨16972, 16976, 176842032, 165959443, 9340508, 1⟩,
  ⟨16976, 16980, 177132628, 166260898, 9302356, 1⟩,
  ⟨16980, 16984, 177423181, 166562789, 9264463, 1⟩,
  ⟨16984, 16988, 177713359, 166864441, 9226828, 1⟩,
  ⟨16988, 16992, 178003234, 168883376, 7544985, 1⟩,
  ⟨16992, 16996, 178291751, 169188960, 7516217, 1⟩,
  ⟨16996, 17000, 178578700, 168307643, 8520975, 1⟩,
  ⟨17000, 17004, 178864825, 168611269, 8487556, 1⟩,
  ⟨17004, 17008, 179150039, 168903693, 8454365, 1⟩,
  ⟨17008, 17012, 179434716, 169207333, 8421400, 1⟩,
  ⟨17012, 17016, 179719198, 169511406, 8388660, 1⟩,
  ⟨17016, 17020, 180002816, 169815239, 8356143, 1⟩,
  ⟨17020, 17024, 180285792, 170108238, 8323849, 1⟩]

theorem new_cells_lower_selectors : newCells.map lowerK = [255, 255, 255, 255, 255, 255, 255, 255, 256, 256, 256, 256, 256, 256, 256, 256, 256, 256, 256, 256, 257, 257, 257, 257, 257, 257, 257, 257, 257, 258, 258, 258, 258, 258, 258, 258, 258, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 260, 260, 260, 260, 260, 260] := by decide +kernel
theorem new_cells_in_domain : ∀ c ∈ newCells, InDomain c := by
  simp only [newCells, List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, (by intro x hx; cases hx)⟩
  · exact (Or.inl (by unfold InBand lowerK; decide +kernel))
  · exact (Or.inl (by unfold InBand lowerK; decide +kernel))
  · exact (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel)))
  · exact (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel)))
  · exact (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel)))
  · exact (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel))))
  · exact (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel))))
  · exact (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel)))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel)))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel)))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel)))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel)))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel)))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel)))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel)))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel)))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel)))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel)))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel)))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel)))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel)))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel)))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel))))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel))))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel))))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel)))))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel))))))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel))))))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel)))))))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel)))))))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel)))))))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel))))))))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel)))))))))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel)))))))))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel)))))))))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel)))))))))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel))))))))))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel))))))))))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel))))))))))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel)))))))))))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel)))))))))))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel))))))))))))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel))))))))))))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel)))))))))))))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by unfold InBand lowerK; decide +kernel)))))))))))))))))))))))
theorem cells_ordinary_lower (c : Cell) (hc : c ∈ newCells)
    (N : ℕ) (he : Even N) (hcell : InCell c N) :
    (c.ordinary : ℝ)/valueScale ≤
      ordinaryPrimeSum (quadraticCell c) N (paperZ c) (paperY c) /
        normalizingMass (quadraticCell c) N (paperZ c) :=
  source_ordinary_lower c (new_cells_in_domain c hc) N he hcell
end
end Section4.Next431Source49
