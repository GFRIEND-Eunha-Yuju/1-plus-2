import Section4.Next361Bands47
import Section4.Next361Bands48
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
namespace Section4.Next361Slice
open scoped BigOperators
open OrdinaryLowerParametric OrdinaryLowerNumerical
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section
open Strategy
/-- Original lower selector values, checked on every exact source cell. -/
def lowerK (c : Cell) : ℕ :=
  if c.lo < 16144 then 246 else
  if c.lo < 16208 then 247 else
  if c.lo < 16272 then 248 else
  if c.lo < 16336 then 249 else
  if c.lo < 16400 then 250 else
  if c.lo < 16480 then 251 else
  if c.lo < 16544 then 252 else
  if c.lo < 16608 then 253 else
  if c.lo < 16664 then 254 else
  255

def InBand (c : Cell) (z y lo hi kl ku cap : ℕ) : Prop :=
  quadraticCell c = true ∧
  (paperStrategy c).stepNum = 1 ∧ (paperStrategy c).stepDen = 8 ∧
  (paperStrategy c).zIndex = z ∧ (paperStrategy c).yIndex = y ∧
  lo ≤ c.lo ∧ c.hi ≤ hi ∧ c.ordinary ≤ cap ∧
  kl ≤ lowerK c ∧ lowerK c ≤ ku

lemma source_of_interval (c : Cell) (z y lo hi kl ku cap : ℕ) (H : ℝ)
    (hh : (hi:ℝ)/256 ≤ H) (hc : InBand c z y lo hi kl ku cap)
    (hbound : ∀ N k : ℕ, kl ≤ k ∧ k ≤ ku → Even N →
      (lo:ℝ)/256 ≤ Real.log (N:ℝ) → Real.log (N:ℝ) ≤ H →
      (cap:ℝ)/1000000000 < ordinaryPrimeSum true N (Real.exp ((z:ℝ)/8)) (Real.exp ((y:ℝ)/8)) /
        normalizingMass true N (Real.exp ((z:ℝ)/8)))
    (N : ℕ) (he : Even N) (hcell : InCell c N) :
    (c.ordinary : ℝ)/valueScale ≤
      ordinaryPrimeSum (quadraticCell c) N (paperZ c) (paperY c) /
        normalizingMass (quadraticCell c) N (paperZ c) := by
  obtain ⟨hquad,hnum,hden,hz,hy,hl,hu,ht,hkl,hku⟩ := hc
  have hlo : (lo:ℝ)/256 ≤ Real.log (N:ℝ) := by
    have hn : (lo:ℝ) ≤ c.lo := by exact_mod_cast hl
    have hx := hcell.1
    change (c.lo:ℝ) ≤ 256*Real.log (N:ℝ) at hx
    linarith
  have hhi : Real.log (N:ℝ) ≤ H := by
    have hn : (c.hi:ℝ) ≤ hi := by exact_mod_cast hu
    have hx := hcell.2
    change 256*Real.log (N:ℝ) ≤ (c.hi:ℝ) at hx
    linarith
  have hz' : paperZ c = Real.exp ((z:ℝ)/8) := by
    simp [paperZ,SourceStrategy.z,SourceStrategy.step,hnum,hden,hz] <;> ring_nf
  have hy' : paperY c = Real.exp ((y:ℝ)/8) := by
    simp [paperY,SourceStrategy.y,SourceStrategy.step,hnum,hden,hy] <;> ring_nf
  rw [hquad,hz',hy']
  change (c.ordinary:ℝ)/1000000000 ≤ _
  have hm : (c.ordinary:ℝ) ≤ cap := by exact_mod_cast ht
  have h := hbound N (lowerK c) ⟨hkl,hku⟩ he hlo hhi
  linarith

def InDomain (c : Cell) : Prop :=
  InBand c 47 175 16088 16432 246 251 174255475 ∨
  InBand c 47 175 16112 16432 246 251 176399617 ∨
  InBand c 47 176 16144 16432 246 251 172606665 ∨
  InBand c 47 176 16176 16432 246 251 175204529 ∨
  InBand c 47 176 16208 16432 246 251 177642461 ∨
  InBand c 47 177 16240 16432 246 251 173573464 ∨
  InBand c 47 177 16288 16432 246 251 176822391 ∨
  InBand c 47 177 16320 16432 246 251 178808728 ∨
  InBand c 47 178 16336 16432 246 251 173494890 ∨
  InBand c 47 178 16368 16432 246 251 175346459 ∨
  InBand c 47 178 16400 16432 246 251 177085942 ∨
  InBand c 47 179 16416 16432 246 251 171621209 ∨
  InBand c 48 179 16432 16704 251 255 172161529 ∨
  InBand c 48 179 16464 16704 251 255 174906263 ∨
  InBand c 48 179 16496 16704 251 255 177478026 ∨
  InBand c 48 180 16512 16704 251 255 172404355 ∨
  InBand c 48 180 16544 16704 251 255 174803750 ∨
  InBand c 48 180 16576 16704 251 255 177051933 ∨
  InBand c 48 181 16608 16704 251 255 172939260 ∨
  InBand c 48 181 16640 16704 251 255 174949404 ∨
  InBand c 48 182 16656 16704 251 255 169701389 ∨
  InBand c 48 181 16672 16704 251 255 176837863 ∨
  InBand c 48 182 16688 16704 251 255 171561892

theorem source_ordinary_lower (c : Cell) (hc : InDomain c)
    (N : ℕ) (he : Even N) (hcell : InCell c N) :
    (c.ordinary : ℝ)/valueScale ≤
      ordinaryPrimeSum (quadraticCell c) N (paperZ c) (paperY c) /
        normalizingMass (quadraticCell c) N (paperZ c) := by
  rcases hc with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15 | h16 | h17 | h18 | h19 | h20 | h21 | h22
  · exact source_of_interval c 47 175 16088 16432 246 251 174255475 (1027/16) (by norm_num) h0 Next361Bands47.band_361_363 N he hcell
  · exact source_of_interval c 47 175 16112 16432 246 251 176399617 (1027/16) (by norm_num) h1 Next361Bands47.band_364_366 N he hcell
  · exact source_of_interval c 47 176 16144 16432 246 251 172606665 (1027/16) (by norm_num) h2 Next361Bands47.band_367_368 N he hcell
  · exact source_of_interval c 47 176 16176 16432 246 251 175204529 (1027/16) (by norm_num) h3 Next361Bands47.band_369_370 N he hcell
  · exact source_of_interval c 47 176 16208 16432 246 251 177642461 (1027/16) (by norm_num) h4 Next361Bands47.band_371_372 N he hcell
  · exact source_of_interval c 47 177 16240 16432 246 251 173573464 (1027/16) (by norm_num) h5 Next361Bands47.band_373_375 N he hcell
  · exact source_of_interval c 47 177 16288 16432 246 251 176822391 (1027/16) (by norm_num) h6 Next361Bands47.band_376_377 N he hcell
  · exact source_of_interval c 47 177 16320 16432 246 251 178808728 (1027/16) (by norm_num) h7 Next361Bands47.band_378_378 N he hcell
  · exact source_of_interval c 47 178 16336 16432 246 251 173494890 (1027/16) (by norm_num) h8 Next361Bands47.band_379_380 N he hcell
  · exact source_of_interval c 47 178 16368 16432 246 251 175346459 (1027/16) (by norm_num) h9 Next361Bands47.band_381_382 N he hcell
  · exact source_of_interval c 47 178 16400 16432 246 251 177085942 (1027/16) (by norm_num) h10 Next361Bands47.band_383_383 N he hcell
  · exact source_of_interval c 47 179 16416 16432 246 251 171621209 (1027/16) (by norm_num) h11 Next361Bands47.band_384_384 N he hcell
  · exact source_of_interval c 48 179 16432 16704 251 255 172161529 (261/4) (by norm_num) h12 Next361Bands48.band_385_386 N he hcell
  · exact source_of_interval c 48 179 16464 16704 251 255 174906263 (261/4) (by norm_num) h13 Next361Bands48.band_387_388 N he hcell
  · exact source_of_interval c 48 179 16496 16704 251 255 177478026 (261/4) (by norm_num) h14 Next361Bands48.band_389_389 N he hcell
  · exact source_of_interval c 48 180 16512 16704 251 255 172404355 (261/4) (by norm_num) h15 Next361Bands48.band_390_391 N he hcell
  · exact source_of_interval c 48 180 16544 16704 251 255 174803750 (261/4) (by norm_num) h16 Next361Bands48.band_392_393 N he hcell
  · exact source_of_interval c 48 180 16576 16704 251 255 177051933 (261/4) (by norm_num) h17 Next361Bands48.band_394_395 N he hcell
  · exact source_of_interval c 48 181 16608 16704 251 255 172939260 (261/4) (by norm_num) h18 Next361Bands48.band_396_397 N he hcell
  · exact source_of_interval c 48 181 16640 16704 251 255 174949404 (261/4) (by norm_num) h19 Next361Bands48.band_398_398 N he hcell
  · exact source_of_interval c 48 182 16656 16704 251 255 169701389 (261/4) (by norm_num) h20 Next361Bands48.band_399_414 N he hcell
  · exact source_of_interval c 48 181 16672 16704 251 255 176837863 (261/4) (by norm_num) h21 Next361Bands48.band_415_422 N he hcell
  · exact source_of_interval c 48 182 16688 16704 251 255 171561892 (261/4) (by norm_num) h22 Next361Bands48.band_423_430 N he hcell

def newCells : List Cell := [
  ⟨16088, 16096, 172856376, 162863506, 7663353, 1⟩,
  ⟨16096, 16104, 173480346, 163506886, 7597603, 1⟩,
  ⟨16104, 16112, 174102069, 164134874, 7532721, 1⟩,
  ⟨16112, 16120, 174725222, 164763507, 7468697, 1⟩,
  ⟨16120, 16128, 175349358, 165392695, 7405517, 1⟩,
  ⟨16128, 16144, 175974217, 166876982, 7392655, 1⟩,
  ⟨16144, 16160, 170373058, 160296052, 8536124, 1⟩,
  ⟨16160, 16176, 171619514, 161547927, 8385970, 1⟩,
  ⟨16176, 16192, 172855527, 162786524, 8239658, 1⟩,
  ⟨16192, 16208, 174096433, 164043303, 8097147, 1⟩,
  ⟨16208, 16224, 175324226, 165286749, 7957573, 1⟩,
  ⟨16224, 16240, 176539939, 166548395, 7821190, 1⟩,
  ⟨16240, 16256, 170993315, 161768066, 7262791, 1⟩,
  ⟨16256, 16272, 172225251, 163017788, 7135879, 1⟩,
  ⟨16272, 16288, 173447504, 163706128, 7549198, 1⟩,
  ⟨16288, 16304, 174656263, 164956519, 7417537, 1⟩,
  ⟨16304, 16320, 175852123, 166193894, 7289305, 1⟩,
  ⟨16320, 16336, 177051237, 167449197, 7164392, 1⟩,
  ⟨16336, 16352, 171577434, 160942332, 8326029, 1⟩,
  ⟨16352, 16368, 172779243, 162172389, 8175231, 1⟩,
  ⟨16368, 16384, 173968021, 163389827, 8028349, 1⟩,
  ⟨16384, 16400, 175157850, 164624730, 7885261, 1⟩,
  ⟨16400, 16416, 176346809, 165846961, 7745912, 1⟩,
  ⟨16416, 16432, 170908986, 161180565, 7207555, 1⟩,
  ⟨16432, 16448, 170763837, 160904383, 7143882, 1⟩,
  ⟨16448, 16464, 171997969, 162138073, 7016991, 1⟩,
  ⟨16464, 16480, 173234784, 162816183, 7428539, 1⟩,
  ⟨16480, 16496, 174455825, 164050613, 7296622, 1⟩,
  ⟨16496, 16512, 175663863, 165272690, 7168152, 1⟩,
  ⟨16512, 16528, 170193215, 160618670, 6669118, 1⟩,
  ⟨16528, 16544, 171422774, 161306395, 7061964, 1⟩,
  ⟨16544, 16560, 172637132, 162530116, 6934482, 1⟩,
  ⟨16560, 16576, 173839006, 162000220, 8531487, 1⟩,
  ⟨16576, 16592, 175033784, 163753720, 7760897, 1⟩,
  ⟨16592, 16608, 176235793, 164961274, 7621228, 1⟩,
  ⟨16608, 16624, 170824535, 160363519, 7097657, 1⟩,
  ⟨16624, 16640, 172020089, 161559872, 6967828, 1⟩,
  ⟨16640, 16656, 173206675, 162772969, 6841379, 1⟩,
  ⟨16656, 16657, 167815746, 159360528, 8144432, 1⟩,
  ⟨16657, 16658, 167891605, 159433655, 8136124, 1⟩,
  ⟨16658, 16659, 167967325, 159506798, 8127830, 1⟩,
  ⟨16659, 16660, 168042897, 159579950, 8119550, 1⟩,
  ⟨16660, 16661, 168118330, 159653102, 8111285, 1⟩,
  ⟨16661, 16662, 168193654, 159738072, 8103033, 1⟩,
  ⟨16662, 16663, 168268831, 159811267, 8094795, 1⟩,
  ⟨16663, 16664, 168343994, 159884456, 8086572, 1⟩,
  ⟨16664, 16665, 168419200, 160491228, 7554968, 1⟩,
  ⟨16665, 16666, 168494387, 160564677, 7547478, 1⟩,
  ⟨16666, 16667, 168569438, 160649570, 7540001, 1⟩,
  ⟨16667, 16668, 168644388, 160188736, 8053817, 1⟩,
  ⟨16668, 16669, 168719193, 160261971, 8045663, 1⟩,
  ⟨16669, 16670, 168793963, 160335220, 8037523, 1⟩,
  ⟨16670, 16671, 168868772, 160408474, 8029397, 1⟩,
  ⟨16671, 16672, 168943435, 160481725, 8021284, 1⟩,
  ⟨16672, 16674, 175582953, 166516275, 8482129, 1⟩,
  ⟨16674, 16676, 175729953, 166664832, 8465683, 1⟩,
  ⟨16676, 16678, 175876516, 166825085, 8449208, 1⟩,
  ⟨16678, 16680, 176023248, 166973808, 8432791, 1⟩,
  ⟨16680, 16682, 176169649, 167122473, 8416430, 1⟩,
  ⟨16682, 16684, 176315703, 167283280, 8400127, 1⟩,
  ⟨16684, 16686, 176461889, 167432076, 8383880, 1⟩,
  ⟨16686, 16688, 176607989, 167580846, 8367689, 1⟩,
  ⟨16688, 16690, 170207584, 161872954, 7892480, 1⟩,
  ⟨16690, 16692, 170354948, 162019848, 7876750, 1⟩,
  ⟨16692, 16694, 170502483, 162178596, 7861073, 1⟩,
  ⟨16694, 16696, 170649967, 162325658, 7845449, 1⟩,
  ⟨16696, 16698, 170797119, 162472662, 7829878, 1⟩,
  ⟨16698, 16700, 170943953, 162631190, 7814361, 1⟩,
  ⟨16700, 16702, 171091166, 162778323, 7798891, 1⟩,
  ⟨16702, 16704, 171238603, 162925428, 7783471, 1⟩]

theorem new_cells_exact : newCells = (paperCells.drop 361).take 70 := by decide +kernel
theorem new_cells_length : newCells.length = 70 := by decide +kernel
theorem new_cells_lower_selectors : newCells.map lowerK = [246, 246, 246, 246, 246, 246, 247, 247, 247, 247, 248, 248, 248, 248, 249, 249, 249, 249, 250, 250, 250, 250, 251, 251, 251, 251, 251, 252, 252, 252, 252, 253, 253, 253, 253, 254, 254, 254, 254, 254, 254, 254, 254, 254, 254, 254, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255] := by decide +kernel
theorem new_cells_in_domain : ∀ c ∈ newCells, InDomain c := by
  simp only [newCells, List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, (by intro x hx; cases hx)⟩
  · exact (Or.inl (by unfold InBand lowerK; decide +kernel))
  · exact (Or.inl (by unfold InBand lowerK; decide +kernel))
  · exact (Or.inl (by unfold InBand lowerK; decide +kernel))
  · exact (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel)))
  · exact (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel)))
  · exact (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel)))
  · exact (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel))))
  · exact (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel)))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel)))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel)))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel)))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel)))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel)))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel)))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel)))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel)))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel))))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel))))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel)))))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel)))))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel))))))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel)))))))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel)))))))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel))))))))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel))))))))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel)))))))))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel)))))))))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel))))))))))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel))))))))))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel)))))))))))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel))))))))))))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel))))))))))))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel))))))))))))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel))))))))))))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel))))))))))))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel))))))))))))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel))))))))))))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel))))))))))))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel))))))))))))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel))))))))))))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel))))))))))))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel))))))))))))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel))))))))))))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel))))))))))))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel))))))))))))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel))))))))))))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel)))))))))))))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel)))))))))))))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel)))))))))))))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel)))))))))))))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel)))))))))))))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel)))))))))))))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel)))))))))))))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel)))))))))))))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by unfold InBand lowerK; decide +kernel)))))))))))))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by unfold InBand lowerK; decide +kernel)))))))))))))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by unfold InBand lowerK; decide +kernel)))))))))))))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by unfold InBand lowerK; decide +kernel)))))))))))))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by unfold InBand lowerK; decide +kernel)))))))))))))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by unfold InBand lowerK; decide +kernel)))))))))))))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by unfold InBand lowerK; decide +kernel)))))))))))))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by unfold InBand lowerK; decide +kernel)))))))))))))))))))))))
/-- Seventy exact original source cells, with no free analytical or budget premise. -/
theorem paper_slice_ordinary_lower (c : Cell)
    (hc : c ∈ (paperCells.drop 361).take 70)
    (N : ℕ) (he : Even N) (hcell : InCell c N) :
    (c.ordinary : ℝ)/valueScale ≤
      ordinaryPrimeSum (quadraticCell c) N (paperZ c) (paperY c) /
        normalizingMass (quadraticCell c) N (paperZ c) := by
  apply source_ordinary_lower c _ N he hcell
  apply new_cells_in_domain c
  simpa only [new_cells_exact] using hc
end
end Section4.Next361Slice
