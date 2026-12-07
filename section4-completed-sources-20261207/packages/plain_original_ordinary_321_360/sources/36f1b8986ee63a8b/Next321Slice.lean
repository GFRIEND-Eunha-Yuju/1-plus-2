import Section4.Next321Bands
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
namespace Section4.Next321Slice
open scoped BigOperators
open OrdinaryLowerParametric OrdinaryLowerNumerical
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section
open Strategy
/-- The original source lower selector, checked against every retained source record below. -/
def lowerK (c : Cell) : ℕ :=
  if c.lo < 15808 then 241 else
  if c.lo < 15872 then 242 else
  if c.lo < 15936 then 243 else
  if c.lo < 16008 then 244 else
  if c.lo < 16072 then 245 else 246

def InBand (c : Cell) (y lo cap : ℕ) : Prop :=
  quadraticCell c = true ∧
  (paperStrategy c).stepNum = 1 ∧ (paperStrategy c).stepDen = 8 ∧
  (paperStrategy c).zIndex = 46 ∧ (paperStrategy c).yIndex = y ∧
  lo ≤ c.lo ∧ c.hi ≤ 16088 ∧ c.ordinary ≤ cap ∧
  241 ≤ lowerK c ∧ lowerK c ≤ 246

lemma source_of_interval (c : Cell) (y lo cap : ℕ) (hc : InBand c y lo cap)
    (hbound : ∀ N k : ℕ, 241 ≤ k ∧ k ≤ 246 → Even N →
      (lo:ℝ)/256 ≤ Real.log (N:ℝ) → Real.log (N:ℝ) ≤ 63 →
      (cap:ℝ)/1000000000 < ordinaryPrimeSum true N (Real.exp (46/8)) (Real.exp ((y:ℝ)/8)) /
        normalizingMass true N (Real.exp (46/8)))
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
  have hhi : Real.log (N:ℝ) ≤ 63 := by
    have hn : (c.hi:ℝ) ≤ 16088 := by exact_mod_cast hu
    have hx := hcell.2
    change 256*Real.log (N:ℝ) ≤ (c.hi:ℝ) at hx
    linarith
  have hz' : paperZ c = Real.exp (46/8) := by
    simp [paperZ,SourceStrategy.z,SourceStrategy.step,hnum,hden,hz] <;> norm_num
  have hy' : paperY c = Real.exp ((y:ℝ)/8) := by
    simp [paperY,SourceStrategy.y,SourceStrategy.step,hnum,hden,hy] <;> ring_nf
  rw [hquad,hz',hy']
  change (c.ordinary:ℝ)/1000000000 ≤ _
  have hm : (c.ordinary:ℝ) ≤ cap := by exact_mod_cast ht
  have h := hbound N (lowerK c) ⟨hkl,hku⟩ he hlo hhi
  linarith

def InDomain (c : Cell) : Prop :=
  InBand c 171 15768 178450253 ∨
  InBand c 172 15776 172542421 ∨
  InBand c 172 15808 175261477 ∨
  InBand c 172 15840 177825502 ∨
  InBand c 173 15864 173105176 ∨
  InBand c 173 15904 176009396 ∨
  InBand c 173 15944 178693256 ∨
  InBand c 174 15960 173233347 ∨
  InBand c 174 15992 175212454 ∨
  InBand c 174 16016 176616261 ∨
  InBand c 174 16040 177939882 ∨
  InBand c 175 16048 171973227 ∨
  InBand c 175 16064 172824243 ∨
  InBand c 175 16080 173655748

theorem source_ordinary_lower (c : Cell) (hc : InDomain c)
    (N : ℕ) (he : Even N) (hcell : InCell c N) :
    (c.ordinary : ℝ)/valueScale ≤
      ordinaryPrimeSum (quadraticCell c) N (paperZ c) (paperY c) /
        normalizingMass (quadraticCell c) N (paperZ c) := by
  rcases hc with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13
  · exact source_of_interval c 171 15768 178450253 h0 Next321Bands.band_321_321 N he hcell
  · exact source_of_interval c 172 15776 172542421 h1 Next321Bands.band_322_325 N he hcell
  · exact source_of_interval c 172 15808 175261477 h2 Next321Bands.band_326_329 N he hcell
  · exact source_of_interval c 172 15840 177825502 h3 Next321Bands.band_330_332 N he hcell
  · exact source_of_interval c 173 15864 173105176 h4 Next321Bands.band_333_337 N he hcell
  · exact source_of_interval c 173 15904 176009396 h5 Next321Bands.band_338_342 N he hcell
  · exact source_of_interval c 173 15944 178693256 h6 Next321Bands.band_343_344 N he hcell
  · exact source_of_interval c 174 15960 173233347 h7 Next321Bands.band_345_348 N he hcell
  · exact source_of_interval c 174 15992 175212454 h8 Next321Bands.band_349_351 N he hcell
  · exact source_of_interval c 174 16016 176616261 h9 Next321Bands.band_352_354 N he hcell
  · exact source_of_interval c 174 16040 177939882 h10 Next321Bands.band_355_355 N he hcell
  · exact source_of_interval c 175 16048 171973227 h11 Next321Bands.band_356_357 N he hcell
  · exact source_of_interval c 175 16064 172824243 h12 Next321Bands.band_358_359 N he hcell
  · exact source_of_interval c 175 16080 173655748 h13 Next321Bands.band_360_360 N he hcell

def newCells : List Cell := [
  ⟨15768, 15776, 176684327, 166621269, 7790121, 1⟩,
  ⟨15776, 15784, 170262908, 159395288, 8902023, 1⟩,
  ⟨15784, 15792, 170914729, 160023720, 8811439, 1⟩,
  ⟨15792, 15800, 171566937, 160665151, 8724188, 1⟩,
  ⟨15800, 15808, 172214771, 161303854, 8631714, 1⟩,
  ⟨15808, 15816, 172856771, 161948351, 8543986, 1⟩,
  ⟨15816, 15824, 173496136, 162579141, 8457418, 1⟩,
  ⟨15824, 15832, 174132353, 163213268, 8414967, 1⟩,
  ⟨15832, 15840, 174763570, 163769551, 8412484, 1⟩,
  ⟨15840, 15848, 175393338, 164887100, 7809435, 1⟩,
  ⟨15848, 15856, 176025218, 165530299, 7730211, 1⟩,
  ⟨15856, 15864, 176657506, 166180254, 7654216, 1⟩,
  ⟨15864, 15872, 170315040, 160594307, 7207111, 1⟩,
  ⟨15872, 15880, 170953873, 162300538, 7406585, 1⟩,
  ⟨15880, 15888, 171589377, 162937822, 7344512, 1⟩,
  ⟨15888, 15896, 172222254, 163024779, 7829942, 1⟩,
  ⟨15896, 15904, 172850326, 163661137, 7764108, 1⟩,
  ⟨15904, 15912, 173475461, 164314704, 7699152, 1⟩,
  ⟨15912, 15920, 174101694, 164952056, 7635040, 1⟩,
  ⟨15920, 15928, 174729348, 165590273, 7571598, 1⟩,
  ⟨15928, 15936, 175357638, 166228813, 7508951, 1⟩,
  ⟨15936, 15944, 175979283, 164961106, 9357289, 1⟩,
  ⟨15944, 15952, 176596580, 165593764, 9277902, 1⟩,
  ⟨15952, 15960, 177211733, 166226778, 9199556, 1⟩,
  ⟨15960, 15968, 170944305, 160727840, 8611743, 1⟩,
  ⟨15968, 15976, 171565451, 161370025, 8537280, 1⟩,
  ⟨15976, 15984, 172187065, 161996495, 8463759, 1⟩,
  ⟨15984, 15992, 172810339, 162623815, 8391057, 1⟩,
  ⟨15992, 16000, 173434342, 163251456, 8319250, 1⟩,
  ⟨16000, 16008, 174053507, 163896088, 8248201, 1⟩,
  ⟨16008, 16016, 174667449, 164525204, 8177790, 1⟩,
  ⟨16016, 16024, 175279009, 165154679, 8107980, 1⟩,
  ⟨16024, 16032, 175887662, 165784974, 8039094, 1⟩,
  ⟨16032, 16040, 176491863, 166432029, 7971116, 1⟩,
  ⟨16040, 16048, 177094880, 167063298, 7904034, 1⟩,
  ⟨16048, 16056, 170899252, 161584432, 7384730, 1⟩,
  ⟨16056, 16064, 171518443, 162208585, 7320870, 1⟩,
  ⟨16064, 16072, 172135367, 162849427, 7257774, 1⟩,
  ⟨16072, 16080, 172746341, 163475051, 7195511, 1⟩,
  ⟨16080, 16088, 173354195, 163549727, 7679563, 1⟩]

theorem new_cells_exact : newCells = (paperCells.drop 321).take 40 := by decide +kernel
theorem new_cells_length : newCells.length = 40 := by decide +kernel
theorem new_cells_lower_selectors : newCells.map lowerK = [241, 241, 241, 241, 241, 242, 242, 242, 242, 242, 242, 242, 242, 243, 243, 243, 243, 243, 243, 243, 243, 244, 244, 244, 244, 244, 244, 244, 244, 244, 245, 245, 245, 245, 245, 245, 245, 245, 246, 246] := by decide +kernel
theorem new_cells_in_domain : ∀ c ∈ newCells, InDomain c := by
  simp only [newCells, List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, (by intro x hx; cases hx)⟩
  · exact (Or.inl (by unfold InBand lowerK; decide +kernel))
  · exact (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel)))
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
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel)))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel)))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel)))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel)))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel)))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel)))))))))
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
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel))))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InBand lowerK; decide +kernel))))))))))))))
  · unfold InDomain
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    unfold InBand lowerK
    decide +kernel
/-- Forty exact original source cells, with no free analytical or budget premise. -/
theorem paper_slice_ordinary_lower (c : Cell)
    (hc : c ∈ (paperCells.drop 321).take 40)
    (N : ℕ) (he : Even N) (hcell : InCell c N) :
    (c.ordinary : ℝ)/valueScale ≤
      ordinaryPrimeSum (quadraticCell c) N (paperZ c) (paperY c) /
        normalizingMass (quadraticCell c) N (paperZ c) := by
  apply source_ordinary_lower c _ N he hcell
  apply new_cells_in_domain c
  simpa only [new_cells_exact] using hc
end
end Section4.Next321Slice
