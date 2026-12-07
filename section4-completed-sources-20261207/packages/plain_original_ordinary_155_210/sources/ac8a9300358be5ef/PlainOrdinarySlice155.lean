import Section4.PlainOrdinary166Bands
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
namespace Section4.PlainOrdinarySlice155
open Strategy
noncomputable section

/-- Only finite source parameters and three certified shared endpoint bands. -/
def InDomain (c : Cell) : Prop :=
  quadraticCell c = true ∧
  (paperStrategy c).stepNum = 1 ∧ (paperStrategy c).stepDen = 8 ∧
  (paperStrategy c).zIndex = 44 ∧ (paperStrategy c).yIndex = 166 ∧
  c.hi ≤ 15360 ∧
  ((15221 ≤ c.lo ∧ c.ordinary ≤ 174442000) ∨
   (15263 ≤ c.lo ∧ c.ordinary ≤ 177075000) ∨
   (15296 ≤ c.lo ∧ c.ordinary ≤ 179073000))

theorem source_ordinary_lower (c : Cell) (hc : InDomain c)
    (N : ℕ) (he : Even N) (hcell : InCell c N) :
    (c.ordinary : ℝ) / valueScale ≤
      ordinaryPrimeSum (quadraticCell c) N (paperZ c) (paperY c) /
        normalizingMass (quadraticCell c) N (paperZ c) := by
  obtain ⟨hquad,hnum,hden,hz,hy,hu,hbands⟩ := hc
  have hhi : Real.log (N:ℝ) ≤ (60:ℝ) := by
    have hn : (c.hi:ℝ) ≤ 15360 := by exact_mod_cast hu
    have hx := hcell.2
    change 256*Real.log (N:ℝ) ≤ (c.hi:ℝ) at hx
    linarith
  have hz' : paperZ c = Real.exp (11/2) := by
    simp [paperZ,SourceStrategy.z,SourceStrategy.step,hnum,hden,hz] <;> norm_num
  have hy' : paperY c = Real.exp (166/8) := by
    simp [paperY,SourceStrategy.y,SourceStrategy.step,hnum,hden,hy] <;> norm_num
  rw [hquad,hz',hy']
  change (c.ordinary:ℝ)/1000000000 ≤ _
  rcases hbands with hb | hb | hb
  · have hlo : (15221/256:ℝ) ≤ Real.log (N:ℝ) := by
      have hn : (15221:ℝ) ≤ c.lo := by exact_mod_cast hb.1
      have hx := hcell.1
      change (c.lo:ℝ) ≤ 256*Real.log (N:ℝ) at hx
      linarith
    have hm : (c.ordinary:ℝ) ≤ 174442000 := by exact_mod_cast hb.2
    have h := PlainOrdinary166Bands.ordinary_lower_band0 he hlo hhi
    linarith
  · have hlo : (15263/256:ℝ) ≤ Real.log (N:ℝ) := by
      have hn : (15263:ℝ) ≤ c.lo := by exact_mod_cast hb.1
      have hx := hcell.1
      change (c.lo:ℝ) ≤ 256*Real.log (N:ℝ) at hx
      linarith
    have hm : (c.ordinary:ℝ) ≤ 177075000 := by exact_mod_cast hb.2
    have h := PlainOrdinary166Bands.ordinary_lower_band1 he hlo hhi
    linarith
  · have hlo : (15296/256:ℝ) ≤ Real.log (N:ℝ) := by
      have hn : (15296:ℝ) ≤ c.lo := by exact_mod_cast hb.1
      have hx := hcell.1
      change (c.lo:ℝ) ≤ 256*Real.log (N:ℝ) at hx
      linarith
    have hm : (c.ordinary:ℝ) ≤ 179073000 := by exact_mod_cast hb.2
    have h := PlainOrdinary166Bands.ordinary_lower_band2 he hlo hhi
    linarith

/-- Exact six-field original cells, not rounded endpoint diagnostics. -/
def newCells : List Cell := [
  ⟨15221, 15222, 170985687, 162711144, 8225710, 1⟩,
  ⟨15222, 15223, 171069959, 162784127, 8219088, 1⟩,
  ⟨15223, 15224, 171154108, 162866534, 8208304, 1⟩,
  ⟨15224, 15225, 171238130, 162948958, 8197541, 1⟩,
  ⟨15225, 15226, 171322051, 163027972, 8189404, 1⟩,
  ⟨15226, 15227, 171405854, 163126978, 8178664, 1⟩,
  ⟨15227, 15228, 171489518, 163209473, 8167942, 1⟩,
  ⟨15228, 15229, 171573397, 163291933, 8157240, 1⟩,
  ⟨15229, 15230, 171657308, 163374411, 8146558, 1⟩,
  ⟨15230, 15231, 171741109, 163456901, 8135898, 1⟩,
  ⟨15231, 15232, 171824774, 163526049, 8131995, 1⟩,
  ⟨15232, 15233, 171908296, 163625737, 8121349, 1⟩,
  ⟨15233, 15234, 171991727, 163708240, 8110720, 1⟩,
  ⟨15234, 15235, 172075041, 163790766, 8100112, 1⟩,
  ⟨15235, 15236, 172158229, 163873307, 8089525, 1⟩,
  ⟨15236, 15237, 172241480, 163955853, 8078959, 1⟩,
  ⟨15237, 15238, 172325048, 164055013, 8068414, 1⟩,
  ⟨15238, 15239, 172408663, 164134197, 8060509, 1⟩,
  ⟨15239, 15240, 172492185, 164216776, 8049982, 1⟩,
  ⟨15240, 15241, 172575550, 164299372, 8039475, 1⟩,
  ⟨15241, 15242, 172658763, 164372080, 8033030, 1⟩,
  ⟨15242, 15243, 172742134, 164471825, 8022558, 1⟩,
  ⟨15243, 15244, 172825634, 164554493, 8011847, 1⟩,
  ⟨15244, 15245, 172909047, 164637123, 8001025, 1⟩,
  ⟨15245, 15246, 172992321, 164716369, 7993834, 1⟩,
  ⟨15246, 15247, 173075483, 164799025, 7983420, 1⟩,
  ⟨15247, 15248, 173159064, 164881683, 7973027, 1⟩,
  ⟨15248, 15249, 173242657, 164980997, 7962502, 1⟩,
  ⟨15249, 15250, 173326123, 165063679, 7951758, 1⟩,
  ⟨15250, 15251, 173409488, 165146384, 7941038, 1⟩,
  ⟨15251, 15252, 173492735, 165216200, 7938215, 1⟩,
  ⟨15252, 15253, 173575845, 165298910, 7927893, 1⟩,
  ⟨15253, 15254, 173658811, 165398804, 7917548, 1⟩,
  ⟨15254, 15255, 173742187, 165481562, 7906873, 1⟩,
  ⟨15255, 15256, 173825479, 165564312, 7896223, 1⟩,
  ⟨15256, 15257, 173909184, 165647080, 7885599, 1⟩,
  ⟨15257, 15258, 173992791, 165729857, 7874999, 1⟩,
  ⟨15258, 15259, 174076234, 165342279, 8377040, 1⟩,
  ⟨15259, 15260, 174159547, 165424949, 8365640, 1⟩,
  ⟨15260, 15261, 174242822, 165507582, 8354202, 1⟩,
  ⟨15261, 15262, 174326009, 165579548, 8347410, 1⟩,
  ⟨15262, 15263, 174409056, 165662204, 8336018, 1⟩,
  ⟨15263, 15264, 174492006, 165744862, 8324652, 1⟩,
  ⟨15264, 15268, 174574817, 166173362, 8330903, 1⟩,
  ⟨15268, 15272, 174904901, 166507211, 8294767, 1⟩,
  ⟨15272, 15276, 175233543, 166842765, 8286199, 1⟩,
  ⟨15276, 15280, 175560909, 167170867, 8245857, 1⟩,
  ⟨15280, 15284, 175887038, 167507916, 8206028, 1⟩,
  ⟨15284, 15288, 176212393, 167853372, 8166162, 1⟩,
  ⟨15288, 15292, 176537183, 168188571, 8131022, 1⟩,
  ⟨15292, 15296, 176860788, 168520497, 8087485, 1⟩,
  ⟨15296, 15300, 177183476, 168866619, 8048418, 1⟩,
  ⟨15300, 15304, 177505223, 169204859, 8009826, 1⟩,
  ⟨15304, 15308, 177826300, 169551164, 7971206, 1⟩,
  ⟨15308, 15312, 178147566, 169791442, 8015800, 1⟩,
  ⟨15312, 15316, 178468869, 170140544, 7973174, 1⟩]

theorem new_cells_exact : newCells = (paperCells.drop 155).take 56 := by decide +kernel
theorem new_cells_length : newCells.length = 56 := by decide +kernel
theorem new_cells_in_domain : ∀ c ∈ newCells, InDomain c := by
  unfold InDomain
  decide +kernel

/-- No free numerical, character, middle, GRH or AP hypothesis. -/
theorem paper_slice_ordinary_lower (c : Cell)
    (hc : c ∈ (paperCells.drop 155).take 56)
    (N : ℕ) (he : Even N) (hcell : InCell c N) :
    (c.ordinary : ℝ) / valueScale ≤
      ordinaryPrimeSum (quadraticCell c) N (paperZ c) (paperY c) /
        normalizingMass (quadraticCell c) N (paperZ c) := by
  apply source_ordinary_lower c _ N he hcell
  apply new_cells_in_domain c
  simpa only [new_cells_exact] using hc
end
end Section4.PlainOrdinarySlice155
