import Section4.PlainOrdinary167Upper61Bands
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
namespace Section4.PlainOrdinarySlice222
open Strategy
noncomputable section
/-- Exact source parameters and seven common, verified numerical domains. -/
def InDomain (c : Cell) : Prop :=
  quadraticCell c = true ∧
  (paperStrategy c).stepNum = 1 ∧ (paperStrategy c).stepDen = 8 ∧
  (paperStrategy c).zIndex = 44 ∧ (paperStrategy c).yIndex = 167 ∧
  c.hi ≤ 15616 ∧
  ((15360 ≤ c.lo ∧ c.ordinary ≤ 176297000) ∨
   (15376 ≤ c.lo ∧ c.ordinary ≤ 177127000) ∨
   (15386 ≤ c.lo ∧ c.ordinary ≤ 177633000) ∨
   (15392 ≤ c.lo ∧ c.ordinary ≤ 177934000) ∨
   (15396 ≤ c.lo ∧ c.ordinary ≤ 178126000) ∨
   (15398 ≤ c.lo ∧ c.ordinary ≤ 178222000) ∨
   (15400 ≤ c.lo ∧ c.ordinary ≤ 178325000))

theorem source_ordinary_lower (c : Cell) (hc : InDomain c)
    (N : ℕ) (he : Even N) (hcell : InCell c N) :
    (c.ordinary : ℝ) / valueScale ≤
      ordinaryPrimeSum (quadraticCell c) N (paperZ c) (paperY c) /
        normalizingMass (quadraticCell c) N (paperZ c) := by
  obtain ⟨hquad,hnum,hden,hz,hy,hu,hbands⟩ := hc
  have hhi : Real.log (N:ℝ) ≤ (61:ℝ) := by
    have hn : (c.hi:ℝ) ≤ 15616 := by exact_mod_cast hu
    have hx := hcell.2
    change 256*Real.log (N:ℝ) ≤ (c.hi:ℝ) at hx
    linarith
  have hz' : paperZ c = Real.exp (11/2) := by
    simp [paperZ,SourceStrategy.z,SourceStrategy.step,hnum,hden,hz] <;> norm_num
  have hy' : paperY c = Real.exp (167/8) := by
    simp [paperY,SourceStrategy.y,SourceStrategy.step,hnum,hden,hy] <;> norm_num
  rw [hquad,hz',hy']
  change (c.ordinary:ℝ)/1000000000 ≤ _
  rcases hbands with hb | hb | hb | hb | hb | hb | hb
  · have hlo : (15360/256:ℝ) ≤ Real.log (N:ℝ) := by
      have hn : (15360:ℝ) ≤ c.lo := by exact_mod_cast hb.1
      have hx := hcell.1
      change (c.lo:ℝ) ≤ 256*Real.log (N:ℝ) at hx
      linarith
    have hm : (c.ordinary:ℝ) ≤ 176297000 := by exact_mod_cast hb.2
    have h := PlainOrdinary167Upper61Bands.ordinary_lower_band0 he hlo hhi
    linarith
  · have hlo : (15376/256:ℝ) ≤ Real.log (N:ℝ) := by
      have hn : (15376:ℝ) ≤ c.lo := by exact_mod_cast hb.1
      have hx := hcell.1
      change (c.lo:ℝ) ≤ 256*Real.log (N:ℝ) at hx
      linarith
    have hm : (c.ordinary:ℝ) ≤ 177127000 := by exact_mod_cast hb.2
    have h := PlainOrdinary167Upper61Bands.ordinary_lower_band1 he hlo hhi
    linarith
  · have hlo : (15386/256:ℝ) ≤ Real.log (N:ℝ) := by
      have hn : (15386:ℝ) ≤ c.lo := by exact_mod_cast hb.1
      have hx := hcell.1
      change (c.lo:ℝ) ≤ 256*Real.log (N:ℝ) at hx
      linarith
    have hm : (c.ordinary:ℝ) ≤ 177633000 := by exact_mod_cast hb.2
    have h := PlainOrdinary167Upper61Bands.ordinary_lower_band2 he hlo hhi
    linarith
  · have hlo : (15392/256:ℝ) ≤ Real.log (N:ℝ) := by
      have hn : (15392:ℝ) ≤ c.lo := by exact_mod_cast hb.1
      have hx := hcell.1
      change (c.lo:ℝ) ≤ 256*Real.log (N:ℝ) at hx
      linarith
    have hm : (c.ordinary:ℝ) ≤ 177934000 := by exact_mod_cast hb.2
    have h := PlainOrdinary167Upper61Bands.ordinary_lower_band3 he hlo hhi
    linarith
  · have hlo : (15396/256:ℝ) ≤ Real.log (N:ℝ) := by
      have hn : (15396:ℝ) ≤ c.lo := by exact_mod_cast hb.1
      have hx := hcell.1
      change (c.lo:ℝ) ≤ 256*Real.log (N:ℝ) at hx
      linarith
    have hm : (c.ordinary:ℝ) ≤ 178126000 := by exact_mod_cast hb.2
    have h := PlainOrdinary167Upper61Bands.ordinary_lower_band4 he hlo hhi
    linarith
  · have hlo : (15398/256:ℝ) ≤ Real.log (N:ℝ) := by
      have hn : (15398:ℝ) ≤ c.lo := by exact_mod_cast hb.1
      have hx := hcell.1
      change (c.lo:ℝ) ≤ 256*Real.log (N:ℝ) at hx
      linarith
    have hm : (c.ordinary:ℝ) ≤ 178222000 := by exact_mod_cast hb.2
    have h := PlainOrdinary167Upper61Bands.ordinary_lower_band5 he hlo hhi
    linarith
  · have hlo : (15400/256:ℝ) ≤ Real.log (N:ℝ) := by
      have hn : (15400:ℝ) ≤ c.lo := by exact_mod_cast hb.1
      have hx := hcell.1
      change (c.lo:ℝ) ≤ 256*Real.log (N:ℝ) at hx
      linarith
    have hm : (c.ordinary:ℝ) ≤ 178325000 := by exact_mod_cast hb.2
    have h := PlainOrdinary167Upper61Bands.ordinary_lower_band6 he hlo hhi
    linarith

def newCells : List Cell := [
  ⟨15360, 15362, 175131064, 165530296, 9112817, 1⟩,
  ⟨15362, 15364, 175291357, 165691839, 9090455, 1⟩,
  ⟨15364, 15366, 175451406, 165859349, 9072158, 1⟩,
  ⟨15366, 15368, 175611012, 166022357, 9048725, 1⟩,
  ⟨15368, 15370, 175770185, 166184015, 9026544, 1⟩,
  ⟨15370, 15372, 175929627, 166363551, 9003230, 1⟩,
  ⟨15372, 15374, 176089506, 166526642, 8980033, 1⟩,
  ⟨15374, 15376, 176248817, 166676933, 8963226, 1⟩,
  ⟨15376, 15378, 176408321, 166856116, 8940129, 1⟩,
  ⟨15378, 15380, 176567789, 167019263, 8917147, 1⟩,
  ⟨15380, 15382, 176727220, 167198955, 8894280, 1⟩,
  ⟨15382, 15384, 176887089, 167349354, 8925661, 1⟩,
  ⟨15384, 15386, 177046520, 167500990, 8908069, 1⟩,
  ⟨15386, 15388, 177205453, 167680224, 8885517, 1⟩,
  ⟨15388, 15390, 177364853, 167842505, 8863605, 1⟩,
  ⟨15390, 15392, 177524964, 168005800, 8841168, 1⟩,
  ⟨15392, 15394, 177684655, 168185769, 8818845, 1⟩,
  ⟨15394, 15396, 177844054, 168336923, 8802125, 1⟩,
  ⟨15396, 15398, 178003059, 168310256, 8979012, 1⟩,
  ⟨15398, 15400, 178161509, 168473436, 8956298, 1⟩,
  ⟨15400, 15402, 178319456, 168636549, 8933696, 1⟩]

theorem new_cells_exact : newCells = (paperCells.drop 222).take 21 := by decide +kernel
theorem new_cells_length : newCells.length = 21 := by decide +kernel
theorem new_cells_in_domain : ∀ c ∈ newCells, InDomain c := by
  unfold InDomain
  decide +kernel
/-- Only exact source membership, Even and InCell; no free numerical budget. -/
theorem paper_slice_ordinary_lower (c : Cell)
    (hc : c ∈ (paperCells.drop 222).take 21)
    (N : ℕ) (he : Even N) (hcell : InCell c N) :
    (c.ordinary : ℝ) / valueScale ≤
      ordinaryPrimeSum (quadraticCell c) N (paperZ c) (paperY c) /
        normalizingMass (quadraticCell c) N (paperZ c) := by
  apply source_ordinary_lower c _ N he hcell
  apply new_cells_in_domain c
  simpa only [new_cells_exact] using hc
end
end Section4.PlainOrdinarySlice222
