import Section4.PlainOrdinary167Bands
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
namespace Section4.PlainOrdinarySlice211
open Strategy
noncomputable section
/-- Exact original source parameters and shared certified endpoint bands. -/
def InDomain (c : Cell) : Prop :=
  quadraticCell c = true ∧
  (paperStrategy c).stepNum = 1 ∧ (paperStrategy c).stepDen = 8 ∧
  (paperStrategy c).zIndex = 44 ∧ (paperStrategy c).yIndex = 167 ∧
  c.hi ≤ 15360 ∧
  ((15316 ≤ c.lo ∧ c.ordinary ≤ 173568000) ∨
   (15344 ≤ c.lo ∧ c.ordinary ≤ 175063000))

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
  have hy' : paperY c = Real.exp (167/8) := by
    simp [paperY,SourceStrategy.y,SourceStrategy.step,hnum,hden,hy] <;> norm_num
  rw [hquad,hz',hy']
  change (c.ordinary:ℝ)/1000000000 ≤ _
  rcases hbands with hb | hb
  · have hlo : (15316/256:ℝ) ≤ Real.log (N:ℝ) := by
      have hn : (15316:ℝ) ≤ c.lo := by exact_mod_cast hb.1
      have hx := hcell.1
      change (c.lo:ℝ) ≤ 256*Real.log (N:ℝ) at hx
      linarith
    have hm : (c.ordinary:ℝ) ≤ 173568000 := by exact_mod_cast hb.2
    have h := PlainOrdinary167Bands.ordinary_lower_band0 he hlo hhi
    linarith
  · have hlo : (15344/256:ℝ) ≤ Real.log (N:ℝ) := by
      have hn : (15344:ℝ) ≤ c.lo := by exact_mod_cast hb.1
      have hx := hcell.1
      change (c.lo:ℝ) ≤ 256*Real.log (N:ℝ) at hx
      linarith
    have hm : (c.ordinary:ℝ) ≤ 175063000 := by exact_mod_cast hb.2
    have h := PlainOrdinary167Bands.ordinary_lower_band1 he hlo hhi
    linarith

def newCells : List Cell := [
  ⟨15316, 15320, 171543142, 163872995, 7530992, 1⟩,
  ⟨15320, 15324, 171873440, 164213984, 7494469, 1⟩,
  ⟨15324, 15328, 172205019, 164532541, 7457595, 1⟩,
  ⟨15328, 15332, 172535693, 163271344, 9012098, 1⟩,
  ⟨15332, 15336, 172864629, 163598690, 8971413, 1⟩,
  ⟨15336, 15340, 173191998, 163941914, 8920830, 1⟩,
  ⟨15340, 15344, 173517656, 164265376, 8874780, 1⟩,
  ⟨15344, 15348, 173842256, 164595953, 8830696, 1⟩,
  ⟨15348, 15352, 174165712, 166085768, 7714197, 1⟩,
  ⟨15352, 15356, 174488158, 166417652, 7680455, 1⟩,
  ⟨15356, 15360, 174810548, 166746734, 7638647, 1⟩]

theorem new_cells_exact : newCells = (paperCells.drop 211).take 11 := by decide +kernel
theorem new_cells_length : newCells.length = 11 := by decide +kernel
theorem new_cells_in_domain : ∀ c ∈ newCells, InDomain c := by
  unfold InDomain
  decide +kernel
/-- Only exact source membership, evenness and InCell; no free budget. -/
theorem paper_slice_ordinary_lower (c : Cell)
    (hc : c ∈ (paperCells.drop 211).take 11)
    (N : ℕ) (he : Even N) (hcell : InCell c N) :
    (c.ordinary : ℝ) / valueScale ≤
      ordinaryPrimeSum (quadraticCell c) N (paperZ c) (paperY c) /
        normalizingMass (quadraticCell c) N (paperZ c) := by
  apply source_ordinary_lower c _ N he hcell
  apply new_cells_in_domain c
  simpa only [new_cells_exact] using hc
end
end Section4.PlainOrdinarySlice211
