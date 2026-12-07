import Section4.Next318Ordinary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
namespace Section4.Next318Slice
open scoped BigOperators Classical
open OrdinaryLowerParametric OrdinaryLowerNumerical
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section
open Strategy
/-- The original finite source domain; numerical budgets and cutoffs are unchanged. -/
def InDomain (c : Cell) : Prop :=
  quadraticCell c = true ∧
  (paperStrategy c).stepNum = 1 ∧ (paperStrategy c).stepDen = 8 ∧
  (paperStrategy c).zIndex = 46 ∧ (paperStrategy c).yIndex = 171 ∧
  15744 ≤ c.lo ∧ c.hi ≤ 15768 ∧ c.ordinary ≤ 176049695

theorem source_ordinary_lower (c : Cell) (hc : InDomain c)
    (N : ℕ) (he : Even N) (hcell : InCell c N) :
    (c.ordinary : ℝ) / valueScale ≤
      ordinaryPrimeSum (quadraticCell c) N (paperZ c) (paperY c) /
        normalizingMass (quadraticCell c) N (paperZ c) := by
  obtain ⟨hquad,hnum,hden,hz,hy,hl,hu,ht⟩ := hc
  have hlo : (123/2:ℝ) ≤ Real.log (N:ℝ) := by
    have hn : (15744:ℝ) ≤ c.lo := by exact_mod_cast hl
    have hx := hcell.1
    change (c.lo:ℝ) ≤ 256*Real.log (N:ℝ) at hx
    linarith
  have hhi : Real.log (N:ℝ) ≤ (1971/32:ℝ) := by
    have hn : (c.hi:ℝ) ≤ 15768 := by exact_mod_cast hu
    have hx := hcell.2
    change 256*Real.log (N:ℝ) ≤ (c.hi:ℝ) at hx
    linarith
  have hz' : paperZ c = Real.exp (46/8) := by
    simp [paperZ,SourceStrategy.z,SourceStrategy.step,hnum,hden,hz] <;> norm_num
  have hy' : paperY c = Real.exp (171/8) := by
    simp [paperY,SourceStrategy.y,SourceStrategy.step,hnum,hden,hy] <;> norm_num
  rw [hquad,hz',hy']
  change (c.ordinary:ℝ)/1000000000 ≤ _
  have hm : (c.ordinary:ℝ) ≤ 176049695 := by exact_mod_cast ht
  have h := Next318Ordinary.ordinary_lower he hlo hhi
  linarith

def newCells : List Cell := [
  ⟨15744, 15752, 174767582, 163771510, 8852253, 1⟩,
  ⟨15752, 15760, 175410543, 164408237, 8764080, 1⟩,
  ⟨15760, 15768, 176049695, 166230516, 7612661, 1⟩]

theorem new_cells_exact : newCells = (paperCells.drop 318).take 3 := by decide +kernel
theorem new_cells_length : newCells.length = 3 := by decide +kernel
theorem new_cells_in_domain : ∀ c ∈ newCells, InDomain c := by
  unfold InDomain
  decide +kernel
/-- Exact original paper cells; no free analytic or numerical budget premise. -/
theorem paper_slice_ordinary_lower (c : Cell)
    (hc : c ∈ (paperCells.drop 318).take 3)
    (N : ℕ) (he : Even N) (hcell : InCell c N) :
    (c.ordinary : ℝ) / valueScale ≤
      ordinaryPrimeSum (quadraticCell c) N (paperZ c) (paperY c) /
        normalizingMass (quadraticCell c) N (paperZ c) := by
  apply source_ordinary_lower c _ N he hcell
  apply new_cells_in_domain c
  simpa only [new_cells_exact] using hc
end
end Section4.Next318Slice
