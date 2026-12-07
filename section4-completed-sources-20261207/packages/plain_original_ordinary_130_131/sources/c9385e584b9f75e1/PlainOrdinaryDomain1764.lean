import Section4.PlainOrdinary1764
import Section4.StrategyResults

/-! A common numerical validity domain for the actual ordinary source.
The inherited bound retains signed-character costs, the whole middle debit,
ALL squares and unit/proper-prime-power deletion. Its lower-selector witness
K=232 need not equal the logged selector of a covered paper cell.
No imported proof or numerical certificate is recompiled in this extension. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000
namespace Section4.PlainOrdinaryDomain1764
open Strategy
noncomputable section

/-- Fixed, decidable source parameters and the already proved numerical bound.
This is not an AP, GRH, character-fee or free analytic-budget premise. -/
def InDomain (c : Cell) : Prop :=
  quadraticCell c = true ∧
  (paperStrategy c).stepNum = 1 ∧ (paperStrategy c).stepDen = 8 ∧
  (paperStrategy c).zIndex = 44 ∧ (paperStrategy c).yIndex = 165 ∧
  15168 ≤ c.lo ∧ c.hi ≤ 15360 ∧ c.ordinary ≤ 176400000

/-- One common lower theorem consumes the fixed domain, rather than rerunning
or copying the sieve/character/middle/correction argument for every cell. -/
theorem source_ordinary_lower (c : Cell) (hc : InDomain c)
    (N : ℕ) (he : Even N) (hcell : InCell c N) :
    (c.ordinary : ℝ) / valueScale ≤
      ordinaryPrimeSum (quadraticCell c) N (paperZ c) (paperY c) /
        normalizingMass (quadraticCell c) N (paperZ c) := by
  obtain ⟨hquad, hnum, hden, hz, hy, hl, hu, hm⟩ := hc
  have hlo : (237/4 : ℝ) ≤ Real.log (N:ℝ) := by
    have hn : (15168 : ℝ) ≤ c.lo := by exact_mod_cast hl
    have hx := hcell.1
    change (c.lo : ℝ) ≤ 256 * Real.log (N:ℝ) at hx
    linarith
  have hhi : Real.log (N:ℝ) ≤ (60 : ℝ) := by
    have hn : (c.hi : ℝ) ≤ 15360 := by exact_mod_cast hu
    have hx := hcell.2
    change 256 * Real.log (N:ℝ) ≤ (c.hi : ℝ) at hx
    linarith
  have hz' : paperZ c = Real.exp (11/2) := by
    simp [paperZ, SourceStrategy.z, SourceStrategy.step, hnum, hden, hz]
    <;> norm_num
  have hy' : paperY c = Real.exp (165/8) := by
    simp [paperY, SourceStrategy.y, SourceStrategy.step, hnum, hden, hy]
    <;> norm_num
  rw [hquad, hz', hy']
  have hmR : (c.ordinary : ℝ) ≤ 176400000 := by exact_mod_cast hm
  have hmain := PlainOrdinary1764.ordinary_lower_strict he hlo hhi
  change (c.ordinary : ℝ) / 1000000000 ≤ _
  linarith

/-- Full six-field original source cells, not just their printed endpoints. -/
def newCells : List Cell := [
  ⟨15196, 15197, 176290595, 167405134, 8755735, 1⟩,
  ⟨15197, 15198, 176374096, 167476776, 8749404, 1⟩]

theorem new_cells_exact : newCells = (paperCells.drop 130).take 2 := by
  decide +kernel

theorem new_cells_length : newCells.length = 2 := by decide +kernel

/-- Closed finite check against actual paperStrategy and all six source fields. -/
theorem new_cells_in_domain : ∀ c ∈ newCells, InDomain c := by
  unfold InDomain
  decide +kernel

/-- The only premises on N are evenness and membership in the original cell.
In particular there is no free numerical budget or chosen-selector premise. -/
theorem paper_slice_ordinary_lower (c : Cell)
    (hc : c ∈ (paperCells.drop 130).take 2)
    (N : ℕ) (he : Even N) (hcell : InCell c N) :
    (c.ordinary : ℝ) / valueScale ≤
      ordinaryPrimeSum (quadraticCell c) N (paperZ c) (paperY c) /
        normalizingMass (quadraticCell c) N (paperZ c) := by
  apply source_ordinary_lower c _ N he hcell
  apply new_cells_in_domain c
  simpa only [new_cells_exact] using hc

end
end Section4.PlainOrdinaryDomain1764
