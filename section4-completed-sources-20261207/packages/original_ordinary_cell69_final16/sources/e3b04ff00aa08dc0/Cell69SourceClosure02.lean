import Ordinary69.Prefix64MiddleClosure02
import Ordinary69.RescaledSifted
import Ordinary69.SquareAssembly
import Section4.StrategyResults

/-! Source-only closure of the original six-field ordinary cell69.
No new numerical premises, cutoffs, lower selectors or budgets are used.
This file is not an acceptance record and has not been compiled. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000
namespace Ordinary69.Cell69SourceClosure02
open Section4 Section4.Strategy
open Section4.OrdinaryLowerParametric Section4.OrdinaryLowerNumerical
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
open scoped BigOperators Classical
noncomputable section

/-- Fixed arithmetic is discharged here, not requested as a hypothesis. -/
lemma fixed_budget_margin :
    (202884263/1000000000:ℝ) <
      999462/1000000 - Prefix64MiddleClosure02.middleBound -
        SquareAssembly.squareDeletionBound := by
  norm_num [Prefix64MiddleClosure02.middleBound,
    SquareAssembly.squareDeletionBound, SquareAssembly.headWeight]

/-- The actual ordinary prime sum on the unchanged closed cell interval. -/
theorem actual_ordinary_lower {N : ℕ} (he : Even N)
    (hlo : 233/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 117/2) :
    (202884263/1000000000:ℝ) <
      ordinaryPrimeSum true N (Real.exp (11/2)) (Real.exp (81/4)) /
        normalizingMass true N (Real.exp (11/2)) := by
  have hN := positive_N N (by linarith)
  have hm := normalizingMass_pos true hN (Real.exp (11/2))
  have hl := RescaledSifted.normalized_sifted_lower_999462 N hlo
    (show Real.log (N:ℝ) ≤ 60 by linarith)
  have hb := div_le_div_of_nonneg_right
    (ordinaryPrimeSum_ge_raw_sub_deletion true hN he
      (Real.exp (11/2)) (Real.exp (81/4))) hm.le
  rw [sub_div, rawScore_eq_siftedA true he, sub_div, sub_div] at hb
  have hmid := Prefix64MiddleClosure02.actual_middle_upper hlo
    (show Real.log (N:ℝ) ≤ 60 by linarith)
  have hc := SquareAssembly.normalized_square_add_deletion_lt he hlo hhi
  rw [add_div] at hc
  change (∑ q ∈ ChenSections.LowerCounting.sievePrimes N (Real.exp (11/2))
      (fun q => (q:ℝ) ≤ Real.exp (81/4)), siftedA true N (Real.exp (11/2)) q) / 2 /
      normalizingMass true N (Real.exp (11/2)) ≤ _ at hmid
  change (∑ q ∈ ChenSections.LowerCounting.sievePrimes N (Real.exp (11/2))
      (fun _ => True), siftedA true N (Real.exp (11/2)) (q*q)) /
      normalizingMass true N (Real.exp (11/2)) +
      deletionLoss true N / normalizingMass true N (Real.exp (11/2)) <
        SquareAssembly.squareDeletionBound at hc
  linarith only [hl, hb, hmid, hc, fixed_budget_margin]

/-- All six original fields, not merely the ordinary target. -/
def cell69 : Cell := ⟨14912, 14976, 202884263, 172809452, 11087088, 1⟩

lemma cell69_strategy :
    quadraticCell cell69 = true ∧
    (paperStrategy cell69).stepNum = 1 ∧
    (paperStrategy cell69).stepDen = 8 ∧
    (paperStrategy cell69).zIndex = 44 ∧
    (paperStrategy cell69).yIndex = 162 := by
  decide +kernel

lemma cell69_cutoffs :
    paperZ cell69 = Real.exp (11/2) ∧
    paperY cell69 = Real.exp (81/4) := by
  obtain ⟨_, hnum, hden, hz, hy⟩ := cell69_strategy
  constructor
  · simp [paperZ, SourceStrategy.z, SourceStrategy.step, hnum, hden, hz] <;> ring_nf
  · simp [paperY, SourceStrategy.y, SourceStrategy.step, hnum, hden, hy] <;> ring_nf

/-- Kernel computation binds all six fields to the original zero-based index. -/
lemma cell69_at_original_index : paperCells[69]? = some cell69 := by
  decide +kernel

lemma cell69_mem_paperCells : cell69 ∈ paperCells := by
  decide +kernel

/-- Exact source-analytic ordinary field for the original six-field cell. -/
theorem cell69_source_ordinary_lower (N : ℕ) (he : Even N)
    (hcell : InCell cell69 N) :
    (cell69.ordinary:ℝ)/valueScale ≤
      ordinaryPrimeSum (quadraticCell cell69) N (paperZ cell69) (paperY cell69) /
        normalizingMass (quadraticCell cell69) N (paperZ cell69) := by
  have hlo0 := hcell.1
  have hhi0 := hcell.2
  change (14912:ℝ) ≤ 256*Real.log (N:ℝ) at hlo0
  change 256*Real.log (N:ℝ) ≤ (14976:ℝ) at hhi0
  have hlo : 233/4 ≤ Real.log (N:ℝ) := by linarith
  have hhi : Real.log (N:ℝ) ≤ 117/2 := by linarith
  rw [cell69_strategy.1, cell69_cutoffs.1, cell69_cutoffs.2]
  change (202884263/1000000000:ℝ) ≤ _
  exact (actual_ordinary_lower he hlo hhi).le

/-- Direct adapter for a consumer selecting original table index69. -/
theorem original_index_source_ordinary_lower (c : Cell)
    (hc : paperCells[69]? = some c) (N : ℕ) (he : Even N)
    (hcell : InCell c N) :
    (c.ordinary:ℝ)/valueScale ≤
      ordinaryPrimeSum (quadraticCell c) N (paperZ c) (paperY c) /
        normalizingMass (quadraticCell c) N (paperZ c) := by
  have heq : cell69 = c := Option.some.inj (cell69_at_original_index.symm.trans hc)
  subst c
  exact cell69_source_ordinary_lower N he hcell

end
end Ordinary69.Cell69SourceClosure02
