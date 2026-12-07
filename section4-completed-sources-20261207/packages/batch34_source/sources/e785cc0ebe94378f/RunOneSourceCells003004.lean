import Section4.RunOneCell003
import Section4.RunOneCell004
import Section4.StrategyResults

/-! Exact ordinary source fields for zero-based cells 3 and 4. No triple bound
or equality of the alternative numeric selector with the source selector is asserted. -/
namespace Section4Integration.RunOneSourceCells003004
open Section4 Section4.Strategy
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

def cell003 : Cell := ⟨11104, 11136, 188095213, 172440174, 7042071, 1⟩

theorem cell003_mem : cell003 ∈ paperCells := by decide

theorem cell003_eq_run001_getElem : paperCellsRun001[3]? = some cell003 := by decide

def strategy003 : SourceStrategy := ⟨1, 16, 12, 125, 71, 200, 66, 246, 4, false, true, [⟨29, 100, 201, 66⟩]⟩

theorem cell003_strategy : paperStrategy cell003 = strategy003 := by decide

theorem cell003_quadratic : quadraticCell cell003 = true := by decide

theorem cell003_z : paperZ cell003 = Real.exp (33/8) := by
  unfold paperZ
  rw [cell003_strategy]
  norm_num [strategy003, SourceStrategy.z, SourceStrategy.step]

theorem cell003_y : paperY cell003 = Real.exp (123/8) := by
  unfold paperY
  rw [cell003_strategy]
  norm_num [strategy003, SourceStrategy.y, SourceStrategy.step]

theorem cell003_contains_iff (N : ℕ) :
    InCell cell003 N ↔ 347/8 ≤ Real.log (N:ℝ) ∧ Real.log (N:ℝ) ≤ 87/2 := by
  change ((11104:ℝ) ≤ 256 * Real.log (N:ℝ) ∧
    256 * Real.log (N:ℝ) ≤ 11136) ↔ _
  constructor
  · rintro ⟨hl, hu⟩
    constructor <;> linarith
  · rintro ⟨hl, hu⟩
    constructor <;> linarith

/-- Original source lower field over the whole closed cell, without a numeric premise. -/
theorem cell003_source_ordinary_lower (N : ℕ) (he : Even N)
    (hc : InCell cell003 N) :
    (cell003.ordinary : ℝ) / valueScale ≤
      ordinaryPrimeSum (quadraticCell cell003) N (paperZ cell003) (paperY cell003) /
        normalizingMass (quadraticCell cell003) N (paperZ cell003) := by
  obtain ⟨hlo, hhi⟩ := (cell003_contains_iff N).mp hc
  rw [cell003_quadratic, cell003_z, cell003_y]
  convert Section4.RunOneCell003.ordinary_lower_printed he hlo hhi
    using 1 <;> norm_num [cell003, valueScale]

def cell004 : Cell := ⟨11136, 11168, 186792856, 171642998, 6598319, 1⟩

theorem cell004_mem : cell004 ∈ paperCells := by decide

theorem cell004_eq_run001_getElem : paperCellsRun001[4]? = some cell004 := by decide

def strategy004 : SourceStrategy := ⟨1, 16, 12, 125, 71, 200, 66, 247, 4, false, true, [⟨29, 100, 201, 66⟩]⟩

theorem cell004_strategy : paperStrategy cell004 = strategy004 := by decide

theorem cell004_quadratic : quadraticCell cell004 = true := by decide

theorem cell004_z : paperZ cell004 = Real.exp (33/8) := by
  unfold paperZ
  rw [cell004_strategy]
  norm_num [strategy004, SourceStrategy.z, SourceStrategy.step]

theorem cell004_y : paperY cell004 = Real.exp (247/16) := by
  unfold paperY
  rw [cell004_strategy]
  norm_num [strategy004, SourceStrategy.y, SourceStrategy.step]

theorem cell004_contains_iff (N : ℕ) :
    InCell cell004 N ↔ 87/2 ≤ Real.log (N:ℝ) ∧ Real.log (N:ℝ) ≤ 349/8 := by
  change ((11136:ℝ) ≤ 256 * Real.log (N:ℝ) ∧
    256 * Real.log (N:ℝ) ≤ 11168) ↔ _
  constructor
  · rintro ⟨hl, hu⟩
    constructor <;> linarith
  · rintro ⟨hl, hu⟩
    constructor <;> linarith

/-- Original source lower field over the whole closed cell, without a numeric premise. -/
theorem cell004_source_ordinary_lower (N : ℕ) (he : Even N)
    (hc : InCell cell004 N) :
    (cell004.ordinary : ℝ) / valueScale ≤
      ordinaryPrimeSum (quadraticCell cell004) N (paperZ cell004) (paperY cell004) /
        normalizingMass (quadraticCell cell004) N (paperZ cell004) := by
  obtain ⟨hlo, hhi⟩ := (cell004_contains_iff N).mp hc
  rw [cell004_quadratic, cell004_z, cell004_y]
  convert Section4.RunOneCell004.ordinary_lower_printed he hlo hhi
    using 1 <;> norm_num [cell004, valueScale]

/-- The two exact source cells are distinct and both covered, not all paperCells. -/
theorem batch_source_ordinary_lower (c : Cell) (hc : c ∈ [cell003, cell004])
    (N : ℕ) (he : Even N) (hn : InCell c N) :
    (c.ordinary : ℝ) / valueScale ≤
      ordinaryPrimeSum (quadraticCell c) N (paperZ c) (paperY c) /
        normalizingMass (quadraticCell c) N (paperZ c) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact cell003_source_ordinary_lower N he hn
  · exact cell004_source_ordinary_lower N he hn

end
end Section4Integration.RunOneSourceCells003004
