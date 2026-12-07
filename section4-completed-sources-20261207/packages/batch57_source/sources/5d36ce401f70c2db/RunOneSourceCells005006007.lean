import Section4.RunOneCell005
import Section4.RunOneCell006
import Section4.RunOneCell007
import Section4.StrategyResults
import Section4Integration.RunOneZ67Transport

/-! Exact source cells 5,6,7. Numeric z66 parent plus proved z67 transport;
no new triple estimate, no source-selector equality, no enlarged interval. -/
namespace Section4Integration.RunOneSourceCells005006007
open Section4 Section4.Strategy
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

def cell005 : Cell := ⟨11168, 11200, 190413514, 175695149, 6601766, 1⟩

theorem cell005_mem : cell005 ∈ paperCells := by decide

theorem cell005_eq_run001_getElem : paperCellsRun001[5]? = some cell005 := by decide

def strategy005 : SourceStrategy := ⟨1, 16, 12, 125, 71, 200, 67, 247, 4, false, true, [⟨29, 100, 202, 67⟩]⟩

theorem cell005_strategy : paperStrategy cell005 = strategy005 := by decide

theorem cell005_quadratic : quadraticCell cell005 = true := by decide

theorem cell005_z : paperZ cell005 = Real.exp (67/16) := by
  unfold paperZ
  rw [cell005_strategy]
  norm_num [strategy005, SourceStrategy.z, SourceStrategy.step]

theorem cell005_y : paperY cell005 = Real.exp (247/16) := by
  unfold paperY
  rw [cell005_strategy]
  norm_num [strategy005, SourceStrategy.y, SourceStrategy.step]

theorem cell005_contains_iff (N : ℕ) :
    InCell cell005 N ↔ 349/8 ≤ Real.log (N:ℝ) ∧ Real.log (N:ℝ) ≤ 175/4 := by
  change ((11168:ℝ) ≤ 256 * Real.log (N:ℝ) ∧
    256 * Real.log (N:ℝ) ≤ 11200) ↔ _
  constructor
  · rintro ⟨hl, hu⟩
    constructor <;> linarith
  · rintro ⟨hl, hu⟩
    constructor <;> linarith

/-- Full closed original source cell with exact z67 cutoff transport. -/
theorem cell005_source_ordinary_lower (N : ℕ) (he : Even N)
    (hc : InCell cell005 N) :
    (cell005.ordinary : ℝ) / valueScale ≤
      ordinaryPrimeSum (quadraticCell cell005) N (paperZ cell005) (paperY cell005) /
        normalizingMass (quadraticCell cell005) N (paperZ cell005) := by
  obtain ⟨hlo, hhi⟩ := (cell005_contains_iff N).mp hc
  rw [cell005_quadratic, cell005_z, cell005_y]
  rw [RunOneZ67Transport.normalized_ordinary_eq]
  convert Section4.RunOneCell005.ordinary_lower_printed he hlo hhi
    using 1 <;> norm_num [cell005, valueScale]

def cell006 : Cell := ⟨11200, 11232, 189006556, 174332792, 6297121, 1⟩

theorem cell006_mem : cell006 ∈ paperCells := by decide

theorem cell006_eq_run001_getElem : paperCellsRun001[6]? = some cell006 := by decide

def strategy006 : SourceStrategy := ⟨1, 16, 12, 125, 71, 200, 67, 248, 4, false, true, [⟨29, 100, 203, 67⟩]⟩

theorem cell006_strategy : paperStrategy cell006 = strategy006 := by decide

theorem cell006_quadratic : quadraticCell cell006 = true := by decide

theorem cell006_z : paperZ cell006 = Real.exp (67/16) := by
  unfold paperZ
  rw [cell006_strategy]
  norm_num [strategy006, SourceStrategy.z, SourceStrategy.step]

theorem cell006_y : paperY cell006 = Real.exp (31/2) := by
  unfold paperY
  rw [cell006_strategy]
  norm_num [strategy006, SourceStrategy.y, SourceStrategy.step]

theorem cell006_contains_iff (N : ℕ) :
    InCell cell006 N ↔ 175/4 ≤ Real.log (N:ℝ) ∧ Real.log (N:ℝ) ≤ 351/8 := by
  change ((11200:ℝ) ≤ 256 * Real.log (N:ℝ) ∧
    256 * Real.log (N:ℝ) ≤ 11232) ↔ _
  constructor
  · rintro ⟨hl, hu⟩
    constructor <;> linarith
  · rintro ⟨hl, hu⟩
    constructor <;> linarith

/-- Full closed original source cell with exact z67 cutoff transport. -/
theorem cell006_source_ordinary_lower (N : ℕ) (he : Even N)
    (hc : InCell cell006 N) :
    (cell006.ordinary : ℝ) / valueScale ≤
      ordinaryPrimeSum (quadraticCell cell006) N (paperZ cell006) (paperY cell006) /
        normalizingMass (quadraticCell cell006) N (paperZ cell006) := by
  obtain ⟨hlo, hhi⟩ := (cell006_contains_iff N).mp hc
  rw [cell006_quadratic, cell006_z, cell006_y]
  rw [RunOneZ67Transport.normalized_ordinary_eq]
  convert Section4.RunOneCell006.ordinary_lower_printed he hlo hhi
    using 1 <;> norm_num [cell006, valueScale]

def cell007 : Cell := ⟨11232, 11264, 187737922, 173606867, 5898781, 1⟩

theorem cell007_mem : cell007 ∈ paperCells := by decide

theorem cell007_eq_run001_getElem : paperCellsRun001[7]? = some cell007 := by decide

def strategy007 : SourceStrategy := ⟨1, 16, 12, 125, 71, 200, 67, 249, 4, false, true, [⟨29, 100, 203, 67⟩]⟩

theorem cell007_strategy : paperStrategy cell007 = strategy007 := by decide

theorem cell007_quadratic : quadraticCell cell007 = true := by decide

theorem cell007_z : paperZ cell007 = Real.exp (67/16) := by
  unfold paperZ
  rw [cell007_strategy]
  norm_num [strategy007, SourceStrategy.z, SourceStrategy.step]

theorem cell007_y : paperY cell007 = Real.exp (249/16) := by
  unfold paperY
  rw [cell007_strategy]
  norm_num [strategy007, SourceStrategy.y, SourceStrategy.step]

theorem cell007_contains_iff (N : ℕ) :
    InCell cell007 N ↔ 351/8 ≤ Real.log (N:ℝ) ∧ Real.log (N:ℝ) ≤ 44 := by
  change ((11232:ℝ) ≤ 256 * Real.log (N:ℝ) ∧
    256 * Real.log (N:ℝ) ≤ 11264) ↔ _
  constructor
  · rintro ⟨hl, hu⟩
    constructor <;> linarith
  · rintro ⟨hl, hu⟩
    constructor <;> linarith

/-- Full closed original source cell with exact z67 cutoff transport. -/
theorem cell007_source_ordinary_lower (N : ℕ) (he : Even N)
    (hc : InCell cell007 N) :
    (cell007.ordinary : ℝ) / valueScale ≤
      ordinaryPrimeSum (quadraticCell cell007) N (paperZ cell007) (paperY cell007) /
        normalizingMass (quadraticCell cell007) N (paperZ cell007) := by
  obtain ⟨hlo, hhi⟩ := (cell007_contains_iff N).mp hc
  rw [cell007_quadratic, cell007_z, cell007_y]
  rw [RunOneZ67Transport.normalized_ordinary_eq]
  convert Section4.RunOneCell007.ordinary_lower_printed he hlo hhi
    using 1 <;> norm_num [cell007, valueScale]

theorem batch_source_ordinary_lower (c : Cell)
    (hc : c ∈ [cell005, cell006, cell007])
    (N : ℕ) (he : Even N) (hn : InCell c N) :
    (c.ordinary : ℝ) / valueScale ≤
      ordinaryPrimeSum (quadraticCell c) N (paperZ c) (paperY c) /
        normalizingMass (quadraticCell c) N (paperZ c) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact cell005_source_ordinary_lower N he hn
  · exact cell006_source_ordinary_lower N he hn
  · exact cell007_source_ordinary_lower N he hn

end
end Section4Integration.RunOneSourceCells005006007
