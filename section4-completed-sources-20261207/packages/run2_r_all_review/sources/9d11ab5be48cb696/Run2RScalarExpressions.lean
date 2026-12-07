import Section4Integration.Run2RMomentCertificates
import TripleScalarExpr435

/-! Rational certificates for the actual R carrier.  The finite expressions
are exactly the signed-Abel ceilings, including the closed-left endpoint fee.
No moment value, enclosure, or character budget is assumed by callers. -/
namespace Section4Integration.Run2RScalarExpressions
open Real Section4Integration.Run2RMomentCertificates TripleScalarGrid435 TripleScalarExpr435
open Section4.IntervalArithmetic Section4Integration.PrimeMomentRounding
open FirstCellRMomentCertificates (companionCap)
open TripleRealBinAbel435
open Section4Integration.RosserProductionWeights Section4Integration.RosserRetainedProduction
open scoped BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

def upperTick (i : Fin 5) : ℤ := ![79160, 70910, 64010, 57910, 54360] i

def edgeTick (i : Fin 5) (k : ℕ) : ℤ :=
  max 48968 (min (upperTick i) (48950 + 25*(k:ℤ)))

theorem upperTick_value (i : Fin 5) :
    (upperTick i:ℝ)/3200 = upperLog i := by
  fin_cases i <;> norm_num [upperTick, upperLog_eq]

theorem edgeTick_value (i : Fin 5) (k : ℕ) :
    (edgeTick i k:ℝ)/3200 = rEdge i k := by
  unfold edgeTick rEdge
  rw [Int.cast_max, Int.cast_min, ← max_div_div_right (by norm_num : (0:ℝ)≤3200),
    ← min_div_div_right (by norm_num : (0:ℝ)≤3200), upperTick_value]
  have h : ((48950 + 25*(k:ℤ) : ℤ):ℝ)/3200 = (1958+(k:ℝ))/128 := by
    push_cast
    ring
  rw [h]
  norm_num

noncomputable def weight (companion : Bool) (i : Fin 5) (k : ℕ) : ℝ :=
  if companion then rCompanionWeight i k else 1

noncomputable def boundary (companion : Bool) (i : Fin 5) : ℝ :=
  if companion then rCompanionBoundary i else 1/exp (6121/400)

noncomputable def ceiling (companion : Bool) (i : Fin 5) : ℝ :=
  boundary companion i + abelUpper (rEdge i) (weight companion i) (rCount i)

theorem ceiling_false (i : Fin 5) : ceiling false i = rDiagonalCeiling i := rfl
theorem ceiling_true (i : Fin 5) : ceiling true i = rCompanionCeiling i := rfl

def weightExpr (companion : Bool) (i : Fin 5) (k : ℕ) : Expr :=
  if companion then .mul (.rat 2) (.maximum (.rat 0)
    (.sub (.exponential (upperTick i + edgeTick i k))
      (.exponential (2*edgeTick i (k-1))))) else .rat 1

theorem sqrt_exp_eq (x : ℝ) : sqrt (exp x) = exp (x/2) := by
  have h : exp x = (exp (x/2))^2 := by rw [← exp_nat_mul]; congr 1; norm_num; ring
  rw [h, sqrt_sq (exp_nonneg _)]

theorem weightExpr_value (companion : Bool) (i : Fin 5) (k : ℕ) :
    (weightExpr companion i k).value = weight companion i k := by
  cases companion
  · simp [weightExpr,weight,Expr.value]
  · simp only [weightExpr,weight,ite_true,Expr.value,
      rCompanionWeight,companionCap,Rat.cast_ofNat,Rat.cast_zero]
    rw [sqrt_exp_eq,sqrt_exp_eq,← exp_add]
    congr 3
    · congr 1
      rw [← upperTick_value, ← edgeTick_value]
      push_cast
      ring
    · congr 1
      rw [← edgeTick_value]
      push_cast
      ring

def boundaryExpr (companion : Bool) (i : Fin 5) : Expr :=
  if companion then .maximum (.rat 0) (.mul (.rat 2)
    (.sub (.exponential (upperTick i - 48968)) (.rat 1)))
  else .exponential (-97936)

theorem boundaryExpr_value (companion : Bool) (i : Fin 5) :
    (boundaryExpr companion i).value = boundary companion i := by
  cases companion
  · simp only [boundaryExpr,boundary,Bool.false_eq_true,ite_false,Expr.value]
    rw [one_div, ← exp_neg]
    congr 1
    norm_num
  · simp only [boundaryExpr,boundary,ite_true,Expr.value,
      rCompanionBoundary,Rat.cast_zero,Rat.cast_ofNat,Rat.cast_one]
    rw [sqrt_exp_eq,sqrt_exp_eq,← exp_sub]
    congr 3
    rw [← upperTick_value]
    push_cast
    ring

def coeffExpr (companion : Bool) (i : Fin 5) (k : ℕ) : Expr :=
  .sub (if 1≤k then .mul (weightExpr companion i k)
      (.exponential (4*(edgeTick i k-edgeTick i (k-1)))) else .rat 0)
    (if k<rCount i then weightExpr companion i (k+1) else .rat 0)

theorem coeffExpr_value (companion : Bool) (i : Fin 5) (k : ℕ) :
    (coeffExpr companion i k).value =
      normalizedCoeff (rEdge i) (weight companion i) (rCount i) k := by
  unfold coeffExpr normalizedCoeff
  simp only [Expr.value]
  congr 1
  · split_ifs <;> simp only [Expr.value,weightExpr_value,Rat.cast_zero]
    congr 2
    rw [← edgeTick_value, ← edgeTick_value]
    push_cast
    ring
  · split_ifs <;> simp only [Expr.value,weightExpr_value,Rat.cast_zero]

def termExpr (companion : Bool) (i : Fin 5) (k : ℕ) : Expr :=
  .maximum (.mul (coeffExpr companion i k) (momentExpr true 1 (edgeTick i k)))
    (.mul (coeffExpr companion i k) (momentExpr false 1 (edgeTick i k)))

theorem termExpr_value (companion : Bool) (i : Fin 5) (k : ℕ) :
    (termExpr companion i k).value =
      max (normalizedCoeff (rEdge i) (weight companion i) (rCount i) k *
        TripleEnvelope435.momentUpper 1 (rEdge i k))
      (normalizedCoeff (rEdge i) (weight companion i) (rCount i) k *
        TripleEnvelope435.momentLower 1 (rEdge i k)) := by
  simp [termExpr,Expr.value,coeffExpr_value,momentExpr_value,edgeTick_value]

def totalGrid (companion : Bool) (i : Fin 5) : GridInterval :=
  (boundaryExpr companion i).grid.add
    ⟨∑ k ∈ Finset.Icc 0 (rCount i), ((termExpr companion i k).grid).lo,
     ∑ k ∈ Finset.Icc 0 (rCount i), ((termExpr companion i k).grid).hi⟩

theorem totalGrid_sound (companion : Bool) (i : Fin 5) :
    GridEncloses precision (totalGrid companion i) (ceiling companion i) := by
  have hs : GridEncloses precision
      ⟨∑ k ∈ Finset.Icc 0 (rCount i), ((termExpr companion i k).grid).lo,
       ∑ k ∈ Finset.Icc 0 (rCount i), ((termExpr companion i k).grid).hi⟩
      (abelUpper (rEdge i) (weight companion i) (rCount i)) := by
    apply (grid_encloses_iff precision_pos _ _).2
    constructor
    · simp only [Int.cast_sum,abelUpper,Finset.sum_mul]
      apply Finset.sum_le_sum
      intro k _
      simpa only [termExpr_value] using
        ((grid_encloses_iff precision_pos _ _).1 (Expr.sound (termExpr companion i k))).1
    · simp only [Int.cast_sum,abelUpper,Finset.sum_mul]
      apply Finset.sum_le_sum
      intro k _
      simpa only [termExpr_value] using
        ((grid_encloses_iff precision_pos _ _).1 (Expr.sound (termExpr companion i k))).2
  simpa only [totalGrid,ceiling,boundaryExpr_value] using
    grid_add_encloses precision_pos (Expr.sound (boundaryExpr companion i)) hs

theorem ceiling_le_of_check (companion : Bool) (i : Fin 5) (b : ℤ)
    (hb : (totalGrid companion i).hi ≤ b) :
    ceiling companion i ≤ (b:ℝ)/(precision:ℝ) := by
  exact (totalGrid_sound companion i).2.trans
    (div_le_div_of_nonneg_right (by exact_mod_cast hb) (by exact_mod_cast precision_pos.le))

/-- Upper endpoint of a bounded chunk of the same finite Abel sum. -/
def sumHi (companion : Bool) (i : Fin 5) (start n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range n, (termExpr companion i (start+k)).grid.hi

theorem sumHi_add (companion : Bool) (i : Fin 5) (start a b : ℕ) :
    sumHi companion i start (a+b) =
      sumHi companion i start a + sumHi companion i (start+a) b := by
  simp only [sumHi, Finset.sum_range_add, Nat.add_assoc]

theorem sumHi_le_add (companion : Bool) (i : Fin 5)
    (start a b : ℕ) (u v : ℤ)
    (ha : sumHi companion i start a ≤ u)
    (hb : sumHi companion i (start+a) b ≤ v) :
    sumHi companion i start (a+b) ≤ u+v := by
  rw [sumHi_add]
  exact add_le_add ha hb

theorem totalGrid_hi (companion : Bool) (i : Fin 5) :
    (totalGrid companion i).hi = (boundaryExpr companion i).grid.hi +
      sumHi companion i 0 (rCount i+1) := by
  have h : Finset.Icc 0 (rCount i) = Finset.range (rCount i+1) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_range]
    omega
  simp only [totalGrid, GridInterval.add, sumHi, h, Nat.zero_add]

theorem totalGrid_le_of_parts
    (companion : Bool) (i : Fin 5)
    (boundaryBound sumBound : ℤ) {cap : ℤ}
    (hb : (boundaryExpr companion i).grid.hi ≤ boundaryBound)
    (hs : sumHi companion i 0 (rCount i+1) ≤ sumBound)
    (ht : boundaryBound+sumBound ≤ cap) :
    (totalGrid companion i).hi ≤ cap := by
  rw [totalGrid_hi]
  exact (add_le_add hb hs).trans ht

/-- The actual broad-ramp carrier span, encoded on the same certified grid. -/
def spanExpr (i : Fin 5) : Expr :=
  .sub (.exponential (2*upperTick i)) (.exponential 97936)

theorem spanExpr_value (i : Fin 5) :
    (spanExpr i).value = Section4Integration.Run2RMomentCertificates.rSpan i := by
  simp only [spanExpr, Expr.value, Section4Integration.Run2RMomentCertificates.rSpan]
  congr 1
  · congr 1
    rw [← upperTick_value]
    push_cast
    ring
  · congr 1
    norm_num


end Section4Integration.Run2RScalarExpressions
