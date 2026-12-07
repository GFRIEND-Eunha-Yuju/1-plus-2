import Section4Integration.Run34IntervalData
import Section4Integration.Run5NextCumulative

/-! Data-only evaluation for one shared signed Abel enclosure per group. -/
namespace Section4Integration.Run5NextCumulativeData
open ChenSections.LowerRowProof FirstCellSignedScalars
open Run34IntervalData Run5NextParameterBridge
open FirstCellSignedCumulativeCertificate (radiusQ paddingQ wide alpha last)
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 65536

def piData : Data := ⟨314159265358979323846/10^20,314159265358979323847/10^20,true⟩
def countData (w : Bool) (s : Fin 7) (r e : ℚ) : Data :=
  if w then
    round (div (exactQ (2*r+2*e))
      (mul (exactQ 2) (sub (sub piData (exactQ (alphaQ s/e)))
        (exactQ (alphaQ s/(2*r+e))))))
  else exactQ ((alphaQ s^2+r^2)/(2*alphaQ s))
def offsetLogData (w : Bool) (r e : ℚ) : Data :=
  if w then logarithm (1+(r+e)/4) else exactQ 0
def offsetData (w : Bool) (s : Fin 7) (r e : ℚ) : Data :=
  round (mul (countData w s r e) (add (exactQ (signedZeroCeiling s)) (offsetLogData w r e)))

def sumData (b : ℕ → Data) : ℕ → Data
  | 0 => exactQ 0
  | n+1 => round (add (sumData b n) (b n))
def abelData (a c : ℕ → Data) (n : ℕ) : Data :=
  round (add (mul (a 0) (c 1))
    (sumData (fun k => round (mul (a (k+1)) (sub (c (k+2)) (c (k+1))))) n))
def capData (j : Fin 5) (t : ℚ) : Data :=
  cap (boxQ lowerMin lowerMax) (boxQ (upperMin j) (upperMax j)) t
def slopeData (j : Fin 5) : Data :=
  abelData (fun n => capData j (radiusQ n))
    (fun n => countData (wide n) (alpha n) (radiusQ n) (paddingQ n)) last
def interceptData (j : Fin 5) : Data :=
  abelData (fun n => capData j (radiusQ n))
    (fun n => offsetData (wide n) (alpha n) (radiusQ n) (paddingQ n)) last

@[simp] theorem data_count (w : Bool) (s : Fin 7) (r e : ℚ) :
    data (FirstCellSignedRational.countSlopeBound w s r e) = countData w s r e := by
  cases w <;> rfl
@[simp] theorem data_offsetLog (w : Bool) (r e : ℚ) :
    data (FirstCellSignedRational.offsetLogBound w r e) = offsetLogData w r e := by
  cases w <;> rfl
@[simp] theorem data_offset (w : Bool) (s : Fin 7) (r e : ℚ) :
    data (FirstCellSignedRational.signedOffsetBound w s r e) = offsetData w s r e := by
  cases w <;> rfl
@[simp] theorem data_sum {x : ℕ → ℝ} (b : ∀ n, Bound (x n)) (n : ℕ) :
    data (FirstCellSignedRational.sumBound b n) = sumData (fun k => data (b k)) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [FirstCellSignedRational.sumBound,data_transport,data_round,data_add,ih,sumData]
@[simp] theorem data_abel {a c : ℕ → ℝ} (ab : ∀ n, Bound (a n))
    (cb : ∀ n, Bound (c n)) (n : ℕ) :
    data (Run34AbelBound.abelBound ab cb n) = abelData (fun k => data (ab k)) (fun k => data (cb k)) n := by
  simp only [Run34AbelBound.abelBound,data_transport,data_round,data_add,data_mul,data_sum,data_sub,abelData]
@[simp] theorem data_actualCap (i : Fin 1) (j : Fin 5) (k : ℕ) (hk : k<80) (t : ℚ) :
    data (Run5NextRectangleCap.actualCapBound i j k hk t) = capData j t := by
  simp only [Run5NextRectangleCap.actualCapBound,data_cap,data_box,capData]

theorem data_slope (j : Fin 5) : data (Run5NextCumulative.referenceSlope j) = slopeData j := by
  calc
    _ = abelData
        (fun n => data (Run5NextRectangleCap.actualCapBound 0 j 0 (by decide) (radiusQ n)))
        (fun n => data (FirstCellSignedRational.countSlopeBound
          (wide n) (alpha n) (radiusQ n) (paddingQ n))) last :=
      data_abel (fun n => Run5NextRectangleCap.actualCapBound 0 j 0 (by decide) (radiusQ n))
        (fun n => FirstCellSignedRational.countSlopeBound
          (wide n) (alpha n) (radiusQ n) (paddingQ n)) last
    _ = _ := by simp only [data_actualCap, data_count, slopeData]

theorem data_intercept (j : Fin 5) : data (Run5NextCumulative.referenceOffset j) = interceptData j := by
  calc
    _ = abelData
        (fun n => data (Run5NextRectangleCap.actualCapBound 0 j 0 (by decide) (radiusQ n)))
        (fun n => data (FirstCellSignedRational.signedOffsetBound
          (wide n) (alpha n) (radiusQ n) (paddingQ n))) last :=
      data_abel (fun n => Run5NextRectangleCap.actualCapBound 0 j 0 (by decide) (radiusQ n))
        (fun n => FirstCellSignedRational.signedOffsetBound
          (wide n) (alpha n) (radiusQ n) (paddingQ n)) last
    _ = _ := by simp only [data_actualCap, data_offset, interceptData]

def Certificate (j : Fin 5) : Prop :=
  (slopeData j).valid = true ∧ (interceptData j).valid = true ∧
  (slopeData j).hi ≤ Run5NextCumulative.slopeCeiling j ∧
  (interceptData j).hi ≤ Run5NextCumulative.offsetCeiling j
instance (j : Fin 5) : Decidable (Certificate j) := inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

theorem reference_checked_of_data (j : Fin 5) (h : Certificate j) :
    (Run5NextCumulative.referenceSlope j).valid = true ∧
    (Run5NextCumulative.referenceOffset j).valid = true ∧
    (Run5NextCumulative.referenceSlope j).hi ≤ Run5NextCumulative.slopeCeiling j ∧
    (Run5NextCumulative.referenceOffset j).hi ≤ Run5NextCumulative.offsetCeiling j := by
  have hv := congrArg Data.valid (data_slope j)
  have ho := congrArg Data.valid (data_intercept j)
  have hs := congrArg Data.hi (data_slope j)
  have hc := congrArg Data.hi (data_intercept j)
  exact ⟨hv.trans h.1,ho.trans h.2.1,hs.le.trans h.2.2.1,hc.le.trans h.2.2.2⟩

end Section4Integration.Run5NextCumulativeData
