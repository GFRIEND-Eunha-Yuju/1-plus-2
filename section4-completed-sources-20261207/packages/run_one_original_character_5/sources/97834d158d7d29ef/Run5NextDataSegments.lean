import Section4Integration.Run5NextCumulativeData

/-! Exact segment joins. Every rounding step is retained. -/
namespace Section4Integration.Run5NextDataSegments
open Run34IntervalData Run5NextCumulativeData
open FirstCellSignedCumulativeCertificate (radiusQ wide alpha paddingQ last)
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

def segmentData (b : ℕ → Data) (start : ℕ) : ℕ → Data → Data
  | 0, x => x
  | n+1, x => round (add (segmentData b start n x) (b (start+n)))

theorem sumData_add (b : ℕ → Data) (m n : ℕ) :
    sumData b (m+n) = segmentData b m n (sumData b m) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (fun s => round (add s (b (m+n)))) ih

def slopeTerm (j : Fin 5) (k : ℕ) : Data :=
  round (mul (capData j (radiusQ (k+1)))
    (sub (countData (wide (k+2)) (alpha (k+2)) (radiusQ (k+2)) (paddingQ (k+2)))
      (countData (wide (k+1)) (alpha (k+1)) (radiusQ (k+1)) (paddingQ (k+1)))))

def offsetTerm (j : Fin 5) (k : ℕ) : Data :=
  round (mul (capData j (radiusQ (k+1)))
    (sub (offsetData (wide (k+2)) (alpha (k+2)) (radiusQ (k+2)) (paddingQ (k+2)))
      (offsetData (wide (k+1)) (alpha (k+1)) (radiusQ (k+1)) (paddingQ (k+1)))))

theorem slopeData_eq (j : Fin 5) (s : Data) (h : sumData (slopeTerm j) last = s) :
    slopeData j = round (add (mul (capData j (radiusQ 0))
      (countData (wide 1) (alpha 1) (radiusQ 1) (paddingQ 1))) s) := by
  change round (add _ (sumData (slopeTerm j) last)) = _
  rw [h]

theorem interceptData_eq (j : Fin 5) (s : Data) (h : sumData (offsetTerm j) last = s) :
    interceptData j = round (add (mul (capData j (radiusQ 0))
      (offsetData (wide 1) (alpha 1) (radiusQ 1) (paddingQ 1))) s) := by
  change round (add _ (sumData (offsetTerm j) last)) = _
  rw [h]

end Section4Integration.Run5NextDataSegments
