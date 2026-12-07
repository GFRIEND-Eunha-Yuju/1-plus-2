import Section4Integration.Run5NextRectangleCap
import Section4Integration.Run34AbelBound

/-! One signed cumulative enclosure per group for original cell 5.
The Abel form bounds cap times signed count increments, keeping both ends. -/
namespace Section4Integration.Run5NextCumulative
open ChenSections.LowerRowProof FirstCellSignedRational FirstCellSignedScalars
open SourceCumulativeZeroEnvelope SourceSignedPrimeEnvelope SourceVariablePoisson
open Run5NextParameterBridge Run5NextRectangleCap Run34AbelBound
open Run1OwnedGroups Run1RampSubdivision FirstCellSignedCumulativeCertificate
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 65536

def slopeBound (i : Fin 1) (j : Fin 5) (k : ℕ) (hk : k < 80) : Bound
    (cumulativeSlope wide (fun n => sourceAlpha (alpha n)) (fun n => (paddingQ n:ℝ))
      (1/100) (logY (sourceIndex i)) (narrowUpper (sourceIndex i) j k)
      (fun n => (radiusQ n:ℝ)) last) :=
  abelBound (fun n => actualCapBound i j k hk (radiusQ n))
    (fun n => countSlopeBound (wide n) (alpha n) (radiusQ n) (paddingQ n)) last

def offsetBound (i : Fin 1) (j : Fin 5) (k : ℕ) (hk : k < 80) : Bound
    (signedCumulativeOffsetCeiling wide alpha (fun n => (paddingQ n:ℝ))
      (1/100) (logY (sourceIndex i)) (narrowUpper (sourceIndex i) j k)
      (fun n => (radiusQ n:ℝ)) last) :=
  abelBound (fun n => actualCapBound i j k hk (radiusQ n))
    (fun n => signedOffsetBound (wide n) (alpha n) (radiusQ n) (paddingQ n)) last

def referenceSlope (j : Fin 5) := slopeBound 0 j 0 (by decide)
def referenceOffset (j : Fin 5) := offsetBound 0 j 0 (by decide)

theorem slope_same (i : Fin 1) (j : Fin 5) (k : ℕ) (hk : k < 80) :
    SameData (slopeBound i j k hk) (referenceSlope j) :=
  same_abel (fun n => same_data i j k hk (radiusQ n)) (fun _ => ⟨rfl,rfl,rfl⟩) last

theorem offset_same (i : Fin 1) (j : Fin 5) (k : ℕ) (hk : k < 80) :
    SameData (offsetBound i j k hk) (referenceOffset j) :=
  same_abel (fun n => same_data i j k hk (radiusQ n)) (fun _ => ⟨rfl,rfl,rfl⟩) last

theorem actual_slope_le (i : Fin 1) (j : Fin 5) (k : ℕ) (hk : k < 80)
    (hv : (referenceSlope j).valid = true) :
    cumulativeSlope wide (fun n => sourceAlpha (alpha n)) (fun n => (paddingQ n:ℝ))
      (1/100) (logY (sourceIndex i)) (narrowUpper (sourceIndex i) j k)
      (fun n => (radiusQ n:ℝ)) last ≤ ((referenceSlope j).hi:ℝ) := by
  have h := slope_same i j k hk
  have hs := ((slopeBound i j k hk).sound (h.2.2.trans hv)).2
  simpa only [h.2.1] using hs

theorem actual_offset_le (i : Fin 1) (j : Fin 5) (k : ℕ) (hk : k < 80)
    (hv : (referenceOffset j).valid = true) :
    cumulativeOffset wide (fun n => sourceAlpha (alpha n)) (fun n => (paddingQ n:ℝ))
      (1/100) (logY (sourceIndex i)) (narrowUpper (sourceIndex i) j k)
      (fun n => (radiusQ n:ℝ)) last ≤ ((referenceOffset j).hi:ℝ) := by
  have h := offset_same i j k hk
  have hs := ((offsetBound i j k hk).sound (h.2.2.trans hv)).2
  have hA : (1/100:ℝ) < (logY (sourceIndex i):ℝ) := by
    have ha := lower_in_rectangle i
    have : (lowerMin:ℝ) ≤ (logY (sourceIndex i):ℝ) := by exact_mod_cast ha.1
    norm_num [lowerMin] at this
    linarith
  have hAU : (logY (sourceIndex i):ℝ) ≤ narrowUpper (sourceIndex i) j k := by
    have ha : (logY (sourceIndex i):ℝ) ≤ (lowerMax:ℝ) := by
      exact_mod_cast (lower_in_rectangle i).2
    have hu := (narrow_upper_in_rectangle i j k hk).1
    have hgap : lowerMax ≤ upperMin j := by
      fin_cases j <;> norm_num [lowerMax,upperMin,upperBase]
    have hr : (lowerMax:ℝ) ≤ (upperMin j:ℝ) := by exact_mod_cast hgap
    exact ha.trans (hr.trans hu)
  have hm : Monotone (fun n => (radiusQ n:ℝ)) := by
    intro a b hab
    exact Rat.cast_le.mpr (radiusQ_mono hab)
  have hz : (radiusQ 0:ℝ) = 0 := by rw [radiusQ_zero]; norm_num
  exact (cumulativeOffset_le_signedCeiling wide alpha (fun n => (paddingQ n:ℝ))
    (by norm_num) hA hAU config.padding_ge (fun n => (radiusQ n:ℝ)) hm hz last).trans
      (by simpa only [h.2.1] using hs)

def slopeCeiling : Fin 5 → ℚ := ![660/1000,620/1000,580/1000,520/1000,480/1000]
def offsetCeiling : Fin 5 → ℚ := ![1100/1000,1050/1000,1000/1000,1050/1000,1150/1000]

end
end Section4Integration.Run5NextCumulative
