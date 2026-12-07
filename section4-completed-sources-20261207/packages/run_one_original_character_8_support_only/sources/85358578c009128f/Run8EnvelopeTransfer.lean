import Section4Integration.Run34Tail
import Section4Integration.Run8Corrections
import Section4Integration.Run8ParameterBridge

/-! The genuine narrow and eighty-shift envelopes on original cell 8.
Only the signed cumulative slope and offset bounds are premises here. -/
namespace Section4Integration.Run8EnvelopeTransfer
open Run8ParameterBridge Run1OwnedGroups Run1CharacterParameters
open Run1SignedEnvelope Run1RampSubdivision SourceSignedPrimeEnvelope
open SourceVariablePoisson FirstCellSignedCumulativeCertificate
open SharpPrimePlateauEnvelope.Shells FirstCellCorrectionScalars
open scoped BigOperators
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 65536

def deletedUnit : ℚ := 321878/10000000000

theorem geometry (i : Fin 1) (j : Fin 5) (k : ℕ) (hk : k < 80) :
    (246:ℝ)/16 ≤ (logY (sourceIndex i):ℝ) ∧
    16 ≤ narrowUpper (sourceIndex i) j k ∧
    narrowUpper (sourceIndex i) j k ≤ (252:ℝ)/10 ∧
    (logRight (sourceIndex i):ℝ) ≤ 45 := by
  have ha : (lowerMin:ℝ) ≤ (logY (sourceIndex i):ℝ) := by
    exact_mod_cast (lower_in_rectangle i).1
  have hu := narrow_upper_in_rectangle i j k hk
  have hmin : (16:ℚ) ≤ upperMin j := by
    fin_cases j <;> norm_num [upperMin,upperBase]
  have hmax : upperMax j ≤ (252:ℚ)/10 := by
    fin_cases j <;> norm_num [upperMax,upperBase]
  refine ⟨?_,?_,?_,?_⟩
  · norm_num only [lowerMin, Rat.cast_div, Rat.cast_ofNat] at ha
    linarith only [ha]
  · exact (show (16:ℝ) ≤ (upperMin j:ℝ) by exact_mod_cast hmin).trans hu.1
  · apply hu.2.trans
    have hr : (upperMax j:ℝ) ≤ (((252:ℚ)/10:ℚ):ℝ) := Rat.cast_le.mpr hmax
    norm_num only [Rat.cast_div,Rat.cast_ofNat] at hr
    convert hr using 1 <;> norm_num
  · fin_cases i <;> norm_num [sourceIndex,logRight]

theorem narrow_bounds (i : Fin 1) (j : Fin 5) (k : ℕ) (hk : k < 80)
    (f : ℕ) (hf : 0 < f) (s c : ℝ) (hs : 0 ≤ s) (hc : 0 ≤ c)
    (hcs : cumulativeSlope wide (fun n => sourceAlpha (alpha n)) (fun n => (paddingQ n:ℝ))
      (1/100) (logY (sourceIndex i)) (narrowUpper (sourceIndex i) j k)
      (fun n => (radiusQ n:ℝ)) last ≤ s)
    (hco : cumulativeOffset wide (fun n => sourceAlpha (alpha n)) (fun n => (paddingQ n:ℝ))
      (1/100) (logY (sourceIndex i)) (narrowUpper (sourceIndex i) j k)
      (fun n => (radiusQ n:ℝ)) last ≤ c) :
    narrowB config (sourceIndex i) j k ≤ s+(Run34Tail.slopeCeiling:ℝ) ∧
    narrowA config f (sourceIndex i) j k ≤
      (s+(Run34Tail.slopeCeiling:ℝ)+(deletedUnit:ℝ))*Real.log (f:ℝ) + c+3/5 := by
  obtain ⟨hA,hU0,hU,hb⟩ := geometry i j k hk
  have hq := Run34Tail.quadratic_bounds _ _ hA hU0
  have ht := Run34Tail.tailSlope_le _ hq.2
  have ho := Run34Tail.tailOffset_le_13_100 _ hq.1 hq.2
  have hAU := Run1SignedEnvelope.narrowUpper_ge (sourceIndex i) j k
  have hcorr := Run8Corrections.small_corrections _ _ _ hA hU hAU hb f hf
  have hlf : 0 ≤ Real.log (f:ℝ) := Real.log_nonneg (by exact_mod_cast hf)
  have hB : narrowB config (sourceIndex i) j k ≤ s+(Run34Tail.slopeCeiling:ℝ) := by
    change cumulativeSlope _ _ _ _ _ _ _ _ + tailSlope (radiusQ (last+1)) 1 _ ≤ _
    rw [last_radius]
    norm_num only [Rat.cast_ofNat]
    exact add_le_add hcs ht
  refine ⟨hB,?_⟩
  have hBm := mul_le_mul_of_nonneg_right hB hlf
  have hpos : 0 ≤ (s+(Run34Tail.slopeCeiling:ℝ)+(deletedUnit:ℝ))*Real.log (f:ℝ) + c+3/5 := by
    have ht0 : (0:ℝ) ≤ (Run34Tail.slopeCeiling:ℝ) := by
      norm_num [Run34Tail.slopeCeiling,FirstCellSignedTailRational.tailFactorQ]
    have hd0 : (0:ℝ) ≤ (deletedUnit:ℝ) := by norm_num [deletedUnit]
    positivity
  unfold narrowA intercept
  apply max_le hpos
  change narrowB config (sourceIndex i) j k * Real.log (f:ℝ) +
    cumulativeOffset wide (fun n => sourceAlpha (alpha n)) (fun n => (paddingQ n:ℝ))
      (1/100) (logY (sourceIndex i)) (narrowUpper (sourceIndex i) j k)
      (fun n => (radiusQ n:ℝ)) last + tailOffset (radiusQ (last+1)) 1 _ + _ + _ + _ + _ ≤ _
  rw [last_radius]
  norm_num only [Rat.cast_ofNat]
  change _ ≤ (deletedUnit:ℝ) * Real.log (f:ℝ) + 45/100 at hcorr
  linarith only [hBm,hco,ho,hcorr]

end
end Section4Integration.Run8EnvelopeTransfer
