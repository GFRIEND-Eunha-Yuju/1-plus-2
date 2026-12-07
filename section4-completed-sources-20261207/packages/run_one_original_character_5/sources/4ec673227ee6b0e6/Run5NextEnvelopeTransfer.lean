import Section4Integration.Run34Tail
import Section4Integration.Run5NextCorrections

/-! The genuine narrow and eighty-shift envelopes on original cell 5.
Only the signed cumulative slope and offset bounds are premises here. -/
namespace Section4Integration.Run5NextEnvelopeTransfer
open Run5NextParameterBridge Run1OwnedGroups Run1CharacterParameters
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
    narrowUpper (sourceIndex i) j k ≤ (251:ℝ)/10 ∧
    (logRight (sourceIndex i):ℝ) ≤ 44 := by
  have ha : (lowerMin:ℝ) ≤ (logY (sourceIndex i):ℝ) := by
    exact_mod_cast (lower_in_rectangle i).1
  have hu := narrow_upper_in_rectangle i j k hk
  have hmin : (16:ℚ) ≤ upperMin j := by
    fin_cases j <;> norm_num [upperMin,upperBase]
  have hmax := Run5NextCorrections.rectangle_upper_le j
  refine ⟨?_,?_,?_,?_⟩
  · norm_num only [lowerMin, Rat.cast_div, Rat.cast_ofNat] at ha
    linarith only [ha]
  · exact (show (16:ℝ) ≤ (upperMin j:ℝ) by exact_mod_cast hmin).trans hu.1
  · apply hu.2.trans
    have hr : (upperMax j:ℝ) ≤ (((251:ℚ)/10:ℚ):ℝ) := Rat.cast_le.mpr hmax
    norm_num only [Rat.cast_div,Rat.cast_ofNat] at hr
    exact hr
  · fin_cases i <;> norm_num [sourceIndex,logRight]

theorem small_corrections (A U b : ℝ) (hA : 246/16 ≤ A) (hU : U ≤ 251/10)
    (hAU : A ≤ U) (hb : b ≤ 44) (f : ℕ) (hf : 0 < f) :
    Real.log ((U+1/100)/(A-1/100))*Real.exp (-(A-1/100)/2)/
        (1-Real.exp (-2*(A-1/100))) +
      (b+Real.log (f:ℝ))*Real.exp (-(A-1/100)/2)/(A-1/100) +
      Section4.ShortWindow.reciprocalMass (Section4.PlateauPrimePowers.squareRootSet (1/100) A U)/2 +
      SharpPrimePlateauEnvelope.sharpPowerFee (A-1/100) ≤
        (deletedUnit:ℝ)*Real.log (f:ℝ) + 42/100 := by
  have ha : 0 < A-1/100 := by linarith
  have hratio : 0 < (U+1/100)/(A-1/100) := div_pos (by linarith) ha
  have hratio2 : (U+1/100)/(A-1/100) ≤ 2 := by
    apply (div_le_iff₀ ha).mpr
    linarith
  have hlog : Real.log ((U+1/100)/(A-1/100)) ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos hratio]
  have hlog0 : 0 ≤ Real.log ((U+1/100)/(A-1/100)) := by
    apply Real.log_nonneg
    apply (le_div_iff₀ ha).mpr
    linarith
  have htrain0 : 0 ≤ Real.exp (-(A-1/100)/2)/(1-Real.exp (-2*(A-1/100))) := by
    apply div_nonneg (Real.exp_pos _).le
    exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
  have htrain := mul_le_mul hlog (Run5NextCorrections.train_factor_le A hA) htrain0 (by norm_num : (0:ℝ) ≤ 1)
  have hfR : (1:ℝ) ≤ f := by exact_mod_cast hf
  have hlf : 0 ≤ Real.log (f:ℝ) := Real.log_nonneg hfR
  have hdel := Run5NextCorrections.deleted_unit_le A hA
  have hd0 : 0 ≤ Real.exp (-(A-1/100)/2)/(A-1/100) := div_nonneg (Real.exp_pos _).le ha.le
  have hbase := mul_le_mul_of_nonneg_right hb hd0
  have h44 := mul_le_mul_of_nonneg_left hdel (by norm_num : (0:ℝ) ≤ 44)
  have hlogdel := mul_le_mul_of_nonneg_left hdel hlf
  have hsquare := Run5NextCorrections.square_mass_le A U hA hU
  have hpower := Run5NextCorrections.power_fee_le A hA
  norm_num only [one_mul, trivialTrainUpper] at htrain
  dsimp only [deletedUnit]
  push_cast
  simp only [div_eq_mul_inv] at htrain hbase h44 hlogdel hsquare hpower ⊢
  nlinarith only [htrain, hbase, h44, hlogdel, hsquare, hpower]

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
  have hcorr := small_corrections _ _ _ hA hU hAU hb f hf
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
  linarith only [hBm,hco,ho,hcorr]

end
end Section4Integration.Run5NextEnvelopeTransfer
