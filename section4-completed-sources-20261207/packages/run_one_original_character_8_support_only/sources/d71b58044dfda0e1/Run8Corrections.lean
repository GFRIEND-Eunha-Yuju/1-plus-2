import Section4Integration.Run67Corrections

/-! Original-cell-8 correction domain. The already proved 240000 prime-square
prefix is imported unchanged. A new coarse integer tail to 300000 covers the
larger endpoint; no prime list or old Numeric proof is regenerated.
The correction cap is 0.45 (the coarse terms do not imply 0.42); together
with the existing 0.13 tail it still fits the unchanged 0.60 intercept.
The original paper character allowance is not changed. -/
namespace Section4Integration.Run8Corrections
open FirstCellCorrectionScalars FirstCellPowerFeeRational SharpPrimePlateauEnvelope
open FirstCellSquareScalars Section4.PlateauPrimePowers Section4.ShortWindow
open ChenSections.LowerRowProof
open scoped BigOperators
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
export Run67Corrections (power_fee_le deleted_unit_le train_factor_le)

private theorem log_upper_checked :
    (Bound.logarithm 300000).valid = true ∧
    (2521:ℚ)/200 < (Bound.logarithm 300000).lo := by decide +kernel

private theorem exp_upper (U : ℝ) (hU : U ≤ (252:ℝ)/10) :
    Real.exp ((U+1/100)/2) < (300000:ℝ) := by
  have h := (Bound.logarithm 300000).sound log_upper_checked.1
  have hl : (2521:ℝ)/200 < ((Bound.logarithm 300000).lo:ℝ) := by
    have hc : (((2521:ℚ)/200:ℚ):ℝ) < ((Bound.logarithm 300000).lo:ℝ) :=
      Rat.cast_lt.mpr log_upper_checked.2
    norm_num only [Rat.cast_div, Rat.cast_ofNat] at hc
    exact hc
  have he := Real.exp_lt_exp.mpr (show (U+1/100)/2 < Real.log (300000:ℝ) by
    norm_num only [Rat.cast_ofNat] at h
    linarith [h.1])
  simpa only [Real.exp_log (by norm_num : (0:ℝ) < 300000)] using he

private theorem square_subset (A U : ℝ) (hA : (246:ℝ)/16 ≤ A) (hU : U ≤ (252:ℝ)/10) :
    squareRootSet (1/100) A U ⊆
      (primeChunk 2039 (240000-2039)).toFinset ∪ Finset.Ico 240000 300000 := by
  intro p hp
  obtain ⟨hprime,hlo,hhi⟩ := squareRootSet_log_bounds hp
  have hpR : (0:ℝ)<p := by exact_mod_cast hprime.pos
  have hlower : (2038:ℝ)<p := by
    apply exp_lower_firstCell.trans_le
    have hl := Real.exp_le_exp.mpr hlo
    rw [Real.exp_log hpR] at hl
    exact (Real.exp_le_exp.mpr (by linarith : (381/50:ℝ) ≤ (A-1/100)/2)).trans hl
  have hupper : (p:ℝ)<300000 := by
    have hu := Real.exp_le_exp.mpr hhi
    rw [Real.exp_log hpR] at hu
    exact hu.trans_lt (exp_upper U hU)
  have hnlo : 2038 < p := by exact_mod_cast hlower
  have hnhi : p < 300000 := by exact_mod_cast hupper
  by_cases hp : p < 240000
  · apply Finset.mem_union_left
    exact List.mem_toFinset.mpr (mem_primeChunk.mpr ⟨hprime,by omega,by omega⟩)
  · exact Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨by omega,hnhi⟩)

theorem square_mass_le (A U : ℝ) (hA : (246:ℝ)/16 ≤ A) (hU : U ≤ (252:ℝ)/10) :
    reciprocalMass (squareRootSet (1/100) A U)/2 ≤ (3:ℝ)/8 := by
  let P := (primeChunk 2039 (240000-2039)).toFinset
  let T := Finset.Ico 240000 300000
  have hsub : reciprocalMass (squareRootSet (1/100) A U) ≤ reciprocalMass (P ∪ T) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (square_subset A U hA hU)
    intro p _ _
    positivity
  have hunion : reciprocalMass (P ∪ T) ≤ reciprocalMass P + reciprocalMass T := by
    have hd : Disjoint P T := by
      apply Finset.disjoint_left.mpr
      intro p hp ht
      have hp1 := (mem_primeChunk.mp (List.mem_toFinset.mp hp)).2.2
      have ht1 := (Finset.mem_Ico.mp ht).1
      omega
    unfold reciprocalMass
    rw [Finset.sum_union hd]
  have hprefix : reciprocalMass P ≤ (483448549511597321:ℝ)/10^18 := by
    have h := reciprocalMass_primeChunk_le 2039 (240000-2039)
    change reciprocalMass P ≤ (intervalWeight 2039 240000:ℝ)/(scale:ℝ) at h
    rw [Run2ShiftedEnvelope.square_extension_5] at h
    convert h using 1 <;> norm_num [FirstCellSquareScalars.scale]
  have htail : reciprocalMass T ≤ (1:ℝ)/4 := by
    calc
      _ ≤ ∑ _p ∈ T, (1:ℝ)/240000 := by
        apply Finset.sum_le_sum
        intro p hp
        have hl : 240000 ≤ p := (Finset.mem_Ico.mp hp).1
        simpa only [one_div] using
          (one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 240000)
            (show (240000:ℝ) ≤ (p:ℝ) by exact_mod_cast hl))
      _ = _ := by norm_num [T]
  linarith


def deletedUnit : ℚ := 321878/10000000000

theorem small_corrections (A U b : ℝ) (hA : 246/16 ≤ A) (hU : U ≤ 252/10)
    (hAU : A ≤ U) (hb : b ≤ 45) (f : ℕ) (hf : 0 < f) :
    Real.log ((U+1/100)/(A-1/100))*Real.exp (-(A-1/100)/2)/
        (1-Real.exp (-2*(A-1/100))) +
      (b+Real.log (f:ℝ))*Real.exp (-(A-1/100)/2)/(A-1/100) +
      Section4.ShortWindow.reciprocalMass (Section4.PlateauPrimePowers.squareRootSet (1/100) A U)/2 +
      SharpPrimePlateauEnvelope.sharpPowerFee (A-1/100) ≤
        (deletedUnit:ℝ)*Real.log (f:ℝ) + 45/100 := by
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
  have htrain := mul_le_mul hlog (train_factor_le A hA) htrain0 (by norm_num : (0:ℝ) ≤ 1)
  have hfR : (1:ℝ) ≤ f := by exact_mod_cast hf
  have hlf : 0 ≤ Real.log (f:ℝ) := Real.log_nonneg hfR
  have hdel := deleted_unit_le A hA
  have hd0 : 0 ≤ Real.exp (-(A-1/100)/2)/(A-1/100) := div_nonneg (Real.exp_pos _).le ha.le
  have hbase := mul_le_mul_of_nonneg_right hb hd0
  have h45 := mul_le_mul_of_nonneg_left hdel (by norm_num : (0:ℝ) ≤ 45)
  have hlogdel := mul_le_mul_of_nonneg_left hdel hlf
  have hsquare := square_mass_le A U hA hU
  have hpower := power_fee_le A hA
  norm_num only [one_mul, trivialTrainUpper] at htrain
  dsimp only [deletedUnit]
  push_cast
  simp only [div_eq_mul_inv] at htrain hbase h45 hlogdel hsquare hpower ⊢
  nlinarith only [htrain, hbase, h45, hlogdel, hsquare, hpower]

end
end Section4Integration.Run8Corrections
