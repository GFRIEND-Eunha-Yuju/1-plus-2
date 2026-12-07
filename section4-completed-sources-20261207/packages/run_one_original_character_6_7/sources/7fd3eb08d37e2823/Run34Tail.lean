import Section4Integration.Run2CharacterParameterBridge

/-! A common bound for the genuine infinite zero tail on original cells 3--4.
The tail still starts at 4096 and uses the unchanged unit spacing. -/
namespace Section4Integration.Run34Tail
open ChenSections.LowerRowProof SourceSignedPrimeEnvelope
open SharpPrimePlateauEnvelope.Shells SharpPrimePlateauEnvelope.Tail
open FirstCellSignedTailRational (tailFactorQ tailFactorQ_cast logTailBound)
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

theorem quadratic_bounds (A U : ℝ) (hA : (246:ℝ)/16 ≤ A) (hU : 16 ≤ U) :
    0 ≤ plateauRefinedQuadratic (1/100) A U ∧
    plateauRefinedQuadratic (1/100) A U ≤ 26 := by
  have ha : 0 < A-1/100 := by linarith
  have hu : 0 < U := by linarith
  have ha0 : 0 < A := by linarith
  have h1 : 2/((1/100)*(A-1/100)) ≤ (2:ℝ)/((1/100)*(246/16-1/100)) := by
    gcongr
  have h2 : 2/((1/100)*U) ≤ (2:ℝ)/((1/100)*16) := by gcongr
  have h3 : 2/A^2 ≤ (2:ℝ)/(246/16)^2 := by gcongr
  constructor
  · unfold plateauRefinedQuadratic
    positivity
  · unfold plateauRefinedQuadratic
    linarith

def slopeCeiling : ℚ := 2*tailFactorQ 1*(26/4096^2+26/4096)

def offsetAtTen : ℝ :=
  (slopeCeiling:ℝ)*10 + 2*(tailFactorQ 1:ℝ)*
    (26/4096^2*Real.log (1+4096+1/2) + 26*logTailPrimitive (1+1/2) 4096)

def offsetBound : Bound offsetAtTen :=
  ((Bound.exact (slopeCeiling*10)).add
    ((Bound.exact (2*tailFactorQ 1)).mul
      (((Bound.exact (26/4096^2)).mul (Bound.logarithm (1+4096+1/2))).add
        ((Bound.exact 26).mul (logTailBound (1+1/2) 4096))))).round.transport
          (by simp [offsetAtTen])

theorem tailSlope_le (q : ℝ) (hq : q ≤ 26) :
    tailSlope 4096 1 q ≤ (slopeCeiling:ℝ) := by
  norm_num [tailSlope, slopeCeiling, tailFactorQ, SharpPrimePlateauEnvelope.Shells.countFactor]
  linarith

theorem tailOffset_le (q : ℝ) (h0 : 0 ≤ q) (hq : q ≤ 26) :
    tailOffset 4096 1 q ≤ offsetAtTen := by
  have hs0 : 0 ≤ tailSlope 4096 1 q := by
    unfold tailSlope SharpPrimePlateauEnvelope.Shells.countFactor
    positivity
  have hc := mul_le_mul_of_nonneg_left SharpPrimePlateauEnvelope.zeroCountConstant_le_ten hs0
  have hs := mul_le_mul_of_nonneg_right (tailSlope_le q hq) (by norm_num : (0:ℝ) ≤ 10)
  have hl : 0 ≤ Real.log (1+4096+1/2:ℝ) := Real.log_nonneg (by norm_num)
  have ht : 0 ≤ logTailPrimitive (1+1/2) 4096 := logTailPrimitive_nonneg (by norm_num) (by norm_num)
  have hm :
      q/4096^2*Real.log (1+4096+1/2) + q*logTailPrimitive (1+1/2) 4096 ≤
      26/4096^2*Real.log (1+4096+1/2) + 26*logTailPrimitive (1+1/2) 4096 := by
    gcongr
  have hf : 0 ≤ (2:ℝ)*SharpPrimePlateauEnvelope.Shells.countFactor (1/2) := by
    norm_num [SharpPrimePlateauEnvelope.Shells.countFactor]
  have hr := mul_le_mul_of_nonneg_left hm hf
  unfold tailOffset offsetAtTen
  norm_num only [div_one, Rat.cast_mul, Rat.cast_ofNat, tailFactorQ_cast, Rat.cast_one] at *
  linarith

private theorem offset_checked : offsetBound.valid = true ∧ offsetBound.hi ≤ (13:ℚ)/100 := by
  decide +kernel

theorem tailOffset_le_13_100 (q : ℝ) (h0 : 0 ≤ q) (hq : q ≤ 26) :
    tailOffset 4096 1 q ≤ (13:ℝ)/100 := by
  have hr : (offsetBound.hi:ℝ) ≤ (13:ℝ)/100 := by
    have hh : (offsetBound.hi:ℝ) ≤ (((13:ℚ)/100:ℚ):ℝ) := Rat.cast_le.mpr offset_checked.2
    norm_num only [Rat.cast_div, Rat.cast_ofNat] at hh
    exact hh
  exact (tailOffset_le q h0 hq).trans (((offsetBound.sound offset_checked.1).2).trans hr)

end
end Section4Integration.Run34Tail
