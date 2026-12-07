import Section4.PlainOrdinarySlice132
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
namespace Section4.PlainMiddle166Inputs
open scoped BigOperators Classical
open PlainMiddleWindows PlainMiddleNumeric PlainMiddleSource PlainMiddleCertificate
open PlainPsiWindowRational PlainFoldTableCertificate
noncomputable section

/-- Strict rational log enclosure checked by the Lean kernel, not native_decide. -/
theorem floor8_166 : ⌊Real.exp ((166:ℝ)/8)⌋₊ = 1027094726 := by
  have h := PrunedLogEndpoint.floor_eq 332 1027094726 29 (by decide +kernel)
  norm_num only at h ⊢
  exact h

/-- Strict rational log enclosure checked by the Lean kernel, not native_decide. -/
theorem floor16_166 : ⌊Real.exp ((166:ℝ)/16)⌋₊ = 32048 := by
  have h := PrunedLogEndpoint.floor_eq 166 32048 14 (by decide +kernel)
  norm_num only at h ⊢
  exact h

/-- The newly inserted open-left window is paid in full, including p dividing N. -/
theorem inputs_165_166 : windowMass 165 166 ≤ ((2439683106777:ℝ)/400000000000000) ∧ windowCount 165 166 ≤ 5903082 := by
  have fa := floor_bounds (Real.exp_pos ((165:ℝ)/8)).le PlainMiddleCertificate.floor8_165
  have fb := floor_bounds (Real.exp_pos ((166:ℝ)/8)).le floor8_166
  have sa := floor_bounds (Real.exp_pos ((165:ℝ)/16)).le PlainMiddleCertificate.floor16_165
  have sb := floor_bounds (Real.exp_pos ((166:ℝ)/16)).le floor16_166
  have hl := log_ratio_le 165 166 7 7 (by decide) (by decide)
    (by decide) (by decide) (60423144559627/10000000000000000) (by decide +kernel)
  have hl' : Real.log (((166:ℝ)/8)/(165/8)) ≤ ((60423144559627:ℝ)/10000000000000000) := by
    convert hl using 1 <;> norm_num
  have h := mass_count_bounds (a:=(165:ℝ)/8) (b:=(166:ℝ)/8) (la:=906407915) (ub:=1027094727)
    (pa:=30106) (pb:=32048) (ell:=((60423144559627:ℝ)/10000000000000000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    fa.1 (by convert fb.2 using 1 <;> norm_num)
    (by convert sa.1 using 1 <;> norm_num) (by convert sa.2 using 1 <;> norm_num)
    (by convert sb.1 using 1 <;> norm_num) (by convert sb.2 using 1 <;> norm_num) hl'
  norm_num only [windowMass,windowCount,primeWindow,Nat.cast_ofNat] at h ⊢
  constructor
  · apply h.1.trans
    norm_num
  · apply h.2.trans
    norm_num

/-- The same frozen k=69 exact signed row, now on the extra window. -/
theorem bound_165_166 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 60)
    (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    windowSum N 165 166 ≤ ((377641326236687:ℝ)/62500000000000000)+5727780714/w+1982646994931/w^2 := by
  have hg : 0 ≤ rowGap 69 := by norm_num [rowGap,gap_69,PlainPrimeBins44.sourceScale]
  exact PlainMiddleScaled.row_window_bound_coeffs hlo hhi w hw hs (a:=165) (b:=166)
    (by omega) (by omega) 69 (by omega) hg ((2439683106777:ℝ)/400000000000000) 5903082
    ((377641326236687:ℝ)/62500000000000000) 5727780714 1982646994931 inputs_165_166.1 inputs_165_166.2
    (by norm_num [rowGap,gap_69,PlainPrimeBins44.sourceScale])
    (by norm_num [rowGap,rowMass,rowMoment,row_69,gap_69,PlainPrimeBins44.sourceScale])
    (by norm_num [rowMass,row_69])
end
end Section4.PlainMiddle166Inputs
