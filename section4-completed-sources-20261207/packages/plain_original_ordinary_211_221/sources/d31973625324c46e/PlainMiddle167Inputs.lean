import Section4.PlainOrdinarySlice155
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
namespace Section4.PlainMiddle167Inputs
open scoped BigOperators Classical
open PlainMiddleWindows PlainMiddleNumeric PlainMiddleSource PlainMiddleCertificate
open PlainPsiWindowRational PlainFoldTableCertificate
noncomputable section

/-- New strict endpoint enclosure, verified in the kernel. -/
theorem floor8_167 : ⌊Real.exp ((167:ℝ)/8)⌋₊ = 1163850800 := by
  have h := PrunedLogEndpoint.floor_eq 334 1163850800 30 (by decide +kernel)
  norm_num only at h ⊢
  exact h

/-- New strict endpoint enclosure, verified in the kernel. -/
theorem floor16_167 : ⌊Real.exp ((167:ℝ)/16)⌋₊ = 34115 := by
  have h := PrunedLogEndpoint.floor_eq 167 34115 15 (by decide +kernel)
  norm_num only at h ⊢
  exact h

/-- Actual added prime support, including primes dividing N. -/
theorem inputs_166_167 : windowMass 166 167 ≤ ((12119584205093:ℝ)/2000000000000000) ∧ windowCount 166 167 ≤ 6645914 := by
  have fa := floor_bounds (Real.exp_pos ((166:ℝ)/8)).le PlainMiddle166Inputs.floor8_166
  have fb := floor_bounds (Real.exp_pos ((167:ℝ)/8)).le floor8_167
  have sa := floor_bounds (Real.exp_pos ((166:ℝ)/16)).le PlainMiddle166Inputs.floor16_166
  have sb := floor_bounds (Real.exp_pos ((167:ℝ)/16)).le floor16_167
  have hl := log_ratio_le 166 167 7 7 (by decide) (by decide)
    (by decide) (by decide) (60060240602119/10000000000000000) (by decide +kernel)
  have hl' : Real.log (((167:ℝ)/8)/(166/8)) ≤ ((60060240602119:ℝ)/10000000000000000) := by
    convert hl using 1 <;> norm_num
  have h := mass_count_bounds (a:=(166:ℝ)/8) (b:=(167:ℝ)/8) (la:=1027094726) (ub:=1163850801)
    (pa:=32048) (pb:=34115) (ell:=((60060240602119:ℝ)/10000000000000000))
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

/-- Exact signed k69 row consumes the new window mass and count. -/
theorem bound_166_167 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 60)
    (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    windowSum N 166 167 ≤ ((1500803392025741:ℝ)/250000000000000000)+6481105461/w+2232139316491/w^2 := by
  have hg : 0 ≤ rowGap 69 := by norm_num [rowGap,gap_69,PlainPrimeBins44.sourceScale]
  exact PlainMiddleScaled.row_window_bound_coeffs hlo hhi w hw hs (a:=166) (b:=167)
    (by omega) (by omega) 69 (by omega) hg ((12119584205093:ℝ)/2000000000000000) 6645914
    ((1500803392025741:ℝ)/250000000000000000) 6481105461 2232139316491 inputs_166_167.1 inputs_166_167.2
    (by norm_num [rowGap,gap_69,PlainPrimeBins44.sourceScale])
    (by norm_num [rowGap,rowMass,rowMoment,row_69,gap_69,PlainPrimeBins44.sourceScale])
    (by norm_num [rowMass,row_69])
end
end Section4.PlainMiddle167Inputs
