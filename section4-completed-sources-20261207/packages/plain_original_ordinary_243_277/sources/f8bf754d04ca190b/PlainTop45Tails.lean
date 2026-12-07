import Section4.PlainOrdinaryTop45
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
namespace Section4.PlainTop45Tails
open scoped BigOperators Classical
open PlainMiddleWindows PlainPsiWindowRational PlainMiddleWindows45 PlainMiddleSource45
open PlainMiddleScaled45 PlainRows45Values PlainFoldTableCertificate PlainMiddleNumeric45
open OrdinaryLowerParametric OrdinaryLowerNumerical
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section

/-- Strict real endpoint enclosure, checked by the kernel. -/
theorem floor8_168 : ⌊Real.exp ((168:ℝ)/8)⌋₊ = 1318815734 := by
  have h := PrunedLogEndpoint.floor_eq 336 1318815734 30 (by decide +kernel)
  norm_num only at h ⊢
  exact h

/-- Strict real endpoint enclosure, checked by the kernel. -/
theorem floor16_168 : ⌊Real.exp ((168:ℝ)/16)⌋₊ = 36315 := by
  have h := PrunedLogEndpoint.floor_eq 168 36315 15 (by decide +kernel)
  norm_num only at h ⊢
  exact h

/-- All primes in the actual window are included, including divisors of N. -/
theorem inputs_167_168 : windowMass 167 168 ≤ ((1505245008488089:ℝ)/250000000000000000) ∧ windowCount 167 168 ≤ 7482645 := by
  have fa := floor_bounds (Real.exp_pos ((167:ℝ)/8)).le PlainMiddle167Inputs.floor8_167
  have fb := floor_bounds (Real.exp_pos ((168:ℝ)/8)).le floor8_168
  have sa := floor_bounds (Real.exp_pos ((167:ℝ)/16)).le PlainMiddle167Inputs.floor16_167
  have sb := floor_bounds (Real.exp_pos ((168:ℝ)/16)).le floor16_168
  have hl := log_ratio_le 167 168 7 7 (by decide) (by decide)
    (by decide) (by decide) (59701669865039/10000000000000000) (by decide +kernel)
  have hl' : Real.log (((168:ℝ)/8)/(167/8)) ≤ ((59701669865039:ℝ)/10000000000000000) := by
    convert hl using 1 <;> norm_num
  have h := mass_count_bounds (a:=(167:ℝ)/8) (b:=(168:ℝ)/8) (la:=1163850800) (ub:=1318815735)
    (pa:=34115) (pb:=36315) (ell:=((59701669865039:ℝ)/10000000000000000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    fa.1 (by convert fb.2 using 1 <;> norm_num)
    (by convert sa.1 using 1 <;> norm_num) (by convert sa.2 using 1 <;> norm_num)
    (by convert sb.1 using 1 <;> norm_num) (by convert sb.2 using 1 <;> norm_num) hl'
  norm_num only [windowMass,windowCount,primeWindow,Nat.cast_ofNat] at h ⊢
  exact ⟨h.1.trans (by norm_num),h.2.trans (by norm_num)⟩

theorem bound_167_168 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 61) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    PlainMiddleWindows45.windowSum N 167 168 ≤ ((6103135875391391:ℝ)/1000000000000000000)+7496807151/w+2768806395427/w^2 := by
  have hg : 0 ≤ rowGap 69 := by norm_num [rowGap,gap_69,PlainGap45.S]
  exact row_window_bound_coeffs hlo hhi w hw hs (a:=167) (b:=168)
    (by omega) (by omega) 69 (by omega) hg ((1505245008488089:ℝ)/250000000000000000) 7482645
    ((6103135875391391:ℝ)/1000000000000000000) 7496807151 2768806395427 inputs_167_168.1 inputs_167_168.2
    (by norm_num [rowGap,gap_69,PlainGap45.S])
    (by norm_num [rowGap,rowMass,rowMoment,row_69,gap_69,PlainGap45.S])
    (by norm_num [rowMass,row_69])

/-- Strict real endpoint enclosure, checked by the kernel. -/
theorem floor8_169 : ⌊Real.exp ((169:ℝ)/8)⌋₊ = 1494414009 := by
  have h := PrunedLogEndpoint.floor_eq 338 1494414009 30 (by decide +kernel)
  norm_num only at h ⊢
  exact h

/-- Strict real endpoint enclosure, checked by the kernel. -/
theorem floor16_169 : ⌊Real.exp ((169:ℝ)/16)⌋₊ = 38657 := by
  have h := PrunedLogEndpoint.floor_eq 169 38657 15 (by decide +kernel)
  norm_num only at h ⊢
  exact h

/-- All primes in the actual window are included, including divisors of N. -/
theorem inputs_168_169 : windowMass 168 169 ≤ ((5982754426340441:ℝ)/1000000000000000000) ∧ windowCount 168 169 ≤ 8425189 := by
  have fa := floor_bounds (Real.exp_pos ((168:ℝ)/8)).le floor8_168
  have fb := floor_bounds (Real.exp_pos ((169:ℝ)/8)).le floor8_169
  have sa := floor_bounds (Real.exp_pos ((168:ℝ)/16)).le floor16_168
  have sb := floor_bounds (Real.exp_pos ((169:ℝ)/16)).le floor16_169
  have hl := log_ratio_le 168 169 7 7 (by decide) (by decide)
    (by decide) (by decide) (29673677599073/5000000000000000) (by decide +kernel)
  have hl' : Real.log (((169:ℝ)/8)/(168/8)) ≤ ((29673677599073:ℝ)/5000000000000000) := by
    convert hl using 1 <;> norm_num
  have h := mass_count_bounds (a:=(168:ℝ)/8) (b:=(169:ℝ)/8) (la:=1318815734) (ub:=1494414010)
    (pa:=36315) (pb:=38657) (ell:=((29673677599073:ℝ)/5000000000000000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    fa.1 (by convert fb.2 using 1 <;> norm_num)
    (by convert sa.1 using 1 <;> norm_num) (by convert sa.2 using 1 <;> norm_num)
    (by convert sb.1 using 1 <;> norm_num) (by convert sb.2 using 1 <;> norm_num) hl'
  norm_num only [windowMass,windowCount,primeWindow,Nat.cast_ofNat] at h ⊢
  exact ⟨h.1.trans (by norm_num),h.2.trans (by norm_num)⟩

theorem bound_168_169 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 61) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    PlainMiddleWindows45.windowSum N 168 169 ≤ ((1212877736420141:ℝ)/200000000000000000)+8483320039/w+3117576363155/w^2 := by
  have hg : 0 ≤ rowGap 69 := by norm_num [rowGap,gap_69,PlainGap45.S]
  exact row_window_bound_coeffs hlo hhi w hw hs (a:=168) (b:=169)
    (by omega) (by omega) 69 (by omega) hg ((5982754426340441:ℝ)/1000000000000000000) 8425189
    ((1212877736420141:ℝ)/200000000000000000) 8483320039 3117576363155 inputs_168_169.1 inputs_168_169.2
    (by norm_num [rowGap,gap_69,PlainGap45.S])
    (by norm_num [rowGap,rowMass,rowMoment,row_69,gap_69,PlainGap45.S])
    (by norm_num [rowMass,row_69])

/-- Strict real endpoint enclosure, checked by the kernel. -/
theorem floor8_170 : ⌊Real.exp ((170:ℝ)/8)⌋₊ = 1693392923 := by
  have h := PrunedLogEndpoint.floor_eq 340 1693392923 30 (by decide +kernel)
  norm_num only at h ⊢
  exact h

/-- Strict real endpoint enclosure, checked by the kernel. -/
theorem floor16_170 : ⌊Real.exp ((170:ℝ)/16)⌋₊ = 41150 := by
  have h := PrunedLogEndpoint.floor_eq 170 41150 15 (by decide +kernel)
  norm_num only at h ⊢
  exact h

/-- All primes in the actual window are included, including divisors of N. -/
theorem inputs_169_170 : windowMass 169 170 ≤ ((1486274721766031:ℝ)/250000000000000000) ∧ windowCount 169 170 ≤ 9486972 := by
  have fa := floor_bounds (Real.exp_pos ((169:ℝ)/8)).le floor8_169
  have fb := floor_bounds (Real.exp_pos ((170:ℝ)/8)).le floor8_170
  have sa := floor_bounds (Real.exp_pos ((169:ℝ)/16)).le floor16_169
  have sb := floor_bounds (Real.exp_pos ((170:ℝ)/16)).le floor16_170
  have hl := log_ratio_le 169 170 7 7 (by decide) (by decide)
    (by decide) (by decide) (58997221271883/10000000000000000) (by decide +kernel)
  have hl' : Real.log (((170:ℝ)/8)/(169/8)) ≤ ((58997221271883:ℝ)/10000000000000000) := by
    convert hl using 1 <;> norm_num
  have h := mass_count_bounds (a:=(169:ℝ)/8) (b:=(170:ℝ)/8) (la:=1494414009) (ub:=1693392924)
    (pa:=38657) (pb:=41150) (ell:=((58997221271883:ℝ)/10000000000000000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    fa.1 (by convert fb.2 using 1 <;> norm_num)
    (by convert sa.1 using 1 <;> norm_num) (by convert sa.2 using 1 <;> norm_num)
    (by convert sb.1 using 1 <;> norm_num) (by convert sb.2 using 1 <;> norm_num) hl'
  norm_num only [windowMass,windowCount,primeWindow,Nat.cast_ofNat] at h ⊢
  exact ⟨h.1.trans (by norm_num),h.2.trans (by norm_num)⟩

theorem bound_169_170 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 61) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    PlainMiddleWindows45.windowSum N 169 170 ≤ ((3013109667843619:ℝ)/500000000000000000)+9599930314/w+3510468390099/w^2 := by
  have hg : 0 ≤ rowGap 69 := by norm_num [rowGap,gap_69,PlainGap45.S]
  exact row_window_bound_coeffs hlo hhi w hw hs (a:=169) (b:=170)
    (by omega) (by omega) 69 (by omega) hg ((1486274721766031:ℝ)/250000000000000000) 9486972
    ((3013109667843619:ℝ)/500000000000000000) 9599930314 3510468390099 inputs_169_170.1 inputs_169_170.2
    (by norm_num [rowGap,gap_69,PlainGap45.S])
    (by norm_num [rowGap,rowMass,rowMoment,row_69,gap_69,PlainGap45.S])
    (by norm_num [rowMass,row_69])

end
end Section4.PlainTop45Tails
