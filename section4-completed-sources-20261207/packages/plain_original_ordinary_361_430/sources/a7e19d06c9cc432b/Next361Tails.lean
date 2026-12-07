import Section4.Next321Tails
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
namespace Section4.Next361Tails
open scoped BigOperators Classical
open PlainMiddleWindows PlainPsiWindowRational
open PlainFoldTableCertificate
open OrdinaryLowerParametric OrdinaryLowerNumerical
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section
theorem floor8_176 : ⌊Real.exp ((176:ℝ)/8)⌋₊ = 3584912846 := by
  have h := PrunedLogEndpoint.floor_eq 352 3584912846 31 (by decide +kernel)
  norm_num only at h ⊢
  exact h

theorem floor16_176 : ⌊Real.exp ((176:ℝ)/16)⌋₊ = 59874 := by
  have h := PrunedLogEndpoint.floor_eq 176 59874 15 (by decide +kernel)
  norm_num only at h ⊢
  exact h

theorem inputs_175_176 : windowMass 175 176 ≤ ((2865154393837531:ℝ)/500000000000000000) ∧ windowCount 175 176 ≤ 19358819 := by
  have fa := floor_bounds (Real.exp_pos ((175:ℝ)/8)).le Next321Tails.floor8_175
  have fb := floor_bounds (Real.exp_pos ((176:ℝ)/8)).le floor8_176
  have sa := floor_bounds (Real.exp_pos ((175:ℝ)/16)).le Next321Tails.floor16_175
  have sb := floor_bounds (Real.exp_pos ((176:ℝ)/16)).le floor16_176
  have hl := log_ratio_le 175 176 7 7 (by decide) (by decide)
    (by decide) (by decide) (569802111463772743/100000000000000000000) (by decide +kernel)
  have hl' : Real.log (((176:ℝ)/8)/(175/8)) ≤ ((569802111463772743:ℝ)/100000000000000000000) := by
    convert hl using 1 <;> norm_num
  have h := mass_count_bounds (a:=(175:ℝ)/8) (b:=(176:ℝ)/8) (la:=3163674482) (ub:=3584912847)
    (pa:=56246) (pb:=59874) (ell:=((569802111463772743:ℝ)/100000000000000000000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    fa.1 (by convert fb.2 using 1 <;> norm_num)
    (by convert sa.1 using 1 <;> norm_num) (by convert sa.2 using 1 <;> norm_num)
    (by convert sb.1 using 1 <;> norm_num) (by convert sb.2 using 1 <;> norm_num) hl'
  norm_num only [windowMass,windowCount,primeWindow,Nat.cast_ofNat] at h ⊢
  exact ⟨h.1.trans (by norm_num),h.2.trans (by norm_num)⟩

theorem floor8_177 : ⌊Real.exp ((177:ℝ)/8)⌋₊ = 4062238445 := by
  have h := PrunedLogEndpoint.floor_eq 354 4062238445 31 (by decide +kernel)
  norm_num only at h ⊢
  exact h

theorem floor16_177 : ⌊Real.exp ((177:ℝ)/16)⌋₊ = 63735 := by
  have h := PrunedLogEndpoint.floor_eq 177 63735 15 (by decide +kernel)
  norm_num only at h ⊢
  exact h

theorem inputs_176_177 : windowMass 176 177 ≤ ((5696241389031961:ℝ)/1000000000000000000) ∧ windowCount 176 177 ≤ 21806036 := by
  have fa := floor_bounds (Real.exp_pos ((176:ℝ)/8)).le floor8_176
  have fb := floor_bounds (Real.exp_pos ((177:ℝ)/8)).le floor8_177
  have sa := floor_bounds (Real.exp_pos ((176:ℝ)/16)).le floor16_176
  have sb := floor_bounds (Real.exp_pos ((177:ℝ)/16)).le floor16_177
  have hl := log_ratio_le 176 177 7 7 (by decide) (by decide)
    (by decide) (by decide) (566573753567736029/100000000000000000000) (by decide +kernel)
  have hl' : Real.log (((177:ℝ)/8)/(176/8)) ≤ ((566573753567736029:ℝ)/100000000000000000000) := by
    convert hl using 1 <;> norm_num
  have h := mass_count_bounds (a:=(176:ℝ)/8) (b:=(177:ℝ)/8) (la:=3584912846) (ub:=4062238446)
    (pa:=59874) (pb:=63735) (ell:=((566573753567736029:ℝ)/100000000000000000000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    fa.1 (by convert fb.2 using 1 <;> norm_num)
    (by convert sa.1 using 1 <;> norm_num) (by convert sa.2 using 1 <;> norm_num)
    (by convert sb.1 using 1 <;> norm_num) (by convert sb.2 using 1 <;> norm_num) hl'
  norm_num only [windowMass,windowCount,primeWindow,Nat.cast_ofNat] at h ⊢
  exact ⟨h.1.trans (by norm_num),h.2.trans (by norm_num)⟩

theorem floor8_178 : ⌊Real.exp ((178:ℝ)/8)⌋₊ = 4603119211 := by
  have h := PrunedLogEndpoint.floor_eq 356 4603119211 32 (by decide +kernel)
  norm_num only at h ⊢
  exact h

theorem floor16_178 : ⌊Real.exp ((178:ℝ)/16)⌋₊ = 67846 := by
  have h := PrunedLogEndpoint.floor_eq 178 67846 16 (by decide +kernel)
  norm_num only at h ⊢
  exact h

theorem inputs_177_178 : windowMass 177 178 ≤ ((353914714732723:ℝ)/62500000000000000) ∧ windowCount 177 178 ≤ 24563720 := by
  have fa := floor_bounds (Real.exp_pos ((177:ℝ)/8)).le floor8_177
  have fb := floor_bounds (Real.exp_pos ((178:ℝ)/8)).le floor8_178
  have sa := floor_bounds (Real.exp_pos ((177:ℝ)/16)).le floor16_177
  have sb := floor_bounds (Real.exp_pos ((178:ℝ)/16)).le floor16_178
  have hl := log_ratio_le 177 178 7 7 (by decide) (by decide)
    (by decide) (by decide) (563381771825600573/100000000000000000000) (by decide +kernel)
  have hl' : Real.log (((178:ℝ)/8)/(177/8)) ≤ ((563381771825600573:ℝ)/100000000000000000000) := by
    convert hl using 1 <;> norm_num
  have h := mass_count_bounds (a:=(177:ℝ)/8) (b:=(178:ℝ)/8) (la:=4062238445) (ub:=4603119212)
    (pa:=63735) (pb:=67846) (ell:=((563381771825600573:ℝ)/100000000000000000000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    fa.1 (by convert fb.2 using 1 <;> norm_num)
    (by convert sa.1 using 1 <;> norm_num) (by convert sa.2 using 1 <;> norm_num)
    (by convert sb.1 using 1 <;> norm_num) (by convert sb.2 using 1 <;> norm_num) hl'
  norm_num only [windowMass,windowCount,primeWindow,Nat.cast_ofNat] at h ⊢
  exact ⟨h.1.trans (by norm_num),h.2.trans (by norm_num)⟩

theorem floor8_179 : ⌊Real.exp ((179:ℝ)/8)⌋₊ = 5216017413 := by
  have h := PrunedLogEndpoint.floor_eq 358 5216017413 32 (by decide +kernel)
  norm_num only at h ⊢
  exact h

theorem floor16_179 : ⌊Real.exp ((179:ℝ)/16)⌋₊ = 72222 := by
  have h := PrunedLogEndpoint.floor_eq 179 72222 16 (by decide +kernel)
  norm_num only at h ⊢
  exact h

theorem inputs_178_179 : windowMass 178 179 ≤ ((225179171142121:ℝ)/40000000000000000) ∧ windowCount 178 179 ≤ 27671374 := by
  have fa := floor_bounds (Real.exp_pos ((178:ℝ)/8)).le floor8_178
  have fb := floor_bounds (Real.exp_pos ((179:ℝ)/8)).le floor8_179
  have sa := floor_bounds (Real.exp_pos ((178:ℝ)/16)).le floor16_178
  have sb := floor_bounds (Real.exp_pos ((179:ℝ)/16)).le floor16_179
  have hl := log_ratio_le 178 179 7 7 (by decide) (by decide)
    (by decide) (by decide) (112045110973396969/20000000000000000000) (by decide +kernel)
  have hl' : Real.log (((179:ℝ)/8)/(178/8)) ≤ ((112045110973396969:ℝ)/20000000000000000000) := by
    convert hl using 1 <;> norm_num
  have h := mass_count_bounds (a:=(178:ℝ)/8) (b:=(179:ℝ)/8) (la:=4603119211) (ub:=5216017414)
    (pa:=67846) (pb:=72222) (ell:=((112045110973396969:ℝ)/20000000000000000000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    fa.1 (by convert fb.2 using 1 <;> norm_num)
    (by convert sa.1 using 1 <;> norm_num) (by convert sa.2 using 1 <;> norm_num)
    (by convert sb.1 using 1 <;> norm_num) (by convert sb.2 using 1 <;> norm_num) hl'
  norm_num only [windowMass,windowCount,primeWindow,Nat.cast_ofNat] at h ⊢
  exact ⟨h.1.trans (by norm_num),h.2.trans (by norm_num)⟩

theorem floor8_180 : ⌊Real.exp ((180:ℝ)/8)⌋₊ = 5910522063 := by
  have h := PrunedLogEndpoint.floor_eq 360 5910522063 32 (by decide +kernel)
  norm_num only at h ⊢
  exact h

theorem floor16_180 : ⌊Real.exp ((180:ℝ)/16)⌋₊ = 76879 := by
  have h := PrunedLogEndpoint.floor_eq 180 76879 16 (by decide +kernel)
  norm_num only at h ⊢
  exact h

theorem inputs_179_180 : windowMass 179 180 ≤ ((1119352475700941:ℝ)/200000000000000000) ∧ windowCount 179 180 ≤ 31173533 := by
  have fa := floor_bounds (Real.exp_pos ((179:ℝ)/8)).le floor8_179
  have fb := floor_bounds (Real.exp_pos ((180:ℝ)/8)).le floor8_180
  have sa := floor_bounds (Real.exp_pos ((179:ℝ)/16)).le floor16_179
  have sb := floor_bounds (Real.exp_pos ((180:ℝ)/16)).le floor16_180
  have hl := log_ratio_le 179 180 7 7 (by decide) (by decide)
    (by decide) (by decide) (111420900989107601/20000000000000000000) (by decide +kernel)
  have hl' : Real.log (((180:ℝ)/8)/(179/8)) ≤ ((111420900989107601:ℝ)/20000000000000000000) := by
    convert hl using 1 <;> norm_num
  have h := mass_count_bounds (a:=(179:ℝ)/8) (b:=(180:ℝ)/8) (la:=5216017413) (ub:=5910522064)
    (pa:=72222) (pb:=76879) (ell:=((111420900989107601:ℝ)/20000000000000000000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    fa.1 (by convert fb.2 using 1 <;> norm_num)
    (by convert sa.1 using 1 <;> norm_num) (by convert sa.2 using 1 <;> norm_num)
    (by convert sb.1 using 1 <;> norm_num) (by convert sb.2 using 1 <;> norm_num) hl'
  norm_num only [windowMass,windowCount,primeWindow,Nat.cast_ofNat] at h ⊢
  exact ⟨h.1.trans (by norm_num),h.2.trans (by norm_num)⟩

theorem floor8_181 : ⌊Real.exp ((181:ℝ)/8)⌋₊ = 6697498932 := by
  have h := PrunedLogEndpoint.floor_eq 362 6697498932 32 (by decide +kernel)
  norm_num only at h ⊢
  exact h

theorem floor16_181 : ⌊Real.exp ((181:ℝ)/16)⌋₊ = 81838 := by
  have h := PrunedLogEndpoint.floor_eq 181 81838 16 (by decide +kernel)
  norm_num only at h ⊢
  exact h

theorem inputs_180_181 : windowMass 180 181 ≤ ((5564473892772799:ℝ)/1000000000000000000) ∧ windowCount 180 181 ≤ 35120418 := by
  have fa := floor_bounds (Real.exp_pos ((180:ℝ)/8)).le floor8_180
  have fb := floor_bounds (Real.exp_pos ((181:ℝ)/8)).le floor8_181
  have sa := floor_bounds (Real.exp_pos ((180:ℝ)/16)).le floor16_180
  have sb := floor_bounds (Real.exp_pos ((181:ℝ)/16)).le floor16_181
  have hl := log_ratio_le 180 181 7 7 (by decide) (by decide)
    (by decide) (by decide) (277009018780768531/50000000000000000000) (by decide +kernel)
  have hl' : Real.log (((181:ℝ)/8)/(180/8)) ≤ ((277009018780768531:ℝ)/50000000000000000000) := by
    convert hl using 1 <;> norm_num
  have h := mass_count_bounds (a:=(180:ℝ)/8) (b:=(181:ℝ)/8) (la:=5910522063) (ub:=6697498933)
    (pa:=76879) (pb:=81838) (ell:=((277009018780768531:ℝ)/50000000000000000000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    fa.1 (by convert fb.2 using 1 <;> norm_num)
    (by convert sa.1 using 1 <;> norm_num) (by convert sa.2 using 1 <;> norm_num)
    (by convert sb.1 using 1 <;> norm_num) (by convert sb.2 using 1 <;> norm_num) hl'
  norm_num only [windowMass,windowCount,primeWindow,Nat.cast_ofNat] at h ⊢
  exact ⟨h.1.trans (by norm_num),h.2.trans (by norm_num)⟩

theorem floor8_182 : ⌊Real.exp ((182:ℝ)/8)⌋₊ = 7589260554 := by
  have h := PrunedLogEndpoint.floor_eq 364 7589260554 32 (by decide +kernel)
  norm_num only at h ⊢
  exact h

theorem floor16_182 : ⌊Real.exp ((182:ℝ)/16)⌋₊ = 87116 := by
  have h := PrunedLogEndpoint.floor_eq 182 87116 16 (by decide +kernel)
  norm_num only at h ⊢
  exact h

theorem inputs_181_182 : windowMass 181 182 ≤ ((5532603487010217:ℝ)/1000000000000000000) ∧ windowCount 181 182 ≤ 39568658 := by
  have fa := floor_bounds (Real.exp_pos ((181:ℝ)/8)).le floor8_181
  have fb := floor_bounds (Real.exp_pos ((182:ℝ)/8)).le floor8_182
  have sa := floor_bounds (Real.exp_pos ((181:ℝ)/16)).le floor16_181
  have sb := floor_bounds (Real.exp_pos ((182:ℝ)/16)).le floor16_182
  have hl := log_ratio_le 181 182 7 7 (by decide) (by decide)
    (by decide) (by decide) (275482790548480187/50000000000000000000) (by decide +kernel)
  have hl' : Real.log (((182:ℝ)/8)/(181/8)) ≤ ((275482790548480187:ℝ)/50000000000000000000) := by
    convert hl using 1 <;> norm_num
  have h := mass_count_bounds (a:=(181:ℝ)/8) (b:=(182:ℝ)/8) (la:=6697498932) (ub:=7589260555)
    (pa:=81838) (pb:=87116) (ell:=((275482790548480187:ℝ)/50000000000000000000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    fa.1 (by convert fb.2 using 1 <;> norm_num)
    (by convert sa.1 using 1 <;> norm_num) (by convert sa.2 using 1 <;> norm_num)
    (by convert sb.1 using 1 <;> norm_num) (by convert sb.2 using 1 <;> norm_num) hl'
  norm_num only [windowMass,windowCount,primeWindow,Nat.cast_ofNat] at h ⊢
  exact ⟨h.1.trans (by norm_num),h.2.trans (by norm_num)⟩

end
end Section4.Next361Tails
