import Section4.Extension278Tail171
import Section4.Next318MiddleWindows
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
namespace Section4.Next321Tails
open scoped BigOperators Classical
open PlainMiddleWindows PlainPsiWindowRational Next318MiddleWindows Next318MiddleSource
open PlainFoldTableCertificate Next318MiddleNumeric
open OrdinaryLowerParametric OrdinaryLowerNumerical
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section
theorem floor8_172 : ⌊Real.exp ((172:ℝ)/8)⌋₊ = 2174359553 := by
  have h := PrunedLogEndpoint.floor_eq 344 2174359553 31 (by decide +kernel)
  norm_num only at h ⊢
  exact h

theorem floor16_172 : ⌊Real.exp ((172:ℝ)/16)⌋₊ = 46630 := by
  have h := PrunedLogEndpoint.floor_eq 172 46630 15 (by decide +kernel)
  norm_num only at h ⊢
  exact h

theorem inputs_171_172 : windowMass 171 172 ≤ ((2935718066085963:ℝ)/500000000000000000) ∧ windowCount 171 172 ≤ 12030726 := by
  have fa := floor_bounds (Real.exp_pos ((171:ℝ)/8)).le Extension278Tail171.floor8_171
  have fb := floor_bounds (Real.exp_pos ((172:ℝ)/8)).le floor8_172
  have sa := floor_bounds (Real.exp_pos ((171:ℝ)/16)).le Extension278Tail171.floor16_171
  have sb := floor_bounds (Real.exp_pos ((172:ℝ)/16)).le floor16_172
  have hl := log_ratio_le 171 172 7 7 (by decide) (by decide)
    (by decide) (by decide) (14577300776983/2500000000000000) (by decide +kernel)
  have hl' : Real.log (((172:ℝ)/8)/(171/8)) ≤ ((14577300776983:ℝ)/2500000000000000) := by
    convert hl using 1 <;> norm_num
  have h := mass_count_bounds (a:=(171:ℝ)/8) (b:=(172:ℝ)/8) (la:=1918865571) (ub:=2174359554)
    (pa:=43804) (pb:=46630) (ell:=((14577300776983:ℝ)/2500000000000000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    fa.1 (by convert fb.2 using 1 <;> norm_num)
    (by convert sa.1 using 1 <;> norm_num) (by convert sa.2 using 1 <;> norm_num)
    (by convert sb.1 using 1 <;> norm_num) (by convert sb.2 using 1 <;> norm_num) hl'
  norm_num only [windowMass,windowCount,primeWindow,Nat.cast_ofNat] at h ⊢
  exact ⟨h.1.trans (by norm_num),h.2.trans (by norm_num)⟩

theorem floor8_173 : ⌊Real.exp ((173:ℝ)/8)⌋₊ = 2463872164 := by
  have h := PrunedLogEndpoint.floor_eq 346 2463872164 31 (by decide +kernel)
  norm_num only at h ⊢
  exact h

theorem floor16_173 : ⌊Real.exp ((173:ℝ)/16)⌋₊ = 49637 := by
  have h := PrunedLogEndpoint.floor_eq 173 49637 15 (by decide +kernel)
  norm_num only at h ⊢
  exact h

theorem inputs_172_173 : windowMass 172 173 ≤ ((1458849968958389:ℝ)/250000000000000000) ∧ windowCount 172 173 ≤ 13548993 := by
  have fa := floor_bounds (Real.exp_pos ((172:ℝ)/8)).le floor8_172
  have fb := floor_bounds (Real.exp_pos ((173:ℝ)/8)).le floor8_173
  have sa := floor_bounds (Real.exp_pos ((172:ℝ)/16)).le floor16_172
  have sb := floor_bounds (Real.exp_pos ((173:ℝ)/16)).le floor16_173
  have hl := log_ratio_le 172 173 7 7 (by decide) (by decide)
    (by decide) (by decide) (2898558842163/500000000000000) (by decide +kernel)
  have hl' : Real.log (((173:ℝ)/8)/(172/8)) ≤ ((2898558842163:ℝ)/500000000000000) := by
    convert hl using 1 <;> norm_num
  have h := mass_count_bounds (a:=(172:ℝ)/8) (b:=(173:ℝ)/8) (la:=2174359553) (ub:=2463872165)
    (pa:=46630) (pb:=49637) (ell:=((2898558842163:ℝ)/500000000000000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    fa.1 (by convert fb.2 using 1 <;> norm_num)
    (by convert sa.1 using 1 <;> norm_num) (by convert sa.2 using 1 <;> norm_num)
    (by convert sb.1 using 1 <;> norm_num) (by convert sb.2 using 1 <;> norm_num) hl'
  norm_num only [windowMass,windowCount,primeWindow,Nat.cast_ofNat] at h ⊢
  exact ⟨h.1.trans (by norm_num),h.2.trans (by norm_num)⟩

theorem floor8_174 : ⌊Real.exp ((174:ℝ)/8)⌋₊ = 2791932931 := by
  have h := PrunedLogEndpoint.floor_eq 348 2791932931 31 (by decide +kernel)
  norm_num only at h ⊢
  exact h

theorem floor16_174 : ⌊Real.exp ((174:ℝ)/16)⌋₊ = 52838 := by
  have h := PrunedLogEndpoint.floor_eq 174 52838 15 (by decide +kernel)
  norm_num only at h ⊢
  exact h

theorem inputs_173_174 : windowMass 173 174 ≤ ((2899937852049741:ℝ)/500000000000000000) ∧ windowCount 173 174 ≤ 15259613 := by
  have fa := floor_bounds (Real.exp_pos ((173:ℝ)/8)).le floor8_173
  have fb := floor_bounds (Real.exp_pos ((174:ℝ)/8)).le floor8_174
  have sa := floor_bounds (Real.exp_pos ((173:ℝ)/16)).le floor16_173
  have sb := floor_bounds (Real.exp_pos ((174:ℝ)/16)).le floor16_174
  have hl := log_ratio_le 173 174 7 7 (by decide) (by decide)
    (by decide) (by decide) (57637047167501/10000000000000000) (by decide +kernel)
  have hl' : Real.log (((174:ℝ)/8)/(173/8)) ≤ ((57637047167501:ℝ)/10000000000000000) := by
    convert hl using 1 <;> norm_num
  have h := mass_count_bounds (a:=(173:ℝ)/8) (b:=(174:ℝ)/8) (la:=2463872164) (ub:=2791932932)
    (pa:=49637) (pb:=52838) (ell:=((57637047167501:ℝ)/10000000000000000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    fa.1 (by convert fb.2 using 1 <;> norm_num)
    (by convert sa.1 using 1 <;> norm_num) (by convert sa.2 using 1 <;> norm_num)
    (by convert sb.1 using 1 <;> norm_num) (by convert sb.2 using 1 <;> norm_num) hl'
  norm_num only [windowMass,windowCount,primeWindow,Nat.cast_ofNat] at h ⊢
  exact ⟨h.1.trans (by norm_num),h.2.trans (by norm_num)⟩

theorem floor8_175 : ⌊Real.exp ((175:ℝ)/8)⌋₊ = 3163674482 := by
  have h := PrunedLogEndpoint.floor_eq 350 3163674482 31 (by decide +kernel)
  norm_num only at h ⊢
  exact h

theorem floor16_175 : ⌊Real.exp ((175:ℝ)/16)⌋₊ = 56246 := by
  have h := PrunedLogEndpoint.floor_eq 175 56246 15 (by decide +kernel)
  norm_num only at h ⊢
  exact h

theorem inputs_174_175 : windowMass 174 175 ≤ ((5764849602161653:ℝ)/1000000000000000000) ∧ windowCount 174 175 ≤ 17187035 := by
  have fa := floor_bounds (Real.exp_pos ((174:ℝ)/8)).le floor8_174
  have fb := floor_bounds (Real.exp_pos ((175:ℝ)/8)).le floor8_175
  have sa := floor_bounds (Real.exp_pos ((174:ℝ)/16)).le floor16_174
  have sb := floor_bounds (Real.exp_pos ((175:ℝ)/16)).le floor16_175
  have hl := log_ratio_le 174 175 7 7 (by decide) (by decide)
    (by decide) (by decide) (57306747089851/10000000000000000) (by decide +kernel)
  have hl' : Real.log (((175:ℝ)/8)/(174/8)) ≤ ((57306747089851:ℝ)/10000000000000000) := by
    convert hl using 1 <;> norm_num
  have h := mass_count_bounds (a:=(174:ℝ)/8) (b:=(175:ℝ)/8) (la:=2791932931) (ub:=3163674483)
    (pa:=52838) (pb:=56246) (ell:=((57306747089851:ℝ)/10000000000000000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    fa.1 (by convert fb.2 using 1 <;> norm_num)
    (by convert sa.1 using 1 <;> norm_num) (by convert sa.2 using 1 <;> norm_num)
    (by convert sb.1 using 1 <;> norm_num) (by convert sb.2 using 1 <;> norm_num) hl'
  norm_num only [windowMass,windowCount,primeWindow,Nat.cast_ofNat] at h ⊢
  exact ⟨h.1.trans (by norm_num),h.2.trans (by norm_num)⟩

end
end Section4.Next321Tails
