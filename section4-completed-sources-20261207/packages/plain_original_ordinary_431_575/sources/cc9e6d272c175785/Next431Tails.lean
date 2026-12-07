import Section4.Next361Tails
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
namespace Section4.Next431Tails
open scoped BigOperators Classical
open PlainMiddleWindows PlainPsiWindowRational
open PlainFoldTableCertificate
open OrdinaryLowerParametric OrdinaryLowerNumerical
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section
theorem floor8_182 : ⌊Real.exp ((182:ℝ)/8)⌋₊ = 7589260554 := by
  have h := PrunedLogEndpoint.floor_eq 364 7589260554 32 (by decide +kernel)
  norm_num only at h ⊢
  exact h

theorem floor16_182 : ⌊Real.exp ((182:ℝ)/16)⌋₊ = 87116 := by
  have h := PrunedLogEndpoint.floor_eq 182 87116 16 (by decide +kernel)
  norm_num only at h ⊢
  exact h

theorem inputs_181_182 : windowMass 181 182 ≤ ((5532603487010217:ℝ)/1000000000000000000) ∧ windowCount 181 182 ≤ 39568658 := by
  have fa := floor_bounds (Real.exp_pos ((181:ℝ)/8)).le Next361Tails.floor8_181
  have fb := floor_bounds (Real.exp_pos ((182:ℝ)/8)).le floor8_182
  have sa := floor_bounds (Real.exp_pos ((181:ℝ)/16)).le Next361Tails.floor16_181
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

theorem floor8_183 : ⌊Real.exp ((183:ℝ)/8)⌋₊ = 8599758857 := by
  have h := PrunedLogEndpoint.floor_eq 366 8599758857 33 (by decide +kernel)
  norm_num only at h ⊢
  exact h

theorem floor16_183 : ⌊Real.exp ((183:ℝ)/16)⌋₊ = 92734 := by
  have h := PrunedLogEndpoint.floor_eq 183 92734 16 (by decide +kernel)
  norm_num only at h ⊢
  exact h

theorem inputs_182_183 : windowMass 182 183 ≤ ((5501141663926959:ℝ)/1000000000000000000) ∧ windowCount 182 183 ≤ 44582104 := by
  have fa := floor_bounds (Real.exp_pos ((182:ℝ)/8)).le floor8_182
  have fb := floor_bounds (Real.exp_pos ((183:ℝ)/8)).le floor8_183
  have sa := floor_bounds (Real.exp_pos ((182:ℝ)/16)).le floor16_182
  have sb := floor_bounds (Real.exp_pos ((183:ℝ)/16)).le floor16_183
  have hl := log_ratio_le 182 183 7 7 (by decide) (by decide)
    (by decide) (by decide) (273973288231279479/50000000000000000000) (by decide +kernel)
  have hl' : Real.log (((183:ℝ)/8)/(182/8)) ≤ ((273973288231279479:ℝ)/50000000000000000000) := by
    convert hl using 1 <;> norm_num
  have h := mass_count_bounds (a:=(182:ℝ)/8) (b:=(183:ℝ)/8) (la:=7589260554) (ub:=8599758858)
    (pa:=87116) (pb:=92734) (ell:=((273973288231279479:ℝ)/50000000000000000000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    fa.1 (by convert fb.2 using 1 <;> norm_num)
    (by convert sa.1 using 1 <;> norm_num) (by convert sa.2 using 1 <;> norm_num)
    (by convert sb.1 using 1 <;> norm_num) (by convert sb.2 using 1 <;> norm_num) hl'
  norm_num only [windowMass,windowCount,primeWindow,Nat.cast_ofNat] at h ⊢
  exact ⟨h.1.trans (by norm_num),h.2.trans (by norm_num)⟩

theorem floor8_184 : ⌊Real.exp ((184:ℝ)/8)⌋₊ = 9744803446 := by
  have h := PrunedLogEndpoint.floor_eq 368 9744803446 33 (by decide +kernel)
  norm_num only at h ⊢
  exact h

theorem floor16_184 : ⌊Real.exp ((184:ℝ)/16)⌋₊ = 98715 := by
  have h := PrunedLogEndpoint.floor_eq 184 98715 16 (by decide +kernel)
  norm_num only at h ⊢
  exact h

theorem inputs_183_184 : windowMass 183 184 ≤ ((5470078742385063:ℝ)/1000000000000000000) ∧ windowCount 183 184 ≤ 50232762 := by
  have fa := floor_bounds (Real.exp_pos ((183:ℝ)/8)).le floor8_183
  have fb := floor_bounds (Real.exp_pos ((184:ℝ)/8)).le floor8_184
  have sa := floor_bounds (Real.exp_pos ((183:ℝ)/16)).le floor16_183
  have sb := floor_bounds (Real.exp_pos ((184:ℝ)/16)).le floor16_184
  have hl := log_ratio_le 183 184 7 7 (by decide) (by decide)
    (by decide) (by decide) (136240119189116973/25000000000000000000) (by decide +kernel)
  have hl' : Real.log (((184:ℝ)/8)/(183/8)) ≤ ((136240119189116973:ℝ)/25000000000000000000) := by
    convert hl using 1 <;> norm_num
  have h := mass_count_bounds (a:=(183:ℝ)/8) (b:=(184:ℝ)/8) (la:=8599758857) (ub:=9744803447)
    (pa:=92734) (pb:=98715) (ell:=((136240119189116973:ℝ)/25000000000000000000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    fa.1 (by convert fb.2 using 1 <;> norm_num)
    (by convert sa.1 using 1 <;> norm_num) (by convert sa.2 using 1 <;> norm_num)
    (by convert sb.1 using 1 <;> norm_num) (by convert sb.2 using 1 <;> norm_num) hl'
  norm_num only [windowMass,windowCount,primeWindow,Nat.cast_ofNat] at h ⊢
  exact ⟨h.1.trans (by norm_num),h.2.trans (by norm_num)⟩

theorem floor8_185 : ⌊Real.exp ((185:ℝ)/8)⌋₊ = 11042308950 := by
  have h := PrunedLogEndpoint.floor_eq 370 11042308950 33 (by decide +kernel)
  norm_num only at h ⊢
  exact h

theorem floor16_185 : ⌊Real.exp ((185:ℝ)/16)⌋₊ = 105082 := by
  have h := PrunedLogEndpoint.floor_eq 185 105082 16 (by decide +kernel)
  norm_num only at h ⊢
  exact h

theorem inputs_184_185 : windowMass 184 185 ≤ ((1359851374721289:ℝ)/250000000000000000) ∧ windowCount 184 185 ≤ 56601832 := by
  have fa := floor_bounds (Real.exp_pos ((184:ℝ)/8)).le floor8_184
  have fb := floor_bounds (Real.exp_pos ((185:ℝ)/8)).le floor8_185
  have sa := floor_bounds (Real.exp_pos ((184:ℝ)/16)).le floor16_184
  have sb := floor_bounds (Real.exp_pos ((185:ℝ)/16)).le floor16_185
  have hl := log_ratio_le 184 185 7 7 (by decide) (by decide)
    (by decide) (by decide) (67750843366739999/12500000000000000000) (by decide +kernel)
  have hl' : Real.log (((185:ℝ)/8)/(184/8)) ≤ ((67750843366739999:ℝ)/12500000000000000000) := by
    convert hl using 1 <;> norm_num
  have h := mass_count_bounds (a:=(184:ℝ)/8) (b:=(185:ℝ)/8) (la:=9744803446) (ub:=11042308951)
    (pa:=98715) (pb:=105082) (ell:=((67750843366739999:ℝ)/12500000000000000000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    fa.1 (by convert fb.2 using 1 <;> norm_num)
    (by convert sa.1 using 1 <;> norm_num) (by convert sa.2 using 1 <;> norm_num)
    (by convert sb.1 using 1 <;> norm_num) (by convert sb.2 using 1 <;> norm_num) hl'
  norm_num only [windowMass,windowCount,primeWindow,Nat.cast_ofNat] at h ⊢
  exact ⟨h.1.trans (by norm_num),h.2.trans (by norm_num)⟩

theorem floor8_186 : ⌊Real.exp ((186:ℝ)/8)⌋₊ = 12512575305 := by
  have h := PrunedLogEndpoint.floor_eq 372 12512575305 33 (by decide +kernel)
  norm_num only at h ⊢
  exact h

theorem floor16_186 : ⌊Real.exp ((186:ℝ)/16)⌋₊ = 111859 := by
  have h := PrunedLogEndpoint.floor_eq 186 111859 16 (by decide +kernel)
  norm_num only at h ⊢
  exact h

theorem inputs_185_186 : windowMass 185 186 ≤ ((5409113235993019:ℝ)/1000000000000000000) ∧ windowCount 185 186 ≤ 63780880 := by
  have fa := floor_bounds (Real.exp_pos ((185:ℝ)/8)).le floor8_185
  have fb := floor_bounds (Real.exp_pos ((186:ℝ)/8)).le floor8_186
  have sa := floor_bounds (Real.exp_pos ((185:ℝ)/16)).le floor16_185
  have sb := floor_bounds (Real.exp_pos ((186:ℝ)/16)).le floor16_186
  have hl := log_ratio_le 185 186 7 7 (by decide) (by decide)
    (by decide) (by decide) (269542431743821389/50000000000000000000) (by decide +kernel)
  have hl' : Real.log (((186:ℝ)/8)/(185/8)) ≤ ((269542431743821389:ℝ)/50000000000000000000) := by
    convert hl using 1 <;> norm_num
  have h := mass_count_bounds (a:=(185:ℝ)/8) (b:=(186:ℝ)/8) (la:=11042308950) (ub:=12512575306)
    (pa:=105082) (pb:=111859) (ell:=((269542431743821389:ℝ)/50000000000000000000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    fa.1 (by convert fb.2 using 1 <;> norm_num)
    (by convert sa.1 using 1 <;> norm_num) (by convert sa.2 using 1 <;> norm_num)
    (by convert sb.1 using 1 <;> norm_num) (by convert sb.2 using 1 <;> norm_num) hl'
  norm_num only [windowMass,windowCount,primeWindow,Nat.cast_ofNat] at h ⊢
  exact ⟨h.1.trans (by norm_num),h.2.trans (by norm_num)⟩

theorem floor8_187 : ⌊Real.exp ((187:ℝ)/8)⌋₊ = 14178605351 := by
  have h := PrunedLogEndpoint.floor_eq 374 14178605351 33 (by decide +kernel)
  norm_num only at h ⊢
  exact h

theorem floor16_187 : ⌊Real.exp ((187:ℝ)/16)⌋₊ = 119073 := by
  have h := PrunedLogEndpoint.floor_eq 187 119073 16 (by decide +kernel)
  norm_num only at h ⊢
  exact h

theorem inputs_186_187 : windowMass 186 187 ≤ ((1344798364953619:ℝ)/250000000000000000) ∧ windowCount 186 187 ≤ 71873169 := by
  have fa := floor_bounds (Real.exp_pos ((186:ℝ)/8)).le floor8_186
  have fb := floor_bounds (Real.exp_pos ((187:ℝ)/8)).le floor8_187
  have sa := floor_bounds (Real.exp_pos ((186:ℝ)/16)).le floor16_186
  have sb := floor_bounds (Real.exp_pos ((187:ℝ)/16)).le floor16_187
  have hl := log_ratio_le 186 187 7 7 (by decide) (by decide)
    (by decide) (by decide) (536194314138537757/100000000000000000000) (by decide +kernel)
  have hl' : Real.log (((187:ℝ)/8)/(186/8)) ≤ ((536194314138537757:ℝ)/100000000000000000000) := by
    convert hl using 1 <;> norm_num
  have h := mass_count_bounds (a:=(186:ℝ)/8) (b:=(187:ℝ)/8) (la:=12512575305) (ub:=14178605352)
    (pa:=111859) (pb:=119073) (ell:=((536194314138537757:ℝ)/100000000000000000000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    fa.1 (by convert fb.2 using 1 <;> norm_num)
    (by convert sa.1 using 1 <;> norm_num) (by convert sa.2 using 1 <;> norm_num)
    (by convert sb.1 using 1 <;> norm_num) (by convert sb.2 using 1 <;> norm_num) hl'
  norm_num only [windowMass,windowCount,primeWindow,Nat.cast_ofNat] at h ⊢
  exact ⟨h.1.trans (by norm_num),h.2.trans (by norm_num)⟩

theorem floor8_188 : ⌊Real.exp ((188:ℝ)/8)⌋₊ = 16066464720 := by
  have h := PrunedLogEndpoint.floor_eq 376 16066464720 33 (by decide +kernel)
  norm_num only at h ⊢
  exact h

theorem floor16_188 : ⌊Real.exp ((188:ℝ)/16)⌋₊ = 126753 := by
  have h := PrunedLogEndpoint.floor_eq 188 126753 16 (by decide +kernel)
  norm_num only at h ⊢
  exact h

theorem inputs_187_188 : windowMass 187 188 ≤ ((534963783145047:ℝ)/100000000000000000) ∧ windowCount 187 188 ≤ 80995158 := by
  have fa := floor_bounds (Real.exp_pos ((187:ℝ)/8)).le floor8_187
  have fb := floor_bounds (Real.exp_pos ((188:ℝ)/8)).le floor8_188
  have sa := floor_bounds (Real.exp_pos ((187:ℝ)/16)).le floor16_187
  have sb := floor_bounds (Real.exp_pos ((188:ℝ)/16)).le floor16_188
  have hl := log_ratio_le 187 188 7 7 (by decide) (by decide)
    (by decide) (by decide) (106666919507251627/20000000000000000000) (by decide +kernel)
  have hl' : Real.log (((188:ℝ)/8)/(187/8)) ≤ ((106666919507251627:ℝ)/20000000000000000000) := by
    convert hl using 1 <;> norm_num
  have h := mass_count_bounds (a:=(187:ℝ)/8) (b:=(188:ℝ)/8) (la:=14178605351) (ub:=16066464721)
    (pa:=119073) (pb:=126753) (ell:=((106666919507251627:ℝ)/20000000000000000000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    fa.1 (by convert fb.2 using 1 <;> norm_num)
    (by convert sa.1 using 1 <;> norm_num) (by convert sa.2 using 1 <;> norm_num)
    (by convert sb.1 using 1 <;> norm_num) (by convert sb.2 using 1 <;> norm_num) hl'
  norm_num only [windowMass,windowCount,primeWindow,Nat.cast_ofNat] at h ⊢
  exact ⟨h.1.trans (by norm_num),h.2.trans (by norm_num)⟩

theorem floor8_189 : ⌊Real.exp ((189:ℝ)/8)⌋₊ = 18205689644 := by
  have h := PrunedLogEndpoint.floor_eq 378 18205689644 34 (by decide +kernel)
  norm_num only at h ⊢
  exact h

theorem floor16_189 : ⌊Real.exp ((189:ℝ)/16)⌋₊ = 134928 := by
  have h := PrunedLogEndpoint.floor_eq 189 134928 17 (by decide +kernel)
  norm_num only at h ⊢
  exact h

theorem inputs_188_189 : windowMass 188 189 ≤ ((1064087681989361:ℝ)/200000000000000000) ∧ windowCount 188 189 ≤ 91278183 := by
  have fa := floor_bounds (Real.exp_pos ((188:ℝ)/8)).le floor8_188
  have fb := floor_bounds (Real.exp_pos ((189:ℝ)/8)).le floor8_189
  have sa := floor_bounds (Real.exp_pos ((188:ℝ)/16)).le floor16_188
  have sb := floor_bounds (Real.exp_pos ((189:ℝ)/16)).le floor16_189
  have hl := log_ratio_le 188 189 7 7 (by decide) (by decide)
    (by decide) (by decide) (132626305742329341/25000000000000000000) (by decide +kernel)
  have hl' : Real.log (((189:ℝ)/8)/(188/8)) ≤ ((132626305742329341:ℝ)/25000000000000000000) := by
    convert hl using 1 <;> norm_num
  have h := mass_count_bounds (a:=(188:ℝ)/8) (b:=(189:ℝ)/8) (la:=16066464720) (ub:=18205689645)
    (pa:=126753) (pb:=134928) (ell:=((132626305742329341:ℝ)/25000000000000000000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    fa.1 (by convert fb.2 using 1 <;> norm_num)
    (by convert sa.1 using 1 <;> norm_num) (by convert sa.2 using 1 <;> norm_num)
    (by convert sb.1 using 1 <;> norm_num) (by convert sb.2 using 1 <;> norm_num) hl'
  norm_num only [windowMass,windowCount,primeWindow,Nat.cast_ofNat] at h ⊢
  exact ⟨h.1.trans (by norm_num),h.2.trans (by norm_num)⟩

theorem floor8_190 : ⌊Real.exp ((190:ℝ)/8)⌋₊ = 20629749057 := by
  have h := PrunedLogEndpoint.floor_eq 380 20629749057 34 (by decide +kernel)
  norm_num only at h ⊢
  exact h

theorem floor16_190 : ⌊Real.exp ((190:ℝ)/16)⌋₊ = 143630 := by
  have h := PrunedLogEndpoint.floor_eq 190 143630 17 (by decide +kernel)
  norm_num only at h ⊢
  exact h

theorem inputs_189_190 : windowMass 189 190 ≤ ((5291587577261847:ℝ)/1000000000000000000) ∧ windowCount 189 190 ≤ 102870369 := by
  have fa := floor_bounds (Real.exp_pos ((189:ℝ)/8)).le floor8_189
  have fb := floor_bounds (Real.exp_pos ((190:ℝ)/8)).le floor8_190
  have sa := floor_bounds (Real.exp_pos ((189:ℝ)/16)).le floor16_189
  have sb := floor_bounds (Real.exp_pos ((190:ℝ)/16)).le floor16_190
  have hl := log_ratio_le 189 190 7 7 (by decide) (by decide)
    (by decide) (by decide) (263852855042188237/50000000000000000000) (by decide +kernel)
  have hl' : Real.log (((190:ℝ)/8)/(189/8)) ≤ ((263852855042188237:ℝ)/50000000000000000000) := by
    convert hl using 1 <;> norm_num
  have h := mass_count_bounds (a:=(189:ℝ)/8) (b:=(190:ℝ)/8) (la:=18205689644) (ub:=20629749058)
    (pa:=134928) (pb:=143630) (ell:=((263852855042188237:ℝ)/50000000000000000000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    fa.1 (by convert fb.2 using 1 <;> norm_num)
    (by convert sa.1 using 1 <;> norm_num) (by convert sa.2 using 1 <;> norm_num)
    (by convert sb.1 using 1 <;> norm_num) (by convert sb.2 using 1 <;> norm_num) hl'
  norm_num only [windowMass,windowCount,primeWindow,Nat.cast_ofNat] at h ⊢
  exact ⟨h.1.trans (by norm_num),h.2.trans (by norm_num)⟩

theorem floor8_191 : ⌊Real.exp ((191:ℝ)/8)⌋₊ = 23376568231 := by
  have h := PrunedLogEndpoint.floor_eq 382 23376568231 34 (by decide +kernel)
  norm_num only at h ⊢
  exact h

theorem floor16_191 : ⌊Real.exp ((191:ℝ)/16)⌋₊ = 152893 := by
  have h := PrunedLogEndpoint.floor_eq 191 152893 17 (by decide +kernel)
  norm_num only at h ⊢
  exact h

theorem inputs_190_191 : windowMass 190 191 ≤ ((5263077890610687:ℝ)/1000000000000000000) ∧ windowCount 190 191 ≤ 115938776 := by
  have fa := floor_bounds (Real.exp_pos ((190:ℝ)/8)).le floor8_190
  have fb := floor_bounds (Real.exp_pos ((191:ℝ)/8)).le floor8_191
  have sa := floor_bounds (Real.exp_pos ((190:ℝ)/16)).le floor16_190
  have sb := floor_bounds (Real.exp_pos ((191:ℝ)/16)).le floor16_191
  have hl := log_ratio_le 190 191 7 7 (by decide) (by decide)
    (by decide) (by decide) (524935588614372883/100000000000000000000) (by decide +kernel)
  have hl' : Real.log (((191:ℝ)/8)/(190/8)) ≤ ((524935588614372883:ℝ)/100000000000000000000) := by
    convert hl using 1 <;> norm_num
  have h := mass_count_bounds (a:=(190:ℝ)/8) (b:=(191:ℝ)/8) (la:=20629749057) (ub:=23376568232)
    (pa:=143630) (pb:=152893) (ell:=((524935588614372883:ℝ)/100000000000000000000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    fa.1 (by convert fb.2 using 1 <;> norm_num)
    (by convert sa.1 using 1 <;> norm_num) (by convert sa.2 using 1 <;> norm_num)
    (by convert sb.1 using 1 <;> norm_num) (by convert sb.2 using 1 <;> norm_num) hl'
  norm_num only [windowMass,windowCount,primeWindow,Nat.cast_ofNat] at h ⊢
  exact ⟨h.1.trans (by norm_num),h.2.trans (by norm_num)⟩

theorem floor8_192 : ⌊Real.exp ((192:ℝ)/8)⌋₊ = 26489122129 := by
  have h := PrunedLogEndpoint.floor_eq 384 26489122129 34 (by decide +kernel)
  norm_num only at h ⊢
  exact h

theorem floor16_192 : ⌊Real.exp ((192:ℝ)/16)⌋₊ = 162754 := by
  have h := PrunedLogEndpoint.floor_eq 192 162754 17 (by decide +kernel)
  norm_num only at h ⊢
  exact h

theorem inputs_191_192 : windowMass 191 192 ≤ ((1308725532409481:ℝ)/250000000000000000) ∧ windowCount 191 192 ≤ 130671827 := by
  have fa := floor_bounds (Real.exp_pos ((191:ℝ)/8)).le floor8_191
  have fb := floor_bounds (Real.exp_pos ((192:ℝ)/8)).le floor8_192
  have sa := floor_bounds (Real.exp_pos ((191:ℝ)/16)).le floor16_191
  have sb := floor_bounds (Real.exp_pos ((192:ℝ)/16)).le floor16_192
  have hl := log_ratio_le 191 192 7 7 (by decide) (by decide)
    (by decide) (by decide) (104438879623033501/20000000000000000000) (by decide +kernel)
  have hl' : Real.log (((192:ℝ)/8)/(191/8)) ≤ ((104438879623033501:ℝ)/20000000000000000000) := by
    convert hl using 1 <;> norm_num
  have h := mass_count_bounds (a:=(191:ℝ)/8) (b:=(192:ℝ)/8) (la:=23376568231) (ub:=26489122130)
    (pa:=152893) (pb:=162754) (ell:=((104438879623033501:ℝ)/20000000000000000000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    fa.1 (by convert fb.2 using 1 <;> norm_num)
    (by convert sa.1 using 1 <;> norm_num) (by convert sa.2 using 1 <;> norm_num)
    (by convert sb.1 using 1 <;> norm_num) (by convert sb.2 using 1 <;> norm_num) hl'
  norm_num only [windowMass,windowCount,primeWindow,Nat.cast_ofNat] at h ⊢
  exact ⟨h.1.trans (by norm_num),h.2.trans (by norm_num)⟩

theorem floor8_193 : ⌊Real.exp ((193:ℝ)/8)⌋₊ = 30016107764 := by
  have h := PrunedLogEndpoint.floor_eq 386 30016107764 34 (by decide +kernel)
  norm_num only at h ⊢
  exact h

theorem floor16_193 : ⌊Real.exp ((193:ℝ)/16)⌋₊ = 173251 := by
  have h := PrunedLogEndpoint.floor_eq 193 173251 17 (by decide +kernel)
  norm_num only at h ⊢
  exact h

theorem inputs_192_193 : windowMass 192 193 ≤ ((5207053333540967:ℝ)/1000000000000000000) ∧ windowCount 192 193 ≤ 147282039 := by
  have fa := floor_bounds (Real.exp_pos ((192:ℝ)/8)).le floor8_192
  have fb := floor_bounds (Real.exp_pos ((193:ℝ)/8)).le floor8_193
  have sa := floor_bounds (Real.exp_pos ((192:ℝ)/16)).le floor16_192
  have sb := floor_bounds (Real.exp_pos ((193:ℝ)/16)).le floor16_193
  have hl := log_ratio_le 192 193 7 7 (by decide) (by decide)
    (by decide) (by decide) (129870421927600099/25000000000000000000) (by decide +kernel)
  have hl' : Real.log (((193:ℝ)/8)/(192/8)) ≤ ((129870421927600099:ℝ)/25000000000000000000) := by
    convert hl using 1 <;> norm_num
  have h := mass_count_bounds (a:=(192:ℝ)/8) (b:=(193:ℝ)/8) (la:=26489122129) (ub:=30016107765)
    (pa:=162754) (pb:=173251) (ell:=((129870421927600099:ℝ)/25000000000000000000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    fa.1 (by convert fb.2 using 1 <;> norm_num)
    (by convert sa.1 using 1 <;> norm_num) (by convert sa.2 using 1 <;> norm_num)
    (by convert sb.1 using 1 <;> norm_num) (by convert sb.2 using 1 <;> norm_num) hl'
  norm_num only [windowMass,windowCount,primeWindow,Nat.cast_ofNat] at h ⊢
  exact ⟨h.1.trans (by norm_num),h.2.trans (by norm_num)⟩

theorem floor8_194 : ⌊Real.exp ((194:ℝ)/8)⌋₊ = 34012706080 := by
  have h := PrunedLogEndpoint.floor_eq 388 34012706080 34 (by decide +kernel)
  norm_num only at h ⊢
  exact h

theorem floor16_194 : ⌊Real.exp ((194:ℝ)/16)⌋₊ = 184425 := by
  have h := PrunedLogEndpoint.floor_eq 194 184425 17 (by decide +kernel)
  norm_num only at h ⊢
  exact h

theorem inputs_193_194 : windowMass 193 194 ≤ ((5179524806694617:ℝ)/1000000000000000000) ∧ windowCount 193 194 ≤ 166009115 := by
  have fa := floor_bounds (Real.exp_pos ((193:ℝ)/8)).le floor8_193
  have fb := floor_bounds (Real.exp_pos ((194:ℝ)/8)).le floor8_194
  have sa := floor_bounds (Real.exp_pos ((193:ℝ)/16)).le floor16_193
  have sb := floor_bounds (Real.exp_pos ((194:ℝ)/16)).le floor16_194
  have hl := log_ratio_le 193 194 7 7 (by decide) (by decide)
    (by decide) (by decide) (32299813490266123/6250000000000000000) (by decide +kernel)
  have hl' : Real.log (((194:ℝ)/8)/(193/8)) ≤ ((32299813490266123:ℝ)/6250000000000000000) := by
    convert hl using 1 <;> norm_num
  have h := mass_count_bounds (a:=(193:ℝ)/8) (b:=(194:ℝ)/8) (la:=30016107764) (ub:=34012706081)
    (pa:=173251) (pb:=184425) (ell:=((32299813490266123:ℝ)/6250000000000000000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    fa.1 (by convert fb.2 using 1 <;> norm_num)
    (by convert sa.1 using 1 <;> norm_num) (by convert sa.2 using 1 <;> norm_num)
    (by convert sb.1 using 1 <;> norm_num) (by convert sb.2 using 1 <;> norm_num) hl'
  norm_num only [windowMass,windowCount,primeWindow,Nat.cast_ofNat] at h ⊢
  exact ⟨h.1.trans (by norm_num),h.2.trans (by norm_num)⟩

theorem floor8_195 : ⌊Real.exp ((195:ℝ)/8)⌋₊ = 38541445279 := by
  have h := PrunedLogEndpoint.floor_eq 390 38541445279 35 (by decide +kernel)
  norm_num only at h ⊢
  exact h

theorem floor16_195 : ⌊Real.exp ((195:ℝ)/16)⌋₊ = 196319 := by
  have h := PrunedLogEndpoint.floor_eq 195 196319 17 (by decide +kernel)
  norm_num only at h ⊢
  exact h

theorem inputs_194_195 : windowMass 194 195 ≤ ((644038757253067:ℝ)/125000000000000000) ∧ windowCount 194 195 ≤ 187123424 := by
  have fa := floor_bounds (Real.exp_pos ((194:ℝ)/8)).le floor8_194
  have fb := floor_bounds (Real.exp_pos ((195:ℝ)/8)).le floor8_195
  have sa := floor_bounds (Real.exp_pos ((194:ℝ)/16)).le floor16_194
  have sb := floor_bounds (Real.exp_pos ((195:ℝ)/16)).le floor16_195
  have hl := log_ratio_le 194 195 7 7 (by decide) (by decide)
    (by decide) (by decide) (128534987510466763/25000000000000000000) (by decide +kernel)
  have hl' : Real.log (((195:ℝ)/8)/(194/8)) ≤ ((128534987510466763:ℝ)/25000000000000000000) := by
    convert hl using 1 <;> norm_num
  have h := mass_count_bounds (a:=(194:ℝ)/8) (b:=(195:ℝ)/8) (la:=34012706080) (ub:=38541445280)
    (pa:=184425) (pb:=196319) (ell:=((128534987510466763:ℝ)/25000000000000000000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    fa.1 (by convert fb.2 using 1 <;> norm_num)
    (by convert sa.1 using 1 <;> norm_num) (by convert sa.2 using 1 <;> norm_num)
    (by convert sb.1 using 1 <;> norm_num) (by convert sb.2 using 1 <;> norm_num) hl'
  norm_num only [windowMass,windowCount,primeWindow,Nat.cast_ofNat] at h ⊢
  exact ⟨h.1.trans (by norm_num),h.2.trans (by norm_num)⟩

theorem floor8_196 : ⌊Real.exp ((196:ℝ)/8)⌋₊ = 43673179097 := by
  have h := PrunedLogEndpoint.floor_eq 392 43673179097 35 (by decide +kernel)
  norm_num only at h ⊢
  exact h

theorem floor16_196 : ⌊Real.exp ((196:ℝ)/16)⌋₊ = 208981 := by
  have h := PrunedLogEndpoint.floor_eq 196 208981 17 (by decide +kernel)
  norm_num only at h ⊢
  exact h

theorem inputs_195_196 : windowMass 195 196 ≤ ((5125402764737209:ℝ)/1000000000000000000) ∧ windowCount 195 196 ≤ 210929935 := by
  have fa := floor_bounds (Real.exp_pos ((195:ℝ)/8)).le floor8_195
  have fb := floor_bounds (Real.exp_pos ((196:ℝ)/8)).le floor8_196
  have sa := floor_bounds (Real.exp_pos ((195:ℝ)/16)).le floor16_195
  have sb := floor_bounds (Real.exp_pos ((196:ℝ)/16)).le floor16_196
  have hl := log_ratio_le 195 196 7 7 (by decide) (by decide)
    (by decide) (by decide) (5115100666770427/1000000000000000000) (by decide +kernel)
  have hl' : Real.log (((196:ℝ)/8)/(195/8)) ≤ ((5115100666770427:ℝ)/1000000000000000000) := by
    convert hl using 1 <;> norm_num
  have h := mass_count_bounds (a:=(195:ℝ)/8) (b:=(196:ℝ)/8) (la:=38541445279) (ub:=43673179098)
    (pa:=196319) (pb:=208981) (ell:=((5115100666770427:ℝ)/1000000000000000000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    fa.1 (by convert fb.2 using 1 <;> norm_num)
    (by convert sa.1 using 1 <;> norm_num) (by convert sa.2 using 1 <;> norm_num)
    (by convert sb.1 using 1 <;> norm_num) (by convert sb.2 using 1 <;> norm_num) hl'
  norm_num only [windowMass,windowCount,primeWindow,Nat.cast_ofNat] at h ⊢
  exact ⟨h.1.trans (by norm_num),h.2.trans (by norm_num)⟩

theorem floor8_197 : ⌊Real.exp ((197:ℝ)/8)⌋₊ = 49488195335 := by
  have h := PrunedLogEndpoint.floor_eq 394 49488195335 35 (by decide +kernel)
  norm_num only at h ⊢
  exact h

theorem floor16_197 : ⌊Real.exp ((197:ℝ)/16)⌋₊ = 222459 := by
  have h := PrunedLogEndpoint.floor_eq 197 222459 17 (by decide +kernel)
  norm_num only at h ⊢
  exact h

theorem inputs_196_197 : windowMass 196 197 ≤ ((5098796814623281:ℝ)/1000000000000000000) ∧ windowCount 196 197 ≤ 237772646 := by
  have fa := floor_bounds (Real.exp_pos ((196:ℝ)/8)).le floor8_196
  have fb := floor_bounds (Real.exp_pos ((197:ℝ)/8)).le floor8_197
  have sa := floor_bounds (Real.exp_pos ((196:ℝ)/16)).le floor16_196
  have sb := floor_bounds (Real.exp_pos ((197:ℝ)/16)).le floor16_197
  have hl := log_ratio_le 196 197 7 7 (by decide) (by decide)
    (by decide) (by decide) (254453475373563887/50000000000000000000) (by decide +kernel)
  have hl' : Real.log (((197:ℝ)/8)/(196/8)) ≤ ((254453475373563887:ℝ)/50000000000000000000) := by
    convert hl using 1 <;> norm_num
  have h := mass_count_bounds (a:=(196:ℝ)/8) (b:=(197:ℝ)/8) (la:=43673179097) (ub:=49488195336)
    (pa:=208981) (pb:=222459) (ell:=((254453475373563887:ℝ)/50000000000000000000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    fa.1 (by convert fb.2 using 1 <;> norm_num)
    (by convert sa.1 using 1 <;> norm_num) (by convert sa.2 using 1 <;> norm_num)
    (by convert sb.1 using 1 <;> norm_num) (by convert sb.2 using 1 <;> norm_num) hl'
  norm_num only [windowMass,windowCount,primeWindow,Nat.cast_ofNat] at h ⊢
  exact ⟨h.1.trans (by norm_num),h.2.trans (by norm_num)⟩

theorem floor8_198 : ⌊Real.exp ((198:ℝ)/8)⌋₊ = 56077471988 := by
  have h := PrunedLogEndpoint.floor_eq 396 56077471988 35 (by decide +kernel)
  norm_num only at h ⊢
  exact h

theorem floor16_198 : ⌊Real.exp ((198:ℝ)/16)⌋₊ = 236806 := by
  have h := PrunedLogEndpoint.floor_eq 198 236806 17 (by decide +kernel)
  norm_num only at h ⊢
  exact h

theorem inputs_197_198 : windowMass 197 198 ≤ ((1014497264997751:ℝ)/200000000000000000) ∧ windowCount 197 198 ≤ 268039591 := by
  have fa := floor_bounds (Real.exp_pos ((197:ℝ)/8)).le floor8_197
  have fb := floor_bounds (Real.exp_pos ((198:ℝ)/8)).le floor8_198
  have sa := floor_bounds (Real.exp_pos ((197:ℝ)/16)).le floor16_197
  have sb := floor_bounds (Real.exp_pos ((198:ℝ)/16)).le floor16_198
  have hl := log_ratio_le 197 198 7 7 (by decide) (by decide)
    (by decide) (by decide) (506330195654672949/100000000000000000000) (by decide +kernel)
  have hl' : Real.log (((198:ℝ)/8)/(197/8)) ≤ ((506330195654672949:ℝ)/100000000000000000000) := by
    convert hl using 1 <;> norm_num
  have h := mass_count_bounds (a:=(197:ℝ)/8) (b:=(198:ℝ)/8) (la:=49488195335) (ub:=56077471989)
    (pa:=222459) (pb:=236806) (ell:=((506330195654672949:ℝ)/100000000000000000000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    fa.1 (by convert fb.2 using 1 <;> norm_num)
    (by convert sa.1 using 1 <;> norm_num) (by convert sa.2 using 1 <;> norm_num)
    (by convert sb.1 using 1 <;> norm_num) (by convert sb.2 using 1 <;> norm_num) hl'
  norm_num only [windowMass,windowCount,primeWindow,Nat.cast_ofNat] at h ⊢
  exact ⟨h.1.trans (by norm_num),h.2.trans (by norm_num)⟩

theorem floor8_199 : ⌊Real.exp ((199:ℝ)/8)⌋₊ = 63544100636 := by
  have h := PrunedLogEndpoint.floor_eq 398 63544100636 35 (by decide +kernel)
  norm_num only at h ⊢
  exact h

theorem floor16_199 : ⌊Real.exp ((199:ℝ)/16)⌋₊ = 252079 := by
  have h := PrunedLogEndpoint.floor_eq 199 252079 17 (by decide +kernel)
  norm_num only at h ⊢
  exact h

theorem inputs_198_199 : windowMass 198 199 ≤ ((504646553664661:ℝ)/100000000000000000) ∧ windowCount 198 199 ≤ 302168491 := by
  have fa := floor_bounds (Real.exp_pos ((198:ℝ)/8)).le floor8_198
  have fb := floor_bounds (Real.exp_pos ((199:ℝ)/8)).le floor8_199
  have sa := floor_bounds (Real.exp_pos ((198:ℝ)/16)).le floor16_198
  have sb := floor_bounds (Real.exp_pos ((199:ℝ)/16)).le floor16_199
  have hl := log_ratio_le 198 199 7 7 (by decide) (by decide)
    (by decide) (by decide) (100755880599143183/20000000000000000000) (by decide +kernel)
  have hl' : Real.log (((199:ℝ)/8)/(198/8)) ≤ ((100755880599143183:ℝ)/20000000000000000000) := by
    convert hl using 1 <;> norm_num
  have h := mass_count_bounds (a:=(198:ℝ)/8) (b:=(199:ℝ)/8) (la:=56077471988) (ub:=63544100637)
    (pa:=236806) (pb:=252079) (ell:=((100755880599143183:ℝ)/20000000000000000000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    fa.1 (by convert fb.2 using 1 <;> norm_num)
    (by convert sa.1 using 1 <;> norm_num) (by convert sa.2 using 1 <;> norm_num)
    (by convert sb.1 using 1 <;> norm_num) (by convert sb.2 using 1 <;> norm_num) hl'
  norm_num only [windowMass,windowCount,primeWindow,Nat.cast_ofNat] at h ⊢
  exact ⟨h.1.trans (by norm_num),h.2.trans (by norm_num)⟩

theorem floor8_200 : ⌊Real.exp ((200:ℝ)/8)⌋₊ = 72004899337 := by
  have h := PrunedLogEndpoint.floor_eq 400 72004899337 36 (by decide +kernel)
  norm_num only at h ⊢
  exact h

theorem floor16_200 : ⌊Real.exp ((200:ℝ)/16)⌋₊ = 268337 := by
  have h := PrunedLogEndpoint.floor_eq 200 268337 18 (by decide +kernel)
  norm_num only at h ⊢
  exact h

theorem inputs_199_200 : windowMass 199 200 ≤ ((1004145777605569:ℝ)/200000000000000000) ∧ windowCount 199 200 ≤ 340653118 := by
  have fa := floor_bounds (Real.exp_pos ((199:ℝ)/8)).le floor8_199
  have fb := floor_bounds (Real.exp_pos ((200:ℝ)/8)).le floor8_200
  have sa := floor_bounds (Real.exp_pos ((199:ℝ)/16)).le floor16_199
  have sb := floor_bounds (Real.exp_pos ((200:ℝ)/16)).le floor16_200
  have hl := log_ratio_le 199 200 7 7 (by decide) (by decide)
    (by decide) (by decide) (100250836470885641/20000000000000000000) (by decide +kernel)
  have hl' : Real.log (((200:ℝ)/8)/(199/8)) ≤ ((100250836470885641:ℝ)/20000000000000000000) := by
    convert hl using 1 <;> norm_num
  have h := mass_count_bounds (a:=(199:ℝ)/8) (b:=(200:ℝ)/8) (la:=63544100636) (ub:=72004899338)
    (pa:=252079) (pb:=268337) (ell:=((100250836470885641:ℝ)/20000000000000000000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    fa.1 (by convert fb.2 using 1 <;> norm_num)
    (by convert sa.1 using 1 <;> norm_num) (by convert sa.2 using 1 <;> norm_num)
    (by convert sb.1 using 1 <;> norm_num) (by convert sb.2 using 1 <;> norm_num) hl'
  norm_num only [windowMass,windowCount,primeWindow,Nat.cast_ofNat] at h ⊢
  exact ⟨h.1.trans (by norm_num),h.2.trans (by norm_num)⟩

theorem floor8_201 : ⌊Real.exp ((201:ℝ)/8)⌋₊ = 81592240297 := by
  have h := PrunedLogEndpoint.floor_eq 402 81592240297 36 (by decide +kernel)
  norm_num only at h ⊢
  exact h

theorem floor16_201 : ⌊Real.exp ((201:ℝ)/16)⌋₊ = 285643 := by
  have h := PrunedLogEndpoint.floor_eq 201 285643 18 (by decide +kernel)
  norm_num only at h ⊢
  exact h

theorem inputs_200_201 : windowMass 200 201 ≤ ((1248817752881163:ℝ)/250000000000000000) ∧ windowCount 200 201 ≤ 384050485 := by
  have fa := floor_bounds (Real.exp_pos ((200:ℝ)/8)).le floor8_200
  have fb := floor_bounds (Real.exp_pos ((201:ℝ)/8)).le floor8_201
  have sa := floor_bounds (Real.exp_pos ((200:ℝ)/16)).le floor16_200
  have sb := floor_bounds (Real.exp_pos ((201:ℝ)/16)).le floor16_201
  have hl := log_ratio_le 200 201 7 7 (by decide) (by decide)
    (by decide) (by decide) (249377075551953681/50000000000000000000) (by decide +kernel)
  have hl' : Real.log (((201:ℝ)/8)/(200/8)) ≤ ((249377075551953681:ℝ)/50000000000000000000) := by
    convert hl using 1 <;> norm_num
  have h := mass_count_bounds (a:=(200:ℝ)/8) (b:=(201:ℝ)/8) (la:=72004899337) (ub:=81592240298)
    (pa:=268337) (pb:=285643) (ell:=((249377075551953681:ℝ)/50000000000000000000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    fa.1 (by convert fb.2 using 1 <;> norm_num)
    (by convert sa.1 using 1 <;> norm_num) (by convert sa.2 using 1 <;> norm_num)
    (by convert sb.1 using 1 <;> norm_num) (by convert sb.2 using 1 <;> norm_num) hl'
  norm_num only [windowMass,windowCount,primeWindow,Nat.cast_ofNat] at h ⊢
  exact ⟨h.1.trans (by norm_num),h.2.trans (by norm_num)⟩

theorem floor8_202 : ⌊Real.exp ((202:ℝ)/8)⌋₊ = 92456120875 := by
  have h := PrunedLogEndpoint.floor_eq 404 92456120875 36 (by decide +kernel)
  norm_num only at h ⊢
  exact h

theorem floor16_202 : ⌊Real.exp ((202:ℝ)/16)⌋₊ = 304065 := by
  have h := PrunedLogEndpoint.floor_eq 202 304065 18 (by decide +kernel)
  norm_num only at h ⊢
  exact h

theorem inputs_201_202 : windowMass 201 202 ≤ ((621260834977503:ℝ)/125000000000000000) ∧ windowCount 201 202 ≤ 432988964 := by
  have fa := floor_bounds (Real.exp_pos ((201:ℝ)/8)).le floor8_201
  have fb := floor_bounds (Real.exp_pos ((202:ℝ)/8)).le floor8_202
  have sa := floor_bounds (Real.exp_pos ((201:ℝ)/16)).le floor16_201
  have sb := floor_bounds (Real.exp_pos ((202:ℝ)/16)).le floor16_202
  have hl := log_ratio_le 201 202 7 7 (by decide) (by decide)
    (by decide) (by decide) (124069733553225231/25000000000000000000) (by decide +kernel)
  have hl' : Real.log (((202:ℝ)/8)/(201/8)) ≤ ((124069733553225231:ℝ)/25000000000000000000) := by
    convert hl using 1 <;> norm_num
  have h := mass_count_bounds (a:=(201:ℝ)/8) (b:=(202:ℝ)/8) (la:=81592240297) (ub:=92456120876)
    (pa:=285643) (pb:=304065) (ell:=((124069733553225231:ℝ)/25000000000000000000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    fa.1 (by convert fb.2 using 1 <;> norm_num)
    (by convert sa.1 using 1 <;> norm_num) (by convert sa.2 using 1 <;> norm_num)
    (by convert sb.1 using 1 <;> norm_num) (by convert sb.2 using 1 <;> norm_num) hl'
  norm_num only [windowMass,windowCount,primeWindow,Nat.cast_ofNat] at h ⊢
  exact ⟨h.1.trans (by norm_num),h.2.trans (by norm_num)⟩

theorem floor8_203 : ⌊Real.exp ((203:ℝ)/8)⌋₊ = 104766510346 := by
  have h := PrunedLogEndpoint.floor_eq 406 104766510346 36 (by decide +kernel)
  norm_num only at h ⊢
  exact h

theorem floor16_203 : ⌊Real.exp ((203:ℝ)/16)⌋₊ = 323676 := by
  have h := PrunedLogEndpoint.floor_eq 203 323676 18 (by decide +kernel)
  norm_num only at h ⊢
  exact h

theorem inputs_202_203 : windowMass 202 203 ≤ ((1236292700465663:ℝ)/250000000000000000) ∧ windowCount 202 203 ≤ 488177443 := by
  have fa := floor_bounds (Real.exp_pos ((202:ℝ)/8)).le floor8_202
  have fb := floor_bounds (Real.exp_pos ((203:ℝ)/8)).le floor8_203
  have sa := floor_bounds (Real.exp_pos ((202:ℝ)/16)).le floor16_202
  have sb := floor_bounds (Real.exp_pos ((203:ℝ)/16)).le floor16_203
  have hl := log_ratio_le 202 203 7 7 (by decide) (by decide)
    (by decide) (by decide) (493828164058257199/100000000000000000000) (by decide +kernel)
  have hl' : Real.log (((203:ℝ)/8)/(202/8)) ≤ ((493828164058257199:ℝ)/100000000000000000000) := by
    convert hl using 1 <;> norm_num
  have h := mass_count_bounds (a:=(202:ℝ)/8) (b:=(203:ℝ)/8) (la:=92456120875) (ub:=104766510347)
    (pa:=304065) (pb:=323676) (ell:=((493828164058257199:ℝ)/100000000000000000000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    fa.1 (by convert fb.2 using 1 <;> norm_num)
    (by convert sa.1 using 1 <;> norm_num) (by convert sa.2 using 1 <;> norm_num)
    (by convert sb.1 using 1 <;> norm_num) (by convert sb.2 using 1 <;> norm_num) hl'
  norm_num only [windowMass,windowCount,primeWindow,Nat.cast_ofNat] at h ⊢
  exact ⟨h.1.trans (by norm_num),h.2.trans (by norm_num)⟩

end
end Section4.Next431Tails
