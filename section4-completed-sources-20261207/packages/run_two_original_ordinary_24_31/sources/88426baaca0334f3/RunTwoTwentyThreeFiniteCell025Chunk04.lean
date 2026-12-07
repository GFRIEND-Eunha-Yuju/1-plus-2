import Section4Integration.RunTwoTwentyThreeFiniteCell025Data
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000
namespace Section4Integration.RunTwoTwentyThreeFiniteCell025
open ChenSections.LowerRowProof
open RunTwoTwentyThreeRows RunTwoTwentyThreeBlockChoice RunOneEarlyChoiceWords
open ChenSections.LowerRowProof.DirectData
open scoped BigOperators Classical
noncomputable section
private def row48 : Row := ⟨33/8,207/16,1,1,1,false,0⟩
private def fee48 : FeeBounds := ⟨31089607419/10000000000,1/100000000000000,5309/10000000000000⟩
private theorem valid48 : RunTwoTwentyThreeRows.validBlocks row48 = true := by decide +kernel
private theorem density48 : blockDensity (RunTwoTwentyThreeRows.tailBlock row48.k row48.m) < 1 := by decide +kernel
private theorem plan48 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row48 fee48 224 226
    (selectedBlocks 150 1) caps 0 = true := by decide +kernel
private theorem fees48 : RunTwoTwentyThreeRows.FeesValid endpoint row48 fee48 := by
  have h := plan48
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group48 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 226 ≤ prefixCost F P 224 + (0:ℝ)/10^12 := by
  simpa only [Nat.cast_zero] using prefix_le_of_plan F P hP divisors row48 fee48
    (hF row48 fee48 fees48 valid48 density48)
    224 226 (selectedBlocks 150 1) caps expDen 0
    (selectedBlocks_checked 150 1) plan48
private def row49 : Row := ⟨33/8,207/16,7,23,1,false,0⟩
private def fee49 : FeeBounds := ⟨10072220553/10000000000,689463369/25000000000000,97848503/50000000000000⟩
private theorem valid49 : RunTwoTwentyThreeRows.validBlocks row49 = true := by decide +kernel
private theorem density49 : blockDensity (RunTwoTwentyThreeRows.tailBlock row49.k row49.m) < 1 := by decide +kernel
private theorem plan49 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row49 fee49 226 230
    (selectedBlocks 151 2) caps 8950799653 = true := by decide +kernel
private theorem fees49 : RunTwoTwentyThreeRows.FeesValid endpoint row49 fee49 := by
  have h := plan49
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group49 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 230 ≤ prefixCost F P 226 + (8950799653:ℝ)/10^12 := by
  exact prefix_le_of_plan F P hP divisors row49 fee49
    (hF row49 fee49 fees49 valid49 density49)
    226 230 (selectedBlocks 151 2) caps expDen 8950799653
    (selectedBlocks_checked 151 2) plan49
private def row50 : Row := ⟨33/8,207/16,1,1,1,false,0⟩
private def fee50 : FeeBounds := ⟨31089607419/10000000000,1/100000000000000,5309/10000000000000⟩
private theorem valid50 : RunTwoTwentyThreeRows.validBlocks row50 = true := by decide +kernel
private theorem density50 : blockDensity (RunTwoTwentyThreeRows.tailBlock row50.k row50.m) < 1 := by decide +kernel
private theorem plan50 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row50 fee50 230 232
    (selectedBlocks 153 1) caps 0 = true := by decide +kernel
private theorem fees50 : RunTwoTwentyThreeRows.FeesValid endpoint row50 fee50 := by
  have h := plan50
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group50 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 232 ≤ prefixCost F P 230 + (0:ℝ)/10^12 := by
  simpa only [Nat.cast_zero] using prefix_le_of_plan F P hP divisors row50 fee50
    (hF row50 fee50 fees50 valid50 density50)
    230 232 (selectedBlocks 153 1) caps expDen 0
    (selectedBlocks_checked 153 1) plan50
private def row51 : Row := ⟨33/8,207/16,7,23,1,false,0⟩
private def fee51 : FeeBounds := ⟨10072220553/10000000000,689463369/25000000000000,97848503/50000000000000⟩
private theorem valid51 : RunTwoTwentyThreeRows.validBlocks row51 = true := by decide +kernel
private theorem density51 : blockDensity (RunTwoTwentyThreeRows.tailBlock row51.k row51.m) < 1 := by decide +kernel
private theorem plan51 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row51 fee51 232 234
    (selectedBlocks 154 1) caps 4379728815 = true := by decide +kernel
private theorem fees51 : RunTwoTwentyThreeRows.FeesValid endpoint row51 fee51 := by
  have h := plan51
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group51 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 234 ≤ prefixCost F P 232 + (4379728815:ℝ)/10^12 := by
  exact prefix_le_of_plan F P hP divisors row51 fee51
    (hF row51 fee51 fees51 valid51 density51)
    232 234 (selectedBlocks 154 1) caps expDen 4379728815
    (selectedBlocks_checked 154 1) plan51
private def row52 : Row := ⟨33/8,207/16,1,1,1,false,0⟩
private def fee52 : FeeBounds := ⟨31089607419/10000000000,1/100000000000000,5309/10000000000000⟩
private theorem valid52 : RunTwoTwentyThreeRows.validBlocks row52 = true := by decide +kernel
private theorem density52 : blockDensity (RunTwoTwentyThreeRows.tailBlock row52.k row52.m) < 1 := by decide +kernel
private theorem plan52 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row52 fee52 234 238
    (selectedBlocks 155 2) caps 0 = true := by decide +kernel
private theorem fees52 : RunTwoTwentyThreeRows.FeesValid endpoint row52 fee52 := by
  have h := plan52
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group52 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 238 ≤ prefixCost F P 234 + (0:ℝ)/10^12 := by
  simpa only [Nat.cast_zero] using prefix_le_of_plan F P hP divisors row52 fee52
    (hF row52 fee52 fees52 valid52 density52)
    234 238 (selectedBlocks 155 2) caps expDen 0
    (selectedBlocks_checked 155 2) plan52
private def row53 : Row := ⟨33/8,207/16,7,23,1,false,0⟩
private def fee53 : FeeBounds := ⟨10072220553/10000000000,689463369/25000000000000,97848503/50000000000000⟩
private theorem valid53 : RunTwoTwentyThreeRows.validBlocks row53 = true := by decide +kernel
private theorem density53 : blockDensity (RunTwoTwentyThreeRows.tailBlock row53.k row53.m) < 1 := by decide +kernel
private theorem plan53 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row53 fee53 238 242
    (selectedBlocks 157 2) caps 8505408214 = true := by decide +kernel
private theorem fees53 : RunTwoTwentyThreeRows.FeesValid endpoint row53 fee53 := by
  have h := plan53
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group53 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 242 ≤ prefixCost F P 238 + (8505408214:ℝ)/10^12 := by
  exact prefix_le_of_plan F P hP divisors row53 fee53
    (hF row53 fee53 fees53 valid53 density53)
    238 242 (selectedBlocks 157 2) caps expDen 8505408214
    (selectedBlocks_checked 157 2) plan53
private def row54 : Row := ⟨33/8,207/16,1,1,1,false,0⟩
private def fee54 : FeeBounds := ⟨31089607419/10000000000,1/100000000000000,5309/10000000000000⟩
private theorem valid54 : RunTwoTwentyThreeRows.validBlocks row54 = true := by decide +kernel
private theorem density54 : blockDensity (RunTwoTwentyThreeRows.tailBlock row54.k row54.m) < 1 := by decide +kernel
private theorem plan54 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row54 fee54 242 250
    (selectedBlocks 159 4) caps 0 = true := by decide +kernel
private theorem fees54 : RunTwoTwentyThreeRows.FeesValid endpoint row54 fee54 := by
  have h := plan54
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group54 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 250 ≤ prefixCost F P 242 + (0:ℝ)/10^12 := by
  simpa only [Nat.cast_zero] using prefix_le_of_plan F P hP divisors row54 fee54
    (hF row54 fee54 fees54 valid54 density54)
    242 250 (selectedBlocks 159 4) caps expDen 0
    (selectedBlocks_checked 159 4) plan54
private def row55 : Row := ⟨33/8,207/16,7,23,1,false,0⟩
private def fee55 : FeeBounds := ⟨10072220553/10000000000,689463369/25000000000000,97848503/50000000000000⟩
private theorem valid55 : RunTwoTwentyThreeRows.validBlocks row55 = true := by decide +kernel
private theorem density55 : blockDensity (RunTwoTwentyThreeRows.tailBlock row55.k row55.m) < 1 := by decide +kernel
private theorem plan55 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row55 fee55 250 252
    (selectedBlocks 163 1) caps 4067287687 = true := by decide +kernel
private theorem fees55 : RunTwoTwentyThreeRows.FeesValid endpoint row55 fee55 := by
  have h := plan55
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group55 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 252 ≤ prefixCost F P 250 + (4067287687:ℝ)/10^12 := by
  exact prefix_le_of_plan F P hP divisors row55 fee55
    (hF row55 fee55 fees55 valid55 density55)
    250 252 (selectedBlocks 163 1) caps expDen 4067287687
    (selectedBlocks_checked 163 1) plan55
private def row56 : Row := ⟨33/8,207/16,1,1,1,false,0⟩
private def fee56 : FeeBounds := ⟨31089607419/10000000000,1/100000000000000,5309/10000000000000⟩
private theorem valid56 : RunTwoTwentyThreeRows.validBlocks row56 = true := by decide +kernel
private theorem density56 : blockDensity (RunTwoTwentyThreeRows.tailBlock row56.k row56.m) < 1 := by decide +kernel
private theorem plan56 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row56 fee56 252 256
    (selectedBlocks 164 2) caps 0 = true := by decide +kernel
private theorem fees56 : RunTwoTwentyThreeRows.FeesValid endpoint row56 fee56 := by
  have h := plan56
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group56 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 256 ≤ prefixCost F P 252 + (0:ℝ)/10^12 := by
  simpa only [Nat.cast_zero] using prefix_le_of_plan F P hP divisors row56 fee56
    (hF row56 fee56 fees56 valid56 density56)
    252 256 (selectedBlocks 164 2) caps expDen 0
    (selectedBlocks_checked 164 2) plan56
private def row57 : Row := ⟨33/8,207/16,7,23,1,false,0⟩
private def fee57 : FeeBounds := ⟨10072220553/10000000000,689463369/25000000000000,97848503/50000000000000⟩
private theorem valid57 : RunTwoTwentyThreeRows.validBlocks row57 = true := by decide +kernel
private theorem density57 : blockDensity (RunTwoTwentyThreeRows.tailBlock row57.k row57.m) < 1 := by decide +kernel
private theorem plan57 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row57 fee57 256 258
    (selectedBlocks 166 1) caps 3972906667 = true := by decide +kernel
private theorem fees57 : RunTwoTwentyThreeRows.FeesValid endpoint row57 fee57 := by
  have h := plan57
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group57 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 258 ≤ prefixCost F P 256 + (3972906667:ℝ)/10^12 := by
  exact prefix_le_of_plan F P hP divisors row57 fee57
    (hF row57 fee57 fees57 valid57 density57)
    256 258 (selectedBlocks 166 1) caps expDen 3972906667
    (selectedBlocks_checked 166 1) plan57
private def row58 : Row := ⟨33/8,207/16,1,1,1,false,0⟩
private def fee58 : FeeBounds := ⟨31089607419/10000000000,1/100000000000000,5309/10000000000000⟩
private theorem valid58 : RunTwoTwentyThreeRows.validBlocks row58 = true := by decide +kernel
private theorem density58 : blockDensity (RunTwoTwentyThreeRows.tailBlock row58.k row58.m) < 1 := by decide +kernel
private theorem plan58 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row58 fee58 258 262
    (selectedBlocks 167 2) caps 0 = true := by decide +kernel
private theorem fees58 : RunTwoTwentyThreeRows.FeesValid endpoint row58 fee58 := by
  have h := plan58
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group58 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 262 ≤ prefixCost F P 258 + (0:ℝ)/10^12 := by
  simpa only [Nat.cast_zero] using prefix_le_of_plan F P hP divisors row58 fee58
    (hF row58 fee58 fees58 valid58 density58)
    258 262 (selectedBlocks 167 2) caps expDen 0
    (selectedBlocks_checked 167 2) plan58
private def row59 : Row := ⟨33/8,207/16,7,23,1,false,0⟩
private def fee59 : FeeBounds := ⟨10072220553/10000000000,689463369/25000000000000,97848503/50000000000000⟩
private theorem valid59 : RunTwoTwentyThreeRows.validBlocks row59 = true := by decide +kernel
private theorem density59 : blockDensity (RunTwoTwentyThreeRows.tailBlock row59.k row59.m) < 1 := by decide +kernel
private theorem plan59 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row59 fee59 262 264
    (selectedBlocks 169 1) caps 3882849494 = true := by decide +kernel
private theorem fees59 : RunTwoTwentyThreeRows.FeesValid endpoint row59 fee59 := by
  have h := plan59
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group59 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 264 ≤ prefixCost F P 262 + (3882849494:ℝ)/10^12 := by
  exact prefix_le_of_plan F P hP divisors row59 fee59
    (hF row59 fee59 fees59 valid59 density59)
    262 264 (selectedBlocks 169 1) caps expDen 3882849494
    (selectedBlocks_checked 169 1) plan59
theorem chunk04 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 264 ≤ prefixCost F P 224 + (33758980530:ℝ)/10^12 := by
  have h48 := group48 F P hP hF
  have h49 := group49 F P hP hF
  have h50 := group50 F P hP hF
  have h51 := group51 F P hP hF
  have h52 := group52 F P hP hF
  have h53 := group53 F P hP hF
  have h54 := group54 F P hP hF
  have h55 := group55 F P hP hF
  have h56 := group56 F P hP hF
  have h57 := group57 F P hP hF
  have h58 := group58 F P hP hF
  have h59 := group59 F P hP hF
  linarith only [h48, h49, h50, h51, h52, h53, h54, h55, h56, h57, h58, h59]

end
end Section4Integration.RunTwoTwentyThreeFiniteCell025
