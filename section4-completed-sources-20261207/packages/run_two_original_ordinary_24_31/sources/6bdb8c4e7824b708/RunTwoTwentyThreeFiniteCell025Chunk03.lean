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
private def row36 : Row := ⟨33/8,207/16,1,1,1,false,0⟩
private def fee36 : FeeBounds := ⟨31089607419/10000000000,1/100000000000000,5309/10000000000000⟩
private theorem valid36 : RunTwoTwentyThreeRows.validBlocks row36 = true := by decide +kernel
private theorem density36 : blockDensity (RunTwoTwentyThreeRows.tailBlock row36.k row36.m) < 1 := by decide +kernel
private theorem plan36 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row36 fee36 182 191
    (selectedBlocks 120 9) caps 0 = true := by decide +kernel
private theorem fees36 : RunTwoTwentyThreeRows.FeesValid endpoint row36 fee36 := by
  have h := plan36
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group36 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 191 ≤ prefixCost F P 182 + (0:ℝ)/10^12 := by
  simpa only [Nat.cast_zero] using prefix_le_of_plan F P hP divisors row36 fee36
    (hF row36 fee36 fees36 valid36 density36)
    182 191 (selectedBlocks 120 9) caps expDen 0
    (selectedBlocks_checked 120 9) plan36
private def row37 : Row := ⟨33/8,207/16,7,23,1,false,0⟩
private def fee37 : FeeBounds := ⟨10072220553/10000000000,689463369/25000000000000,97848503/50000000000000⟩
private theorem valid37 : RunTwoTwentyThreeRows.validBlocks row37 = true := by decide +kernel
private theorem density37 : blockDensity (RunTwoTwentyThreeRows.tailBlock row37.k row37.m) < 1 := by decide +kernel
private theorem plan37 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row37 fee37 191 192
    (selectedBlocks 129 1) caps 5339036012 = true := by decide +kernel
private theorem fees37 : RunTwoTwentyThreeRows.FeesValid endpoint row37 fee37 := by
  have h := plan37
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group37 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 192 ≤ prefixCost F P 191 + (5339036012:ℝ)/10^12 := by
  exact prefix_le_of_plan F P hP divisors row37 fee37
    (hF row37 fee37 fees37 valid37 density37)
    191 192 (selectedBlocks 129 1) caps expDen 5339036012
    (selectedBlocks_checked 129 1) plan37
private def row38 : Row := ⟨33/8,207/16,1,1,1,false,0⟩
private def fee38 : FeeBounds := ⟨31089607419/10000000000,1/100000000000000,5309/10000000000000⟩
private theorem valid38 : RunTwoTwentyThreeRows.validBlocks row38 = true := by decide +kernel
private theorem density38 : blockDensity (RunTwoTwentyThreeRows.tailBlock row38.k row38.m) < 1 := by decide +kernel
private theorem plan38 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row38 fee38 192 193
    (selectedBlocks 130 1) caps 0 = true := by decide +kernel
private theorem fees38 : RunTwoTwentyThreeRows.FeesValid endpoint row38 fee38 := by
  have h := plan38
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group38 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 193 ≤ prefixCost F P 192 + (0:ℝ)/10^12 := by
  simpa only [Nat.cast_zero] using prefix_le_of_plan F P hP divisors row38 fee38
    (hF row38 fee38 fees38 valid38 density38)
    192 193 (selectedBlocks 130 1) caps expDen 0
    (selectedBlocks_checked 130 1) plan38
private def row39 : Row := ⟨33/8,207/16,7,23,1,false,0⟩
private def fee39 : FeeBounds := ⟨10072220553/10000000000,689463369/25000000000000,97848503/50000000000000⟩
private theorem valid39 : RunTwoTwentyThreeRows.validBlocks row39 = true := by decide +kernel
private theorem density39 : blockDensity (RunTwoTwentyThreeRows.tailBlock row39.k row39.m) < 1 := by decide +kernel
private theorem plan39 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row39 fee39 193 194
    (selectedBlocks 131 1) caps 5283835784 = true := by decide +kernel
private theorem fees39 : RunTwoTwentyThreeRows.FeesValid endpoint row39 fee39 := by
  have h := plan39
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group39 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 194 ≤ prefixCost F P 193 + (5283835784:ℝ)/10^12 := by
  exact prefix_le_of_plan F P hP divisors row39 fee39
    (hF row39 fee39 fees39 valid39 density39)
    193 194 (selectedBlocks 131 1) caps expDen 5283835784
    (selectedBlocks_checked 131 1) plan39
private def row40 : Row := ⟨33/8,207/16,1,1,1,false,0⟩
private def fee40 : FeeBounds := ⟨31089607419/10000000000,1/100000000000000,5309/10000000000000⟩
private theorem valid40 : RunTwoTwentyThreeRows.validBlocks row40 = true := by decide +kernel
private theorem density40 : blockDensity (RunTwoTwentyThreeRows.tailBlock row40.k row40.m) < 1 := by decide +kernel
private theorem plan40 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row40 fee40 194 197
    (selectedBlocks 132 3) caps 0 = true := by decide +kernel
private theorem fees40 : RunTwoTwentyThreeRows.FeesValid endpoint row40 fee40 := by
  have h := plan40
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group40 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 197 ≤ prefixCost F P 194 + (0:ℝ)/10^12 := by
  simpa only [Nat.cast_zero] using prefix_le_of_plan F P hP divisors row40 fee40
    (hF row40 fee40 fees40 valid40 density40)
    194 197 (selectedBlocks 132 3) caps expDen 0
    (selectedBlocks_checked 132 3) plan40
private def row41 : Row := ⟨33/8,207/16,7,23,1,false,0⟩
private def fee41 : FeeBounds := ⟨10072220553/10000000000,689463369/25000000000000,97848503/50000000000000⟩
private theorem valid41 : RunTwoTwentyThreeRows.validBlocks row41 = true := by decide +kernel
private theorem density41 : blockDensity (RunTwoTwentyThreeRows.tailBlock row41.k row41.m) < 1 := by decide +kernel
private theorem plan41 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row41 fee41 197 198
    (selectedBlocks 135 1) caps 5176815557 = true := by decide +kernel
private theorem fees41 : RunTwoTwentyThreeRows.FeesValid endpoint row41 fee41 := by
  have h := plan41
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group41 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 198 ≤ prefixCost F P 197 + (5176815557:ℝ)/10^12 := by
  exact prefix_le_of_plan F P hP divisors row41 fee41
    (hF row41 fee41 fees41 valid41 density41)
    197 198 (selectedBlocks 135 1) caps expDen 5176815557
    (selectedBlocks_checked 135 1) plan41
private def row42 : Row := ⟨33/8,207/16,1,1,1,false,0⟩
private def fee42 : FeeBounds := ⟨31089607419/10000000000,1/100000000000000,5309/10000000000000⟩
private theorem valid42 : RunTwoTwentyThreeRows.validBlocks row42 = true := by decide +kernel
private theorem density42 : blockDensity (RunTwoTwentyThreeRows.tailBlock row42.k row42.m) < 1 := by decide +kernel
private theorem plan42 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row42 fee42 198 199
    (selectedBlocks 136 1) caps 0 = true := by decide +kernel
private theorem fees42 : RunTwoTwentyThreeRows.FeesValid endpoint row42 fee42 := by
  have h := plan42
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group42 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 199 ≤ prefixCost F P 198 + (0:ℝ)/10^12 := by
  simpa only [Nat.cast_zero] using prefix_le_of_plan F P hP divisors row42 fee42
    (hF row42 fee42 fees42 valid42 density42)
    198 199 (selectedBlocks 136 1) caps expDen 0
    (selectedBlocks_checked 136 1) plan42
private def row43 : Row := ⟨33/8,207/16,7,23,1,false,0⟩
private def fee43 : FeeBounds := ⟨10072220553/10000000000,689463369/25000000000000,97848503/50000000000000⟩
private theorem valid43 : RunTwoTwentyThreeRows.validBlocks row43 = true := by decide +kernel
private theorem density43 : blockDensity (RunTwoTwentyThreeRows.tailBlock row43.k row43.m) < 1 := by decide +kernel
private theorem plan43 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row43 fee43 199 200
    (selectedBlocks 137 1) caps 5124927264 = true := by decide +kernel
private theorem fees43 : RunTwoTwentyThreeRows.FeesValid endpoint row43 fee43 := by
  have h := plan43
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group43 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 200 ≤ prefixCost F P 199 + (5124927264:ℝ)/10^12 := by
  exact prefix_le_of_plan F P hP divisors row43 fee43
    (hF row43 fee43 fees43 valid43 density43)
    199 200 (selectedBlocks 137 1) caps expDen 5124927264
    (selectedBlocks_checked 137 1) plan43
private def row44 : Row := ⟨33/8,207/16,1,1,1,false,0⟩
private def fee44 : FeeBounds := ⟨31089607419/10000000000,1/100000000000000,5309/10000000000000⟩
private theorem valid44 : RunTwoTwentyThreeRows.validBlocks row44 = true := by decide +kernel
private theorem density44 : blockDensity (RunTwoTwentyThreeRows.tailBlock row44.k row44.m) < 1 := by decide +kernel
private theorem plan44 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row44 fee44 200 210
    (selectedBlocks 138 5) caps 0 = true := by decide +kernel
private theorem fees44 : RunTwoTwentyThreeRows.FeesValid endpoint row44 fee44 := by
  have h := plan44
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group44 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 210 ≤ prefixCost F P 200 + (0:ℝ)/10^12 := by
  simpa only [Nat.cast_zero] using prefix_le_of_plan F P hP divisors row44 fee44
    (hF row44 fee44 fees44 valid44 density44)
    200 210 (selectedBlocks 138 5) caps expDen 0
    (selectedBlocks_checked 138 5) plan44
private def row45 : Row := ⟨33/8,207/16,7,23,1,false,0⟩
private def fee45 : FeeBounds := ⟨10072220553/10000000000,689463369/25000000000000,97848503/50000000000000⟩
private theorem valid45 : RunTwoTwentyThreeRows.validBlocks row45 = true := by decide +kernel
private theorem density45 : blockDensity (RunTwoTwentyThreeRows.tailBlock row45.k row45.m) < 1 := by decide +kernel
private theorem plan45 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row45 fee45 210 212
    (selectedBlocks 143 1) caps 4834356719 = true := by decide +kernel
private theorem fees45 : RunTwoTwentyThreeRows.FeesValid endpoint row45 fee45 := by
  have h := plan45
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group45 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 212 ≤ prefixCost F P 210 + (4834356719:ℝ)/10^12 := by
  exact prefix_le_of_plan F P hP divisors row45 fee45
    (hF row45 fee45 fees45 valid45 density45)
    210 212 (selectedBlocks 143 1) caps expDen 4834356719
    (selectedBlocks_checked 143 1) plan45
private def row46 : Row := ⟨33/8,207/16,1,1,1,false,0⟩
private def fee46 : FeeBounds := ⟨31089607419/10000000000,1/100000000000000,5309/10000000000000⟩
private theorem valid46 : RunTwoTwentyThreeRows.validBlocks row46 = true := by decide +kernel
private theorem density46 : blockDensity (RunTwoTwentyThreeRows.tailBlock row46.k row46.m) < 1 := by decide +kernel
private theorem plan46 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row46 fee46 212 222
    (selectedBlocks 144 5) caps 0 = true := by decide +kernel
private theorem fees46 : RunTwoTwentyThreeRows.FeesValid endpoint row46 fee46 := by
  have h := plan46
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group46 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 222 ≤ prefixCost F P 212 + (0:ℝ)/10^12 := by
  simpa only [Nat.cast_zero] using prefix_le_of_plan F P hP divisors row46 fee46
    (hF row46 fee46 fees46 valid46 density46)
    212 222 (selectedBlocks 144 5) caps expDen 0
    (selectedBlocks_checked 144 5) plan46
private def row47 : Row := ⟨33/8,207/16,7,23,1,false,0⟩
private def fee47 : FeeBounds := ⟨10072220553/10000000000,689463369/25000000000000,97848503/50000000000000⟩
private theorem valid47 : RunTwoTwentyThreeRows.validBlocks row47 = true := by decide +kernel
private theorem density47 : blockDensity (RunTwoTwentyThreeRows.tailBlock row47.k row47.m) < 1 := by decide +kernel
private theorem plan47 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row47 fee47 222 224
    (selectedBlocks 149 1) caps 4575205254 = true := by decide +kernel
private theorem fees47 : RunTwoTwentyThreeRows.FeesValid endpoint row47 fee47 := by
  have h := plan47
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group47 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 224 ≤ prefixCost F P 222 + (4575205254:ℝ)/10^12 := by
  exact prefix_le_of_plan F P hP divisors row47 fee47
    (hF row47 fee47 fees47 valid47 density47)
    222 224 (selectedBlocks 149 1) caps expDen 4575205254
    (selectedBlocks_checked 149 1) plan47
theorem chunk03 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 224 ≤ prefixCost F P 182 + (30334176590:ℝ)/10^12 := by
  have h36 := group36 F P hP hF
  have h37 := group37 F P hP hF
  have h38 := group38 F P hP hF
  have h39 := group39 F P hP hF
  have h40 := group40 F P hP hF
  have h41 := group41 F P hP hF
  have h42 := group42 F P hP hF
  have h43 := group43 F P hP hF
  have h44 := group44 F P hP hF
  have h45 := group45 F P hP hF
  have h46 := group46 F P hP hF
  have h47 := group47 F P hP hF
  linarith only [h36, h37, h38, h39, h40, h41, h42, h43, h44, h45, h46, h47]

end
end Section4Integration.RunTwoTwentyThreeFiniteCell025
