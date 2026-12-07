import Section4Integration.RunTwoTwentyThreeFiniteCell024Data
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000
namespace Section4Integration.RunTwoTwentyThreeFiniteCell024
open ChenSections.LowerRowProof
open RunTwoTwentyThreeRows RunTwoTwentyThreeBlockChoice RunOneEarlyChoiceWords
open ChenSections.LowerRowProof.DirectData
open scoped BigOperators Classical
noncomputable section
private def row84 : Row := ⟨33/8,207/16,1,1,1,false,0⟩
private def fee84 : FeeBounds := ⟨1554480371/500000000,1/100000000000000,60159/100000000000000⟩
private theorem valid84 : RunTwoTwentyThreeRows.validBlocks row84 = true := by decide +kernel
private theorem density84 : blockDensity (RunTwoTwentyThreeRows.tailBlock row84.k row84.m) < 1 := by decide +kernel
private theorem plan84 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row84 fee84 384 387
    (selectedBlocks 216 1) caps 0 = true := by decide +kernel
private theorem fees84 : RunTwoTwentyThreeRows.FeesValid endpoint row84 fee84 := by
  have h := plan84
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group84 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 387 ≤ prefixCost F P 384 + (0:ℝ)/10^12 := by
  simpa only [Nat.cast_zero] using prefix_le_of_plan F P hP divisors row84 fee84
    (hF row84 fee84 fees84 valid84 density84)
    384 387 (selectedBlocks 216 1) caps expDen 0
    (selectedBlocks_checked 216 1) plan84
private def row85 : Row := ⟨33/8,207/16,6,23,1,false,0⟩
private def fee85 : FeeBounds := ⟨10118371367/10000000000,1643770047/100000000000000,130888981/100000000000000⟩
private theorem valid85 : RunTwoTwentyThreeRows.validBlocks row85 = true := by decide +kernel
private theorem density85 : blockDensity (RunTwoTwentyThreeRows.tailBlock row85.k row85.m) < 1 := by decide +kernel
private theorem plan85 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row85 fee85 387 390
    (selectedBlocks 217 1) caps 2632074403 = true := by decide +kernel
private theorem fees85 : RunTwoTwentyThreeRows.FeesValid endpoint row85 fee85 := by
  have h := plan85
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group85 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 390 ≤ prefixCost F P 387 + (2632074403:ℝ)/10^12 := by
  exact prefix_le_of_plan F P hP divisors row85 fee85
    (hF row85 fee85 fees85 valid85 density85)
    387 390 (selectedBlocks 217 1) caps expDen 2632074403
    (selectedBlocks_checked 217 1) plan85
private def row86 : Row := ⟨33/8,207/16,1,1,1,false,0⟩
private def fee86 : FeeBounds := ⟨1554480371/500000000,1/100000000000000,60159/100000000000000⟩
private theorem valid86 : RunTwoTwentyThreeRows.validBlocks row86 = true := by decide +kernel
private theorem density86 : blockDensity (RunTwoTwentyThreeRows.tailBlock row86.k row86.m) < 1 := by decide +kernel
private theorem plan86 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row86 fee86 390 396
    (selectedBlocks 218 2) caps 0 = true := by decide +kernel
private theorem fees86 : RunTwoTwentyThreeRows.FeesValid endpoint row86 fee86 := by
  have h := plan86
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group86 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 396 ≤ prefixCost F P 390 + (0:ℝ)/10^12 := by
  simpa only [Nat.cast_zero] using prefix_le_of_plan F P hP divisors row86 fee86
    (hF row86 fee86 fees86 valid86 density86)
    390 396 (selectedBlocks 218 2) caps expDen 0
    (selectedBlocks_checked 218 2) plan86
private def row87 : Row := ⟨33/8,207/16,6,23,1,false,0⟩
private def fee87 : FeeBounds := ⟨10118371367/10000000000,1643770047/100000000000000,130888981/100000000000000⟩
private theorem valid87 : RunTwoTwentyThreeRows.validBlocks row87 = true := by decide +kernel
private theorem density87 : blockDensity (RunTwoTwentyThreeRows.tailBlock row87.k row87.m) < 1 := by decide +kernel
private theorem plan87 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row87 fee87 396 402
    (selectedBlocks 220 2) caps 5133300118 = true := by decide +kernel
private theorem fees87 : RunTwoTwentyThreeRows.FeesValid endpoint row87 fee87 := by
  have h := plan87
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group87 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 402 ≤ prefixCost F P 396 + (5133300118:ℝ)/10^12 := by
  exact prefix_le_of_plan F P hP divisors row87 fee87
    (hF row87 fee87 fees87 valid87 density87)
    396 402 (selectedBlocks 220 2) caps expDen 5133300118
    (selectedBlocks_checked 220 2) plan87
private def row88 : Row := ⟨33/8,207/16,1,1,1,false,0⟩
private def fee88 : FeeBounds := ⟨1554480371/500000000,1/100000000000000,60159/100000000000000⟩
private theorem valid88 : RunTwoTwentyThreeRows.validBlocks row88 = true := by decide +kernel
private theorem density88 : blockDensity (RunTwoTwentyThreeRows.tailBlock row88.k row88.m) < 1 := by decide +kernel
private theorem plan88 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row88 fee88 402 406
    (selectedBlocks 222 1) caps 0 = true := by decide +kernel
private theorem fees88 : RunTwoTwentyThreeRows.FeesValid endpoint row88 fee88 := by
  have h := plan88
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group88 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 406 ≤ prefixCost F P 402 + (0:ℝ)/10^12 := by
  simpa only [Nat.cast_zero] using prefix_le_of_plan F P hP divisors row88 fee88
    (hF row88 fee88 fees88 valid88 density88)
    402 406 (selectedBlocks 222 1) caps expDen 0
    (selectedBlocks_checked 222 1) plan88
private def row89 : Row := ⟨33/8,207/16,6,23,1,false,0⟩
private def fee89 : FeeBounds := ⟨10118371367/10000000000,1643770047/100000000000000,130888981/100000000000000⟩
private theorem valid89 : RunTwoTwentyThreeRows.validBlocks row89 = true := by decide +kernel
private theorem density89 : blockDensity (RunTwoTwentyThreeRows.tailBlock row89.k row89.m) < 1 := by decide +kernel
private theorem plan89 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row89 fee89 406 410
    (selectedBlocks 223 1) caps 2504305172 = true := by decide +kernel
private theorem fees89 : RunTwoTwentyThreeRows.FeesValid endpoint row89 fee89 := by
  have h := plan89
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group89 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 410 ≤ prefixCost F P 406 + (2504305172:ℝ)/10^12 := by
  exact prefix_le_of_plan F P hP divisors row89 fee89
    (hF row89 fee89 fees89 valid89 density89)
    406 410 (selectedBlocks 223 1) caps expDen 2504305172
    (selectedBlocks_checked 223 1) plan89
private def row90 : Row := ⟨33/8,207/16,1,1,1,false,0⟩
private def fee90 : FeeBounds := ⟨1554480371/500000000,1/100000000000000,60159/100000000000000⟩
private theorem valid90 : RunTwoTwentyThreeRows.validBlocks row90 = true := by decide +kernel
private theorem density90 : blockDensity (RunTwoTwentyThreeRows.tailBlock row90.k row90.m) < 1 := by decide +kernel
private theorem plan90 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row90 fee90 410 418
    (selectedBlocks 224 2) caps 0 = true := by decide +kernel
private theorem fees90 : RunTwoTwentyThreeRows.FeesValid endpoint row90 fee90 := by
  have h := plan90
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group90 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 418 ≤ prefixCost F P 410 + (0:ℝ)/10^12 := by
  simpa only [Nat.cast_zero] using prefix_le_of_plan F P hP divisors row90 fee90
    (hF row90 fee90 fees90 valid90 density90)
    410 418 (selectedBlocks 224 2) caps expDen 0
    (selectedBlocks_checked 224 2) plan90
private def row91 : Row := ⟨33/8,207/16,6,23,1,false,0⟩
private def fee91 : FeeBounds := ⟨10118371367/10000000000,1643770047/100000000000000,130888981/100000000000000⟩
private theorem valid91 : RunTwoTwentyThreeRows.validBlocks row91 = true := by decide +kernel
private theorem density91 : blockDensity (RunTwoTwentyThreeRows.tailBlock row91.k row91.m) < 1 := by decide +kernel
private theorem plan91 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row91 fee91 418 422
    (selectedBlocks 226 1) caps 4878498944 = true := by decide +kernel
private theorem fees91 : RunTwoTwentyThreeRows.FeesValid endpoint row91 fee91 := by
  have h := plan91
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group91 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 422 ≤ prefixCost F P 418 + (4878498944:ℝ)/10^12 := by
  exact prefix_le_of_plan F P hP divisors row91 fee91
    (hF row91 fee91 fees91 valid91 density91)
    418 422 (selectedBlocks 226 1) caps expDen 4878498944
    (selectedBlocks_checked 226 1) plan91
private def row92 : Row := ⟨33/8,207/16,1,1,1,false,0⟩
private def fee92 : FeeBounds := ⟨1554480371/500000000,1/100000000000000,60159/100000000000000⟩
private theorem valid92 : RunTwoTwentyThreeRows.validBlocks row92 = true := by decide +kernel
private theorem density92 : blockDensity (RunTwoTwentyThreeRows.tailBlock row92.k row92.m) < 1 := by decide +kernel
private theorem plan92 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row92 fee92 422 430
    (selectedBlocks 227 2) caps 0 = true := by decide +kernel
private theorem fees92 : RunTwoTwentyThreeRows.FeesValid endpoint row92 fee92 := by
  have h := plan92
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group92 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 430 ≤ prefixCost F P 422 + (0:ℝ)/10^12 := by
  simpa only [Nat.cast_zero] using prefix_le_of_plan F P hP divisors row92 fee92
    (hF row92 fee92 fees92 valid92 density92)
    422 430 (selectedBlocks 227 2) caps expDen 0
    (selectedBlocks_checked 227 2) plan92
private def row93 : Row := ⟨33/8,207/16,6,23,1,false,0⟩
private def fee93 : FeeBounds := ⟨10118371367/10000000000,1643770047/100000000000000,130888981/100000000000000⟩
private theorem valid93 : RunTwoTwentyThreeRows.validBlocks row93 = true := by decide +kernel
private theorem density93 : blockDensity (RunTwoTwentyThreeRows.tailBlock row93.k row93.m) < 1 := by decide +kernel
private theorem plan93 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row93 fee93 430 434
    (selectedBlocks 229 1) caps 4744098512 = true := by decide +kernel
private theorem fees93 : RunTwoTwentyThreeRows.FeesValid endpoint row93 fee93 := by
  have h := plan93
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group93 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 434 ≤ prefixCost F P 430 + (4744098512:ℝ)/10^12 := by
  exact prefix_le_of_plan F P hP divisors row93 fee93
    (hF row93 fee93 fees93 valid93 density93)
    430 434 (selectedBlocks 229 1) caps expDen 4744098512
    (selectedBlocks_checked 229 1) plan93
private def row94 : Row := ⟨33/8,207/16,1,1,1,false,0⟩
private def fee94 : FeeBounds := ⟨1554480371/500000000,1/100000000000000,60159/100000000000000⟩
private theorem valid94 : RunTwoTwentyThreeRows.validBlocks row94 = true := by decide +kernel
private theorem density94 : blockDensity (RunTwoTwentyThreeRows.tailBlock row94.k row94.m) < 1 := by decide +kernel
private theorem plan94 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row94 fee94 434 438
    (selectedBlocks 230 1) caps 0 = true := by decide +kernel
private theorem fees94 : RunTwoTwentyThreeRows.FeesValid endpoint row94 fee94 := by
  have h := plan94
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group94 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 438 ≤ prefixCost F P 434 + (0:ℝ)/10^12 := by
  simpa only [Nat.cast_zero] using prefix_le_of_plan F P hP divisors row94 fee94
    (hF row94 fee94 fees94 valid94 density94)
    434 438 (selectedBlocks 230 1) caps expDen 0
    (selectedBlocks_checked 230 1) plan94
private def row95 : Row := ⟨33/8,207/16,6,23,1,false,0⟩
private def fee95 : FeeBounds := ⟨10118371367/10000000000,1643770047/100000000000000,130888981/100000000000000⟩
private theorem valid95 : RunTwoTwentyThreeRows.validBlocks row95 = true := by decide +kernel
private theorem density95 : blockDensity (RunTwoTwentyThreeRows.tailBlock row95.k row95.m) < 1 := by decide +kernel
private theorem plan95 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row95 fee95 438 450
    (selectedBlocks 231 3) caps 6931186716 = true := by decide +kernel
private theorem fees95 : RunTwoTwentyThreeRows.FeesValid endpoint row95 fee95 := by
  have h := plan95
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group95 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 450 ≤ prefixCost F P 438 + (6931186716:ℝ)/10^12 := by
  exact prefix_le_of_plan F P hP divisors row95 fee95
    (hF row95 fee95 fees95 valid95 density95)
    438 450 (selectedBlocks 231 3) caps expDen 6931186716
    (selectedBlocks_checked 231 3) plan95
theorem chunk07 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 450 ≤ prefixCost F P 384 + (26823463865:ℝ)/10^12 := by
  have h84 := group84 F P hP hF
  have h85 := group85 F P hP hF
  have h86 := group86 F P hP hF
  have h87 := group87 F P hP hF
  have h88 := group88 F P hP hF
  have h89 := group89 F P hP hF
  have h90 := group90 F P hP hF
  have h91 := group91 F P hP hF
  have h92 := group92 F P hP hF
  have h93 := group93 F P hP hF
  have h94 := group94 F P hP hF
  have h95 := group95 F P hP hF
  linarith only [h84, h85, h86, h87, h88, h89, h90, h91, h92, h93, h94, h95]

end
end Section4Integration.RunTwoTwentyThreeFiniteCell024
