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
private def row72 : Row := ⟨33/8,207/16,1,1,1,false,0⟩
private def fee72 : FeeBounds := ⟨1554480371/500000000,1/100000000000000,60159/100000000000000⟩
private theorem valid72 : RunTwoTwentyThreeRows.validBlocks row72 = true := by decide +kernel
private theorem density72 : blockDensity (RunTwoTwentyThreeRows.tailBlock row72.k row72.m) < 1 := by decide +kernel
private theorem plan72 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row72 fee72 333 336
    (selectedBlocks 199 1) caps 0 = true := by decide +kernel
private theorem fees72 : RunTwoTwentyThreeRows.FeesValid endpoint row72 fee72 := by
  have h := plan72
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group72 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 336 ≤ prefixCost F P 333 + (0:ℝ)/10^12 := by
  simpa only [Nat.cast_zero] using prefix_le_of_plan F P hP divisors row72 fee72
    (hF row72 fee72 fees72 valid72 density72)
    333 336 (selectedBlocks 199 1) caps expDen 0
    (selectedBlocks_checked 199 1) plan72
private def row73 : Row := ⟨33/8,207/16,6,23,1,false,0⟩
private def fee73 : FeeBounds := ⟨10118371367/10000000000,1643770047/100000000000000,130888981/100000000000000⟩
private theorem valid73 : RunTwoTwentyThreeRows.validBlocks row73 = true := by decide +kernel
private theorem density73 : blockDensity (RunTwoTwentyThreeRows.tailBlock row73.k row73.m) < 1 := by decide +kernel
private theorem plan73 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row73 fee73 336 339
    (selectedBlocks 200 1) caps 3035483345 = true := by decide +kernel
private theorem fees73 : RunTwoTwentyThreeRows.FeesValid endpoint row73 fee73 := by
  have h := plan73
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group73 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 339 ≤ prefixCost F P 336 + (3035483345:ℝ)/10^12 := by
  exact prefix_le_of_plan F P hP divisors row73 fee73
    (hF row73 fee73 fees73 valid73 density73)
    336 339 (selectedBlocks 200 1) caps expDen 3035483345
    (selectedBlocks_checked 200 1) plan73
private def row74 : Row := ⟨33/8,207/16,1,1,1,false,0⟩
private def fee74 : FeeBounds := ⟨1554480371/500000000,1/100000000000000,60159/100000000000000⟩
private theorem valid74 : RunTwoTwentyThreeRows.validBlocks row74 = true := by decide +kernel
private theorem density74 : blockDensity (RunTwoTwentyThreeRows.tailBlock row74.k row74.m) < 1 := by decide +kernel
private theorem plan74 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row74 fee74 339 345
    (selectedBlocks 201 2) caps 0 = true := by decide +kernel
private theorem fees74 : RunTwoTwentyThreeRows.FeesValid endpoint row74 fee74 := by
  have h := plan74
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group74 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 345 ≤ prefixCost F P 339 + (0:ℝ)/10^12 := by
  simpa only [Nat.cast_zero] using prefix_le_of_plan F P hP divisors row74 fee74
    (hF row74 fee74 fees74 valid74 density74)
    339 345 (selectedBlocks 201 2) caps expDen 0
    (selectedBlocks_checked 201 2) plan74
private def row75 : Row := ⟨33/8,207/16,6,23,1,false,0⟩
private def fee75 : FeeBounds := ⟨10118371367/10000000000,1643770047/100000000000000,130888981/100000000000000⟩
private theorem valid75 : RunTwoTwentyThreeRows.validBlocks row75 = true := by decide +kernel
private theorem density75 : blockDensity (RunTwoTwentyThreeRows.tailBlock row75.k row75.m) < 1 := by decide +kernel
private theorem plan75 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row75 fee75 345 354
    (selectedBlocks 203 3) caps 8778826470 = true := by decide +kernel
private theorem fees75 : RunTwoTwentyThreeRows.FeesValid endpoint row75 fee75 := by
  have h := plan75
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group75 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 354 ≤ prefixCost F P 345 + (8778826470:ℝ)/10^12 := by
  exact prefix_le_of_plan F P hP divisors row75 fee75
    (hF row75 fee75 fees75 valid75 density75)
    345 354 (selectedBlocks 203 3) caps expDen 8778826470
    (selectedBlocks_checked 203 3) plan75
private def row76 : Row := ⟨33/8,207/16,1,1,1,false,0⟩
private def fee76 : FeeBounds := ⟨1554480371/500000000,1/100000000000000,60159/100000000000000⟩
private theorem valid76 : RunTwoTwentyThreeRows.validBlocks row76 = true := by decide +kernel
private theorem density76 : blockDensity (RunTwoTwentyThreeRows.tailBlock row76.k row76.m) < 1 := by decide +kernel
private theorem plan76 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row76 fee76 354 357
    (selectedBlocks 206 1) caps 0 = true := by decide +kernel
private theorem fees76 : RunTwoTwentyThreeRows.FeesValid endpoint row76 fee76 := by
  have h := plan76
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group76 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 357 ≤ prefixCost F P 354 + (0:ℝ)/10^12 := by
  simpa only [Nat.cast_zero] using prefix_le_of_plan F P hP divisors row76 fee76
    (hF row76 fee76 fees76 valid76 density76)
    354 357 (selectedBlocks 206 1) caps expDen 0
    (selectedBlocks_checked 206 1) plan76
private def row77 : Row := ⟨33/8,207/16,6,23,1,false,0⟩
private def fee77 : FeeBounds := ⟨10118371367/10000000000,1643770047/100000000000000,130888981/100000000000000⟩
private theorem valid77 : RunTwoTwentyThreeRows.validBlocks row77 = true := by decide +kernel
private theorem density77 : blockDensity (RunTwoTwentyThreeRows.tailBlock row77.k row77.m) < 1 := by decide +kernel
private theorem plan77 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row77 fee77 357 360
    (selectedBlocks 207 1) caps 2850502682 = true := by decide +kernel
private theorem fees77 : RunTwoTwentyThreeRows.FeesValid endpoint row77 fee77 := by
  have h := plan77
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group77 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 360 ≤ prefixCost F P 357 + (2850502682:ℝ)/10^12 := by
  exact prefix_le_of_plan F P hP divisors row77 fee77
    (hF row77 fee77 fees77 valid77 density77)
    357 360 (selectedBlocks 207 1) caps expDen 2850502682
    (selectedBlocks_checked 207 1) plan77
private def row78 : Row := ⟨33/8,207/16,1,1,1,false,0⟩
private def fee78 : FeeBounds := ⟨1554480371/500000000,1/100000000000000,60159/100000000000000⟩
private theorem valid78 : RunTwoTwentyThreeRows.validBlocks row78 = true := by decide +kernel
private theorem density78 : blockDensity (RunTwoTwentyThreeRows.tailBlock row78.k row78.m) < 1 := by decide +kernel
private theorem plan78 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row78 fee78 360 366
    (selectedBlocks 208 2) caps 0 = true := by decide +kernel
private theorem fees78 : RunTwoTwentyThreeRows.FeesValid endpoint row78 fee78 := by
  have h := plan78
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group78 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 366 ≤ prefixCost F P 360 + (0:ℝ)/10^12 := by
  simpa only [Nat.cast_zero] using prefix_le_of_plan F P hP divisors row78 fee78
    (hF row78 fee78 fees78 valid78 density78)
    360 366 (selectedBlocks 208 2) caps expDen 0
    (selectedBlocks_checked 208 2) plan78
private def row79 : Row := ⟨33/8,207/16,6,23,1,false,0⟩
private def fee79 : FeeBounds := ⟨10118371367/10000000000,1643770047/100000000000000,130888981/100000000000000⟩
private theorem valid79 : RunTwoTwentyThreeRows.validBlocks row79 = true := by decide +kernel
private theorem density79 : blockDensity (RunTwoTwentyThreeRows.tailBlock row79.k row79.m) < 1 := by decide +kernel
private theorem plan79 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row79 fee79 366 369
    (selectedBlocks 210 1) caps 2788756625 = true := by decide +kernel
private theorem fees79 : RunTwoTwentyThreeRows.FeesValid endpoint row79 fee79 := by
  have h := plan79
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group79 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 369 ≤ prefixCost F P 366 + (2788756625:ℝ)/10^12 := by
  exact prefix_le_of_plan F P hP divisors row79 fee79
    (hF row79 fee79 fees79 valid79 density79)
    366 369 (selectedBlocks 210 1) caps expDen 2788756625
    (selectedBlocks_checked 210 1) plan79
private def row80 : Row := ⟨33/8,207/16,1,1,1,false,0⟩
private def fee80 : FeeBounds := ⟨1554480371/500000000,1/100000000000000,60159/100000000000000⟩
private theorem valid80 : RunTwoTwentyThreeRows.validBlocks row80 = true := by decide +kernel
private theorem density80 : blockDensity (RunTwoTwentyThreeRows.tailBlock row80.k row80.m) < 1 := by decide +kernel
private theorem plan80 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row80 fee80 369 372
    (selectedBlocks 211 1) caps 0 = true := by decide +kernel
private theorem fees80 : RunTwoTwentyThreeRows.FeesValid endpoint row80 fee80 := by
  have h := plan80
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group80 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 372 ≤ prefixCost F P 369 + (0:ℝ)/10^12 := by
  simpa only [Nat.cast_zero] using prefix_le_of_plan F P hP divisors row80 fee80
    (hF row80 fee80 fees80 valid80 density80)
    369 372 (selectedBlocks 211 1) caps expDen 0
    (selectedBlocks_checked 211 1) plan80
private def row81 : Row := ⟨33/8,207/16,6,23,1,false,0⟩
private def fee81 : FeeBounds := ⟨10118371367/10000000000,1643770047/100000000000000,130888981/100000000000000⟩
private theorem valid81 : RunTwoTwentyThreeRows.validBlocks row81 = true := by decide +kernel
private theorem density81 : blockDensity (RunTwoTwentyThreeRows.tailBlock row81.k row81.m) < 1 := by decide +kernel
private theorem plan81 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row81 fee81 372 375
    (selectedBlocks 212 1) caps 2744187700 = true := by decide +kernel
private theorem fees81 : RunTwoTwentyThreeRows.FeesValid endpoint row81 fee81 := by
  have h := plan81
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group81 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 375 ≤ prefixCost F P 372 + (2744187700:ℝ)/10^12 := by
  exact prefix_le_of_plan F P hP divisors row81 fee81
    (hF row81 fee81 fees81 valid81 density81)
    372 375 (selectedBlocks 212 1) caps expDen 2744187700
    (selectedBlocks_checked 212 1) plan81
private def row82 : Row := ⟨33/8,207/16,1,1,1,false,0⟩
private def fee82 : FeeBounds := ⟨1554480371/500000000,1/100000000000000,60159/100000000000000⟩
private theorem valid82 : RunTwoTwentyThreeRows.validBlocks row82 = true := by decide +kernel
private theorem density82 : blockDensity (RunTwoTwentyThreeRows.tailBlock row82.k row82.m) < 1 := by decide +kernel
private theorem plan82 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row82 fee82 375 378
    (selectedBlocks 213 1) caps 0 = true := by decide +kernel
private theorem fees82 : RunTwoTwentyThreeRows.FeesValid endpoint row82 fee82 := by
  have h := plan82
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group82 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 378 ≤ prefixCost F P 375 + (0:ℝ)/10^12 := by
  simpa only [Nat.cast_zero] using prefix_le_of_plan F P hP divisors row82 fee82
    (hF row82 fee82 fees82 valid82 density82)
    375 378 (selectedBlocks 213 1) caps expDen 0
    (selectedBlocks_checked 213 1) plan82
private def row83 : Row := ⟨33/8,207/16,6,23,1,false,0⟩
private def fee83 : FeeBounds := ⟨10118371367/10000000000,1643770047/100000000000000,130888981/100000000000000⟩
private theorem valid83 : RunTwoTwentyThreeRows.validBlocks row83 = true := by decide +kernel
private theorem density83 : blockDensity (RunTwoTwentyThreeRows.tailBlock row83.k row83.m) < 1 := by decide +kernel
private theorem plan83 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row83 fee83 378 384
    (selectedBlocks 214 2) caps 5374048749 = true := by decide +kernel
private theorem fees83 : RunTwoTwentyThreeRows.FeesValid endpoint row83 fee83 := by
  have h := plan83
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group83 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 384 ≤ prefixCost F P 378 + (5374048749:ℝ)/10^12 := by
  exact prefix_le_of_plan F P hP divisors row83 fee83
    (hF row83 fee83 fees83 valid83 density83)
    378 384 (selectedBlocks 214 2) caps expDen 5374048749
    (selectedBlocks_checked 214 2) plan83
theorem chunk06 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 384 ≤ prefixCost F P 333 + (25571805571:ℝ)/10^12 := by
  have h72 := group72 F P hP hF
  have h73 := group73 F P hP hF
  have h74 := group74 F P hP hF
  have h75 := group75 F P hP hF
  have h76 := group76 F P hP hF
  have h77 := group77 F P hP hF
  have h78 := group78 F P hP hF
  have h79 := group79 F P hP hF
  have h80 := group80 F P hP hF
  have h81 := group81 F P hP hF
  have h82 := group82 F P hP hF
  have h83 := group83 F P hP hF
  linarith only [h72, h73, h74, h75, h76, h77, h78, h79, h80, h81, h82, h83]

end
end Section4Integration.RunTwoTwentyThreeFiniteCell024
