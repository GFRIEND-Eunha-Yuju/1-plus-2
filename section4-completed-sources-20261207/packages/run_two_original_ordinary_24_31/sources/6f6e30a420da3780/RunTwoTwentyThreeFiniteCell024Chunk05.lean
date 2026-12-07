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
private def row60 : Row := ⟨33/8,207/16,1,1,1,false,0⟩
private def fee60 : FeeBounds := ⟨1554480371/500000000,1/100000000000000,60159/100000000000000⟩
private theorem valid60 : RunTwoTwentyThreeRows.validBlocks row60 = true := by decide +kernel
private theorem density60 : blockDensity (RunTwoTwentyThreeRows.tailBlock row60.k row60.m) < 1 := by decide +kernel
private theorem plan60 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row60 fee60 264 268
    (selectedBlocks 170 2) caps 0 = true := by decide +kernel
private theorem fees60 : RunTwoTwentyThreeRows.FeesValid endpoint row60 fee60 := by
  have h := plan60
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group60 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 268 ≤ prefixCost F P 264 + (0:ℝ)/10^12 := by
  simpa only [Nat.cast_zero] using prefix_le_of_plan F P hP divisors row60 fee60
    (hF row60 fee60 fees60 valid60 density60)
    264 268 (selectedBlocks 170 2) caps expDen 0
    (selectedBlocks_checked 170 2) plan60
private def row61 : Row := ⟨33/8,207/16,6,23,1,false,0⟩
private def fee61 : FeeBounds := ⟨10118371367/10000000000,1643770047/100000000000000,130888981/100000000000000⟩
private theorem valid61 : RunTwoTwentyThreeRows.validBlocks row61 = true := by decide +kernel
private theorem density61 : blockDensity (RunTwoTwentyThreeRows.tailBlock row61.k row61.m) < 1 := by decide +kernel
private theorem plan61 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row61 fee61 268 272
    (selectedBlocks 172 2) caps 7570597155 = true := by decide +kernel
private theorem fees61 : RunTwoTwentyThreeRows.FeesValid endpoint row61 fee61 := by
  have h := plan61
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group61 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 272 ≤ prefixCost F P 268 + (7570597155:ℝ)/10^12 := by
  exact prefix_le_of_plan F P hP divisors row61 fee61
    (hF row61 fee61 fees61 valid61 density61)
    268 272 (selectedBlocks 172 2) caps expDen 7570597155
    (selectedBlocks_checked 172 2) plan61
private def row62 : Row := ⟨33/8,207/16,1,1,1,false,0⟩
private def fee62 : FeeBounds := ⟨1554480371/500000000,1/100000000000000,60159/100000000000000⟩
private theorem valid62 : RunTwoTwentyThreeRows.validBlocks row62 = true := by decide +kernel
private theorem density62 : blockDensity (RunTwoTwentyThreeRows.tailBlock row62.k row62.m) < 1 := by decide +kernel
private theorem plan62 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row62 fee62 272 276
    (selectedBlocks 174 2) caps 0 = true := by decide +kernel
private theorem fees62 : RunTwoTwentyThreeRows.FeesValid endpoint row62 fee62 := by
  have h := plan62
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group62 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 276 ≤ prefixCost F P 272 + (0:ℝ)/10^12 := by
  simpa only [Nat.cast_zero] using prefix_le_of_plan F P hP divisors row62 fee62
    (hF row62 fee62 fees62 valid62 density62)
    272 276 (selectedBlocks 174 2) caps expDen 0
    (selectedBlocks_checked 174 2) plan62
private def row63 : Row := ⟨33/8,207/16,6,23,1,false,0⟩
private def fee63 : FeeBounds := ⟨10118371367/10000000000,1643770047/100000000000000,130888981/100000000000000⟩
private theorem valid63 : RunTwoTwentyThreeRows.validBlocks row63 = true := by decide +kernel
private theorem density63 : blockDensity (RunTwoTwentyThreeRows.tailBlock row63.k row63.m) < 1 := by decide +kernel
private theorem plan63 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row63 fee63 276 278
    (selectedBlocks 176 1) caps 3689880222 = true := by decide +kernel
private theorem fees63 : RunTwoTwentyThreeRows.FeesValid endpoint row63 fee63 := by
  have h := plan63
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group63 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 278 ≤ prefixCost F P 276 + (3689880222:ℝ)/10^12 := by
  exact prefix_le_of_plan F P hP divisors row63 fee63
    (hF row63 fee63 fees63 valid63 density63)
    276 278 (selectedBlocks 176 1) caps expDen 3689880222
    (selectedBlocks_checked 176 1) plan63
private def row64 : Row := ⟨33/8,207/16,1,1,1,false,0⟩
private def fee64 : FeeBounds := ⟨1554480371/500000000,1/100000000000000,60159/100000000000000⟩
private theorem valid64 : RunTwoTwentyThreeRows.validBlocks row64 = true := by decide +kernel
private theorem density64 : blockDensity (RunTwoTwentyThreeRows.tailBlock row64.k row64.m) < 1 := by decide +kernel
private theorem plan64 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row64 fee64 278 280
    (selectedBlocks 177 1) caps 0 = true := by decide +kernel
private theorem fees64 : RunTwoTwentyThreeRows.FeesValid endpoint row64 fee64 := by
  have h := plan64
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group64 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 280 ≤ prefixCost F P 278 + (0:ℝ)/10^12 := by
  simpa only [Nat.cast_zero] using prefix_le_of_plan F P hP divisors row64 fee64
    (hF row64 fee64 fees64 valid64 density64)
    278 280 (selectedBlocks 177 1) caps expDen 0
    (selectedBlocks_checked 177 1) plan64
private def row65 : Row := ⟨33/8,207/16,6,23,1,false,0⟩
private def fee65 : FeeBounds := ⟨10118371367/10000000000,1643770047/100000000000000,130888981/100000000000000⟩
private theorem valid65 : RunTwoTwentyThreeRows.validBlocks row65 = true := by decide +kernel
private theorem density65 : blockDensity (RunTwoTwentyThreeRows.tailBlock row65.k row65.m) < 1 := by decide +kernel
private theorem plan65 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row65 fee65 280 284
    (selectedBlocks 178 2) caps 7249432939 = true := by decide +kernel
private theorem fees65 : RunTwoTwentyThreeRows.FeesValid endpoint row65 fee65 := by
  have h := plan65
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group65 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 284 ≤ prefixCost F P 280 + (7249432939:ℝ)/10^12 := by
  exact prefix_le_of_plan F P hP divisors row65 fee65
    (hF row65 fee65 fees65 valid65 density65)
    280 284 (selectedBlocks 178 2) caps expDen 7249432939
    (selectedBlocks_checked 178 2) plan65
private def row66 : Row := ⟨33/8,207/16,1,1,1,false,0⟩
private def fee66 : FeeBounds := ⟨1554480371/500000000,1/100000000000000,60159/100000000000000⟩
private theorem valid66 : RunTwoTwentyThreeRows.validBlocks row66 = true := by decide +kernel
private theorem density66 : blockDensity (RunTwoTwentyThreeRows.tailBlock row66.k row66.m) < 1 := by decide +kernel
private theorem plan66 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row66 fee66 284 292
    (selectedBlocks 180 4) caps 0 = true := by decide +kernel
private theorem fees66 : RunTwoTwentyThreeRows.FeesValid endpoint row66 fee66 := by
  have h := plan66
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group66 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 292 ≤ prefixCost F P 284 + (0:ℝ)/10^12 := by
  simpa only [Nat.cast_zero] using prefix_le_of_plan F P hP divisors row66 fee66
    (hF row66 fee66 fees66 valid66 density66)
    284 292 (selectedBlocks 180 4) caps expDen 0
    (selectedBlocks_checked 180 4) plan66
private def row67 : Row := ⟨33/8,207/16,6,23,1,false,0⟩
private def fee67 : FeeBounds := ⟨10118371367/10000000000,1643770047/100000000000000,130888981/100000000000000⟩
private theorem valid67 : RunTwoTwentyThreeRows.validBlocks row67 = true := by decide +kernel
private theorem density67 : blockDensity (RunTwoTwentyThreeRows.tailBlock row67.k row67.m) < 1 := by decide +kernel
private theorem plan67 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row67 fee67 292 294
    (selectedBlocks 184 1) caps 3489072556 = true := by decide +kernel
private theorem fees67 : RunTwoTwentyThreeRows.FeesValid endpoint row67 fee67 := by
  have h := plan67
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group67 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 294 ≤ prefixCost F P 292 + (3489072556:ℝ)/10^12 := by
  exact prefix_le_of_plan F P hP divisors row67 fee67
    (hF row67 fee67 fees67 valid67 density67)
    292 294 (selectedBlocks 184 1) caps expDen 3489072556
    (selectedBlocks_checked 184 1) plan67
private def row68 : Row := ⟨33/8,207/16,1,1,1,false,0⟩
private def fee68 : FeeBounds := ⟨1554480371/500000000,1/100000000000000,60159/100000000000000⟩
private theorem valid68 : RunTwoTwentyThreeRows.validBlocks row68 = true := by decide +kernel
private theorem density68 : blockDensity (RunTwoTwentyThreeRows.tailBlock row68.k row68.m) < 1 := by decide +kernel
private theorem plan68 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row68 fee68 294 306
    (selectedBlocks 185 5) caps 0 = true := by decide +kernel
private theorem fees68 : RunTwoTwentyThreeRows.FeesValid endpoint row68 fee68 := by
  have h := plan68
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group68 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 306 ≤ prefixCost F P 294 + (0:ℝ)/10^12 := by
  simpa only [Nat.cast_zero] using prefix_le_of_plan F P hP divisors row68 fee68
    (hF row68 fee68 fees68 valid68 density68)
    294 306 (selectedBlocks 185 5) caps expDen 0
    (selectedBlocks_checked 185 5) plan68
private def row69 : Row := ⟨33/8,207/16,6,23,1,false,0⟩
private def fee69 : FeeBounds := ⟨10118371367/10000000000,1643770047/100000000000000,130888981/100000000000000⟩
private theorem valid69 : RunTwoTwentyThreeRows.validBlocks row69 = true := by decide +kernel
private theorem density69 : blockDensity (RunTwoTwentyThreeRows.tailBlock row69.k row69.m) < 1 := by decide +kernel
private theorem plan69 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row69 fee69 306 318
    (selectedBlocks 190 4) caps 13111575531 = true := by decide +kernel
private theorem fees69 : RunTwoTwentyThreeRows.FeesValid endpoint row69 fee69 := by
  have h := plan69
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group69 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 318 ≤ prefixCost F P 306 + (13111575531:ℝ)/10^12 := by
  exact prefix_le_of_plan F P hP divisors row69 fee69
    (hF row69 fee69 fees69 valid69 density69)
    306 318 (selectedBlocks 190 4) caps expDen 13111575531
    (selectedBlocks_checked 190 4) plan69
private def row70 : Row := ⟨33/8,207/16,1,1,1,false,0⟩
private def fee70 : FeeBounds := ⟨1554480371/500000000,1/100000000000000,60159/100000000000000⟩
private theorem valid70 : RunTwoTwentyThreeRows.validBlocks row70 = true := by decide +kernel
private theorem density70 : blockDensity (RunTwoTwentyThreeRows.tailBlock row70.k row70.m) < 1 := by decide +kernel
private theorem plan70 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row70 fee70 318 330
    (selectedBlocks 194 4) caps 0 = true := by decide +kernel
private theorem fees70 : RunTwoTwentyThreeRows.FeesValid endpoint row70 fee70 := by
  have h := plan70
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group70 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 330 ≤ prefixCost F P 318 + (0:ℝ)/10^12 := by
  simpa only [Nat.cast_zero] using prefix_le_of_plan F P hP divisors row70 fee70
    (hF row70 fee70 fees70 valid70 density70)
    318 330 (selectedBlocks 194 4) caps expDen 0
    (selectedBlocks_checked 194 4) plan70
private def row71 : Row := ⟨33/8,207/16,6,23,1,false,0⟩
private def fee71 : FeeBounds := ⟨10118371367/10000000000,1643770047/100000000000000,130888981/100000000000000⟩
private theorem valid71 : RunTwoTwentyThreeRows.validBlocks row71 = true := by decide +kernel
private theorem density71 : blockDensity (RunTwoTwentyThreeRows.tailBlock row71.k row71.m) < 1 := by decide +kernel
private theorem plan71 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row71 fee71 330 333
    (selectedBlocks 198 1) caps 3090213063 = true := by decide +kernel
private theorem fees71 : RunTwoTwentyThreeRows.FeesValid endpoint row71 fee71 := by
  have h := plan71
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group71 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 333 ≤ prefixCost F P 330 + (3090213063:ℝ)/10^12 := by
  exact prefix_le_of_plan F P hP divisors row71 fee71
    (hF row71 fee71 fees71 valid71 density71)
    330 333 (selectedBlocks 198 1) caps expDen 3090213063
    (selectedBlocks_checked 198 1) plan71
theorem chunk05 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 333 ≤ prefixCost F P 264 + (38200771466:ℝ)/10^12 := by
  have h60 := group60 F P hP hF
  have h61 := group61 F P hP hF
  have h62 := group62 F P hP hF
  have h63 := group63 F P hP hF
  have h64 := group64 F P hP hF
  have h65 := group65 F P hP hF
  have h66 := group66 F P hP hF
  have h67 := group67 F P hP hF
  have h68 := group68 F P hP hF
  have h69 := group69 F P hP hF
  have h70 := group70 F P hP hF
  have h71 := group71 F P hP hF
  linarith only [h60, h61, h62, h63, h64, h65, h66, h67, h68, h69, h70, h71]

end
end Section4Integration.RunTwoTwentyThreeFiniteCell024
