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
private def row12 : Row := ⟨33/8,207/16,1,1,1,false,0⟩
private def fee12 : FeeBounds := ⟨31089607419/10000000000,1/100000000000000,5309/10000000000000⟩
private theorem valid12 : RunTwoTwentyThreeRows.validBlocks row12 = true := by decide +kernel
private theorem density12 : blockDensity (RunTwoTwentyThreeRows.tailBlock row12.k row12.m) < 1 := by decide +kernel
private theorem plan12 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row12 fee12 114 127
    (selectedBlocks 52 13) caps 0 = true := by decide +kernel
private theorem fees12 : RunTwoTwentyThreeRows.FeesValid endpoint row12 fee12 := by
  have h := plan12
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group12 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 127 ≤ prefixCost F P 114 + (0:ℝ)/10^12 := by
  simpa only [Nat.cast_zero] using prefix_le_of_plan F P hP divisors row12 fee12
    (hF row12 fee12 fees12 valid12 density12)
    114 127 (selectedBlocks 52 13) caps expDen 0
    (selectedBlocks_checked 52 13) plan12
private def row13 : Row := ⟨33/8,207/16,7,23,1,false,0⟩
private def fee13 : FeeBounds := ⟨10072220553/10000000000,689463369/25000000000000,97848503/50000000000000⟩
private theorem valid13 : RunTwoTwentyThreeRows.validBlocks row13 = true := by decide +kernel
private theorem density13 : blockDensity (RunTwoTwentyThreeRows.tailBlock row13.k row13.m) < 1 := by decide +kernel
private theorem plan13 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row13 fee13 127 128
    (selectedBlocks 65 1) caps 8030899652 = true := by decide +kernel
private theorem fees13 : RunTwoTwentyThreeRows.FeesValid endpoint row13 fee13 := by
  have h := plan13
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group13 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 128 ≤ prefixCost F P 127 + (8030899652:ℝ)/10^12 := by
  exact prefix_le_of_plan F P hP divisors row13 fee13
    (hF row13 fee13 fees13 valid13 density13)
    127 128 (selectedBlocks 65 1) caps expDen 8030899652
    (selectedBlocks_checked 65 1) plan13
private def row14 : Row := ⟨33/8,207/16,1,1,1,false,0⟩
private def fee14 : FeeBounds := ⟨31089607419/10000000000,1/100000000000000,5309/10000000000000⟩
private theorem valid14 : RunTwoTwentyThreeRows.validBlocks row14 = true := by decide +kernel
private theorem density14 : blockDensity (RunTwoTwentyThreeRows.tailBlock row14.k row14.m) < 1 := by decide +kernel
private theorem plan14 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row14 fee14 128 131
    (selectedBlocks 66 3) caps 0 = true := by decide +kernel
private theorem fees14 : RunTwoTwentyThreeRows.FeesValid endpoint row14 fee14 := by
  have h := plan14
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group14 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 131 ≤ prefixCost F P 128 + (0:ℝ)/10^12 := by
  simpa only [Nat.cast_zero] using prefix_le_of_plan F P hP divisors row14 fee14
    (hF row14 fee14 fees14 valid14 density14)
    128 131 (selectedBlocks 66 3) caps expDen 0
    (selectedBlocks_checked 66 3) plan14
private def row15 : Row := ⟨33/8,207/16,7,23,1,false,0⟩
private def fee15 : FeeBounds := ⟨10072220553/10000000000,689463369/25000000000000,97848503/50000000000000⟩
private theorem valid15 : RunTwoTwentyThreeRows.validBlocks row15 = true := by decide +kernel
private theorem density15 : blockDensity (RunTwoTwentyThreeRows.tailBlock row15.k row15.m) < 1 := by decide +kernel
private theorem plan15 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row15 fee15 131 132
    (selectedBlocks 69 1) caps 7784995998 = true := by decide +kernel
private theorem fees15 : RunTwoTwentyThreeRows.FeesValid endpoint row15 fee15 := by
  have h := plan15
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group15 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 132 ≤ prefixCost F P 131 + (7784995998:ℝ)/10^12 := by
  exact prefix_le_of_plan F P hP divisors row15 fee15
    (hF row15 fee15 fees15 valid15 density15)
    131 132 (selectedBlocks 69 1) caps expDen 7784995998
    (selectedBlocks_checked 69 1) plan15
private def row16 : Row := ⟨33/8,207/16,1,1,1,false,0⟩
private def fee16 : FeeBounds := ⟨31089607419/10000000000,1/100000000000000,5309/10000000000000⟩
private theorem valid16 : RunTwoTwentyThreeRows.validBlocks row16 = true := by decide +kernel
private theorem density16 : blockDensity (RunTwoTwentyThreeRows.tailBlock row16.k row16.m) < 1 := by decide +kernel
private theorem plan16 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row16 fee16 132 137
    (selectedBlocks 70 5) caps 0 = true := by decide +kernel
private theorem fees16 : RunTwoTwentyThreeRows.FeesValid endpoint row16 fee16 := by
  have h := plan16
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group16 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 137 ≤ prefixCost F P 132 + (0:ℝ)/10^12 := by
  simpa only [Nat.cast_zero] using prefix_le_of_plan F P hP divisors row16 fee16
    (hF row16 fee16 fees16 valid16 density16)
    132 137 (selectedBlocks 70 5) caps expDen 0
    (selectedBlocks_checked 70 5) plan16
private def row17 : Row := ⟨33/8,207/16,7,23,1,false,0⟩
private def fee17 : FeeBounds := ⟨10072220553/10000000000,689463369/25000000000000,97848503/50000000000000⟩
private theorem valid17 : RunTwoTwentyThreeRows.validBlocks row17 = true := by decide +kernel
private theorem density17 : blockDensity (RunTwoTwentyThreeRows.tailBlock row17.k row17.m) < 1 := by decide +kernel
private theorem plan17 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row17 fee17 137 138
    (selectedBlocks 75 1) caps 7443265550 = true := by decide +kernel
private theorem fees17 : RunTwoTwentyThreeRows.FeesValid endpoint row17 fee17 := by
  have h := plan17
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group17 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 138 ≤ prefixCost F P 137 + (7443265550:ℝ)/10^12 := by
  exact prefix_le_of_plan F P hP divisors row17 fee17
    (hF row17 fee17 fees17 valid17 density17)
    137 138 (selectedBlocks 75 1) caps expDen 7443265550
    (selectedBlocks_checked 75 1) plan17
private def row18 : Row := ⟨33/8,207/16,1,1,1,false,0⟩
private def fee18 : FeeBounds := ⟨31089607419/10000000000,1/100000000000000,5309/10000000000000⟩
private theorem valid18 : RunTwoTwentyThreeRows.validBlocks row18 = true := by decide +kernel
private theorem density18 : blockDensity (RunTwoTwentyThreeRows.tailBlock row18.k row18.m) < 1 := by decide +kernel
private theorem plan18 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row18 fee18 138 139
    (selectedBlocks 76 1) caps 0 = true := by decide +kernel
private theorem fees18 : RunTwoTwentyThreeRows.FeesValid endpoint row18 fee18 := by
  have h := plan18
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group18 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 139 ≤ prefixCost F P 138 + (0:ℝ)/10^12 := by
  simpa only [Nat.cast_zero] using prefix_le_of_plan F P hP divisors row18 fee18
    (hF row18 fee18 fees18 valid18 density18)
    138 139 (selectedBlocks 76 1) caps expDen 0
    (selectedBlocks_checked 76 1) plan18
private def row19 : Row := ⟨33/8,207/16,7,23,1,false,0⟩
private def fee19 : FeeBounds := ⟨10072220553/10000000000,689463369/25000000000000,97848503/50000000000000⟩
private theorem valid19 : RunTwoTwentyThreeRows.validBlocks row19 = true := by decide +kernel
private theorem density19 : blockDensity (RunTwoTwentyThreeRows.tailBlock row19.k row19.m) < 1 := by decide +kernel
private theorem plan19 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row19 fee19 139 140
    (selectedBlocks 77 1) caps 7335959730 = true := by decide +kernel
private theorem fees19 : RunTwoTwentyThreeRows.FeesValid endpoint row19 fee19 := by
  have h := plan19
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group19 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 140 ≤ prefixCost F P 139 + (7335959730:ℝ)/10^12 := by
  exact prefix_le_of_plan F P hP divisors row19 fee19
    (hF row19 fee19 fees19 valid19 density19)
    139 140 (selectedBlocks 77 1) caps expDen 7335959730
    (selectedBlocks_checked 77 1) plan19
private def row20 : Row := ⟨33/8,207/16,1,1,1,false,0⟩
private def fee20 : FeeBounds := ⟨31089607419/10000000000,1/100000000000000,5309/10000000000000⟩
private theorem valid20 : RunTwoTwentyThreeRows.validBlocks row20 = true := by decide +kernel
private theorem density20 : blockDensity (RunTwoTwentyThreeRows.tailBlock row20.k row20.m) < 1 := by decide +kernel
private theorem plan20 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row20 fee20 140 149
    (selectedBlocks 78 9) caps 0 = true := by decide +kernel
private theorem fees20 : RunTwoTwentyThreeRows.FeesValid endpoint row20 fee20 := by
  have h := plan20
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group20 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 149 ≤ prefixCost F P 140 + (0:ℝ)/10^12 := by
  simpa only [Nat.cast_zero] using prefix_le_of_plan F P hP divisors row20 fee20
    (hF row20 fee20 fees20 valid20 density20)
    140 149 (selectedBlocks 78 9) caps expDen 0
    (selectedBlocks_checked 78 9) plan20
private def row21 : Row := ⟨33/8,207/16,7,23,1,false,0⟩
private def fee21 : FeeBounds := ⟨10072220553/10000000000,689463369/25000000000000,97848503/50000000000000⟩
private theorem valid21 : RunTwoTwentyThreeRows.validBlocks row21 = true := by decide +kernel
private theorem density21 : blockDensity (RunTwoTwentyThreeRows.tailBlock row21.k row21.m) < 1 := by decide +kernel
private theorem plan21 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row21 fee21 149 150
    (selectedBlocks 87 1) caps 6842938630 = true := by decide +kernel
private theorem fees21 : RunTwoTwentyThreeRows.FeesValid endpoint row21 fee21 := by
  have h := plan21
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group21 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 150 ≤ prefixCost F P 149 + (6842938630:ℝ)/10^12 := by
  exact prefix_le_of_plan F P hP divisors row21 fee21
    (hF row21 fee21 fees21 valid21 density21)
    149 150 (selectedBlocks 87 1) caps expDen 6842938630
    (selectedBlocks_checked 87 1) plan21
private def row22 : Row := ⟨33/8,207/16,1,1,1,false,0⟩
private def fee22 : FeeBounds := ⟨31089607419/10000000000,1/100000000000000,5309/10000000000000⟩
private theorem valid22 : RunTwoTwentyThreeRows.validBlocks row22 = true := by decide +kernel
private theorem density22 : blockDensity (RunTwoTwentyThreeRows.tailBlock row22.k row22.m) < 1 := by decide +kernel
private theorem plan22 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row22 fee22 150 151
    (selectedBlocks 88 1) caps 0 = true := by decide +kernel
private theorem fees22 : RunTwoTwentyThreeRows.FeesValid endpoint row22 fee22 := by
  have h := plan22
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group22 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 151 ≤ prefixCost F P 150 + (0:ℝ)/10^12 := by
  simpa only [Nat.cast_zero] using prefix_le_of_plan F P hP divisors row22 fee22
    (hF row22 fee22 fees22 valid22 density22)
    150 151 (selectedBlocks 88 1) caps expDen 0
    (selectedBlocks_checked 88 1) plan22
private def row23 : Row := ⟨33/8,207/16,7,23,1,false,0⟩
private def fee23 : FeeBounds := ⟨10072220553/10000000000,689463369/25000000000000,97848503/50000000000000⟩
private theorem valid23 : RunTwoTwentyThreeRows.validBlocks row23 = true := by decide +kernel
private theorem density23 : blockDensity (RunTwoTwentyThreeRows.tailBlock row23.k row23.m) < 1 := by decide +kernel
private theorem plan23 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row23 fee23 151 152
    (selectedBlocks 89 1) caps 6752223824 = true := by decide +kernel
private theorem fees23 : RunTwoTwentyThreeRows.FeesValid endpoint row23 fee23 := by
  have h := plan23
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group23 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 152 ≤ prefixCost F P 151 + (6752223824:ℝ)/10^12 := by
  exact prefix_le_of_plan F P hP divisors row23 fee23
    (hF row23 fee23 fees23 valid23 density23)
    151 152 (selectedBlocks 89 1) caps expDen 6752223824
    (selectedBlocks_checked 89 1) plan23
theorem chunk01 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 152 ≤ prefixCost F P 114 + (44190283384:ℝ)/10^12 := by
  have h12 := group12 F P hP hF
  have h13 := group13 F P hP hF
  have h14 := group14 F P hP hF
  have h15 := group15 F P hP hF
  have h16 := group16 F P hP hF
  have h17 := group17 F P hP hF
  have h18 := group18 F P hP hF
  have h19 := group19 F P hP hF
  have h20 := group20 F P hP hF
  have h21 := group21 F P hP hF
  have h22 := group22 F P hP hF
  have h23 := group23 F P hP hF
  linarith only [h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23]

end
end Section4Integration.RunTwoTwentyThreeFiniteCell025
