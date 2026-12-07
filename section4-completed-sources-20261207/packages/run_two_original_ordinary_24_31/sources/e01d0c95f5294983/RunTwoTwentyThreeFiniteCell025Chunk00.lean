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
private def row0 : Row := ⟨33/8,207/16,1,1,1,false,0⟩
private def fee0 : FeeBounds := ⟨31089607419/10000000000,1/100000000000000,5309/10000000000000⟩
private theorem valid0 : RunTwoTwentyThreeRows.validBlocks row0 = true := by decide +kernel
private theorem density0 : blockDensity (RunTwoTwentyThreeRows.tailBlock row0.k row0.m) < 1 := by decide +kernel
private theorem plan0 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row0 fee0 62 97
    (selectedBlocks 0 35) caps 0 = true := by decide +kernel
private theorem fees0 : RunTwoTwentyThreeRows.FeesValid endpoint row0 fee0 := by
  have h := plan0
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group0 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 97 ≤ prefixCost F P 62 + (0:ℝ)/10^12 := by
  simpa only [Nat.cast_zero] using prefix_le_of_plan F P hP divisors row0 fee0
    (hF row0 fee0 fees0 valid0 density0)
    62 97 (selectedBlocks 0 35) caps expDen 0
    (selectedBlocks_checked 0 35) plan0
private def row1 : Row := ⟨33/8,207/16,7,23,1,false,0⟩
private def fee1 : FeeBounds := ⟨10072220553/10000000000,689463369/25000000000000,97848503/50000000000000⟩
private theorem valid1 : RunTwoTwentyThreeRows.validBlocks row1 = true := by decide +kernel
private theorem density1 : blockDensity (RunTwoTwentyThreeRows.tailBlock row1.k row1.m) < 1 := by decide +kernel
private theorem plan1 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row1 fee1 97 98
    (selectedBlocks 35 1) caps 10528447592 = true := by decide +kernel
private theorem fees1 : RunTwoTwentyThreeRows.FeesValid endpoint row1 fee1 := by
  have h := plan1
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group1 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 98 ≤ prefixCost F P 97 + (10528447592:ℝ)/10^12 := by
  exact prefix_le_of_plan F P hP divisors row1 fee1
    (hF row1 fee1 fees1 valid1 density1)
    97 98 (selectedBlocks 35 1) caps expDen 10528447592
    (selectedBlocks_checked 35 1) plan1
private def row2 : Row := ⟨33/8,207/16,1,1,1,false,0⟩
private def fee2 : FeeBounds := ⟨31089607419/10000000000,1/100000000000000,5309/10000000000000⟩
private theorem valid2 : RunTwoTwentyThreeRows.validBlocks row2 = true := by decide +kernel
private theorem density2 : blockDensity (RunTwoTwentyThreeRows.tailBlock row2.k row2.m) < 1 := by decide +kernel
private theorem plan2 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row2 fee2 98 101
    (selectedBlocks 36 3) caps 0 = true := by decide +kernel
private theorem fees2 : RunTwoTwentyThreeRows.FeesValid endpoint row2 fee2 := by
  have h := plan2
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group2 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 101 ≤ prefixCost F P 98 + (0:ℝ)/10^12 := by
  simpa only [Nat.cast_zero] using prefix_le_of_plan F P hP divisors row2 fee2
    (hF row2 fee2 fees2 valid2 density2)
    98 101 (selectedBlocks 36 3) caps expDen 0
    (selectedBlocks_checked 36 3) plan2
private def row3 : Row := ⟨33/8,207/16,7,23,1,false,0⟩
private def fee3 : FeeBounds := ⟨10072220553/10000000000,689463369/25000000000000,97848503/50000000000000⟩
private theorem valid3 : RunTwoTwentyThreeRows.validBlocks row3 = true := by decide +kernel
private theorem density3 : blockDensity (RunTwoTwentyThreeRows.tailBlock row3.k row3.m) < 1 := by decide +kernel
private theorem plan3 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row3 fee3 101 102
    (selectedBlocks 39 1) caps 10108850024 = true := by decide +kernel
private theorem fees3 : RunTwoTwentyThreeRows.FeesValid endpoint row3 fee3 := by
  have h := plan3
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group3 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 102 ≤ prefixCost F P 101 + (10108850024:ℝ)/10^12 := by
  exact prefix_le_of_plan F P hP divisors row3 fee3
    (hF row3 fee3 fees3 valid3 density3)
    101 102 (selectedBlocks 39 1) caps expDen 10108850024
    (selectedBlocks_checked 39 1) plan3
private def row4 : Row := ⟨33/8,207/16,1,1,1,false,0⟩
private def fee4 : FeeBounds := ⟨31089607419/10000000000,1/100000000000000,5309/10000000000000⟩
private theorem valid4 : RunTwoTwentyThreeRows.validBlocks row4 = true := by decide +kernel
private theorem density4 : blockDensity (RunTwoTwentyThreeRows.tailBlock row4.k row4.m) < 1 := by decide +kernel
private theorem plan4 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row4 fee4 102 103
    (selectedBlocks 40 1) caps 0 = true := by decide +kernel
private theorem fees4 : RunTwoTwentyThreeRows.FeesValid endpoint row4 fee4 := by
  have h := plan4
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group4 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 103 ≤ prefixCost F P 102 + (0:ℝ)/10^12 := by
  simpa only [Nat.cast_zero] using prefix_le_of_plan F P hP divisors row4 fee4
    (hF row4 fee4 fees4 valid4 density4)
    102 103 (selectedBlocks 40 1) caps expDen 0
    (selectedBlocks_checked 40 1) plan4
private def row5 : Row := ⟨33/8,207/16,7,23,1,false,0⟩
private def fee5 : FeeBounds := ⟨10072220553/10000000000,689463369/25000000000000,97848503/50000000000000⟩
private theorem valid5 : RunTwoTwentyThreeRows.validBlocks row5 = true := by decide +kernel
private theorem density5 : blockDensity (RunTwoTwentyThreeRows.tailBlock row5.k row5.m) < 1 := by decide +kernel
private theorem plan5 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row5 fee5 103 104
    (selectedBlocks 41 1) caps 9911393504 = true := by decide +kernel
private theorem fees5 : RunTwoTwentyThreeRows.FeesValid endpoint row5 fee5 := by
  have h := plan5
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group5 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 104 ≤ prefixCost F P 103 + (9911393504:ℝ)/10^12 := by
  exact prefix_le_of_plan F P hP divisors row5 fee5
    (hF row5 fee5 fees5 valid5 density5)
    103 104 (selectedBlocks 41 1) caps expDen 9911393504
    (selectedBlocks_checked 41 1) plan5
private def row6 : Row := ⟨33/8,207/16,1,1,1,false,0⟩
private def fee6 : FeeBounds := ⟨31089607419/10000000000,1/100000000000000,5309/10000000000000⟩
private theorem valid6 : RunTwoTwentyThreeRows.validBlocks row6 = true := by decide +kernel
private theorem density6 : blockDensity (RunTwoTwentyThreeRows.tailBlock row6.k row6.m) < 1 := by decide +kernel
private theorem plan6 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row6 fee6 104 107
    (selectedBlocks 42 3) caps 0 = true := by decide +kernel
private theorem fees6 : RunTwoTwentyThreeRows.FeesValid endpoint row6 fee6 := by
  have h := plan6
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group6 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 107 ≤ prefixCost F P 104 + (0:ℝ)/10^12 := by
  simpa only [Nat.cast_zero] using prefix_le_of_plan F P hP divisors row6 fee6
    (hF row6 fee6 fees6 valid6 density6)
    104 107 (selectedBlocks 42 3) caps expDen 0
    (selectedBlocks_checked 42 3) plan6
private def row7 : Row := ⟨33/8,207/16,7,23,1,false,0⟩
private def fee7 : FeeBounds := ⟨10072220553/10000000000,689463369/25000000000000,97848503/50000000000000⟩
private theorem valid7 : RunTwoTwentyThreeRows.validBlocks row7 = true := by decide +kernel
private theorem density7 : blockDensity (RunTwoTwentyThreeRows.tailBlock row7.k row7.m) < 1 := by decide +kernel
private theorem plan7 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row7 fee7 107 108
    (selectedBlocks 45 1) caps 9538836191 = true := by decide +kernel
private theorem fees7 : RunTwoTwentyThreeRows.FeesValid endpoint row7 fee7 := by
  have h := plan7
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group7 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 108 ≤ prefixCost F P 107 + (9538836191:ℝ)/10^12 := by
  exact prefix_le_of_plan F P hP divisors row7 fee7
    (hF row7 fee7 fees7 valid7 density7)
    107 108 (selectedBlocks 45 1) caps expDen 9538836191
    (selectedBlocks_checked 45 1) plan7
private def row8 : Row := ⟨33/8,207/16,1,1,1,false,0⟩
private def fee8 : FeeBounds := ⟨31089607419/10000000000,1/100000000000000,5309/10000000000000⟩
private theorem valid8 : RunTwoTwentyThreeRows.validBlocks row8 = true := by decide +kernel
private theorem density8 : blockDensity (RunTwoTwentyThreeRows.tailBlock row8.k row8.m) < 1 := by decide +kernel
private theorem plan8 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row8 fee8 108 109
    (selectedBlocks 46 1) caps 0 = true := by decide +kernel
private theorem fees8 : RunTwoTwentyThreeRows.FeesValid endpoint row8 fee8 := by
  have h := plan8
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group8 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 109 ≤ prefixCost F P 108 + (0:ℝ)/10^12 := by
  simpa only [Nat.cast_zero] using prefix_le_of_plan F P hP divisors row8 fee8
    (hF row8 fee8 fees8 valid8 density8)
    108 109 (selectedBlocks 46 1) caps expDen 0
    (selectedBlocks_checked 46 1) plan8
private def row9 : Row := ⟨33/8,207/16,7,23,1,false,0⟩
private def fee9 : FeeBounds := ⟨10072220553/10000000000,689463369/25000000000000,97848503/50000000000000⟩
private theorem valid9 : RunTwoTwentyThreeRows.validBlocks row9 = true := by decide +kernel
private theorem density9 : blockDensity (RunTwoTwentyThreeRows.tailBlock row9.k row9.m) < 1 := by decide +kernel
private theorem plan9 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row9 fee9 109 110
    (selectedBlocks 47 1) caps 9362907379 = true := by decide +kernel
private theorem fees9 : RunTwoTwentyThreeRows.FeesValid endpoint row9 fee9 := by
  have h := plan9
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group9 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 110 ≤ prefixCost F P 109 + (9362907379:ℝ)/10^12 := by
  exact prefix_le_of_plan F P hP divisors row9 fee9
    (hF row9 fee9 fees9 valid9 density9)
    109 110 (selectedBlocks 47 1) caps expDen 9362907379
    (selectedBlocks_checked 47 1) plan9
private def row10 : Row := ⟨33/8,207/16,1,1,1,false,0⟩
private def fee10 : FeeBounds := ⟨31089607419/10000000000,1/100000000000000,5309/10000000000000⟩
private theorem valid10 : RunTwoTwentyThreeRows.validBlocks row10 = true := by decide +kernel
private theorem density10 : blockDensity (RunTwoTwentyThreeRows.tailBlock row10.k row10.m) < 1 := by decide +kernel
private theorem plan10 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row10 fee10 110 113
    (selectedBlocks 48 3) caps 0 = true := by decide +kernel
private theorem fees10 : RunTwoTwentyThreeRows.FeesValid endpoint row10 fee10 := by
  have h := plan10
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group10 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 113 ≤ prefixCost F P 110 + (0:ℝ)/10^12 := by
  simpa only [Nat.cast_zero] using prefix_le_of_plan F P hP divisors row10 fee10
    (hF row10 fee10 fees10 valid10 density10)
    110 113 (selectedBlocks 48 3) caps expDen 0
    (selectedBlocks_checked 48 3) plan10
private def row11 : Row := ⟨33/8,207/16,7,23,1,false,0⟩
private def fee11 : FeeBounds := ⟨10072220553/10000000000,689463369/25000000000000,97848503/50000000000000⟩
private theorem valid11 : RunTwoTwentyThreeRows.validBlocks row11 = true := by decide +kernel
private theorem density11 : blockDensity (RunTwoTwentyThreeRows.tailBlock row11.k row11.m) < 1 := by decide +kernel
private theorem plan11 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row11 fee11 113 114
    (selectedBlocks 51 1) caps 9029901202 = true := by decide +kernel
private theorem fees11 : RunTwoTwentyThreeRows.FeesValid endpoint row11 fee11 := by
  have h := plan11
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group11 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 114 ≤ prefixCost F P 113 + (9029901202:ℝ)/10^12 := by
  exact prefix_le_of_plan F P hP divisors row11 fee11
    (hF row11 fee11 fees11 valid11 density11)
    113 114 (selectedBlocks 51 1) caps expDen 9029901202
    (selectedBlocks_checked 51 1) plan11
theorem chunk00 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 114 ≤ prefixCost F P 62 + (58480335892:ℝ)/10^12 := by
  have h0 := group0 F P hP hF
  have h1 := group1 F P hP hF
  have h2 := group2 F P hP hF
  have h3 := group3 F P hP hF
  have h4 := group4 F P hP hF
  have h5 := group5 F P hP hF
  have h6 := group6 F P hP hF
  have h7 := group7 F P hP hF
  have h8 := group8 F P hP hF
  have h9 := group9 F P hP hF
  have h10 := group10 F P hP hF
  have h11 := group11 F P hP hF
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

end
end Section4Integration.RunTwoTwentyThreeFiniteCell025
