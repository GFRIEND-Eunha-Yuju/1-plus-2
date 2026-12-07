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
private def row108 : Row := ⟨33/8,207/16,1,1,1,false,0⟩
private def fee108 : FeeBounds := ⟨1554480371/500000000,1/100000000000000,60159/100000000000000⟩
private theorem valid108 : RunTwoTwentyThreeRows.validBlocks row108 = true := by decide +kernel
private theorem density108 : blockDensity (RunTwoTwentyThreeRows.tailBlock row108.k row108.m) < 1 := by decide +kernel
private theorem plan108 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row108 fee108 542 547
    (selectedBlocks 255 1) caps 0 = true := by decide +kernel
private theorem fees108 : RunTwoTwentyThreeRows.FeesValid endpoint row108 fee108 := by
  have h := plan108
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group108 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 547 ≤ prefixCost F P 542 + (0:ℝ)/10^12 := by
  simpa only [Nat.cast_zero] using prefix_le_of_plan F P hP divisors row108 fee108
    (hF row108 fee108 fees108 valid108 density108)
    542 547 (selectedBlocks 255 1) caps expDen 0
    (selectedBlocks_checked 255 1) plan108
private def row109 : Row := ⟨33/8,207/16,6,23,1,false,0⟩
private def fee109 : FeeBounds := ⟨10118371367/10000000000,1643770047/100000000000000,130888981/100000000000000⟩
private theorem valid109 : RunTwoTwentyThreeRows.validBlocks row109 = true := by decide +kernel
private theorem density109 : blockDensity (RunTwoTwentyThreeRows.tailBlock row109.k row109.m) < 1 := by decide +kernel
private theorem plan109 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row109 fee109 547 552
    (selectedBlocks 256 1) caps 1877883011 = true := by decide +kernel
private theorem fees109 : RunTwoTwentyThreeRows.FeesValid endpoint row109 fee109 := by
  have h := plan109
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group109 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 552 ≤ prefixCost F P 547 + (1877883011:ℝ)/10^12 := by
  exact prefix_le_of_plan F P hP divisors row109 fee109
    (hF row109 fee109 fees109 valid109 density109)
    547 552 (selectedBlocks 256 1) caps expDen 1877883011
    (selectedBlocks_checked 256 1) plan109
private def row110 : Row := ⟨33/8,207/16,1,1,1,false,0⟩
private def fee110 : FeeBounds := ⟨1554480371/500000000,1/100000000000000,60159/100000000000000⟩
private theorem valid110 : RunTwoTwentyThreeRows.validBlocks row110 = true := by decide +kernel
private theorem density110 : blockDensity (RunTwoTwentyThreeRows.tailBlock row110.k row110.m) < 1 := by decide +kernel
private theorem plan110 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row110 fee110 552 557
    (selectedBlocks 257 1) caps 0 = true := by decide +kernel
private theorem fees110 : RunTwoTwentyThreeRows.FeesValid endpoint row110 fee110 := by
  have h := plan110
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group110 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 557 ≤ prefixCost F P 552 + (0:ℝ)/10^12 := by
  simpa only [Nat.cast_zero] using prefix_le_of_plan F P hP divisors row110 fee110
    (hF row110 fee110 fees110 valid110 density110)
    552 557 (selectedBlocks 257 1) caps expDen 0
    (selectedBlocks_checked 257 1) plan110
private def row111 : Row := ⟨33/8,207/16,6,23,1,false,0⟩
private def fee111 : FeeBounds := ⟨10118371367/10000000000,1643770047/100000000000000,130888981/100000000000000⟩
private theorem valid111 : RunTwoTwentyThreeRows.validBlocks row111 = true := by decide +kernel
private theorem density111 : blockDensity (RunTwoTwentyThreeRows.tailBlock row111.k row111.m) < 1 := by decide +kernel
private theorem plan111 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row111 fee111 557 572
    (selectedBlocks 258 3) caps 7275786724 = true := by decide +kernel
private theorem fees111 : RunTwoTwentyThreeRows.FeesValid endpoint row111 fee111 := by
  have h := plan111
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group111 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 572 ≤ prefixCost F P 557 + (7275786724:ℝ)/10^12 := by
  exact prefix_le_of_plan F P hP divisors row111 fee111
    (hF row111 fee111 fees111 valid111 density111)
    557 572 (selectedBlocks 258 3) caps expDen 7275786724
    (selectedBlocks_checked 258 3) plan111
private def row112 : Row := ⟨33/8,207/16,1,1,1,false,0⟩
private def fee112 : FeeBounds := ⟨1554480371/500000000,1/100000000000000,60159/100000000000000⟩
private theorem valid112 : RunTwoTwentyThreeRows.validBlocks row112 = true := by decide +kernel
private theorem density112 : blockDensity (RunTwoTwentyThreeRows.tailBlock row112.k row112.m) < 1 := by decide +kernel
private theorem plan112 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row112 fee112 572 577
    (selectedBlocks 261 1) caps 0 = true := by decide +kernel
private theorem fees112 : RunTwoTwentyThreeRows.FeesValid endpoint row112 fee112 := by
  have h := plan112
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group112 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 577 ≤ prefixCost F P 572 + (0:ℝ)/10^12 := by
  simpa only [Nat.cast_zero] using prefix_le_of_plan F P hP divisors row112 fee112
    (hF row112 fee112 fees112 valid112 density112)
    572 577 (selectedBlocks 261 1) caps expDen 0
    (selectedBlocks_checked 261 1) plan112
private def row113 : Row := ⟨33/8,207/16,6,23,1,false,0⟩
private def fee113 : FeeBounds := ⟨10118371367/10000000000,1643770047/100000000000000,130888981/100000000000000⟩
private theorem valid113 : RunTwoTwentyThreeRows.validBlocks row113 = true := by decide +kernel
private theorem density113 : blockDensity (RunTwoTwentyThreeRows.tailBlock row113.k row113.m) < 1 := by decide +kernel
private theorem plan113 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row113 fee113 577 582
    (selectedBlocks 262 1) caps 1781432407 = true := by decide +kernel
private theorem fees113 : RunTwoTwentyThreeRows.FeesValid endpoint row113 fee113 := by
  have h := plan113
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group113 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 582 ≤ prefixCost F P 577 + (1781432407:ℝ)/10^12 := by
  exact prefix_le_of_plan F P hP divisors row113 fee113
    (hF row113 fee113 fees113 valid113 density113)
    577 582 (selectedBlocks 262 1) caps expDen 1781432407
    (selectedBlocks_checked 262 1) plan113
private def row114 : Row := ⟨33/8,207/16,1,1,1,false,0⟩
private def fee114 : FeeBounds := ⟨1554480371/500000000,1/100000000000000,60159/100000000000000⟩
private theorem valid114 : RunTwoTwentyThreeRows.validBlocks row114 = true := by decide +kernel
private theorem density114 : blockDensity (RunTwoTwentyThreeRows.tailBlock row114.k row114.m) < 1 := by decide +kernel
private theorem plan114 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row114 fee114 582 587
    (selectedBlocks 263 1) caps 0 = true := by decide +kernel
private theorem fees114 : RunTwoTwentyThreeRows.FeesValid endpoint row114 fee114 := by
  have h := plan114
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group114 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 587 ≤ prefixCost F P 582 + (0:ℝ)/10^12 := by
  simpa only [Nat.cast_zero] using prefix_le_of_plan F P hP divisors row114 fee114
    (hF row114 fee114 fees114 valid114 density114)
    582 587 (selectedBlocks 263 1) caps expDen 0
    (selectedBlocks_checked 263 1) plan114
private def row115 : Row := ⟨33/8,207/16,6,23,1,false,0⟩
private def fee115 : FeeBounds := ⟨10118371367/10000000000,1643770047/100000000000000,130888981/100000000000000⟩
private theorem valid115 : RunTwoTwentyThreeRows.validBlocks row115 = true := by decide +kernel
private theorem density115 : blockDensity (RunTwoTwentyThreeRows.tailBlock row115.k row115.m) < 1 := by decide +kernel
private theorem plan115 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row115 fee115 587 620
    (selectedBlocks 264 6) caps 13615798609 = true := by decide +kernel
private theorem fees115 : RunTwoTwentyThreeRows.FeesValid endpoint row115 fee115 := by
  have h := plan115
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group115 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 620 ≤ prefixCost F P 587 + (13615798609:ℝ)/10^12 := by
  exact prefix_le_of_plan F P hP divisors row115 fee115
    (hF row115 fee115 fees115 valid115 density115)
    587 620 (selectedBlocks 264 6) caps expDen 13615798609
    (selectedBlocks_checked 264 6) plan115
private def row116 : Row := ⟨33/8,207/16,1,1,1,false,0⟩
private def fee116 : FeeBounds := ⟨1554480371/500000000,1/100000000000000,60159/100000000000000⟩
private theorem valid116 : RunTwoTwentyThreeRows.validBlocks row116 = true := by decide +kernel
private theorem density116 : blockDensity (RunTwoTwentyThreeRows.tailBlock row116.k row116.m) < 1 := by decide +kernel
private theorem plan116 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row116 fee116 620 626
    (selectedBlocks 270 1) caps 0 = true := by decide +kernel
private theorem fees116 : RunTwoTwentyThreeRows.FeesValid endpoint row116 fee116 := by
  have h := plan116
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group116 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 626 ≤ prefixCost F P 620 + (0:ℝ)/10^12 := by
  simpa only [Nat.cast_zero] using prefix_le_of_plan F P hP divisors row116 fee116
    (hF row116 fee116 fees116 valid116 density116)
    620 626 (selectedBlocks 270 1) caps expDen 0
    (selectedBlocks_checked 270 1) plan116
private def row117 : Row := ⟨33/8,207/16,6,23,1,false,0⟩
private def fee117 : FeeBounds := ⟨10118371367/10000000000,1643770047/100000000000000,130888981/100000000000000⟩
private theorem valid117 : RunTwoTwentyThreeRows.validBlocks row117 = true := by decide +kernel
private theorem density117 : blockDensity (RunTwoTwentyThreeRows.tailBlock row117.k row117.m) < 1 := by decide +kernel
private theorem plan117 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row117 fee117 626 632
    (selectedBlocks 271 1) caps 1630969282 = true := by decide +kernel
private theorem fees117 : RunTwoTwentyThreeRows.FeesValid endpoint row117 fee117 := by
  have h := plan117
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group117 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 632 ≤ prefixCost F P 626 + (1630969282:ℝ)/10^12 := by
  exact prefix_le_of_plan F P hP divisors row117 fee117
    (hF row117 fee117 fees117 valid117 density117)
    626 632 (selectedBlocks 271 1) caps expDen 1630969282
    (selectedBlocks_checked 271 1) plan117
private def row118 : Row := ⟨33/8,207/16,1,1,1,false,0⟩
private def fee118 : FeeBounds := ⟨1554480371/500000000,1/100000000000000,60159/100000000000000⟩
private theorem valid118 : RunTwoTwentyThreeRows.validBlocks row118 = true := by decide +kernel
private theorem density118 : blockDensity (RunTwoTwentyThreeRows.tailBlock row118.k row118.m) < 1 := by decide +kernel
private theorem plan118 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row118 fee118 632 638
    (selectedBlocks 272 1) caps 0 = true := by decide +kernel
private theorem fees118 : RunTwoTwentyThreeRows.FeesValid endpoint row118 fee118 := by
  have h := plan118
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group118 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 638 ≤ prefixCost F P 632 + (0:ℝ)/10^12 := by
  simpa only [Nat.cast_zero] using prefix_le_of_plan F P hP divisors row118 fee118
    (hF row118 fee118 fees118 valid118 density118)
    632 638 (selectedBlocks 272 1) caps expDen 0
    (selectedBlocks_checked 272 1) plan118
private def row119 : Row := ⟨33/8,207/16,6,23,1,false,0⟩
private def fee119 : FeeBounds := ⟨10118371367/10000000000,1643770047/100000000000000,130888981/100000000000000⟩
private theorem valid119 : RunTwoTwentyThreeRows.validBlocks row119 = true := by decide +kernel
private theorem density119 : blockDensity (RunTwoTwentyThreeRows.tailBlock row119.k row119.m) < 1 := by decide +kernel
private theorem plan119 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row119 fee119 638 656
    (selectedBlocks 273 3) caps 6374923772 = true := by decide +kernel
private theorem fees119 : RunTwoTwentyThreeRows.FeesValid endpoint row119 fee119 := by
  have h := plan119
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group119 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 656 ≤ prefixCost F P 638 + (6374923772:ℝ)/10^12 := by
  exact prefix_le_of_plan F P hP divisors row119 fee119
    (hF row119 fee119 fees119 valid119 density119)
    638 656 (selectedBlocks 273 3) caps expDen 6374923772
    (selectedBlocks_checked 273 3) plan119
theorem chunk09 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 656 ≤ prefixCost F P 542 + (32556793805:ℝ)/10^12 := by
  have h108 := group108 F P hP hF
  have h109 := group109 F P hP hF
  have h110 := group110 F P hP hF
  have h111 := group111 F P hP hF
  have h112 := group112 F P hP hF
  have h113 := group113 F P hP hF
  have h114 := group114 F P hP hF
  have h115 := group115 F P hP hF
  have h116 := group116 F P hP hF
  have h117 := group117 F P hP hF
  have h118 := group118 F P hP hF
  have h119 := group119 F P hP hF
  linarith only [h108, h109, h110, h111, h112, h113, h114, h115, h116, h117, h118, h119]

end
end Section4Integration.RunTwoTwentyThreeFiniteCell024
