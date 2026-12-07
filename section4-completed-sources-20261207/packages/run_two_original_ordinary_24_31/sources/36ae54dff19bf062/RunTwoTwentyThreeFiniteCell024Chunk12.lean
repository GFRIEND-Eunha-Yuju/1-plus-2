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
private def row144 : Row := ⟨33/8,207/16,5,23,1,false,0⟩
private def fee144 : FeeBounds := ⟨5096499389/5000000000,856037187/100000000000000,77275681/100000000000000⟩
private theorem valid144 : RunTwoTwentyThreeRows.validBlocks row144 = true := by decide +kernel
private theorem density144 : blockDensity (RunTwoTwentyThreeRows.tailBlock row144.k row144.m) < 1 := by decide +kernel
private theorem plan144 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row144 fee144 1352 1639
    (selectedBlocks 353 20) caps 29124432314 = true := by decide +kernel
private theorem fees144 : RunTwoTwentyThreeRows.FeesValid endpoint row144 fee144 := by
  have h := plan144
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group144 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 1639 ≤ prefixCost F P 1352 + (29124432314:ℝ)/10^12 := by
  exact prefix_le_of_plan F P hP divisors row144 fee144
    (hF row144 fee144 fees144 valid144 density144)
    1352 1639 (selectedBlocks 353 20) caps expDen 29124432314
    (selectedBlocks_checked 353 20) plan144
private def row145 : Row := ⟨33/8,207/16,1,1,1,false,0⟩
private def fee145 : FeeBounds := ⟨1554480371/500000000,1/100000000000000,60159/100000000000000⟩
private theorem valid145 : RunTwoTwentyThreeRows.validBlocks row145 = true := by decide +kernel
private theorem density145 : blockDensity (RunTwoTwentyThreeRows.tailBlock row145.k row145.m) < 1 := by decide +kernel
private theorem plan145 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row145 fee145 1639 1655
    (selectedBlocks 373 1) caps 0 = true := by decide +kernel
private theorem fees145 : RunTwoTwentyThreeRows.FeesValid endpoint row145 fee145 := by
  have h := plan145
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group145 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 1655 ≤ prefixCost F P 1639 + (0:ℝ)/10^12 := by
  simpa only [Nat.cast_zero] using prefix_le_of_plan F P hP divisors row145 fee145
    (hF row145 fee145 fees145 valid145 density145)
    1639 1655 (selectedBlocks 373 1) caps expDen 0
    (selectedBlocks_checked 373 1) plan145
private def row146 : Row := ⟨33/8,207/16,5,23,1,false,0⟩
private def fee146 : FeeBounds := ⟨5096499389/5000000000,856037187/100000000000000,77275681/100000000000000⟩
private theorem valid146 : RunTwoTwentyThreeRows.validBlocks row146 = true := by decide +kernel
private theorem density146 : blockDensity (RunTwoTwentyThreeRows.tailBlock row146.k row146.m) < 1 := by decide +kernel
private theorem plan146 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row146 fee146 1655 1671
    (selectedBlocks 374 1) caps 2508912676 = true := by decide +kernel
private theorem fees146 : RunTwoTwentyThreeRows.FeesValid endpoint row146 fee146 := by
  have h := plan146
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group146 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 1671 ≤ prefixCost F P 1655 + (2508912676:ℝ)/10^12 := by
  exact prefix_le_of_plan F P hP divisors row146 fee146
    (hF row146 fee146 fees146 valid146 density146)
    1655 1671 (selectedBlocks 374 1) caps expDen 2508912676
    (selectedBlocks_checked 374 1) plan146
private def row147 : Row := ⟨33/8,207/16,1,1,1,false,0⟩
private def fee147 : FeeBounds := ⟨1554480371/500000000,1/100000000000000,60159/100000000000000⟩
private theorem valid147 : RunTwoTwentyThreeRows.validBlocks row147 = true := by decide +kernel
private theorem density147 : blockDensity (RunTwoTwentyThreeRows.tailBlock row147.k row147.m) < 1 := by decide +kernel
private theorem plan147 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row147 fee147 1671 1687
    (selectedBlocks 375 1) caps 0 = true := by decide +kernel
private theorem fees147 : RunTwoTwentyThreeRows.FeesValid endpoint row147 fee147 := by
  have h := plan147
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group147 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 1687 ≤ prefixCost F P 1671 + (0:ℝ)/10^12 := by
  simpa only [Nat.cast_zero] using prefix_le_of_plan F P hP divisors row147 fee147
    (hF row147 fee147 fees147 valid147 density147)
    1671 1687 (selectedBlocks 375 1) caps expDen 0
    (selectedBlocks_checked 375 1) plan147
private def row148 : Row := ⟨33/8,207/16,5,23,1,false,0⟩
private def fee148 : FeeBounds := ⟨5096499389/5000000000,856037187/100000000000000,77275681/100000000000000⟩
private theorem valid148 : RunTwoTwentyThreeRows.validBlocks row148 = true := by decide +kernel
private theorem density148 : blockDensity (RunTwoTwentyThreeRows.tailBlock row148.k row148.m) < 1 := by decide +kernel
private theorem plan148 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row148 fee148 1687 1805
    (selectedBlocks 376 7) caps 9587060785 = true := by decide +kernel
private theorem fees148 : RunTwoTwentyThreeRows.FeesValid endpoint row148 fee148 := by
  have h := plan148
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group148 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 1805 ≤ prefixCost F P 1687 + (9587060785:ℝ)/10^12 := by
  exact prefix_le_of_plan F P hP divisors row148 fee148
    (hF row148 fee148 fees148 valid148 density148)
    1687 1805 (selectedBlocks 376 7) caps expDen 9587060785
    (selectedBlocks_checked 376 7) plan148
private def row149 : Row := ⟨33/8,207/16,1,1,1,false,0⟩
private def fee149 : FeeBounds := ⟨1554480371/500000000,1/100000000000000,60159/100000000000000⟩
private theorem valid149 : RunTwoTwentyThreeRows.validBlocks row149 = true := by decide +kernel
private theorem density149 : blockDensity (RunTwoTwentyThreeRows.tailBlock row149.k row149.m) < 1 := by decide +kernel
private theorem plan149 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row149 fee149 1805 1809
    (selectedBlocks 383 1) caps 0 = true := by decide +kernel
private theorem fees149 : RunTwoTwentyThreeRows.FeesValid endpoint row149 fee149 := by
  have h := plan149
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group149 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 1809 ≤ prefixCost F P 1805 + (0:ℝ)/10^12 := by
  simpa only [Nat.cast_zero] using prefix_le_of_plan F P hP divisors row149 fee149
    (hF row149 fee149 fees149 valid149 density149)
    1805 1809 (selectedBlocks 383 1) caps expDen 0
    (selectedBlocks_checked 383 1) plan149
private def row150 : Row := ⟨33/8,207/16,5,23,1,false,0⟩
private def fee150 : FeeBounds := ⟨5096499389/5000000000,856037187/100000000000000,77275681/100000000000000⟩
private theorem valid150 : RunTwoTwentyThreeRows.validBlocks row150 = true := by decide +kernel
private theorem density150 : blockDensity (RunTwoTwentyThreeRows.tailBlock row150.k row150.m) < 1 := by decide +kernel
private theorem plan150 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row150 fee150 1809 2261
    (selectedBlocks 384 23) caps 29018715428 = true := by decide +kernel
private theorem fees150 : RunTwoTwentyThreeRows.FeesValid endpoint row150 fee150 := by
  have h := plan150
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group150 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 2261 ≤ prefixCost F P 1809 + (29018715428:ℝ)/10^12 := by
  exact prefix_le_of_plan F P hP divisors row150 fee150
    (hF row150 fee150 fees150 valid150 density150)
    1809 2261 (selectedBlocks 384 23) caps expDen 29018715428
    (selectedBlocks_checked 384 23) plan150
private def row151 : Row := ⟨33/8,207/16,4,23,1,false,0⟩
private def fee151 : FeeBounds := ⟨10338103807/10000000000,224673299/50000000000000,288921/625000000000⟩
private theorem valid151 : RunTwoTwentyThreeRows.validBlocks row151 = true := by decide +kernel
private theorem density151 : blockDensity (RunTwoTwentyThreeRows.tailBlock row151.k row151.m) < 1 := by decide +kernel
private theorem plan151 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row151 fee151 2261 7137
    (selectedBlocks 407 117) caps 148032057744 = true := by decide +kernel
private theorem fees151 : RunTwoTwentyThreeRows.FeesValid endpoint row151 fee151 := by
  have h := plan151
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group151 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 7137 ≤ prefixCost F P 2261 + (148032057744:ℝ)/10^12 := by
  exact prefix_le_of_plan F P hP divisors row151 fee151
    (hF row151 fee151 fees151 valid151 density151)
    2261 7137 (selectedBlocks 407 117) caps expDen 148032057744
    (selectedBlocks_checked 407 117) plan151
private def row152 : Row := ⟨33/8,207/16,3,23,1,false,0⟩
private def fee152 : FeeBounds := ⟨662916991/625000000,29512103/12500000000000,27956523/100000000000000⟩
private theorem valid152 : RunTwoTwentyThreeRows.validBlocks row152 = true := by decide +kernel
private theorem density152 : blockDensity (RunTwoTwentyThreeRows.tailBlock row152.k row152.m) < 1 := by decide +kernel
private theorem plan152 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row152 fee152 7137 15350
    (selectedBlocks 524 78) caps 91582913669 = true := by decide +kernel
private theorem fees152 : RunTwoTwentyThreeRows.FeesValid endpoint row152 fee152 := by
  have h := plan152
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group152 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 15350 ≤ prefixCost F P 7137 + (91582913669:ℝ)/10^12 := by
  exact prefix_le_of_plan F P hP divisors row152 fee152
    (hF row152 fee152 fees152 valid152 density152)
    7137 15350 (selectedBlocks 524 78) caps expDen 91582913669
    (selectedBlocks_checked 524 78) plan152
private def row153 : Row := ⟨33/8,207/16,3,22,1,false,0⟩
private def fee153 : FeeBounds := ⟨10687111581/10000000000,210386231/100000000000000,25203879/100000000000000⟩
private theorem valid153 : RunTwoTwentyThreeRows.validBlocks row153 = true := by decide +kernel
private theorem density153 : blockDensity (RunTwoTwentyThreeRows.tailBlock row153.k row153.m) < 1 := by decide +kernel
private theorem plan153 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row153 fee153 15350 17991
    (selectedBlocks 602 16) caps 18641841952 = true := by decide +kernel
private theorem fees153 : RunTwoTwentyThreeRows.FeesValid endpoint row153 fee153 := by
  have h := plan153
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group153 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 17991 ≤ prefixCost F P 15350 + (18641841952:ℝ)/10^12 := by
  exact prefix_le_of_plan F P hP divisors row153 fee153
    (hF row153 fee153 fees153 valid153 density153)
    15350 17991 (selectedBlocks 602 16) caps expDen 18641841952
    (selectedBlocks_checked 602 16) plan153
private def row154 : Row := ⟨33/8,207/16,3,21,1,false,0⟩
private def fee154 : FeeBounds := ⟨538816351/500000000,18635659/10000000000000,4519813/20000000000000⟩
private theorem valid154 : RunTwoTwentyThreeRows.validBlocks row154 = true := by decide +kernel
private theorem density154 : blockDensity (RunTwoTwentyThreeRows.tailBlock row154.k row154.m) < 1 := by decide +kernel
private theorem plan154 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row154 fee154 17991 20671
    (selectedBlocks 618 14) caps 15818264870 = true := by decide +kernel
private theorem fees154 : RunTwoTwentyThreeRows.FeesValid endpoint row154 fee154 := by
  have h := plan154
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group154 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 20671 ≤ prefixCost F P 17991 + (15818264870:ℝ)/10^12 := by
  exact prefix_le_of_plan F P hP divisors row154 fee154
    (hF row154 fee154 fees154 valid154 density154)
    17991 20671 (selectedBlocks 618 14) caps expDen 15818264870
    (selectedBlocks_checked 618 14) plan154
private def row155 : Row := ⟨33/8,207/16,3,20,1,false,0⟩
private def fee155 : FeeBounds := ⟨10873311463/10000000000,163916957/100000000000000,20140371/100000000000000⟩
private theorem valid155 : RunTwoTwentyThreeRows.validBlocks row155 = true := by decide +kernel
private theorem density155 : blockDensity (RunTwoTwentyThreeRows.tailBlock row155.k row155.m) < 1 := by decide +kernel
private theorem plan155 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row155 fee155 20671 24569
    (selectedBlocks 632 18) caps 20545915613 = true := by decide +kernel
private theorem fees155 : RunTwoTwentyThreeRows.FeesValid endpoint row155 fee155 := by
  have h := plan155
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group155 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 24569 ≤ prefixCost F P 20671 + (20545915613:ℝ)/10^12 := by
  exact prefix_le_of_plan F P hP divisors row155 fee155
    (hF row155 fee155 fees155 valid155 density155)
    20671 24569 (selectedBlocks 632 18) caps expDen 20545915613
    (selectedBlocks_checked 632 18) plan155
theorem chunk12 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 24569 ≤ prefixCost F P 1352 + (364860115051:ℝ)/10^12 := by
  have h144 := group144 F P hP hF
  have h145 := group145 F P hP hF
  have h146 := group146 F P hP hF
  have h147 := group147 F P hP hF
  have h148 := group148 F P hP hF
  have h149 := group149 F P hP hF
  have h150 := group150 F P hP hF
  have h151 := group151 F P hP hF
  have h152 := group152 F P hP hF
  have h153 := group153 F P hP hF
  have h154 := group154 F P hP hF
  have h155 := group155 F P hP hF
  linarith only [h144, h145, h146, h147, h148, h149, h150, h151, h152, h153, h154, h155]

end
end Section4Integration.RunTwoTwentyThreeFiniteCell024
