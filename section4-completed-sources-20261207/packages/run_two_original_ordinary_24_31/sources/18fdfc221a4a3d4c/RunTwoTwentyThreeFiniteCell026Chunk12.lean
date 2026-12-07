import Section4Integration.RunTwoTwentyThreeFiniteCell026Data
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000
namespace Section4Integration.RunTwoTwentyThreeFiniteCell026
open ChenSections.LowerRowProof
open RunTwoTwentyThreeRows RunTwoTwentyThreeBlockChoice RunOneEarlyChoiceWords
open ChenSections.LowerRowProof.DirectData
open scoped BigOperators Classical
noncomputable section
private def row144 : Row := ⟨33/8,207/16,5,23,1,false,0⟩
private def fee144 : FeeBounds := ⟨10192994753/10000000000,10416913/1562500000000,60182361/100000000000000⟩
private theorem valid144 : RunTwoTwentyThreeRows.validBlocks row144 = true := by decide +kernel
private theorem density144 : blockDensity (RunTwoTwentyThreeRows.tailBlock row144.k row144.m) < 1 := by decide +kernel
private theorem plan144 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row144 fee144 1352 1639
    (selectedBlocks 353 20) caps 28992335313 = true := by decide +kernel
private theorem fees144 : RunTwoTwentyThreeRows.FeesValid endpoint row144 fee144 := by
  have h := plan144
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group144 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 1639 ≤ prefixCost F P 1352 + (28992335313:ℝ)/10^12 := by
  exact prefix_le_of_plan F P hP divisors row144 fee144
    (hF row144 fee144 fees144 valid144 density144)
    1352 1639 (selectedBlocks 353 20) caps expDen 28992335313
    (selectedBlocks_checked 353 20) plan144
private def row145 : Row := ⟨33/8,207/16,1,1,1,false,0⟩
private def fee145 : FeeBounds := ⟨31089607417/10000000000,1/100000000000000,11713/25000000000000⟩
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
private def fee146 : FeeBounds := ⟨10192994753/10000000000,10416913/1562500000000,60182361/100000000000000⟩
private theorem valid146 : RunTwoTwentyThreeRows.validBlocks row146 = true := by decide +kernel
private theorem density146 : blockDensity (RunTwoTwentyThreeRows.tailBlock row146.k row146.m) < 1 := by decide +kernel
private theorem plan146 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row146 fee146 1655 1671
    (selectedBlocks 374 1) caps 2496263413 = true := by decide +kernel
private theorem fees146 : RunTwoTwentyThreeRows.FeesValid endpoint row146 fee146 := by
  have h := plan146
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group146 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 1671 ≤ prefixCost F P 1655 + (2496263413:ℝ)/10^12 := by
  exact prefix_le_of_plan F P hP divisors row146 fee146
    (hF row146 fee146 fees146 valid146 density146)
    1655 1671 (selectedBlocks 374 1) caps expDen 2496263413
    (selectedBlocks_checked 374 1) plan146
private def row147 : Row := ⟨33/8,207/16,1,1,1,false,0⟩
private def fee147 : FeeBounds := ⟨31089607417/10000000000,1/100000000000000,11713/25000000000000⟩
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
private def fee148 : FeeBounds := ⟨10192994753/10000000000,10416913/1562500000000,60182361/100000000000000⟩
private theorem valid148 : RunTwoTwentyThreeRows.validBlocks row148 = true := by decide +kernel
private theorem density148 : blockDensity (RunTwoTwentyThreeRows.tailBlock row148.k row148.m) < 1 := by decide +kernel
private theorem plan148 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row148 fee148 1687 1805
    (selectedBlocks 376 7) caps 9536333515 = true := by decide +kernel
private theorem fees148 : RunTwoTwentyThreeRows.FeesValid endpoint row148 fee148 := by
  have h := plan148
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group148 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 1805 ≤ prefixCost F P 1687 + (9536333515:ℝ)/10^12 := by
  exact prefix_le_of_plan F P hP divisors row148 fee148
    (hF row148 fee148 fees148 valid148 density148)
    1687 1805 (selectedBlocks 376 7) caps expDen 9536333515
    (selectedBlocks_checked 376 7) plan148
private def row149 : Row := ⟨33/8,207/16,1,1,1,false,0⟩
private def fee149 : FeeBounds := ⟨31089607417/10000000000,1/100000000000000,11713/25000000000000⟩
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
private def fee150 : FeeBounds := ⟨10192994753/10000000000,10416913/1562500000000,60182361/100000000000000⟩
private theorem valid150 : RunTwoTwentyThreeRows.validBlocks row150 = true := by decide +kernel
private theorem density150 : blockDensity (RunTwoTwentyThreeRows.tailBlock row150.k row150.m) < 1 := by decide +kernel
private theorem plan150 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row150 fee150 1809 2857
    (selectedBlocks 384 47) caps 61393942558 = true := by decide +kernel
private theorem fees150 : RunTwoTwentyThreeRows.FeesValid endpoint row150 fee150 := by
  have h := plan150
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group150 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 2857 ≤ prefixCost F P 1809 + (61393942558:ℝ)/10^12 := by
  exact prefix_le_of_plan F P hP divisors row150 fee150
    (hF row150 fee150 fees150 valid150 density150)
    1809 2857 (selectedBlocks 384 47) caps expDen 61393942558
    (selectedBlocks_checked 384 47) plan150
private def row151 : Row := ⟨33/8,207/16,4,23,1,false,0⟩
private def fee151 : FeeBounds := ⟨10338101399/10000000000,349951483/100000000000000,2250119/6250000000000⟩
private theorem valid151 : RunTwoTwentyThreeRows.validBlocks row151 = true := by decide +kernel
private theorem density151 : blockDensity (RunTwoTwentyThreeRows.tailBlock row151.k row151.m) < 1 := by decide +kernel
private theorem plan151 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row151 fee151 2857 9126
    (selectedBlocks 431 118) caps 143400874399 = true := by decide +kernel
private theorem fees151 : RunTwoTwentyThreeRows.FeesValid endpoint row151 fee151 := by
  have h := plan151
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group151 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 9126 ≤ prefixCost F P 2857 + (143400874399:ℝ)/10^12 := by
  exact prefix_le_of_plan F P hP divisors row151 fee151
    (hF row151 fee151 fees151 valid151 density151)
    2857 9126 (selectedBlocks 431 118) caps expDen 143400874399
    (selectedBlocks_checked 431 118) plan151
private def row152 : Row := ⟨33/8,207/16,3,23,1,false,0⟩
private def fee152 : FeeBounds := ⟨6629169/6250000,22984049/12500000000000,21772563/100000000000000⟩
private theorem valid152 : RunTwoTwentyThreeRows.validBlocks row152 = true := by decide +kernel
private theorem density152 : blockDensity (RunTwoTwentyThreeRows.tailBlock row152.k row152.m) < 1 := by decide +kernel
private theorem plan152 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row152 fee152 9126 19477
    (selectedBlocks 549 77) caps 88628684206 = true := by decide +kernel
private theorem fees152 : RunTwoTwentyThreeRows.FeesValid endpoint row152 fee152 := by
  have h := plan152
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group152 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 19477 ≤ prefixCost F P 9126 + (88628684206:ℝ)/10^12 := by
  exact prefix_le_of_plan F P hP divisors row152 fee152
    (hF row152 fee152 fees152 valid152 density152)
    9126 19477 (selectedBlocks 549 77) caps expDen 88628684206
    (selectedBlocks_checked 549 77) plan152
private def row153 : Row := ⟨33/8,207/16,3,22,1,false,0⟩
private def fee153 : FeeBounds := ⟨2671777567/2500000000,81924481/50000000000000,19628801/100000000000000⟩
private theorem valid153 : RunTwoTwentyThreeRows.validBlocks row153 = true := by decide +kernel
private theorem density153 : blockDensity (RunTwoTwentyThreeRows.tailBlock row153.k row153.m) < 1 := by decide +kernel
private theorem plan153 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row153 fee153 19477 22919
    (selectedBlocks 626 17) caps 18836348997 = true := by decide +kernel
private theorem fees153 : RunTwoTwentyThreeRows.FeesValid endpoint row153 fee153 := by
  have h := plan153
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group153 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 22919 ≤ prefixCost F P 19477 + (18836348997:ℝ)/10^12 := by
  exact prefix_le_of_plan F P hP divisors row153 fee153
    (hF row153 fee153 fees153 valid153 density153)
    19477 22919 (selectedBlocks 626 17) caps expDen 18836348997
    (selectedBlocks_checked 626 17) plan153
private def row154 : Row := ⟨33/8,207/16,3,21,1,false,0⟩
private def fee154 : FeeBounds := ⟨10776325843/10000000000,145134659/100000000000000,1760017/10000000000000⟩
private theorem valid154 : RunTwoTwentyThreeRows.validBlocks row154 = true := by decide +kernel
private theorem density154 : blockDensity (RunTwoTwentyThreeRows.tailBlock row154.k row154.m) < 1 := by decide +kernel
private theorem plan154 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row154 fee154 22919 26338
    (selectedBlocks 643 14) caps 15824066504 = true := by decide +kernel
private theorem fees154 : RunTwoTwentyThreeRows.FeesValid endpoint row154 fee154 := by
  have h := plan154
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group154 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 26338 ≤ prefixCost F P 22919 + (15824066504:ℝ)/10^12 := by
  exact prefix_le_of_plan F P hP divisors row154 fee154
    (hF row154 fee154 fees154 valid154 density154)
    22919 26338 (selectedBlocks 643 14) caps expDen 15824066504
    (selectedBlocks_checked 643 14) plan154
private def row155 : Row := ⟨33/8,207/16,3,20,1,false,0⟩
private def fee155 : FeeBounds := ⟨5436655207/5000000000,25531731/20000000000000,15685337/100000000000000⟩
private theorem valid155 : RunTwoTwentyThreeRows.validBlocks row155 = true := by decide +kernel
private theorem density155 : blockDensity (RunTwoTwentyThreeRows.tailBlock row155.k row155.m) < 1 := by decide +kernel
private theorem plan155 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row155 fee155 26338 31183
    (selectedBlocks 657 17) caps 19016609202 = true := by decide +kernel
private theorem fees155 : RunTwoTwentyThreeRows.FeesValid endpoint row155 fee155 := by
  have h := plan155
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group155 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 31183 ≤ prefixCost F P 26338 + (19016609202:ℝ)/10^12 := by
  exact prefix_le_of_plan F P hP divisors row155 fee155
    (hF row155 fee155 fees155 valid155 density155)
    26338 31183 (selectedBlocks 657 17) caps expDen 19016609202
    (selectedBlocks_checked 657 17) plan155
theorem chunk12 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 31183 ≤ prefixCost F P 1352 + (388125458107:ℝ)/10^12 := by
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
end Section4Integration.RunTwoTwentyThreeFiniteCell026
