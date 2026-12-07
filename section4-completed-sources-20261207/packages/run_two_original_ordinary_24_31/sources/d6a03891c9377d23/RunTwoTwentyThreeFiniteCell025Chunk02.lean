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
private def row24 : Row := ⟨33/8,207/16,1,1,1,false,0⟩
private def fee24 : FeeBounds := ⟨31089607419/10000000000,1/100000000000000,5309/10000000000000⟩
private theorem valid24 : RunTwoTwentyThreeRows.validBlocks row24 = true := by decide +kernel
private theorem density24 : blockDensity (RunTwoTwentyThreeRows.tailBlock row24.k row24.m) < 1 := by decide +kernel
private theorem plan24 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row24 fee24 152 157
    (selectedBlocks 90 5) caps 0 = true := by decide +kernel
private theorem fees24 : RunTwoTwentyThreeRows.FeesValid endpoint row24 fee24 := by
  have h := plan24
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group24 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 157 ≤ prefixCost F P 152 + (0:ℝ)/10^12 := by
  simpa only [Nat.cast_zero] using prefix_le_of_plan F P hP divisors row24 fee24
    (hF row24 fee24 fees24 valid24 density24)
    152 157 (selectedBlocks 90 5) caps expDen 0
    (selectedBlocks_checked 90 5) plan24
private def row25 : Row := ⟨33/8,207/16,7,23,1,false,0⟩
private def fee25 : FeeBounds := ⟨10072220553/10000000000,689463369/25000000000000,97848503/50000000000000⟩
private theorem valid25 : RunTwoTwentyThreeRows.validBlocks row25 = true := by decide +kernel
private theorem density25 : blockDensity (RunTwoTwentyThreeRows.tailBlock row25.k row25.m) < 1 := by decide +kernel
private theorem plan25 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row25 fee25 157 158
    (selectedBlocks 95 1) caps 6494037523 = true := by decide +kernel
private theorem fees25 : RunTwoTwentyThreeRows.FeesValid endpoint row25 fee25 := by
  have h := plan25
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group25 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 158 ≤ prefixCost F P 157 + (6494037523:ℝ)/10^12 := by
  exact prefix_le_of_plan F P hP divisors row25 fee25
    (hF row25 fee25 fees25 valid25 density25)
    157 158 (selectedBlocks 95 1) caps expDen 6494037523
    (selectedBlocks_checked 95 1) plan25
private def row26 : Row := ⟨33/8,207/16,1,1,1,false,0⟩
private def fee26 : FeeBounds := ⟨31089607419/10000000000,1/100000000000000,5309/10000000000000⟩
private theorem valid26 : RunTwoTwentyThreeRows.validBlocks row26 = true := by decide +kernel
private theorem density26 : blockDensity (RunTwoTwentyThreeRows.tailBlock row26.k row26.m) < 1 := by decide +kernel
private theorem plan26 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row26 fee26 158 163
    (selectedBlocks 96 5) caps 0 = true := by decide +kernel
private theorem fees26 : RunTwoTwentyThreeRows.FeesValid endpoint row26 fee26 := by
  have h := plan26
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group26 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 163 ≤ prefixCost F P 158 + (0:ℝ)/10^12 := by
  simpa only [Nat.cast_zero] using prefix_le_of_plan F P hP divisors row26 fee26
    (hF row26 fee26 fees26 valid26 density26)
    158 163 (selectedBlocks 96 5) caps expDen 0
    (selectedBlocks_checked 96 5) plan26
private def row27 : Row := ⟨33/8,207/16,7,23,1,false,0⟩
private def fee27 : FeeBounds := ⟨10072220553/10000000000,689463369/25000000000000,97848503/50000000000000⟩
private theorem valid27 : RunTwoTwentyThreeRows.validBlocks row27 = true := by decide +kernel
private theorem density27 : blockDensity (RunTwoTwentyThreeRows.tailBlock row27.k row27.m) < 1 := by decide +kernel
private theorem plan27 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row27 fee27 163 164
    (selectedBlocks 101 1) caps 6254978919 = true := by decide +kernel
private theorem fees27 : RunTwoTwentyThreeRows.FeesValid endpoint row27 fee27 := by
  have h := plan27
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group27 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 164 ≤ prefixCost F P 163 + (6254978919:ℝ)/10^12 := by
  exact prefix_le_of_plan F P hP divisors row27 fee27
    (hF row27 fee27 fees27 valid27 density27)
    163 164 (selectedBlocks 101 1) caps expDen 6254978919
    (selectedBlocks_checked 101 1) plan27
private def row28 : Row := ⟨33/8,207/16,1,1,1,false,0⟩
private def fee28 : FeeBounds := ⟨31089607419/10000000000,1/100000000000000,5309/10000000000000⟩
private theorem valid28 : RunTwoTwentyThreeRows.validBlocks row28 = true := by decide +kernel
private theorem density28 : blockDensity (RunTwoTwentyThreeRows.tailBlock row28.k row28.m) < 1 := by decide +kernel
private theorem plan28 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row28 fee28 164 167
    (selectedBlocks 102 3) caps 0 = true := by decide +kernel
private theorem fees28 : RunTwoTwentyThreeRows.FeesValid endpoint row28 fee28 := by
  have h := plan28
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group28 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 167 ≤ prefixCost F P 164 + (0:ℝ)/10^12 := by
  simpa only [Nat.cast_zero] using prefix_le_of_plan F P hP divisors row28 fee28
    (hF row28 fee28 fees28 valid28 density28)
    164 167 (selectedBlocks 102 3) caps expDen 0
    (selectedBlocks_checked 102 3) plan28
private def row29 : Row := ⟨33/8,207/16,7,23,1,false,0⟩
private def fee29 : FeeBounds := ⟨10072220553/10000000000,689463369/25000000000000,97848503/50000000000000⟩
private theorem valid29 : RunTwoTwentyThreeRows.validBlocks row29 = true := by decide +kernel
private theorem density29 : blockDensity (RunTwoTwentyThreeRows.tailBlock row29.k row29.m) < 1 := by decide +kernel
private theorem plan29 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row29 fee29 167 168
    (selectedBlocks 105 1) caps 6105208724 = true := by decide +kernel
private theorem fees29 : RunTwoTwentyThreeRows.FeesValid endpoint row29 fee29 := by
  have h := plan29
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group29 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 168 ≤ prefixCost F P 167 + (6105208724:ℝ)/10^12 := by
  exact prefix_le_of_plan F P hP divisors row29 fee29
    (hF row29 fee29 fees29 valid29 density29)
    167 168 (selectedBlocks 105 1) caps expDen 6105208724
    (selectedBlocks_checked 105 1) plan29
private def row30 : Row := ⟨33/8,207/16,1,1,1,false,0⟩
private def fee30 : FeeBounds := ⟨31089607419/10000000000,1/100000000000000,5309/10000000000000⟩
private theorem valid30 : RunTwoTwentyThreeRows.validBlocks row30 = true := by decide +kernel
private theorem density30 : blockDensity (RunTwoTwentyThreeRows.tailBlock row30.k row30.m) < 1 := by decide +kernel
private theorem plan30 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row30 fee30 168 173
    (selectedBlocks 106 5) caps 0 = true := by decide +kernel
private theorem fees30 : RunTwoTwentyThreeRows.FeesValid endpoint row30 fee30 := by
  have h := plan30
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group30 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 173 ≤ prefixCost F P 168 + (0:ℝ)/10^12 := by
  simpa only [Nat.cast_zero] using prefix_le_of_plan F P hP divisors row30 fee30
    (hF row30 fee30 fees30 valid30 density30)
    168 173 (selectedBlocks 106 5) caps expDen 0
    (selectedBlocks_checked 106 5) plan30
private def row31 : Row := ⟨33/8,207/16,7,23,1,false,0⟩
private def fee31 : FeeBounds := ⟨10072220553/10000000000,689463369/25000000000000,97848503/50000000000000⟩
private theorem valid31 : RunTwoTwentyThreeRows.validBlocks row31 = true := by decide +kernel
private theorem density31 : blockDensity (RunTwoTwentyThreeRows.tailBlock row31.k row31.m) < 1 := by decide +kernel
private theorem plan31 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row31 fee31 173 174
    (selectedBlocks 111 1) caps 5893616837 = true := by decide +kernel
private theorem fees31 : RunTwoTwentyThreeRows.FeesValid endpoint row31 fee31 := by
  have h := plan31
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group31 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 174 ≤ prefixCost F P 173 + (5893616837:ℝ)/10^12 := by
  exact prefix_le_of_plan F P hP divisors row31 fee31
    (hF row31 fee31 fees31 valid31 density31)
    173 174 (selectedBlocks 111 1) caps expDen 5893616837
    (selectedBlocks_checked 111 1) plan31
private def row32 : Row := ⟨33/8,207/16,1,1,1,false,0⟩
private def fee32 : FeeBounds := ⟨31089607419/10000000000,1/100000000000000,5309/10000000000000⟩
private theorem valid32 : RunTwoTwentyThreeRows.validBlocks row32 = true := by decide +kernel
private theorem density32 : blockDensity (RunTwoTwentyThreeRows.tailBlock row32.k row32.m) < 1 := by decide +kernel
private theorem plan32 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row32 fee32 174 179
    (selectedBlocks 112 5) caps 0 = true := by decide +kernel
private theorem fees32 : RunTwoTwentyThreeRows.FeesValid endpoint row32 fee32 := by
  have h := plan32
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group32 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 179 ≤ prefixCost F P 174 + (0:ℝ)/10^12 := by
  simpa only [Nat.cast_zero] using prefix_le_of_plan F P hP divisors row32 fee32
    (hF row32 fee32 fees32 valid32 density32)
    174 179 (selectedBlocks 112 5) caps expDen 0
    (selectedBlocks_checked 112 5) plan32
private def row33 : Row := ⟨33/8,207/16,7,23,1,false,0⟩
private def fee33 : FeeBounds := ⟨10072220553/10000000000,689463369/25000000000000,97848503/50000000000000⟩
private theorem valid33 : RunTwoTwentyThreeRows.validBlocks row33 = true := by decide +kernel
private theorem density33 : blockDensity (RunTwoTwentyThreeRows.tailBlock row33.k row33.m) < 1 := by decide +kernel
private theorem plan33 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row33 fee33 179 180
    (selectedBlocks 117 1) caps 5696291871 = true := by decide +kernel
private theorem fees33 : RunTwoTwentyThreeRows.FeesValid endpoint row33 fee33 := by
  have h := plan33
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group33 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 180 ≤ prefixCost F P 179 + (5696291871:ℝ)/10^12 := by
  exact prefix_le_of_plan F P hP divisors row33 fee33
    (hF row33 fee33 fees33 valid33 density33)
    179 180 (selectedBlocks 117 1) caps expDen 5696291871
    (selectedBlocks_checked 117 1) plan33
private def row34 : Row := ⟨33/8,207/16,1,1,1,false,0⟩
private def fee34 : FeeBounds := ⟨31089607419/10000000000,1/100000000000000,5309/10000000000000⟩
private theorem valid34 : RunTwoTwentyThreeRows.validBlocks row34 = true := by decide +kernel
private theorem density34 : blockDensity (RunTwoTwentyThreeRows.tailBlock row34.k row34.m) < 1 := by decide +kernel
private theorem plan34 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row34 fee34 180 181
    (selectedBlocks 118 1) caps 0 = true := by decide +kernel
private theorem fees34 : RunTwoTwentyThreeRows.FeesValid endpoint row34 fee34 := by
  have h := plan34
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group34 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 181 ≤ prefixCost F P 180 + (0:ℝ)/10^12 := by
  simpa only [Nat.cast_zero] using prefix_le_of_plan F P hP divisors row34 fee34
    (hF row34 fee34 fees34 valid34 density34)
    180 181 (selectedBlocks 118 1) caps expDen 0
    (selectedBlocks_checked 118 1) plan34
private def row35 : Row := ⟨33/8,207/16,7,23,1,false,0⟩
private def fee35 : FeeBounds := ⟨10072220553/10000000000,689463369/25000000000000,97848503/50000000000000⟩
private theorem valid35 : RunTwoTwentyThreeRows.validBlocks row35 = true := by decide +kernel
private theorem density35 : blockDensity (RunTwoTwentyThreeRows.tailBlock row35.k row35.m) < 1 := by decide +kernel
private theorem plan35 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row35 fee35 181 182
    (selectedBlocks 119 1) caps 5633440708 = true := by decide +kernel
private theorem fees35 : RunTwoTwentyThreeRows.FeesValid endpoint row35 fee35 := by
  have h := plan35
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group35 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 182 ≤ prefixCost F P 181 + (5633440708:ℝ)/10^12 := by
  exact prefix_le_of_plan F P hP divisors row35 fee35
    (hF row35 fee35 fees35 valid35 density35)
    181 182 (selectedBlocks 119 1) caps expDen 5633440708
    (selectedBlocks_checked 119 1) plan35
theorem chunk02 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 182 ≤ prefixCost F P 152 + (36077574582:ℝ)/10^12 := by
  have h24 := group24 F P hP hF
  have h25 := group25 F P hP hF
  have h26 := group26 F P hP hF
  have h27 := group27 F P hP hF
  have h28 := group28 F P hP hF
  have h29 := group29 F P hP hF
  have h30 := group30 F P hP hF
  have h31 := group31 F P hP hF
  have h32 := group32 F P hP hF
  have h33 := group33 F P hP hF
  have h34 := group34 F P hP hF
  have h35 := group35 F P hP hF
  linarith only [h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35]

end
end Section4Integration.RunTwoTwentyThreeFiniteCell025
