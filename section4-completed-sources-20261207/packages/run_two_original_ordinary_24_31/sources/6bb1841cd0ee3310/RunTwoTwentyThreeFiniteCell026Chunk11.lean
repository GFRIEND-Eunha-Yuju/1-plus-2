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
private def row132 : Row := ⟨33/8,207/16,5,23,1,false,0⟩
private def fee132 : FeeBounds := ⟨10192994753/10000000000,10416913/1562500000000,60182361/100000000000000⟩
private theorem valid132 : RunTwoTwentyThreeRows.validBlocks row132 = true := by decide +kernel
private theorem density132 : blockDensity (RunTwoTwentyThreeRows.tailBlock row132.k row132.m) < 1 := by decide +kernel
private theorem plan132 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row132 fee132 850 866
    (selectedBlocks 304 2) caps 4800546813 = true := by decide +kernel
private theorem fees132 : RunTwoTwentyThreeRows.FeesValid endpoint row132 fee132 := by
  have h := plan132
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group132 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 866 ≤ prefixCost F P 850 + (4800546813:ℝ)/10^12 := by
  exact prefix_le_of_plan F P hP divisors row132 fee132
    (hF row132 fee132 fees132 valid132 density132)
    850 866 (selectedBlocks 304 2) caps expDen 4800546813
    (selectedBlocks_checked 304 2) plan132
private def row133 : Row := ⟨33/8,207/16,1,1,1,false,0⟩
private def fee133 : FeeBounds := ⟨31089607417/10000000000,1/100000000000000,11713/25000000000000⟩
private theorem valid133 : RunTwoTwentyThreeRows.validBlocks row133 = true := by decide +kernel
private theorem density133 : blockDensity (RunTwoTwentyThreeRows.tailBlock row133.k row133.m) < 1 := by decide +kernel
private theorem plan133 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row133 fee133 866 874
    (selectedBlocks 306 1) caps 0 = true := by decide +kernel
private theorem fees133 : RunTwoTwentyThreeRows.FeesValid endpoint row133 fee133 := by
  have h := plan133
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group133 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 874 ≤ prefixCost F P 866 + (0:ℝ)/10^12 := by
  simpa only [Nat.cast_zero] using prefix_le_of_plan F P hP divisors row133 fee133
    (hF row133 fee133 fees133 valid133 density133)
    866 874 (selectedBlocks 306 1) caps expDen 0
    (selectedBlocks_checked 306 1) plan133
private def row134 : Row := ⟨33/8,207/16,5,23,1,false,0⟩
private def fee134 : FeeBounds := ⟨10192994753/10000000000,10416913/1562500000000,60182361/100000000000000⟩
private theorem valid134 : RunTwoTwentyThreeRows.validBlocks row134 = true := by decide +kernel
private theorem density134 : blockDensity (RunTwoTwentyThreeRows.tailBlock row134.k row134.m) < 1 := by decide +kernel
private theorem plan134 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row134 fee134 874 890
    (selectedBlocks 307 2) caps 4671002854 = true := by decide +kernel
private theorem fees134 : RunTwoTwentyThreeRows.FeesValid endpoint row134 fee134 := by
  have h := plan134
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group134 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 890 ≤ prefixCost F P 874 + (4671002854:ℝ)/10^12 := by
  exact prefix_le_of_plan F P hP divisors row134 fee134
    (hF row134 fee134 fees134 valid134 density134)
    874 890 (selectedBlocks 307 2) caps expDen 4671002854
    (selectedBlocks_checked 307 2) plan134
private def row135 : Row := ⟨33/8,207/16,1,1,1,false,0⟩
private def fee135 : FeeBounds := ⟨31089607417/10000000000,1/100000000000000,11713/25000000000000⟩
private theorem valid135 : RunTwoTwentyThreeRows.validBlocks row135 = true := by decide +kernel
private theorem density135 : blockDensity (RunTwoTwentyThreeRows.tailBlock row135.k row135.m) < 1 := by decide +kernel
private theorem plan135 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row135 fee135 890 906
    (selectedBlocks 309 2) caps 0 = true := by decide +kernel
private theorem fees135 : RunTwoTwentyThreeRows.FeesValid endpoint row135 fee135 := by
  have h := plan135
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group135 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 906 ≤ prefixCost F P 890 + (0:ℝ)/10^12 := by
  simpa only [Nat.cast_zero] using prefix_le_of_plan F P hP divisors row135 fee135
    (hF row135 fee135 fees135 valid135 density135)
    890 906 (selectedBlocks 309 2) caps expDen 0
    (selectedBlocks_checked 309 2) plan135
private def row136 : Row := ⟨33/8,207/16,5,23,1,false,0⟩
private def fee136 : FeeBounds := ⟨10192994753/10000000000,10416913/1562500000000,60182361/100000000000000⟩
private theorem valid136 : RunTwoTwentyThreeRows.validBlocks row136 = true := by decide +kernel
private theorem density136 : blockDensity (RunTwoTwentyThreeRows.tailBlock row136.k row136.m) < 1 := by decide +kernel
private theorem plan136 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row136 fee136 906 1075
    (selectedBlocks 311 18) caps 27095584674 = true := by decide +kernel
private theorem fees136 : RunTwoTwentyThreeRows.FeesValid endpoint row136 fee136 := by
  have h := plan136
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group136 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 1075 ≤ prefixCost F P 906 + (27095584674:ℝ)/10^12 := by
  exact prefix_le_of_plan F P hP divisors row136 fee136
    (hF row136 fee136 fees136 valid136 density136)
    906 1075 (selectedBlocks 311 18) caps expDen 27095584674
    (selectedBlocks_checked 311 18) plan136
private def row137 : Row := ⟨33/8,207/16,1,1,1,false,0⟩
private def fee137 : FeeBounds := ⟨31089607417/10000000000,1/100000000000000,11713/25000000000000⟩
private theorem valid137 : RunTwoTwentyThreeRows.validBlocks row137 = true := by decide +kernel
private theorem density137 : blockDensity (RunTwoTwentyThreeRows.tailBlock row137.k row137.m) < 1 := by decide +kernel
private theorem plan137 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row137 fee137 1075 1085
    (selectedBlocks 329 1) caps 0 = true := by decide +kernel
private theorem fees137 : RunTwoTwentyThreeRows.FeesValid endpoint row137 fee137 := by
  have h := plan137
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group137 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 1085 ≤ prefixCost F P 1075 + (0:ℝ)/10^12 := by
  simpa only [Nat.cast_zero] using prefix_le_of_plan F P hP divisors row137 fee137
    (hF row137 fee137 fees137 valid137 density137)
    1075 1085 (selectedBlocks 329 1) caps expDen 0
    (selectedBlocks_checked 329 1) plan137
private def row138 : Row := ⟨33/8,207/16,5,23,1,false,0⟩
private def fee138 : FeeBounds := ⟨10192994753/10000000000,10416913/1562500000000,60182361/100000000000000⟩
private theorem valid138 : RunTwoTwentyThreeRows.validBlocks row138 = true := by decide +kernel
private theorem density138 : blockDensity (RunTwoTwentyThreeRows.tailBlock row138.k row138.m) < 1 := by decide +kernel
private theorem plan138 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row138 fee138 1085 1138
    (selectedBlocks 330 5) caps 8405500427 = true := by decide +kernel
private theorem fees138 : RunTwoTwentyThreeRows.FeesValid endpoint row138 fee138 := by
  have h := plan138
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group138 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 1138 ≤ prefixCost F P 1085 + (8405500427:ℝ)/10^12 := by
  exact prefix_le_of_plan F P hP divisors row138 fee138
    (hF row138 fee138 fees138 valid138 density138)
    1085 1138 (selectedBlocks 330 5) caps expDen 8405500427
    (selectedBlocks_checked 330 5) plan138
private def row139 : Row := ⟨33/8,207/16,1,1,1,false,0⟩
private def fee139 : FeeBounds := ⟨31089607417/10000000000,1/100000000000000,11713/25000000000000⟩
private theorem valid139 : RunTwoTwentyThreeRows.validBlocks row139 = true := by decide +kernel
private theorem density139 : blockDensity (RunTwoTwentyThreeRows.tailBlock row139.k row139.m) < 1 := by decide +kernel
private theorem plan139 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row139 fee139 1138 1149
    (selectedBlocks 335 1) caps 0 = true := by decide +kernel
private theorem fees139 : RunTwoTwentyThreeRows.FeesValid endpoint row139 fee139 := by
  have h := plan139
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group139 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 1149 ≤ prefixCost F P 1138 + (0:ℝ)/10^12 := by
  simpa only [Nat.cast_zero] using prefix_le_of_plan F P hP divisors row139 fee139
    (hF row139 fee139 fees139 valid139 density139)
    1138 1149 (selectedBlocks 335 1) caps expDen 0
    (selectedBlocks_checked 335 1) plan139
private def row140 : Row := ⟨33/8,207/16,5,23,1,false,0⟩
private def fee140 : FeeBounds := ⟨10192994753/10000000000,10416913/1562500000000,60182361/100000000000000⟩
private theorem valid140 : RunTwoTwentyThreeRows.validBlocks row140 = true := by decide +kernel
private theorem density140 : blockDensity (RunTwoTwentyThreeRows.tailBlock row140.k row140.m) < 1 := by decide +kernel
private theorem plan140 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row140 fee140 1149 1264
    (selectedBlocks 336 10) caps 13746148157 = true := by decide +kernel
private theorem fees140 : RunTwoTwentyThreeRows.FeesValid endpoint row140 fee140 := by
  have h := plan140
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group140 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 1264 ≤ prefixCost F P 1149 + (13746148157:ℝ)/10^12 := by
  exact prefix_le_of_plan F P hP divisors row140 fee140
    (hF row140 fee140 fees140 valid140 density140)
    1149 1264 (selectedBlocks 336 10) caps expDen 13746148157
    (selectedBlocks_checked 336 10) plan140
private def row141 : Row := ⟨33/8,207/16,1,1,1,false,0⟩
private def fee141 : FeeBounds := ⟨31089607417/10000000000,1/100000000000000,11713/25000000000000⟩
private theorem valid141 : RunTwoTwentyThreeRows.validBlocks row141 = true := by decide +kernel
private theorem density141 : blockDensity (RunTwoTwentyThreeRows.tailBlock row141.k row141.m) < 1 := by decide +kernel
private theorem plan141 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row141 fee141 1264 1276
    (selectedBlocks 346 1) caps 0 = true := by decide +kernel
private theorem fees141 : RunTwoTwentyThreeRows.FeesValid endpoint row141 fee141 := by
  have h := plan141
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group141 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 1276 ≤ prefixCost F P 1264 + (0:ℝ)/10^12 := by
  simpa only [Nat.cast_zero] using prefix_le_of_plan F P hP divisors row141 fee141
    (hF row141 fee141 fees141 valid141 density141)
    1264 1276 (selectedBlocks 346 1) caps expDen 0
    (selectedBlocks_checked 346 1) plan141
private def row142 : Row := ⟨33/8,207/16,5,23,1,false,0⟩
private def fee142 : FeeBounds := ⟨10192994753/10000000000,10416913/1562500000000,60182361/100000000000000⟩
private theorem valid142 : RunTwoTwentyThreeRows.validBlocks row142 = true := by decide +kernel
private theorem density142 : blockDensity (RunTwoTwentyThreeRows.tailBlock row142.k row142.m) < 1 := by decide +kernel
private theorem plan142 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row142 fee142 1276 1339
    (selectedBlocks 347 5) caps 9553032936 = true := by decide +kernel
private theorem fees142 : RunTwoTwentyThreeRows.FeesValid endpoint row142 fee142 := by
  have h := plan142
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group142 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 1339 ≤ prefixCost F P 1276 + (9553032936:ℝ)/10^12 := by
  exact prefix_le_of_plan F P hP divisors row142 fee142
    (hF row142 fee142 fees142 valid142 density142)
    1276 1339 (selectedBlocks 347 5) caps expDen 9553032936
    (selectedBlocks_checked 347 5) plan142
private def row143 : Row := ⟨33/8,207/16,1,1,1,false,0⟩
private def fee143 : FeeBounds := ⟨31089607417/10000000000,1/100000000000000,11713/25000000000000⟩
private theorem valid143 : RunTwoTwentyThreeRows.validBlocks row143 = true := by decide +kernel
private theorem density143 : blockDensity (RunTwoTwentyThreeRows.tailBlock row143.k row143.m) < 1 := by decide +kernel
private theorem plan143 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row143 fee143 1339 1352
    (selectedBlocks 352 1) caps 0 = true := by decide +kernel
private theorem fees143 : RunTwoTwentyThreeRows.FeesValid endpoint row143 fee143 := by
  have h := plan143
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group143 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 1352 ≤ prefixCost F P 1339 + (0:ℝ)/10^12 := by
  simpa only [Nat.cast_zero] using prefix_le_of_plan F P hP divisors row143 fee143
    (hF row143 fee143 fees143 valid143 density143)
    1339 1352 (selectedBlocks 352 1) caps expDen 0
    (selectedBlocks_checked 352 1) plan143
theorem chunk11 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 1352 ≤ prefixCost F P 850 + (68271815861:ℝ)/10^12 := by
  have h132 := group132 F P hP hF
  have h133 := group133 F P hP hF
  have h134 := group134 F P hP hF
  have h135 := group135 F P hP hF
  have h136 := group136 F P hP hF
  have h137 := group137 F P hP hF
  have h138 := group138 F P hP hF
  have h139 := group139 F P hP hF
  have h140 := group140 F P hP hF
  have h141 := group141 F P hP hF
  have h142 := group142 F P hP hF
  have h143 := group143 F P hP hF
  linarith only [h132, h133, h134, h135, h136, h137, h138, h139, h140, h141, h142, h143]

end
end Section4Integration.RunTwoTwentyThreeFiniteCell026
