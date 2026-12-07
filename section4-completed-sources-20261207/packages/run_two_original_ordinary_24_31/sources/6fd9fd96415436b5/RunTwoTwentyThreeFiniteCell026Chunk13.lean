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
private def row156 : Row := ⟨33/8,207/16,3,19,1,false,0⟩
private def fee156 : FeeBounds := ⟨5491062681/5000000000,55730947/50000000000000,13885413/100000000000000⟩
private theorem valid156 : RunTwoTwentyThreeRows.validBlocks row156 = true := by decide +kernel
private theorem density156 : blockDensity (RunTwoTwentyThreeRows.tailBlock row156.k row156.m) < 1 := by decide +kernel
private theorem plan156 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row156 fee156 31183 35481
    (selectedBlocks 674 13) caps 14867607322 = true := by decide +kernel
private theorem fees156 : RunTwoTwentyThreeRows.FeesValid endpoint row156 fee156 := by
  have h := plan156
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group156 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 35481 ≤ prefixCost F P 31183 + (14867607322:ℝ)/10^12 := by
  exact prefix_le_of_plan F P hP divisors row156 fee156
    (hF row156 fee156 fees156 valid156 density156)
    31183 35481 (selectedBlocks 674 13) caps expDen 14867607322
    (selectedBlocks_checked 674 13) plan156
private def row157 : Row := ⟨33/8,207/16,3,18,1,false,0⟩
private def fee157 : FeeBounds := ⟨5549007429/5000000000,96415443/100000000000000,762343/6250000000000⟩
private theorem valid157 : RunTwoTwentyThreeRows.validBlocks row157 = true := by decide +kernel
private theorem density157 : blockDensity (RunTwoTwentyThreeRows.tailBlock row157.k row157.m) < 1 := by decide +kernel
private theorem plan157 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row157 fee157 35481 41594
    (selectedBlocks 687 16) caps 17770206433 = true := by decide +kernel
private theorem fees157 : RunTwoTwentyThreeRows.FeesValid endpoint row157 fee157 := by
  have h := plan157
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group157 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 41594 ≤ prefixCost F P 35481 + (17770206433:ℝ)/10^12 := by
  exact prefix_le_of_plan F P hP divisors row157 fee157
    (hF row157 fee157 fees157 valid157 density157)
    35481 41594 (selectedBlocks 687 16) caps expDen 17770206433
    (selectedBlocks_checked 687 16) plan157
private def row158 : Row := ⟨33/8,207/16,3,17,1,false,0⟩
private def fee158 : FeeBounds := ⟨2806347189/2500000000,82562087/100000000000000,10622707/100000000000000⟩
private theorem valid158 : RunTwoTwentyThreeRows.validBlocks row158 = true := by decide +kernel
private theorem density158 : blockDensity (RunTwoTwentyThreeRows.tailBlock row158.k row158.m) < 1 := by decide +kernel
private theorem plan158 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row158 fee158 41594 50994
    (selectedBlocks 703 21) caps 23010283356 = true := by decide +kernel
private theorem fees158 : RunTwoTwentyThreeRows.FeesValid endpoint row158 fee158 := by
  have h := plan158
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group158 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 50994 ≤ prefixCost F P 41594 + (23010283356:ℝ)/10^12 := by
  exact prefix_le_of_plan F P hP divisors row158 fee158
    (hF row158 fee158 fees158 valid158 density158)
    41594 50994 (selectedBlocks 703 21) caps expDen 23010283356
    (selectedBlocks_checked 703 21) plan158
private def row159 : Row := ⟨33/8,207/16,3,16,1,false,0⟩
private def fee159 : FeeBounds := ⟨11370897609/10000000000,69938717/100000000000000,1832459/20000000000000⟩
private theorem valid159 : RunTwoTwentyThreeRows.validBlocks row159 = true := by decide +kernel
private theorem density159 : blockDensity (RunTwoTwentyThreeRows.tailBlock row159.k row159.m) < 1 := by decide +kernel
private theorem plan159 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row159 fee159 50994 59195
    (selectedBlocks 724 15) caps 17047233247 = true := by decide +kernel
private theorem fees159 : RunTwoTwentyThreeRows.FeesValid endpoint row159 fee159 := by
  have h := plan159
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group159 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 59195 ≤ prefixCost F P 50994 + (17047233247:ℝ)/10^12 := by
  exact prefix_le_of_plan F P hP divisors row159 fee159
    (hF row159 fee159 fees159 valid159 density159)
    50994 59195 (selectedBlocks 724 15) caps expDen 17047233247
    (selectedBlocks_checked 724 15) plan159
private def row160 : Row := ⟨33/8,207/16,3,15,1,false,0⟩
private def fee160 : FeeBounds := ⟨11527200207/10000000000,11682871/20000000000000,976601/12500000000000⟩
private theorem valid160 : RunTwoTwentyThreeRows.validBlocks row160 = true := by decide +kernel
private theorem density160 : blockDensity (RunTwoTwentyThreeRows.tailBlock row160.k row160.m) < 1 := by decide +kernel
private theorem plan160 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row160 fee160 59195 75147
    (selectedBlocks 739 24) caps 26526212470 = true := by decide +kernel
private theorem fees160 : RunTwoTwentyThreeRows.FeesValid endpoint row160 fee160 := by
  have h := plan160
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group160 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 75147 ≤ prefixCost F P 59195 + (26526212470:ℝ)/10^12 := by
  exact prefix_le_of_plan F P hP divisors row160 fee160
    (hF row160 fee160 fees160 valid160 density160)
    59195 75147 (selectedBlocks 739 24) caps expDen 26526212470
    (selectedBlocks_checked 739 24) plan160
private def row161 : Row := ⟨33/8,207/16,3,14,1,false,0⟩
private def fee161 : FeeBounds := ⟨5854361903/5000000000,12020153/25000000000000,1644293/25000000000000⟩
private theorem valid161 : RunTwoTwentyThreeRows.validBlocks row161 = true := by decide +kernel
private theorem density161 : blockDensity (RunTwoTwentyThreeRows.tailBlock row161.k row161.m) < 1 := by decide +kernel
private theorem plan161 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row161 fee161 75147 97318
    (selectedBlocks 763 26) caps 29137664147 = true := by decide +kernel
private theorem fees161 : RunTwoTwentyThreeRows.FeesValid endpoint row161 fee161 := by
  have h := plan161
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group161 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 97318 ≤ prefixCost F P 75147 + (29137664147:ℝ)/10^12 := by
  exact prefix_le_of_plan F P hP divisors row161 fee161
    (hF row161 fee161 fees161 valid161 density161)
    75147 97318 (selectedBlocks 763 26) caps expDen 29137664147
    (selectedBlocks_checked 763 26) plan161
private def row162 : Row := ⟨33/8,207/16,3,13,1,false,0⟩
private def fee162 : FeeBounds := ⟨2980776839/2500000000,38911863/100000000000000,2727573/50000000000000⟩
private theorem valid162 : RunTwoTwentyThreeRows.validBlocks row162 = true := by decide +kernel
private theorem density162 : blockDensity (RunTwoTwentyThreeRows.tailBlock row162.k row162.m) < 1 := by decide +kernel
private theorem plan162 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row162 fee162 97318 106893
    (selectedBlocks 789 10) caps 10517265570 = true := by decide +kernel
private theorem fees162 : RunTwoTwentyThreeRows.FeesValid endpoint row162 fee162 := by
  have h := plan162
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group162 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 106893 ≤ prefixCost F P 97318 + (10517265570:ℝ)/10^12 := by
  exact prefix_le_of_plan F P hP divisors row162 fee162
    (hF row162 fee162 fees162 valid162 density162)
    97318 106893 (selectedBlocks 789 10) caps expDen 10517265570
    (selectedBlocks_checked 789 10) plan162
private def row163 : Row := ⟨33/8,207/16,2,14,1,false,0⟩
private def fee163 : FeeBounds := ⟨12162619301/10000000000,2797617/10000000000000,557541/12500000000000⟩
private theorem valid163 : RunTwoTwentyThreeRows.validBlocks row163 = true := by decide +kernel
private theorem density163 : blockDensity (RunTwoTwentyThreeRows.tailBlock row163.k row163.m) < 1 := by decide +kernel
private theorem plan163 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row163 fee163 106893 126585
    (selectedBlocks 799 17) caps 18904446150 = true := by decide +kernel
private theorem fees163 : RunTwoTwentyThreeRows.FeesValid endpoint row163 fee163 := by
  have h := plan163
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group163 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 126585 ≤ prefixCost F P 106893 + (18904446150:ℝ)/10^12 := by
  exact prefix_le_of_plan F P hP divisors row163 fee163
    (hF row163 fee163 fees163 valid163 density163)
    106893 126585 (selectedBlocks 799 17) caps expDen 18904446150
    (selectedBlocks_checked 799 17) plan163
private def row164 : Row := ⟨33/8,207/16,2,13,1,false,0⟩
private def fee164 : FeeBounds := ⟨308384927/250000000,22833949/100000000000000,3742299/100000000000000⟩
private theorem valid164 : RunTwoTwentyThreeRows.validBlocks row164 = true := by decide +kernel
private theorem density164 : blockDensity (RunTwoTwentyThreeRows.tailBlock row164.k row164.m) < 1 := by decide +kernel
private theorem plan164 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row164 fee164 126585 164382
    (selectedBlocks 816 27) caps 29261786569 = true := by decide +kernel
private theorem fees164 : RunTwoTwentyThreeRows.FeesValid endpoint row164 fee164 := by
  have h := plan164
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group164 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 164382 ≤ prefixCost F P 126585 + (29261786569:ℝ)/10^12 := by
  exact prefix_le_of_plan F P hP divisors row164 fee164
    (hF row164 fee164 fees164 valid164 density164)
    126585 164382 (selectedBlocks 816 27) caps expDen 29261786569
    (selectedBlocks_checked 816 27) plan164
private def row165 : Row := ⟨33/8,207/16,2,12,1,false,0⟩
private def fee165 : FeeBounds := ⟨391807759/312500000,9139677/50000000000000,38639/1250000000000⟩
private theorem valid165 : RunTwoTwentyThreeRows.validBlocks row165 = true := by decide +kernel
private theorem density165 : blockDensity (RunTwoTwentyThreeRows.tailBlock row165.k row165.m) < 1 := by decide +kernel
private theorem plan165 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row165 fee165 164382 202569
    (selectedBlocks 843 21) caps 23285084425 = true := by decide +kernel
private theorem fees165 : RunTwoTwentyThreeRows.FeesValid endpoint row165 fee165 := by
  have h := plan165
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group165 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 202569 ≤ prefixCost F P 164382 + (23285084425:ℝ)/10^12 := by
  exact prefix_le_of_plan F P hP divisors row165 fee165
    (hF row165 fee165 fees165 valid165 density165)
    164382 202569 (selectedBlocks 843 21) caps expDen 23285084425
    (selectedBlocks_checked 843 21) plan165
private def row166 : Row := ⟨33/8,207/16,2,11,1,false,0⟩
private def fee166 : FeeBounds := ⟨3191248833/2500000000,713151/5000000000000,1252497/50000000000000⟩
private theorem valid166 : RunTwoTwentyThreeRows.validBlocks row166 = true := by decide +kernel
private theorem density166 : blockDensity (RunTwoTwentyThreeRows.tailBlock row166.k row166.m) < 1 := by decide +kernel
private theorem plan166 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row166 fee166 202569 271021
    (selectedBlocks 864 30) caps 32591408245 = true := by decide +kernel
private theorem fees166 : RunTwoTwentyThreeRows.FeesValid endpoint row166 fee166 := by
  have h := plan166
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group166 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 271021 ≤ prefixCost F P 202569 + (32591408245:ℝ)/10^12 := by
  exact prefix_le_of_plan F P hP divisors row166 fee166
    (hF row166 fee166 fees166 valid166 density166)
    202569 271021 (selectedBlocks 864 30) caps expDen 32591408245
    (selectedBlocks_checked 864 30) plan166
private def row167 : Row := ⟨33/8,207/16,2,10,1,false,0⟩
private def fee167 : FeeBounds := ⟨13035372639/10000000000,10805771/100000000000000,1984979/100000000000000⟩
private theorem valid167 : RunTwoTwentyThreeRows.validBlocks row167 = true := by decide +kernel
private theorem density167 : blockDensity (RunTwoTwentyThreeRows.tailBlock row167.k row167.m) < 1 := by decide +kernel
private theorem plan167 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row167 fee167 271021 400005
    (selectedBlocks 894 40) caps 43541825155 = true := by decide +kernel
private theorem fees167 : RunTwoTwentyThreeRows.FeesValid endpoint row167 fee167 := by
  have h := plan167
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group167 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 400005 ≤ prefixCost F P 271021 + (43541825155:ℝ)/10^12 := by
  exact prefix_le_of_plan F P hP divisors row167 fee167
    (hF row167 fee167 fees167 valid167 density167)
    271021 400005 (selectedBlocks 894 40) caps expDen 43541825155
    (selectedBlocks_checked 894 40) plan167
theorem chunk13 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 400005 ≤ prefixCost F P 31183 + (286461023089:ℝ)/10^12 := by
  have h156 := group156 F P hP hF
  have h157 := group157 F P hP hF
  have h158 := group158 F P hP hF
  have h159 := group159 F P hP hF
  have h160 := group160 F P hP hF
  have h161 := group161 F P hP hF
  have h162 := group162 F P hP hF
  have h163 := group163 F P hP hF
  have h164 := group164 F P hP hF
  have h165 := group165 F P hP hF
  have h166 := group166 F P hP hF
  have h167 := group167 F P hP hF
  linarith only [h156, h157, h158, h159, h160, h161, h162, h163, h164, h165, h166, h167]

end
end Section4Integration.RunTwoTwentyThreeFiniteCell026
