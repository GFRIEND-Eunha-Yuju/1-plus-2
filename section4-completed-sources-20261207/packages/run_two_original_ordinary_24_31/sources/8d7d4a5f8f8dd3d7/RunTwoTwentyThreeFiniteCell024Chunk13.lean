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
private def row156 : Row := ⟨33/8,207/16,3,19,1,false,0⟩
private def fee156 : FeeBounds := ⟨10982126291/10000000000,4472497/3125000000000,17829223/100000000000000⟩
private theorem valid156 : RunTwoTwentyThreeRows.validBlocks row156 = true := by decide +kernel
private theorem density156 : blockDensity (RunTwoTwentyThreeRows.tailBlock row156.k row156.m) < 1 := by decide +kernel
private theorem plan156 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row156 fee156 24569 27956
    (selectedBlocks 650 13) caps 14742055649 = true := by decide +kernel
private theorem fees156 : RunTwoTwentyThreeRows.FeesValid endpoint row156 fee156 := by
  have h := plan156
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group156 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 27956 ≤ prefixCost F P 24569 + (14742055649:ℝ)/10^12 := by
  exact prefix_le_of_plan F P hP divisors row156 fee156
    (hF row156 fee156 fees156 valid156 density156)
    24569 27956 (selectedBlocks 650 13) caps expDen 14742055649
    (selectedBlocks_checked 650 13) plan156
private def row157 : Row := ⟨33/8,207/16,3,18,1,false,0⟩
private def fee157 : FeeBounds := ⟨5549007837/5000000000,123799879/100000000000000,3915471/25000000000000⟩
private theorem valid157 : RunTwoTwentyThreeRows.validBlocks row157 = true := by decide +kernel
private theorem density157 : blockDensity (RunTwoTwentyThreeRows.tailBlock row157.k row157.m) < 1 := by decide +kernel
private theorem plan157 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row157 fee157 27956 32771
    (selectedBlocks 663 16) caps 18202268822 = true := by decide +kernel
private theorem fees157 : RunTwoTwentyThreeRows.FeesValid endpoint row157 fee157 := by
  have h := plan157
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group157 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 32771 ≤ prefixCost F P 27956 + (18202268822:ℝ)/10^12 := by
  exact prefix_le_of_plan F P hP divisors row157 fee157
    (hF row157 fee157 fees157 valid157 density157)
    27956 32771 (selectedBlocks 663 16) caps expDen 18202268822
    (selectedBlocks_checked 663 16) plan157
private def row158 : Row := ⟨33/8,207/16,3,17,1,false,0⟩
private def fee158 : FeeBounds := ⟨11225389467/10000000000,106011817/100000000000000,545593/4000000000000⟩
private theorem valid158 : RunTwoTwentyThreeRows.validBlocks row158 = true := by decide +kernel
private theorem density158 : blockDensity (RunTwoTwentyThreeRows.tailBlock row158.k row158.m) < 1 := by decide +kernel
private theorem plan158 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row158 fee158 32771 40373
    (selectedBlocks 679 21) caps 24112071255 = true := by decide +kernel
private theorem fees158 : RunTwoTwentyThreeRows.FeesValid endpoint row158 fee158 := by
  have h := plan158
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group158 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 40373 ≤ prefixCost F P 32771 + (24112071255:ℝ)/10^12 := by
  exact prefix_le_of_plan F P hP divisors row158 fee158
    (hF row158 fee158 fees158 valid158 density158)
    32771 40373 (selectedBlocks 679 21) caps expDen 24112071255
    (selectedBlocks_checked 679 21) plan158
private def row159 : Row := ⟨33/8,207/16,3,16,1,false,0⟩
private def fee159 : FeeBounds := ⟨5685449111/5000000000,8980309/10000000000000,11764619/100000000000000⟩
private theorem valid159 : RunTwoTwentyThreeRows.validBlocks row159 = true := by decide +kernel
private theorem density159 : blockDensity (RunTwoTwentyThreeRows.tailBlock row159.k row159.m) < 1 := by decide +kernel
private theorem plan159 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row159 fee159 40373 46631
    (selectedBlocks 700 15) caps 16513456479 = true := by decide +kernel
private theorem fees159 : RunTwoTwentyThreeRows.FeesValid endpoint row159 fee159 := by
  have h := plan159
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group159 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 46631 ≤ prefixCost F P 40373 + (16513456479:ℝ)/10^12 := by
  exact prefix_le_of_plan F P hP divisors row159 fee159
    (hF row159 fee159 fees159 valid159 density159)
    40373 46631 (selectedBlocks 700 15) caps expDen 16513456479
    (selectedBlocks_checked 700 15) plan159
private def row160 : Row := ⟨33/8,207/16,3,15,1,false,0⟩
private def fee160 : FeeBounds := ⟨1152720073/1000000000,75005517/100000000000000,10031843/100000000000000⟩
private theorem valid160 : RunTwoTwentyThreeRows.validBlocks row160 = true := by decide +kernel
private theorem density160 : blockDensity (RunTwoTwentyThreeRows.tailBlock row160.k row160.m) < 1 := by decide +kernel
private theorem plan160 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row160 fee160 46631 59195
    (selectedBlocks 715 24) caps 27689664997 = true := by decide +kernel
private theorem fees160 : RunTwoTwentyThreeRows.FeesValid endpoint row160 fee160 := by
  have h := plan160
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group160 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 59195 ≤ prefixCost F P 46631 + (27689664997:ℝ)/10^12 := by
  exact prefix_le_of_plan F P hP divisors row160 fee160
    (hF row160 fee160 fees160 valid160 density160)
    46631 59195 (selectedBlocks 715 24) caps expDen 27689664997
    (selectedBlocks_checked 715 24) plan160
private def row161 : Row := ⟨33/8,207/16,3,14,1,false,0⟩
private def fee161 : FeeBounds := ⟨5854362123/5000000000,61736727/100000000000000,1055657/12500000000000⟩
private theorem valid161 : RunTwoTwentyThreeRows.validBlocks row161 = true := by decide +kernel
private theorem density161 : blockDensity (RunTwoTwentyThreeRows.tailBlock row161.k row161.m) < 1 := by decide +kernel
private theorem plan161 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row161 fee161 59195 76656
    (selectedBlocks 739 26) caps 29370288039 = true := by decide +kernel
private theorem fees161 : RunTwoTwentyThreeRows.FeesValid endpoint row161 fee161 := by
  have h := plan161
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group161 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 76656 ≤ prefixCost F P 59195 + (29370288039:ℝ)/10^12 := by
  exact prefix_le_of_plan F P hP divisors row161 fee161
    (hF row161 fee161 fees161 valid161 density161)
    59195 76656 (selectedBlocks 739 26) caps expDen 29370288039
    (selectedBlocks_checked 739 26) plan161
private def row162 : Row := ⟨33/8,207/16,3,13,1,false,0⟩
private def fee162 : FeeBounds := ⟨11923107721/10000000000,49963821/100000000000000,3502273/50000000000000⟩
private theorem valid162 : RunTwoTwentyThreeRows.validBlocks row162 = true := by decide +kernel
private theorem density162 : blockDensity (RunTwoTwentyThreeRows.tailBlock row162.k row162.m) < 1 := by decide +kernel
private theorem plan162 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row162 fee162 76656 83832
    (selectedBlocks 765 9) caps 10295710995 = true := by decide +kernel
private theorem fees162 : RunTwoTwentyThreeRows.FeesValid endpoint row162 fee162 := by
  have h := plan162
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group162 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 83832 ≤ prefixCost F P 76656 + (10295710995:ℝ)/10^12 := by
  exact prefix_le_of_plan F P hP divisors row162 fee162
    (hF row162 fee162 fees162 valid162 density162)
    76656 83832 (selectedBlocks 765 9) caps expDen 10295710995
    (selectedBlocks_checked 765 9) plan162
private def row163 : Row := ⟨33/8,207/16,2,14,1,false,0⟩
private def fee163 : FeeBounds := ⟨30406549/25000000,35922113/100000000000000,229087/4000000000000⟩
private theorem valid163 : RunTwoTwentyThreeRows.validBlocks row163 = true := by decide +kernel
private theorem density163 : blockDensity (RunTwoTwentyThreeRows.tailBlock row163.k row163.m) < 1 := by decide +kernel
private theorem plan163 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row163 fee163 83832 100700
    (selectedBlocks 774 19) caps 20983631175 = true := by decide +kernel
private theorem fees163 : RunTwoTwentyThreeRows.FeesValid endpoint row163 fee163 := by
  have h := plan163
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group163 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 100700 ≤ prefixCost F P 83832 + (20983631175:ℝ)/10^12 := by
  exact prefix_le_of_plan F P hP divisors row163 fee163
    (hF row163 fee163 fees163 valid163 density163)
    83832 100700 (selectedBlocks 774 19) caps expDen 20983631175
    (selectedBlocks_checked 774 19) plan163
private def row164 : Row := ⟨33/8,207/16,2,13,1,false,0⟩
private def fee164 : FeeBounds := ⟨1233539733/1000000000,29319371/100000000000000,4805207/100000000000000⟩
private theorem valid164 : RunTwoTwentyThreeRows.validBlocks row164 = true := by decide +kernel
private theorem density164 : blockDensity (RunTwoTwentyThreeRows.tailBlock row164.k row164.m) < 1 := by decide +kernel
private theorem plan164 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row164 fee164 100700 129128
    (selectedBlocks 793 25) caps 28395865723 = true := by decide +kernel
private theorem fees164 : RunTwoTwentyThreeRows.FeesValid endpoint row164 fee164 := by
  have h := plan164
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group164 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 129128 ≤ prefixCost F P 100700 + (28395865723:ℝ)/10^12 := by
  exact prefix_le_of_plan F P hP divisors row164 fee164
    (hF row164 fee164 fees164 valid164 density164)
    100700 129128 (selectedBlocks 793 25) caps expDen 28395865723
    (selectedBlocks_checked 793 25) plan164
private def row165 : Row := ⟨33/8,207/16,2,12,1,false,0⟩
private def fee165 : FeeBounds := ⟨6268924247/5000000000,11735577/50000000000000,3969077/100000000000000⟩
private theorem valid165 : RunTwoTwentyThreeRows.validBlocks row165 = true := by decide +kernel
private theorem density165 : blockDensity (RunTwoTwentyThreeRows.tailBlock row165.k row165.m) < 1 := by decide +kernel
private theorem plan165 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row165 fee165 129128 160719
    (selectedBlocks 818 22) caps 24951852534 = true := by decide +kernel
private theorem fees165 : RunTwoTwentyThreeRows.FeesValid endpoint row165 fee165 := by
  have h := plan165
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group165 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 160719 ≤ prefixCost F P 129128 + (24951852534:ℝ)/10^12 := by
  exact prefix_le_of_plan F P hP divisors row165 fee165
    (hF row165 fee165 fees165 valid165 density165)
    129128 160719 (selectedBlocks 818 22) caps expDen 24951852534
    (selectedBlocks_checked 818 22) plan165
private def row166 : Row := ⟨33/8,207/16,2,11,1,false,0⟩
private def fee166 : FeeBounds := ⟨12764995499/10000000000,114463/625000000000,128659/4000000000000⟩
private theorem valid166 : RunTwoTwentyThreeRows.validBlocks row166 = true := by decide +kernel
private theorem density166 : blockDensity (RunTwoTwentyThreeRows.tailBlock row166.k row166.m) < 1 := by decide +kernel
private theorem plan166 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row166 fee166 160719 212899
    (selectedBlocks 840 29) caps 31992412224 = true := by decide +kernel
private theorem fees166 : RunTwoTwentyThreeRows.FeesValid endpoint row166 fee166 := by
  have h := plan166
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group166 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 212899 ≤ prefixCost F P 160719 + (31992412224:ℝ)/10^12 := by
  exact prefix_le_of_plan F P hP divisors row166 fee166
    (hF row166 fee166 fees166 valid166 density166)
    160719 212899 (selectedBlocks 840 29) caps expDen 31992412224
    (selectedBlocks_checked 840 29) plan166
private def row167 : Row := ⟨33/8,207/16,2,10,1,false,0⟩
private def fee167 : FeeBounds := ⟨13035372771/10000000000,3468721/25000000000000,2548763/100000000000000⟩
private theorem valid167 : RunTwoTwentyThreeRows.validBlocks row167 = true := by decide +kernel
private theorem density167 : blockDensity (RunTwoTwentyThreeRows.tailBlock row167.k row167.m) < 1 := by decide +kernel
private theorem plan167 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row167 fee167 212899 317785
    (selectedBlocks 869 41) caps 45620650088 = true := by decide +kernel
private theorem fees167 : RunTwoTwentyThreeRows.FeesValid endpoint row167 fee167 := by
  have h := plan167
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group167 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 317785 ≤ prefixCost F P 212899 + (45620650088:ℝ)/10^12 := by
  exact prefix_le_of_plan F P hP divisors row167 fee167
    (hF row167 fee167 fees167 valid167 density167)
    212899 317785 (selectedBlocks 869 41) caps expDen 45620650088
    (selectedBlocks_checked 869 41) plan167
theorem chunk13 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 317785 ≤ prefixCost F P 24569 + (292869927980:ℝ)/10^12 := by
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
end Section4Integration.RunTwoTwentyThreeFiniteCell024
