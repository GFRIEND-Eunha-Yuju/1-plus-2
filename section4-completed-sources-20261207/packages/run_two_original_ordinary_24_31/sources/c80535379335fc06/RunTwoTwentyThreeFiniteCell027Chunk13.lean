import Section4Integration.RunTwoTwentyThreeFiniteCell027Data
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000
namespace Section4Integration.RunTwoTwentyThreeFiniteCell027
open ChenSections.LowerRowProof
open RunTwoTwentyThreeRows RunTwoTwentyThreeBlockChoice RunOneEarlyChoiceWords
open ChenSections.LowerRowProof.DirectData
open scoped BigOperators Classical
noncomputable section
private def row156 : Row := ⟨33/8,207/16,3,19,1,false,0⟩
private def fee156 : FeeBounds := ⟨5491062489/5000000000,12295597/12500000000000,6126917/50000000000000⟩
private theorem valid156 : RunTwoTwentyThreeRows.validBlocks row156 = true := by decide +kernel
private theorem density156 : blockDensity (RunTwoTwentyThreeRows.tailBlock row156.k row156.m) < 1 := by decide +kernel
private theorem plan156 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row156 fee156 35130 39974
    (selectedBlocks 686 13) caps 14324112050 = true := by decide +kernel
private theorem fees156 : RunTwoTwentyThreeRows.FeesValid endpoint row156 fee156 := by
  have h := plan156
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group156 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 39974 ≤ prefixCost F P 35130 + (14324112050:ℝ)/10^12 := by
  exact prefix_le_of_plan F P hP divisors row156 fee156
    (hF row156 fee156 fees156 valid156 density156)
    35130 39974 (selectedBlocks 686 13) caps expDen 14324112050
    (selectedBlocks_checked 686 13) plan156
private def row157 : Row := ⟨33/8,207/16,3,18,1,false,0⟩
private def fee157 : FeeBounds := ⟨11098014521/10000000000,8508633/10000000000000,2152849/20000000000000⟩
private theorem valid157 : RunTwoTwentyThreeRows.validBlocks row157 = true := by decide +kernel
private theorem density157 : blockDensity (RunTwoTwentyThreeRows.tailBlock row157.k row157.m) < 1 := by decide +kernel
private theorem plan157 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row157 fee157 39974 47097
    (selectedBlocks 699 17) caps 18148536356 = true := by decide +kernel
private theorem fees157 : RunTwoTwentyThreeRows.FeesValid endpoint row157 fee157 := by
  have h := plan157
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group157 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 47097 ≤ prefixCost F P 39974 + (18148536356:ℝ)/10^12 := by
  exact prefix_le_of_plan F P hP divisors row157 fee157
    (hF row157 fee157 fees157 valid157 density157)
    39974 47097 (selectedBlocks 699 17) caps expDen 18148536356
    (selectedBlocks_checked 699 17) plan157
private def row158 : Row := ⟨33/8,207/16,3,17,1,false,0⟩
private def fee158 : FeeBounds := ⟨5612694231/5000000000,36430393/50000000000000,4687253/50000000000000⟩
private theorem valid158 : RunTwoTwentyThreeRows.validBlocks row158 = true := by decide +kernel
private theorem density158 : blockDensity (RunTwoTwentyThreeRows.tailBlock row158.k row158.m) < 1 := by decide +kernel
private theorem plan158 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row158 fee158 47097 57455
    (selectedBlocks 716 20) caps 22476625735 = true := by decide +kernel
private theorem fees158 : RunTwoTwentyThreeRows.FeesValid endpoint row158 fee158 := by
  have h := plan158
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group158 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 57455 ≤ prefixCost F P 47097 + (22476625735:ℝ)/10^12 := by
  exact prefix_le_of_plan F P hP divisors row158 fee158
    (hF row158 fee158 fees158 valid158 density158)
    47097 57455 (selectedBlocks 716 20) caps expDen 22476625735
    (selectedBlocks_checked 716 20) plan158
private def row159 : Row := ⟨33/8,207/16,3,16,1,false,0⟩
private def fee159 : FeeBounds := ⟨2274179471/2000000000,61720701/100000000000000,8085697/100000000000000⟩
private theorem valid159 : RunTwoTwentyThreeRows.validBlocks row159 = true := by decide +kernel
private theorem density159 : blockDensity (RunTwoTwentyThreeRows.tailBlock row159.k row159.m) < 1 := by decide +kernel
private theorem plan159 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row159 fee159 57455 66694
    (selectedBlocks 736 15) caps 16358089821 = true := by decide +kernel
private theorem fees159 : RunTwoTwentyThreeRows.FeesValid endpoint row159 fee159 := by
  have h := plan159
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group159 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 66694 ≤ prefixCost F P 57455 + (16358089821:ℝ)/10^12 := by
  exact prefix_le_of_plan F P hP divisors row159 fee159
    (hF row159 fee159 fees159 valid159 density159)
    57455 66694 (selectedBlocks 736 15) caps expDen 16358089821
    (selectedBlocks_checked 736 15) plan159
private def row160 : Row := ⟨33/8,207/16,3,15,1,false,0⟩
private def fee160 : FeeBounds := ⟨11527199991/10000000000,6443811/12500000000000,6894779/100000000000000⟩
private theorem valid160 : RunTwoTwentyThreeRows.validBlocks row160 = true := by decide +kernel
private theorem density160 : blockDensity (RunTwoTwentyThreeRows.tailBlock row160.k row160.m) < 1 := by decide +kernel
private theorem plan160 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row160 fee160 66694 84670
    (selectedBlocks 751 24) caps 26630785461 = true := by decide +kernel
private theorem fees160 : RunTwoTwentyThreeRows.FeesValid endpoint row160 fee160 := by
  have h := plan160
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group160 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 84670 ≤ prefixCost F P 66694 + (26630785461:ℝ)/10^12 := by
  exact prefix_le_of_plan F P hP divisors row160 fee160
    (hF row160 fee160 fees160 valid160 density160)
    66694 84670 (selectedBlocks 751 24) caps expDen 26630785461
    (selectedBlocks_checked 751 24) plan160
private def row161 : Row := ⟨33/8,207/16,3,14,1,false,0⟩
private def fee161 : FeeBounds := ⟨1463590453/1250000000,42430991/100000000000000,2902167/50000000000000⟩
private theorem valid161 : RunTwoTwentyThreeRows.validBlocks row161 = true := by decide +kernel
private theorem density161 : blockDensity (RunTwoTwentyThreeRows.tailBlock row161.k row161.m) < 1 := by decide +kernel
private theorem plan161 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row161 fee161 84670 109040
    (selectedBlocks 775 26) caps 28065033544 = true := by decide +kernel
private theorem fees161 : RunTwoTwentyThreeRows.FeesValid endpoint row161 fee161 := by
  have h := plan161
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group161 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 109040 ≤ prefixCost F P 84670 + (28065033544:ℝ)/10^12 := by
  exact prefix_le_of_plan F P hP divisors row161 fee161
    (hF row161 fee161 fees161 valid161 density161)
    84670 109040 (selectedBlocks 775 26) caps expDen 28065033544
    (selectedBlocks_checked 775 26) plan161
private def row162 : Row := ⟨33/8,207/16,3,13,1,false,0⟩
private def fee162 : FeeBounds := ⟨2384621441/2000000000,34339599/100000000000000,96283/2000000000000⟩
private theorem valid162 : RunTwoTwentyThreeRows.validBlocks row162 = true := by decide +kernel
private theorem density162 : blockDensity (RunTwoTwentyThreeRows.tailBlock row162.k row162.m) < 1 := by decide +kernel
private theorem plan162 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row162 fee162 109040 120444
    (selectedBlocks 801 10) caps 10964945523 = true := by decide +kernel
private theorem fees162 : RunTwoTwentyThreeRows.FeesValid endpoint row162 fee162 := by
  have h := plan162
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group162 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 120444 ≤ prefixCost F P 109040 + (10964945523:ℝ)/10^12 := by
  exact prefix_le_of_plan F P hP divisors row162 fee162
    (hF row162 fee162 fees162 valid162 density162)
    109040 120444 (selectedBlocks 801 10) caps expDen 10964945523
    (selectedBlocks_checked 801 10) plan162
private def row163 : Row := ⟨33/8,207/16,2,14,1,false,0⟩
private def fee163 : FeeBounds := ⟨6081309589/5000000000,6172221/25000000000000,1968113/50000000000000⟩
private theorem valid163 : RunTwoTwentyThreeRows.validBlocks row163 = true := by decide +kernel
private theorem density163 : blockDensity (RunTwoTwentyThreeRows.tailBlock row163.k row163.m) < 1 := by decide +kernel
private theorem plan163 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row163 fee163 120444 142634
    (selectedBlocks 811 17) caps 18954248397 = true := by decide +kernel
private theorem fees163 : RunTwoTwentyThreeRows.FeesValid endpoint row163 fee163 := by
  have h := plan163
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group163 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 142634 ≤ prefixCost F P 120444 + (18954248397:ℝ)/10^12 := by
  exact prefix_le_of_plan F P hP divisors row163 fee163
    (hF row163 fee163 fees163 valid163 density163)
    120444 142634 (selectedBlocks 811 17) caps expDen 18954248397
    (selectedBlocks_checked 811 17) plan163
private def row164 : Row := ⟨33/8,207/16,2,13,1,false,0⟩
private def fee164 : FeeBounds := ⟨770962311/625000000,20150889/100000000000000,3302567/100000000000000⟩
private theorem valid164 : RunTwoTwentyThreeRows.validBlocks row164 = true := by decide +kernel
private theorem density164 : blockDensity (RunTwoTwentyThreeRows.tailBlock row164.k row164.m) < 1 := by decide +kernel
private theorem plan164 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row164 fee164 142634 183388
    (selectedBlocks 828 26) caps 27701812672 = true := by decide +kernel
private theorem fees164 : RunTwoTwentyThreeRows.FeesValid endpoint row164 fee164 := by
  have h := plan164
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group164 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 183388 ≤ prefixCost F P 142634 + (27701812672:ℝ)/10^12 := by
  exact prefix_le_of_plan F P hP divisors row164 fee164
    (hF row164 fee164 fees164 valid164 density164)
    142634 183388 (selectedBlocks 828 26) caps expDen 27701812672
    (selectedBlocks_checked 828 26) plan164
private def row165 : Row := ⟨33/8,207/16,2,12,1,false,0⟩
private def fee165 : FeeBounds := ⟨6268924101/5000000000,16131473/100000000000000,85247/3125000000000⟩
private theorem valid165 : RunTwoTwentyThreeRows.validBlocks row165 = true := by decide +kernel
private theorem density165 : blockDensity (RunTwoTwentyThreeRows.tailBlock row165.k row165.m) < 1 := by decide +kernel
private theorem plan165 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row165 fee165 183388 228252
    (selectedBlocks 854 22) caps 24249761570 = true := by decide +kernel
private theorem fees165 : RunTwoTwentyThreeRows.FeesValid endpoint row165 fee165 := by
  have h := plan165
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group165 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 228252 ≤ prefixCost F P 183388 + (24249761570:ℝ)/10^12 := by
  exact prefix_le_of_plan F P hP divisors row165 fee165
    (hF row165 fee165 fees165 valid165 density165)
    183388 228252 (selectedBlocks 854 22) caps expDen 24249761570
    (selectedBlocks_checked 854 22) plan165
private def row166 : Row := ⟨33/8,207/16,2,11,1,false,0⟩
private def fee166 : FeeBounds := ⟨12764995263/10000000000,12587071/100000000000000,2210649/100000000000000⟩
private theorem valid166 : RunTwoTwentyThreeRows.validBlocks row166 = true := by decide +kernel
private theorem density166 : blockDensity (RunTwoTwentyThreeRows.tailBlock row166.k row166.m) < 1 := by decide +kernel
private theorem plan166 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row166 fee166 228252 305387
    (selectedBlocks 876 30) caps 32178215472 = true := by decide +kernel
private theorem fees166 : RunTwoTwentyThreeRows.FeesValid endpoint row166 fee166 := by
  have h := plan166
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group166 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 305387 ≤ prefixCost F P 228252 + (32178215472:ℝ)/10^12 := by
  exact prefix_le_of_plan F P hP divisors row166 fee166
    (hF row166 fee166 fees166 valid166 density166)
    228252 305387 (selectedBlocks 876 30) caps expDen 32178215472
    (selectedBlocks_checked 876 30) plan166
private def row167 : Row := ⟨33/8,207/16,2,10,1,false,0⟩
private def fee167 : FeeBounds := ⟨1629421573/1250000000,9536059/100000000000000,875869/50000000000000⟩
private theorem valid167 : RunTwoTwentyThreeRows.validBlocks row167 = true := by decide +kernel
private theorem density167 : blockDensity (RunTwoTwentyThreeRows.tailBlock row167.k row167.m) < 1 := by decide +kernel
private theorem plan167 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row167 fee167 305387 416246
    (selectedBlocks 906 32) caps 34326361743 = true := by decide +kernel
private theorem fees167 : RunTwoTwentyThreeRows.FeesValid endpoint row167 fee167 := by
  have h := plan167
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group167 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 416246 ≤ prefixCost F P 305387 + (34326361743:ℝ)/10^12 := by
  exact prefix_le_of_plan F P hP divisors row167 fee167
    (hF row167 fee167 fees167 valid167 density167)
    305387 416246 (selectedBlocks 906 32) caps expDen 34326361743
    (selectedBlocks_checked 906 32) plan167
theorem chunk13 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 416246 ≤ prefixCost F P 35130 + (274378528344:ℝ)/10^12 := by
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
end Section4Integration.RunTwoTwentyThreeFiniteCell027
