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
private def row156 : Row := ⟨33/8,207/16,3,19,1,false,0⟩
private def fee156 : FeeBounds := ⟨10982125797/10000000000,15787859/12500000000000,7867117/50000000000000⟩
private theorem valid156 : RunTwoTwentyThreeRows.validBlocks row156 = true := by decide +kernel
private theorem density156 : blockDensity (RunTwoTwentyThreeRows.tailBlock row156.k row156.m) < 1 := by decide +kernel
private theorem plan156 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row156 fee156 27680 31494
    (selectedBlocks 662 13) caps 14879327851 = true := by decide +kernel
private theorem fees156 : RunTwoTwentyThreeRows.FeesValid endpoint row156 fee156 := by
  have h := plan156
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group156 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 31494 ≤ prefixCost F P 27680 + (14879327851:ℝ)/10^12 := by
  exact prefix_le_of_plan F P hP divisors row156 fee156
    (hF row156 fee156 fees156 valid156 density156)
    27680 31494 (selectedBlocks 662 13) caps expDen 14879327851
    (selectedBlocks_checked 662 13) plan156
private def row157 : Row := ⟨33/8,207/16,3,18,1,false,0⟩
private def fee157 : FeeBounds := ⟨11098015241/10000000000,10925301/10000000000000,3455391/25000000000000⟩
private theorem valid157 : RunTwoTwentyThreeRows.validBlocks row157 = true := by decide +kernel
private theorem density157 : blockDensity (RunTwoTwentyThreeRows.tailBlock row157.k row157.m) < 1 := by decide +kernel
private theorem plan157 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row157 fee157 31494 36919
    (selectedBlocks 675 16) caps 18408399296 = true := by decide +kernel
private theorem fees157 : RunTwoTwentyThreeRows.FeesValid endpoint row157 fee157 := by
  have h := plan157
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group157 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 36919 ≤ prefixCost F P 31494 + (18408399296:ℝ)/10^12 := by
  exact prefix_le_of_plan F P hP divisors row157 fee157
    (hF row157 fee157 fees157 valid157 density157)
    31494 36919 (selectedBlocks 675 16) caps expDen 18408399296
    (selectedBlocks_checked 675 16) plan157
private def row158 : Row := ⟨33/8,207/16,3,17,1,false,0⟩
private def fee158 : FeeBounds := ⟨11225389089/10000000000,93555101/100000000000000,12037103/100000000000000⟩
private theorem valid158 : RunTwoTwentyThreeRows.validBlocks row158 = true := by decide +kernel
private theorem density158 : blockDensity (RunTwoTwentyThreeRows.tailBlock row158.k row158.m) < 1 := by decide +kernel
private theorem plan158 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row158 fee158 36919 45486
    (selectedBlocks 691 21) caps 23684626646 = true := by decide +kernel
private theorem fees158 : RunTwoTwentyThreeRows.FeesValid endpoint row158 fee158 := by
  have h := plan158
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group158 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 45486 ≤ prefixCost F P 36919 + (23684626646:ℝ)/10^12 := by
  exact prefix_le_of_plan F P hP divisors row158 fee158
    (hF row158 fee158 fees158 valid158 density158)
    36919 45486 (selectedBlocks 691 21) caps expDen 23684626646
    (selectedBlocks_checked 691 21) plan158
private def row159 : Row := ⟨33/8,207/16,3,16,1,false,0⟩
private def fee159 : FeeBounds := ⟨1421362237/1250000000,79250949/100000000000000,64889/625000000000⟩
private theorem valid159 : RunTwoTwentyThreeRows.validBlocks row159 = true := by decide +kernel
private theorem density159 : blockDensity (RunTwoTwentyThreeRows.tailBlock row159.k row159.m) < 1 := by decide +kernel
private theorem plan159 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row159 fee159 45486 52538
    (selectedBlocks 712 15) caps 16300325469 = true := by decide +kernel
private theorem fees159 : RunTwoTwentyThreeRows.FeesValid endpoint row159 fee159 := by
  have h := plan159
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group159 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 52538 ≤ prefixCost F P 45486 + (16300325469:ℝ)/10^12 := by
  exact prefix_le_of_plan F P hP divisors row159 fee159
    (hF row159 fee159 fees159 valid159 density159)
    45486 52538 (selectedBlocks 712 15) caps expDen 16300325469
    (selectedBlocks_checked 712 15) plan159
private def row160 : Row := ⟨33/8,207/16,3,15,1,false,0⟩
private def fee160 : FeeBounds := ⟨2881800113/2500000000,8274017/12500000000000,8853071/100000000000000⟩
private theorem valid160 : RunTwoTwentyThreeRows.validBlocks row160 = true := by decide +kernel
private theorem density160 : blockDensity (RunTwoTwentyThreeRows.tailBlock row160.k row160.m) < 1 := by decide +kernel
private theorem plan160 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row160 fee160 52538 66694
    (selectedBlocks 727 24) caps 27066306746 = true := by decide +kernel
private theorem fees160 : RunTwoTwentyThreeRows.FeesValid endpoint row160 fee160 := by
  have h := plan160
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group160 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 66694 ≤ prefixCost F P 52538 + (27066306746:ℝ)/10^12 := by
  exact prefix_le_of_plan F P hP divisors row160 fee160
    (hF row160 fee160 fees160 valid160 density160)
    52538 66694 (selectedBlocks 727 24) caps expDen 27066306746
    (selectedBlocks_checked 727 24) plan160
private def row161 : Row := ⟨33/8,207/16,3,14,1,false,0⟩
private def fee161 : FeeBounds := ⟨11708724013/10000000000,54482471/100000000000000,465807/6250000000000⟩
private theorem valid161 : RunTwoTwentyThreeRows.validBlocks row161 = true := by decide +kernel
private theorem density161 : blockDensity (RunTwoTwentyThreeRows.tailBlock row161.k row161.m) < 1 := by decide +kernel
private theorem plan161 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row161 fee161 66694 86371
    (selectedBlocks 751 26) caps 29412174205 = true := by decide +kernel
private theorem fees161 : RunTwoTwentyThreeRows.FeesValid endpoint row161 fee161 := by
  have h := plan161
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group161 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 86371 ≤ prefixCost F P 66694 + (29412174205:ℝ)/10^12 := by
  exact prefix_le_of_plan F P hP divisors row161 fee161
    (hF row161 fee161 fees161 valid161 density161)
    66694 86371 (selectedBlocks 751 26) caps expDen 29412174205
    (selectedBlocks_checked 751 26) plan161
private def row162 : Row := ⟨33/8,207/16,3,13,1,false,0⟩
private def fee162 : FeeBounds := ⟨11923107527/10000000000,44092917/100000000000000,618149/10000000000000⟩
private theorem valid162 : RunTwoTwentyThreeRows.validBlocks row162 = true := by decide +kernel
private theorem density162 : blockDensity (RunTwoTwentyThreeRows.tailBlock row162.k row162.m) < 1 := by decide +kernel
private theorem plan162 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row162 fee162 86371 94457
    (selectedBlocks 777 9) caps 10193517417 = true := by decide +kernel
private theorem fees162 : RunTwoTwentyThreeRows.FeesValid endpoint row162 fee162 := by
  have h := plan162
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group162 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 94457 ≤ prefixCost F P 86371 + (10193517417:ℝ)/10^12 := by
  exact prefix_le_of_plan F P hP divisors row162 fee162
    (hF row162 fee162 fees162 valid162 density162)
    86371 94457 (selectedBlocks 777 9) caps expDen 10193517417
    (selectedBlocks_checked 777 9) plan162
private def row163 : Row := ⟨33/8,207/16,2,14,1,false,0⟩
private def fee163 : FeeBounds := ⟨12162619441/10000000000,15850577/50000000000000,2527107/50000000000000⟩
private theorem valid163 : RunTwoTwentyThreeRows.validBlocks row163 = true := by decide +kernel
private theorem density163 : blockDensity (RunTwoTwentyThreeRows.tailBlock row163.k row163.m) < 1 := by decide +kernel
private theorem plan163 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row163 fee163 94457 113466
    (selectedBlocks 786 19) caps 20686245163 = true := by decide +kernel
private theorem fees163 : RunTwoTwentyThreeRows.FeesValid endpoint row163 fee163 := by
  have h := plan163
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group163 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 113466 ≤ prefixCost F P 94457 + (20686245163:ℝ)/10^12 := by
  exact prefix_le_of_plan F P hP divisors row163 fee163
    (hF row163 fee163 fees163 valid163 density163)
    94457 113466 (selectedBlocks 786 19) caps expDen 20686245163
    (selectedBlocks_checked 786 19) plan163
private def row164 : Row := ⟨33/8,207/16,2,13,1,false,0⟩
private def fee164 : FeeBounds := ⟨12335397197/10000000000,12937127/50000000000000,212029/5000000000000⟩
private theorem valid164 : RunTwoTwentyThreeRows.validBlocks row164 = true := by decide +kernel
private theorem density164 : blockDensity (RunTwoTwentyThreeRows.tailBlock row164.k row164.m) < 1 := by decide +kernel
private theorem plan164 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row164 fee164 113466 145500
    (selectedBlocks 805 25) caps 28072365739 = true := by decide +kernel
private theorem fees164 : RunTwoTwentyThreeRows.FeesValid endpoint row164 fee164 := by
  have h := plan164
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group164 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 145500 ≤ prefixCost F P 113466 + (28072365739:ℝ)/10^12 := by
  exact prefix_le_of_plan F P hP divisors row164 fee164
    (hF row164 fee164 fees164 valid164 density164)
    113466 145500 (selectedBlocks 805 25) caps expDen 28072365739
    (selectedBlocks_checked 805 25) plan164
private def row165 : Row := ⟨33/8,207/16,2,12,1,false,0⟩
private def fee165 : FeeBounds := ⟨195903881/156250000,20713221/100000000000000,1751349/50000000000000⟩
private theorem valid165 : RunTwoTwentyThreeRows.validBlocks row165 = true := by decide +kernel
private theorem density165 : blockDensity (RunTwoTwentyThreeRows.tailBlock row165.k row165.m) < 1 := by decide +kernel
private theorem plan165 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row165 fee165 145500 179776
    (selectedBlocks 830 22) caps 23902269001 = true := by decide +kernel
private theorem fees165 : RunTwoTwentyThreeRows.FeesValid endpoint row165 fee165 := by
  have h := plan165
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group165 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 179776 ≤ prefixCost F P 145500 + (23902269001:ℝ)/10^12 := by
  exact prefix_le_of_plan F P hP divisors row165 fee165
    (hF row165 fee165 fees165 valid165 density165)
    145500 179776 (selectedBlocks 830 22) caps expDen 23902269001
    (selectedBlocks_checked 830 22) plan165
private def row166 : Row := ⟨33/8,207/16,2,11,1,false,0⟩
private def fee166 : FeeBounds := ⟨1276499541/1000000000,16162119/100000000000000,283853/10000000000000⟩
private theorem valid166 : RunTwoTwentyThreeRows.validBlocks row166 = true := by decide +kernel
private theorem density166 : blockDensity (RunTwoTwentyThreeRows.tailBlock row166.k row166.m) < 1 := by decide +kernel
private theorem plan166 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row166 fee166 179776 239893
    (selectedBlocks 852 29) caps 32505548992 = true := by decide +kernel
private theorem fees166 : RunTwoTwentyThreeRows.FeesValid endpoint row166 fee166 := by
  have h := plan166
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group166 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 239893 ≤ prefixCost F P 179776 + (32505548992:ℝ)/10^12 := by
  exact prefix_le_of_plan F P hP divisors row166 fee166
    (hF row166 fee166 fees166 valid166 density166)
    179776 239893 (selectedBlocks 852 29) caps expDen 32505548992
    (selectedBlocks_checked 852 29) plan166
private def row167 : Row := ⟨33/8,207/16,2,10,1,false,0⟩
private def fee167 : FeeBounds := ⟨13035372701/10000000000,6122271/50000000000000,562319/25000000000000⟩
private theorem valid167 : RunTwoTwentyThreeRows.validBlocks row167 = true := by decide +kernel
private theorem density167 : blockDensity (RunTwoTwentyThreeRows.tailBlock row167.k row167.m) < 1 := by decide +kernel
private theorem plan167 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row167 fee167 239893 354990
    (selectedBlocks 881 41) caps 44417692315 = true := by decide +kernel
private theorem fees167 : RunTwoTwentyThreeRows.FeesValid endpoint row167 fee167 := by
  have h := plan167
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group167 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 354990 ≤ prefixCost F P 239893 + (44417692315:ℝ)/10^12 := by
  exact prefix_le_of_plan F P hP divisors row167 fee167
    (hF row167 fee167 fees167 valid167 density167)
    239893 354990 (selectedBlocks 881 41) caps expDen 44417692315
    (selectedBlocks_checked 881 41) plan167
theorem chunk13 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 354990 ≤ prefixCost F P 27680 + (289528798840:ℝ)/10^12 := by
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
end Section4Integration.RunTwoTwentyThreeFiniteCell025
