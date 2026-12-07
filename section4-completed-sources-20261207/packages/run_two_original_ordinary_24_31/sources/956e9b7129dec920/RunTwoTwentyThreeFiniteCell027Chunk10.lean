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
private def row120 : Row := ⟨33/8,207/16,1,1,1,false,0⟩
private def fee120 : FeeBounds := ⟨3886200927/1250000000,1/100000000000000,41347/100000000000000⟩
private theorem valid120 : RunTwoTwentyThreeRows.validBlocks row120 = true := by decide +kernel
private theorem density120 : blockDensity (RunTwoTwentyThreeRows.tailBlock row120.k row120.m) < 1 := by decide +kernel
private theorem plan120 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row120 fee120 662 668
    (selectedBlocks 277 1) caps 0 = true := by decide +kernel
private theorem fees120 : RunTwoTwentyThreeRows.FeesValid endpoint row120 fee120 := by
  have h := plan120
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group120 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 668 ≤ prefixCost F P 662 + (0:ℝ)/10^12 := by
  simpa only [Nat.cast_zero] using prefix_le_of_plan F P hP divisors row120 fee120
    (hF row120 fee120 fees120 valid120 density120)
    662 668 (selectedBlocks 277 1) caps expDen 0
    (selectedBlocks_checked 277 1) plan120
private def row121 : Row := ⟨33/8,207/16,6,23,1,false,0⟩
private def fee121 : FeeBounds := ⟨10118361729/10000000000,1129745531/100000000000000,44979297/50000000000000⟩
private theorem valid121 : RunTwoTwentyThreeRows.validBlocks row121 = true := by decide +kernel
private theorem density121 : blockDensity (RunTwoTwentyThreeRows.tailBlock row121.k row121.m) < 1 := by decide +kernel
private theorem plan121 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row121 fee121 668 692
    (selectedBlocks 278 4) caps 6021241877 = true := by decide +kernel
private theorem fees121 : RunTwoTwentyThreeRows.FeesValid endpoint row121 fee121 := by
  have h := plan121
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group121 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 692 ≤ prefixCost F P 668 + (6021241877:ℝ)/10^12 := by
  exact prefix_le_of_plan F P hP divisors row121 fee121
    (hF row121 fee121 fees121 valid121 density121)
    668 692 (selectedBlocks 278 4) caps expDen 6021241877
    (selectedBlocks_checked 278 4) plan121
private def row122 : Row := ⟨33/8,207/16,1,1,1,false,0⟩
private def fee122 : FeeBounds := ⟨3886200927/1250000000,1/100000000000000,41347/100000000000000⟩
private theorem valid122 : RunTwoTwentyThreeRows.validBlocks row122 = true := by decide +kernel
private theorem density122 : blockDensity (RunTwoTwentyThreeRows.tailBlock row122.k row122.m) < 1 := by decide +kernel
private theorem plan122 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row122 fee122 692 698
    (selectedBlocks 282 1) caps 0 = true := by decide +kernel
private theorem fees122 : RunTwoTwentyThreeRows.FeesValid endpoint row122 fee122 := by
  have h := plan122
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group122 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 698 ≤ prefixCost F P 692 + (0:ℝ)/10^12 := by
  simpa only [Nat.cast_zero] using prefix_le_of_plan F P hP divisors row122 fee122
    (hF row122 fee122 fees122 valid122 density122)
    692 698 (selectedBlocks 282 1) caps expDen 0
    (selectedBlocks_checked 282 1) plan122
private def row123 : Row := ⟨33/8,207/16,6,23,1,false,0⟩
private def fee123 : FeeBounds := ⟨10118361729/10000000000,1129745531/100000000000000,44979297/50000000000000⟩
private theorem valid123 : RunTwoTwentyThreeRows.validBlocks row123 = true := by decide +kernel
private theorem density123 : blockDensity (RunTwoTwentyThreeRows.tailBlock row123.k row123.m) < 1 := by decide +kernel
private theorem plan123 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row123 fee123 698 711
    (selectedBlocks 283 2) caps 2909027970 = true := by decide +kernel
private theorem fees123 : RunTwoTwentyThreeRows.FeesValid endpoint row123 fee123 := by
  have h := plan123
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group123 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 711 ≤ prefixCost F P 698 + (2909027970:ℝ)/10^12 := by
  exact prefix_le_of_plan F P hP divisors row123 fee123
    (hF row123 fee123 fees123 valid123 density123)
    698 711 (selectedBlocks 283 2) caps expDen 2909027970
    (selectedBlocks_checked 283 2) plan123
private def row124 : Row := ⟨33/8,207/16,1,1,1,false,0⟩
private def fee124 : FeeBounds := ⟨3886200927/1250000000,1/100000000000000,41347/100000000000000⟩
private theorem valid124 : RunTwoTwentyThreeRows.validBlocks row124 = true := by decide +kernel
private theorem density124 : blockDensity (RunTwoTwentyThreeRows.tailBlock row124.k row124.m) < 1 := by decide +kernel
private theorem plan124 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row124 fee124 711 718
    (selectedBlocks 285 1) caps 0 = true := by decide +kernel
private theorem fees124 : RunTwoTwentyThreeRows.FeesValid endpoint row124 fee124 := by
  have h := plan124
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group124 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 718 ≤ prefixCost F P 711 + (0:ℝ)/10^12 := by
  simpa only [Nat.cast_zero] using prefix_le_of_plan F P hP divisors row124 fee124
    (hF row124 fee124 fees124 valid124 density124)
    711 718 (selectedBlocks 285 1) caps expDen 0
    (selectedBlocks_checked 285 1) plan124
private def row125 : Row := ⟨33/8,207/16,6,23,1,false,0⟩
private def fee125 : FeeBounds := ⟨10118361729/10000000000,1129745531/100000000000000,44979297/50000000000000⟩
private theorem valid125 : RunTwoTwentyThreeRows.validBlocks row125 = true := by decide +kernel
private theorem density125 : blockDensity (RunTwoTwentyThreeRows.tailBlock row125.k row125.m) < 1 := by decide +kernel
private theorem plan125 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row125 fee125 718 774
    (selectedBlocks 286 8) caps 13739552955 = true := by decide +kernel
private theorem fees125 : RunTwoTwentyThreeRows.FeesValid endpoint row125 fee125 := by
  have h := plan125
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group125 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 774 ≤ prefixCost F P 718 + (13739552955:ℝ)/10^12 := by
  exact prefix_le_of_plan F P hP divisors row125 fee125
    (hF row125 fee125 fees125 valid125 density125)
    718 774 (selectedBlocks 286 8) caps expDen 13739552955
    (selectedBlocks_checked 286 8) plan125
private def row126 : Row := ⟨33/8,207/16,1,1,1,false,0⟩
private def fee126 : FeeBounds := ⟨3886200927/1250000000,1/100000000000000,41347/100000000000000⟩
private theorem valid126 : RunTwoTwentyThreeRows.validBlocks row126 = true := by decide +kernel
private theorem density126 : blockDensity (RunTwoTwentyThreeRows.tailBlock row126.k row126.m) < 1 := by decide +kernel
private theorem plan126 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row126 fee126 774 781
    (selectedBlocks 294 1) caps 0 = true := by decide +kernel
private theorem fees126 : RunTwoTwentyThreeRows.FeesValid endpoint row126 fee126 := by
  have h := plan126
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group126 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 781 ≤ prefixCost F P 774 + (0:ℝ)/10^12 := by
  simpa only [Nat.cast_zero] using prefix_le_of_plan F P hP divisors row126 fee126
    (hF row126 fee126 fees126 valid126 density126)
    774 781 (selectedBlocks 294 1) caps expDen 0
    (selectedBlocks_checked 294 1) plan126
private def row127 : Row := ⟨33/8,207/16,6,23,1,false,0⟩
private def fee127 : FeeBounds := ⟨10118361729/10000000000,1129745531/100000000000000,44979297/50000000000000⟩
private theorem valid127 : RunTwoTwentyThreeRows.validBlocks row127 = true := by decide +kernel
private theorem density127 : blockDensity (RunTwoTwentyThreeRows.tailBlock row127.k row127.m) < 1 := by decide +kernel
private theorem plan127 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row127 fee127 781 788
    (selectedBlocks 295 1) caps 1304620619 = true := by decide +kernel
private theorem fees127 : RunTwoTwentyThreeRows.FeesValid endpoint row127 fee127 := by
  have h := plan127
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group127 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 788 ≤ prefixCost F P 781 + (1304620619:ℝ)/10^12 := by
  exact prefix_le_of_plan F P hP divisors row127 fee127
    (hF row127 fee127 fees127 valid127 density127)
    781 788 (selectedBlocks 295 1) caps expDen 1304620619
    (selectedBlocks_checked 295 1) plan127
private def row128 : Row := ⟨33/8,207/16,1,1,1,false,0⟩
private def fee128 : FeeBounds := ⟨3886200927/1250000000,1/100000000000000,41347/100000000000000⟩
private theorem valid128 : RunTwoTwentyThreeRows.validBlocks row128 = true := by decide +kernel
private theorem density128 : blockDensity (RunTwoTwentyThreeRows.tailBlock row128.k row128.m) < 1 := by decide +kernel
private theorem plan128 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row128 fee128 788 795
    (selectedBlocks 296 1) caps 0 = true := by decide +kernel
private theorem fees128 : RunTwoTwentyThreeRows.FeesValid endpoint row128 fee128 := by
  have h := plan128
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group128 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 795 ≤ prefixCost F P 788 + (0:ℝ)/10^12 := by
  simpa only [Nat.cast_zero] using prefix_le_of_plan F P hP divisors row128 fee128
    (hF row128 fee128 fees128 valid128 density128)
    788 795 (selectedBlocks 296 1) caps expDen 0
    (selectedBlocks_checked 296 1) plan128
private def row129 : Row := ⟨33/8,207/16,6,23,1,false,0⟩
private def fee129 : FeeBounds := ⟨10118361729/10000000000,1129745531/100000000000000,44979297/50000000000000⟩
private theorem valid129 : RunTwoTwentyThreeRows.validBlocks row129 = true := by decide +kernel
private theorem density129 : blockDensity (RunTwoTwentyThreeRows.tailBlock row129.k row129.m) < 1 := by decide +kernel
private theorem plan129 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row129 fee129 795 842
    (selectedBlocks 297 6) caps 10030642695 = true := by decide +kernel
private theorem fees129 : RunTwoTwentyThreeRows.FeesValid endpoint row129 fee129 := by
  have h := plan129
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group129 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 842 ≤ prefixCost F P 795 + (10030642695:ℝ)/10^12 := by
  exact prefix_le_of_plan F P hP divisors row129 fee129
    (hF row129 fee129 fees129 valid129 density129)
    795 842 (selectedBlocks 297 6) caps expDen 10030642695
    (selectedBlocks_checked 297 6) plan129
private def row130 : Row := ⟨33/8,207/16,1,1,1,false,0⟩
private def fee130 : FeeBounds := ⟨3886200927/1250000000,1/100000000000000,41347/100000000000000⟩
private theorem valid130 : RunTwoTwentyThreeRows.validBlocks row130 = true := by decide +kernel
private theorem density130 : blockDensity (RunTwoTwentyThreeRows.tailBlock row130.k row130.m) < 1 := by decide +kernel
private theorem plan130 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row130 fee130 842 850
    (selectedBlocks 303 1) caps 0 = true := by decide +kernel
private theorem fees130 : RunTwoTwentyThreeRows.FeesValid endpoint row130 fee130 := by
  have h := plan130
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group130 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 850 ≤ prefixCost F P 842 + (0:ℝ)/10^12 := by
  simpa only [Nat.cast_zero] using prefix_le_of_plan F P hP divisors row130 fee130
    (hF row130 fee130 fees130 valid130 density130)
    842 850 (selectedBlocks 303 1) caps expDen 0
    (selectedBlocks_checked 303 1) plan130
private def row131 : Row := ⟨33/8,207/16,6,23,1,false,0⟩
private def fee131 : FeeBounds := ⟨10118361729/10000000000,1129745531/100000000000000,44979297/50000000000000⟩
private theorem valid131 : RunTwoTwentyThreeRows.validBlocks row131 = true := by decide +kernel
private theorem density131 : blockDensity (RunTwoTwentyThreeRows.tailBlock row131.k row131.m) < 1 := by decide +kernel
private theorem plan131 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row131 fee131 850 866
    (selectedBlocks 304 2) caps 4792284764 = true := by decide +kernel
private theorem fees131 : RunTwoTwentyThreeRows.FeesValid endpoint row131 fee131 := by
  have h := plan131
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group131 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 866 ≤ prefixCost F P 850 + (4792284764:ℝ)/10^12 := by
  exact prefix_le_of_plan F P hP divisors row131 fee131
    (hF row131 fee131 fees131 valid131 density131)
    850 866 (selectedBlocks 304 2) caps expDen 4792284764
    (selectedBlocks_checked 304 2) plan131
theorem chunk10 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 866 ≤ prefixCost F P 662 + (38797370880:ℝ)/10^12 := by
  have h120 := group120 F P hP hF
  have h121 := group121 F P hP hF
  have h122 := group122 F P hP hF
  have h123 := group123 F P hP hF
  have h124 := group124 F P hP hF
  have h125 := group125 F P hP hF
  have h126 := group126 F P hP hF
  have h127 := group127 F P hP hF
  have h128 := group128 F P hP hF
  have h129 := group129 F P hP hF
  have h130 := group130 F P hP hF
  have h131 := group131 F P hP hF
  linarith only [h120, h121, h122, h123, h124, h125, h126, h127, h128, h129, h130, h131]

end
end Section4Integration.RunTwoTwentyThreeFiniteCell027
