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
private def row96 : Row := ⟨33/8,207/16,1,1,1,false,0⟩
private def fee96 : FeeBounds := ⟨1554480371/500000000,1/100000000000000,60159/100000000000000⟩
private theorem valid96 : RunTwoTwentyThreeRows.validBlocks row96 = true := by decide +kernel
private theorem density96 : blockDensity (RunTwoTwentyThreeRows.tailBlock row96.k row96.m) < 1 := by decide +kernel
private theorem plan96 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row96 fee96 450 454
    (selectedBlocks 234 1) caps 0 = true := by decide +kernel
private theorem fees96 : RunTwoTwentyThreeRows.FeesValid endpoint row96 fee96 := by
  have h := plan96
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group96 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 454 ≤ prefixCost F P 450 + (0:ℝ)/10^12 := by
  simpa only [Nat.cast_zero] using prefix_le_of_plan F P hP divisors row96 fee96
    (hF row96 fee96 fees96 valid96 density96)
    450 454 (selectedBlocks 234 1) caps expDen 0
    (selectedBlocks_checked 234 1) plan96
private def row97 : Row := ⟨33/8,207/16,6,23,1,false,0⟩
private def fee97 : FeeBounds := ⟨10118371367/10000000000,1643770047/100000000000000,130888981/100000000000000⟩
private theorem valid97 : RunTwoTwentyThreeRows.validBlocks row97 = true := by decide +kernel
private theorem density97 : blockDensity (RunTwoTwentyThreeRows.tailBlock row97.k row97.m) < 1 := by decide +kernel
private theorem plan97 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row97 fee97 454 470
    (selectedBlocks 235 4) caps 8877931335 = true := by decide +kernel
private theorem fees97 : RunTwoTwentyThreeRows.FeesValid endpoint row97 fee97 := by
  have h := plan97
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group97 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 470 ≤ prefixCost F P 454 + (8877931335:ℝ)/10^12 := by
  exact prefix_le_of_plan F P hP divisors row97 fee97
    (hF row97 fee97 fees97 valid97 density97)
    454 470 (selectedBlocks 235 4) caps expDen 8877931335
    (selectedBlocks_checked 235 4) plan97
private def row98 : Row := ⟨33/8,207/16,1,1,1,false,0⟩
private def fee98 : FeeBounds := ⟨1554480371/500000000,1/100000000000000,60159/100000000000000⟩
private theorem valid98 : RunTwoTwentyThreeRows.validBlocks row98 = true := by decide +kernel
private theorem density98 : blockDensity (RunTwoTwentyThreeRows.tailBlock row98.k row98.m) < 1 := by decide +kernel
private theorem plan98 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row98 fee98 470 478
    (selectedBlocks 239 2) caps 0 = true := by decide +kernel
private theorem fees98 : RunTwoTwentyThreeRows.FeesValid endpoint row98 fee98 := by
  have h := plan98
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group98 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 478 ≤ prefixCost F P 470 + (0:ℝ)/10^12 := by
  simpa only [Nat.cast_zero] using prefix_le_of_plan F P hP divisors row98 fee98
    (hF row98 fee98 fees98 valid98 density98)
    470 478 (selectedBlocks 239 2) caps expDen 0
    (selectedBlocks_checked 239 2) plan98
private def row99 : Row := ⟨33/8,207/16,6,23,1,false,0⟩
private def fee99 : FeeBounds := ⟨10118371367/10000000000,1643770047/100000000000000,130888981/100000000000000⟩
private theorem valid99 : RunTwoTwentyThreeRows.validBlocks row99 = true := by decide +kernel
private theorem density99 : blockDensity (RunTwoTwentyThreeRows.tailBlock row99.k row99.m) < 1 := by decide +kernel
private theorem plan99 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row99 fee99 478 482
    (selectedBlocks 241 1) caps 2141338045 = true := by decide +kernel
private theorem fees99 : RunTwoTwentyThreeRows.FeesValid endpoint row99 fee99 := by
  have h := plan99
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group99 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 482 ≤ prefixCost F P 478 + (2141338045:ℝ)/10^12 := by
  exact prefix_le_of_plan F P hP divisors row99 fee99
    (hF row99 fee99 fees99 valid99 density99)
    478 482 (selectedBlocks 241 1) caps expDen 2141338045
    (selectedBlocks_checked 241 1) plan99
private def row100 : Row := ⟨33/8,207/16,1,1,1,false,0⟩
private def fee100 : FeeBounds := ⟨1554480371/500000000,1/100000000000000,60159/100000000000000⟩
private theorem valid100 : RunTwoTwentyThreeRows.validBlocks row100 = true := by decide +kernel
private theorem density100 : blockDensity (RunTwoTwentyThreeRows.tailBlock row100.k row100.m) < 1 := by decide +kernel
private theorem plan100 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row100 fee100 482 486
    (selectedBlocks 242 1) caps 0 = true := by decide +kernel
private theorem fees100 : RunTwoTwentyThreeRows.FeesValid endpoint row100 fee100 := by
  have h := plan100
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group100 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 486 ≤ prefixCost F P 482 + (0:ℝ)/10^12 := by
  simpa only [Nat.cast_zero] using prefix_le_of_plan F P hP divisors row100 fee100
    (hF row100 fee100 fees100 valid100 density100)
    482 486 (selectedBlocks 242 1) caps expDen 0
    (selectedBlocks_checked 242 1) plan100
private def row101 : Row := ⟨33/8,207/16,6,23,1,false,0⟩
private def fee101 : FeeBounds := ⟨10118371367/10000000000,1643770047/100000000000000,130888981/100000000000000⟩
private theorem valid101 : RunTwoTwentyThreeRows.validBlocks row101 = true := by decide +kernel
private theorem density101 : blockDensity (RunTwoTwentyThreeRows.tailBlock row101.k row101.m) < 1 := by decide +kernel
private theorem plan101 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row101 fee101 486 494
    (selectedBlocks 243 2) caps 4196044801 = true := by decide +kernel
private theorem fees101 : RunTwoTwentyThreeRows.FeesValid endpoint row101 fee101 := by
  have h := plan101
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group101 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 494 ≤ prefixCost F P 486 + (4196044801:ℝ)/10^12 := by
  exact prefix_le_of_plan F P hP divisors row101 fee101
    (hF row101 fee101 fees101 valid101 density101)
    486 494 (selectedBlocks 243 2) caps expDen 4196044801
    (selectedBlocks_checked 243 2) plan101
private def row102 : Row := ⟨33/8,207/16,1,1,1,false,0⟩
private def fee102 : FeeBounds := ⟨1554480371/500000000,1/100000000000000,60159/100000000000000⟩
private theorem valid102 : RunTwoTwentyThreeRows.validBlocks row102 = true := by decide +kernel
private theorem density102 : blockDensity (RunTwoTwentyThreeRows.tailBlock row102.k row102.m) < 1 := by decide +kernel
private theorem plan102 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row102 fee102 494 498
    (selectedBlocks 245 1) caps 0 = true := by decide +kernel
private theorem fees102 : RunTwoTwentyThreeRows.FeesValid endpoint row102 fee102 := by
  have h := plan102
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group102 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 498 ≤ prefixCost F P 494 + (0:ℝ)/10^12 := by
  simpa only [Nat.cast_zero] using prefix_le_of_plan F P hP divisors row102 fee102
    (hF row102 fee102 fees102 valid102 density102)
    494 498 (selectedBlocks 245 1) caps expDen 0
    (selectedBlocks_checked 245 1) plan102
private def row103 : Row := ⟨33/8,207/16,6,23,1,false,0⟩
private def fee103 : FeeBounds := ⟨10118371367/10000000000,1643770047/100000000000000,130888981/100000000000000⟩
private theorem valid103 : RunTwoTwentyThreeRows.validBlocks row103 = true := by decide +kernel
private theorem density103 : blockDensity (RunTwoTwentyThreeRows.tailBlock row103.k row103.m) < 1 := by decide +kernel
private theorem plan103 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row103 fee103 498 512
    (selectedBlocks 246 3) caps 6112988979 = true := by decide +kernel
private theorem fees103 : RunTwoTwentyThreeRows.FeesValid endpoint row103 fee103 := by
  have h := plan103
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group103 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 512 ≤ prefixCost F P 498 + (6112988979:ℝ)/10^12 := by
  exact prefix_le_of_plan F P hP divisors row103 fee103
    (hF row103 fee103 fees103 valid103 density103)
    498 512 (selectedBlocks 246 3) caps expDen 6112988979
    (selectedBlocks_checked 246 3) plan103
private def row104 : Row := ⟨33/8,207/16,1,1,1,false,0⟩
private def fee104 : FeeBounds := ⟨1554480371/500000000,1/100000000000000,60159/100000000000000⟩
private theorem valid104 : RunTwoTwentyThreeRows.validBlocks row104 = true := by decide +kernel
private theorem density104 : blockDensity (RunTwoTwentyThreeRows.tailBlock row104.k row104.m) < 1 := by decide +kernel
private theorem plan104 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row104 fee104 512 517
    (selectedBlocks 249 1) caps 0 = true := by decide +kernel
private theorem fees104 : RunTwoTwentyThreeRows.FeesValid endpoint row104 fee104 := by
  have h := plan104
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group104 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 517 ≤ prefixCost F P 512 + (0:ℝ)/10^12 := by
  simpa only [Nat.cast_zero] using prefix_le_of_plan F P hP divisors row104 fee104
    (hF row104 fee104 fees104 valid104 density104)
    512 517 (selectedBlocks 249 1) caps expDen 0
    (selectedBlocks_checked 249 1) plan104
private def row105 : Row := ⟨33/8,207/16,6,23,1,false,0⟩
private def fee105 : FeeBounds := ⟨10118371367/10000000000,1643770047/100000000000000,130888981/100000000000000⟩
private theorem valid105 : RunTwoTwentyThreeRows.validBlocks row105 = true := by decide +kernel
private theorem density105 : blockDensity (RunTwoTwentyThreeRows.tailBlock row105.k row105.m) < 1 := by decide +kernel
private theorem plan105 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row105 fee105 517 527
    (selectedBlocks 250 2) caps 3933495045 = true := by decide +kernel
private theorem fees105 : RunTwoTwentyThreeRows.FeesValid endpoint row105 fee105 := by
  have h := plan105
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group105 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 527 ≤ prefixCost F P 517 + (3933495045:ℝ)/10^12 := by
  exact prefix_le_of_plan F P hP divisors row105 fee105
    (hF row105 fee105 fees105 valid105 density105)
    517 527 (selectedBlocks 250 2) caps expDen 3933495045
    (selectedBlocks_checked 250 2) plan105
private def row106 : Row := ⟨33/8,207/16,1,1,1,false,0⟩
private def fee106 : FeeBounds := ⟨1554480371/500000000,1/100000000000000,60159/100000000000000⟩
private theorem valid106 : RunTwoTwentyThreeRows.validBlocks row106 = true := by decide +kernel
private theorem density106 : blockDensity (RunTwoTwentyThreeRows.tailBlock row106.k row106.m) < 1 := by decide +kernel
private theorem plan106 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row106 fee106 527 537
    (selectedBlocks 252 2) caps 0 = true := by decide +kernel
private theorem fees106 : RunTwoTwentyThreeRows.FeesValid endpoint row106 fee106 := by
  have h := plan106
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group106 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 537 ≤ prefixCost F P 527 + (0:ℝ)/10^12 := by
  simpa only [Nat.cast_zero] using prefix_le_of_plan F P hP divisors row106 fee106
    (hF row106 fee106 fees106 valid106 density106)
    527 537 (selectedBlocks 252 2) caps expDen 0
    (selectedBlocks_checked 252 2) plan106
private def row107 : Row := ⟨33/8,207/16,6,23,1,false,0⟩
private def fee107 : FeeBounds := ⟨10118371367/10000000000,1643770047/100000000000000,130888981/100000000000000⟩
private theorem valid107 : RunTwoTwentyThreeRows.validBlocks row107 = true := by decide +kernel
private theorem density107 : blockDensity (RunTwoTwentyThreeRows.tailBlock row107.k row107.m) < 1 := by decide +kernel
private theorem plan107 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row107 fee107 537 542
    (selectedBlocks 254 1) caps 1898449988 = true := by decide +kernel
private theorem fees107 : RunTwoTwentyThreeRows.FeesValid endpoint row107 fee107 := by
  have h := plan107
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group107 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 542 ≤ prefixCost F P 537 + (1898449988:ℝ)/10^12 := by
  exact prefix_le_of_plan F P hP divisors row107 fee107
    (hF row107 fee107 fees107 valid107 density107)
    537 542 (selectedBlocks 254 1) caps expDen 1898449988
    (selectedBlocks_checked 254 1) plan107
theorem chunk08 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 542 ≤ prefixCost F P 450 + (27160248193:ℝ)/10^12 := by
  have h96 := group96 F P hP hF
  have h97 := group97 F P hP hF
  have h98 := group98 F P hP hF
  have h99 := group99 F P hP hF
  have h100 := group100 F P hP hF
  have h101 := group101 F P hP hF
  have h102 := group102 F P hP hF
  have h103 := group103 F P hP hF
  have h104 := group104 F P hP hF
  have h105 := group105 F P hP hF
  have h106 := group106 F P hP hF
  have h107 := group107 F P hP hF
  linarith only [h96, h97, h98, h99, h100, h101, h102, h103, h104, h105, h106, h107]

end
end Section4Integration.RunTwoTwentyThreeFiniteCell024
