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
private def row168 : Row := ⟨33/8,207/16,2,9,1,false,0⟩
private def fee168 : FeeBounds := ⟨3346433389/2500000000,2542851/25000000000000,245939/12500000000000⟩
private theorem valid168 : RunTwoTwentyThreeRows.validBlocks row168 = true := by decide +kernel
private theorem density168 : blockDensity (RunTwoTwentyThreeRows.tailBlock row168.k row168.m) < 1 := by decide +kernel
private theorem plan168 : RunTwoTwentyThreeBlockChoice.planCheck endpoint expDen row168 fee168 317785 416246
    (selectedBlocks 910 28) caps 30891902593 = true := by decide +kernel
private theorem fees168 : RunTwoTwentyThreeRows.FeesValid endpoint row168 fee168 := by
  have h := plan168
  simp only [RunTwoTwentyThreeBlockChoice.planCheck, Bool.and_eq_true] at h
  exact RunTwoTwentyThreeDirectedBounds.fees_sound h.1.1.1
private theorem group168 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 416246 ≤ prefixCost F P 317785 + (30891902593:ℝ)/10^12 := by
  exact prefix_le_of_plan F P hP divisors row168 fee168
    (hF row168 fee168 fees168 valid168 density168)
    317785 416246 (selectedBlocks 910 28) caps expDen 30891902593
    (selectedBlocks_checked 910 28) plan168
theorem chunk14 (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P) :
    prefixCost F P 416246 ≤ prefixCost F P 317785 + (30891902593:ℝ)/10^12 := by
  have h168 := group168 F P hP hF
  linarith only [h168]

end
end Section4Integration.RunTwoTwentyThreeFiniteCell024
