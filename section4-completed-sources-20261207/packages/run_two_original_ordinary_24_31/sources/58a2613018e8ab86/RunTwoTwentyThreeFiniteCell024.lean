import Section4Integration.RunTwoTwentyThreeFiniteCell024Data
import Section4Integration.RunTwoTwentyThreeFiniteCell024Chunk00
import Section4Integration.RunTwoTwentyThreeFiniteCell024Chunk01
import Section4Integration.RunTwoTwentyThreeFiniteCell024Chunk02
import Section4Integration.RunTwoTwentyThreeFiniteCell024Chunk03
import Section4Integration.RunTwoTwentyThreeFiniteCell024Chunk04
import Section4Integration.RunTwoTwentyThreeFiniteCell024Chunk05
import Section4Integration.RunTwoTwentyThreeFiniteCell024Chunk06
import Section4Integration.RunTwoTwentyThreeFiniteCell024Chunk07
import Section4Integration.RunTwoTwentyThreeFiniteCell024Chunk08
import Section4Integration.RunTwoTwentyThreeFiniteCell024Chunk09
import Section4Integration.RunTwoTwentyThreeFiniteCell024Chunk10
import Section4Integration.RunTwoTwentyThreeFiniteCell024Chunk11
import Section4Integration.RunTwoTwentyThreeFiniteCell024Chunk12
import Section4Integration.RunTwoTwentyThreeFiniteCell024Chunk13
import Section4Integration.RunTwoTwentyThreeFiniteCell024Chunk14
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
theorem finite_sum_le (F : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 89 < q) (hF : RowBound F P)
    (hstop : ∀ q ∈ P, q < 416246) :
    (∑ q ∈ P, F q) ≤ (1147705422845:ℝ)/10^12 := by
  have hl := prefix_eq_zero F P 62 (fun q hq => by have := (hP q hq).2; omega)
  have hu := prefix_eq_sum F P 416246 hstop
  have h0 := chunk00 F P hP hF
  have h1 := chunk01 F P hP hF
  have h2 := chunk02 F P hP hF
  have h3 := chunk03 F P hP hF
  have h4 := chunk04 F P hP hF
  have h5 := chunk05 F P hP hF
  have h6 := chunk06 F P hP hF
  have h7 := chunk07 F P hP hF
  have h8 := chunk08 F P hP hF
  have h9 := chunk09 F P hP hF
  have h10 := chunk10 F P hP hF
  have h11 := chunk11 F P hP hF
  have h12 := chunk12 F P hP hF
  have h13 := chunk13 F P hP hF
  have h14 := chunk14 F P hP hF
  linarith only [hl, hu, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14]

end
end Section4Integration.RunTwoTwentyThreeFiniteCell024
