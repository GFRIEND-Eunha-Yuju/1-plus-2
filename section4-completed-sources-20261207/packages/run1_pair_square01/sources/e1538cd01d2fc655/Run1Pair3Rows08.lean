import Section4Integration.Run1Pair3CandidateParams
namespace Section4Integration.Run1Pair3Rows
open Section4Integration.Run1ConductorLiterals
open Section4Integration.Run1ConductorLiterals.Normalized
open Section4Integration.Run1QRestSquareRows (AveragedBounds rootValue actualRow actual_integral_le_rows)
open Section4Integration.Run1PairSquareRows
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000
def rows08 : List (List ℕ × ℤ) := Table66.chainsChunk08.zip Table66.backwardsChunk08
def certificates08 : List (ℕ × ℕ × ℕ) :=
  [(105149276295,2401420169,58831023), (130012203004,4694492014,49700131), (98470251638,4353297048,35940881), (153309077386,2959565127,85991751), (105727212439,2499557709,57742446), (130962872574,4895142198,48849476), (99841088782,4569048446,35530391), (154659579809,3271134785,87007528), (107304808383,2779402773,58633514), (155426553029,3465417327,84369885), (108262977618,2956086973,57000619), (155781114922,3559192398,83171512), (108721411149,3041982861,56264265), (156444574695,3740847763,80977243), (109605145076,3209532053,54925533), (157351127619,4000567800,78104901), (110865060718,3451771660,53193221), (158179699491,4247445103,75630719), (112065280175,3685004559,51721101)]
theorem checked08 : List.Forall₂ (RowCertificate 3 aOffset aSlope bUpper) rows08 certificates08 := by
  decide +kernel

theorem cap08 : (certificates08.map (fun c => rootValue c.2.2)).sum =
    (1193586140 : ℚ) / 10^6 := by
  decide +kernel
end Section4Integration.Run1Pair3Rows
