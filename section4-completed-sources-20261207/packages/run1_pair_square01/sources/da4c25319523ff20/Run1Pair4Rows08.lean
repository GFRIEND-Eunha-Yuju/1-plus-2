import Section4Integration.Run1Pair4CandidateParams
namespace Section4Integration.Run1Pair4Rows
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
  [(56288112330,2888432805,54865799), (68577426693,5563015254,45541213), (49020204083,4865390636,30899992), (83360668898,3616280174,81972196), (56507530109,3001651793,53744607), (68912240061,5786658757,44637595), (49463593107,5081605700,30389196), (83948524519,3989967945,82701484), (57082784665,3321977582,54265086), (84267661554,4222035822,80049999), (57417168622,3522297383,52563336), (84411482087,4333779259,78844240), (57573681423,3619149911,51792782), (84674313173,4549731134,76634318), (57869809046,3807075432,50386198), (85020537750,4857289896,73736491), (58281099811,4076480852,48553677), (85324705474,5148303081,71234772), (58663303674,4333366570,46983449)]
theorem checked08 : List.Forall₂ (RowCertificate 4 aOffset aSlope bUpper) rows08 certificates08 := by
  decide +kernel

theorem cap08 : (certificates08.map (fun c => rootValue c.2.2)).sum =
    (1109796430 : ℚ) / 10^6 := by
  decide +kernel
end Section4Integration.Run1Pair4Rows
