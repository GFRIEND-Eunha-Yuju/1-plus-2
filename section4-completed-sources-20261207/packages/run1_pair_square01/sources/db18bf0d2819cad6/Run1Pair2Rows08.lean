import Section4Integration.Run1Pair2CandidateParams
namespace Section4Integration.Run1Pair2Rows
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
  [(294517933039,2245134283,68766657), (377267964856,4547216772,60276339), (319349708509,4713935313,48865295), (411898536917,2653977498,96089159), (297318851698,2346226175,67777408), (382107201823,4767574283,59580439), (326312525088,4986153931,48691619), (417563705463,2947770329,97761161), (305237887425,2639057040,69654555), (420978306758,3132859259,95134478), (310212751340,2827350054,68229948), (422606006875,3222730143,93946656), (312629037442,2919819619,67596337), (425734184535,3397826688,91781694), (317341932551,3101900952,66459835), (430175473608,3650504803,88969466), (324160435221,3369023540,65021954), (434390336610,3893274434,86569607), (330733161576,3630348861,63833010)]
theorem checked08 : List.Forall₂ (RowCertificate 2 aOffset aSlope bUpper) rows08 certificates08 := by
  decide +kernel

theorem cap08 : (certificates08.map (fun c => rootValue c.2.2)).sum =
    (1405005617 : ℚ) / 10^6 := by
  decide +kernel
end Section4Integration.Run1Pair2Rows
