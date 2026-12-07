import Section4Integration.Run5NextCharacterRows
namespace Section4Integration.Run5NextRowData
open Run5NextConductorLiterals Run5NextConductorLiterals.Normalized
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
def rows00 : List (List ℕ × ℤ) := Table66.chainsChunk00.zip Table66.backwardsChunk00
def rows01 : List (List ℕ × ℤ) := Table66.chainsChunk01.zip Table66.backwardsChunk01
def rows02 : List (List ℕ × ℤ) := Table66.chainsChunk02.zip Table66.backwardsChunk02
def rows03 : List (List ℕ × ℤ) := Table66.chainsChunk03.zip Table66.backwardsChunk03
def rows04 : List (List ℕ × ℤ) := Table66.chainsChunk04.zip Table66.backwardsChunk04
def rows05 : List (List ℕ × ℤ) := Table66.chainsChunk05.zip Table66.backwardsChunk05
def rows06 : List (List ℕ × ℤ) := Table66.chainsChunk06.zip Table66.backwardsChunk06
def rows07 : List (List ℕ × ℤ) := Table66.chainsChunk07.zip Table66.backwardsChunk07
def rows08 : List (List ℕ × ℤ) := Table66.chainsChunk08.zip Table66.backwardsChunk08
theorem rows_eq_chunks (j : Fin 5) : rows j = rows00 ++ rows01 ++ rows02 ++ rows03 ++ rows04 ++ rows05 ++ rows06 ++ rows07 ++ rows08 := by
  rfl
end Section4Integration.Run5NextRowData
