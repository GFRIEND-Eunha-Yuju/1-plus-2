import Section4Integration.Run2RScalarExpressions

/-! Kernel-checked outward rational bounds for original Run1 source index2, group 4.
The actual R carrier includes the full upper +4/5 ramp and closed-left fee. -/
namespace Section4Integration.Run2R4ScalarCertificates
open Section4Integration.Run2RScalarExpressions
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

def rDiagonalNumerator : ℤ := 107168709759
def rCompanionInteger : ℤ := 1012061
def rSpanInteger : ℤ := 19431138

theorem diagonal_chunk_0 : sumHi false (4:Fin 5) 0 32 ≤ (-17118601640117117516055) := by
  decide +kernel

theorem diagonal_chunk_32 : sumHi false (4:Fin 5) 32 32 ≤ (16840726472625450795584) := by
  decide +kernel

theorem diagonal_chunk_64 : sumHi false (4:Fin 5) 64 32 ≤ (16548714565149608973308) := by
  decide +kernel

theorem diagonal_chunk_96 : sumHi false (4:Fin 5) 96 32 ≤ (16267586412521970696213) := by
  decide +kernel

theorem diagonal_chunk_128 : sumHi false (4:Fin 5) 128 32 ≤ (15996701693159388460170) := by
  decide +kernel

theorem diagonal_chunk_160 : sumHi false (4:Fin 5) 160 32 ≤ (15735471638447934891130) := by
  decide +kernel

theorem diagonal_chunk_192 : sumHi false (4:Fin 5) 192 26 ≤ (42897884564259425866299) := by
  decide +kernel

theorem diagonal_suffix_160 : sumHi false (4:Fin 5) 160 58 ≤ (58633356202707360757429) := by
  exact sumHi_le_add false (4:Fin 5) 160 32 26 (15735471638447934891130) (42897884564259425866299) diagonal_chunk_160 diagonal_chunk_192

theorem diagonal_suffix_128 : sumHi false (4:Fin 5) 128 90 ≤ (74630057895866749217599) := by
  exact sumHi_le_add false (4:Fin 5) 128 32 58 (15996701693159388460170) (58633356202707360757429) diagonal_chunk_128 diagonal_suffix_160

theorem diagonal_suffix_96 : sumHi false (4:Fin 5) 96 122 ≤ (90897644308388719913812) := by
  exact sumHi_le_add false (4:Fin 5) 96 32 90 (16267586412521970696213) (74630057895866749217599) diagonal_chunk_96 diagonal_suffix_128

theorem diagonal_suffix_64 : sumHi false (4:Fin 5) 64 154 ≤ (107446358873538328887120) := by
  exact sumHi_le_add false (4:Fin 5) 64 32 122 (16548714565149608973308) (90897644308388719913812) diagonal_chunk_64 diagonal_suffix_96

theorem diagonal_suffix_32 : sumHi false (4:Fin 5) 32 186 ≤ (124287085346163779682704) := by
  exact sumHi_le_add false (4:Fin 5) 32 32 154 (16840726472625450795584) (107446358873538328887120) diagonal_chunk_32 diagonal_suffix_64

theorem diagonal_suffix_0 : sumHi false (4:Fin 5) 0 218 ≤ (107168483706046662166649) := by
  exact sumHi_le_add false (4:Fin 5) 0 32 186 (-17118601640117117516055) (124287085346163779682704) diagonal_chunk_0 diagonal_suffix_32

theorem diagonal_check : (totalGrid false (4:Fin 5)).hi ≤ rDiagonalNumerator * 10^12 := by
  apply totalGrid_le_of_parts false (4:Fin 5) (226052175336137249) (107168483706046662166649)
  · decide +kernel
  · exact diagonal_suffix_0
  · decide +kernel

theorem companion_chunk_0 : sumHi true (4:Fin 5) 0 32 ≤ (-207339107515301647630174078603) := by
  decide +kernel

theorem companion_chunk_32 : sumHi true (4:Fin 5) 32 32 ≤ (205093993110121123591218516820) := by
  decide +kernel

theorem companion_chunk_64 : sumHi true (4:Fin 5) 64 32 ≤ (212480805670799192280162586497) := by
  decide +kernel

theorem companion_chunk_96 : sumHi true (4:Fin 5) 96 32 ≤ (216623430756819452283737326238) := by
  decide +kernel

theorem companion_chunk_128 : sumHi true (4:Fin 5) 128 32 ≤ (216051720376371695883914075333) := by
  decide +kernel

theorem companion_chunk_160 : sumHi true (4:Fin 5) 160 32 ≤ (208830435186684873539960550450) := by
  decide +kernel

theorem companion_chunk_192 : sumHi true (4:Fin 5) 192 26 ≤ (160316214079279191813735675715) := by
  decide +kernel

theorem companion_suffix_160 : sumHi true (4:Fin 5) 160 58 ≤ (369146649265964065353696226165) := by
  exact sumHi_le_add true (4:Fin 5) 160 32 26 (208830435186684873539960550450) (160316214079279191813735675715) companion_chunk_160 companion_chunk_192

theorem companion_suffix_128 : sumHi true (4:Fin 5) 128 90 ≤ (585198369642335761237610301498) := by
  exact sumHi_le_add true (4:Fin 5) 128 32 58 (216051720376371695883914075333) (369146649265964065353696226165) companion_chunk_128 companion_suffix_160

theorem companion_suffix_96 : sumHi true (4:Fin 5) 96 122 ≤ (801821800399155213521347627736) := by
  exact sumHi_le_add true (4:Fin 5) 96 32 90 (216623430756819452283737326238) (585198369642335761237610301498) companion_chunk_96 companion_suffix_128

theorem companion_suffix_64 : sumHi true (4:Fin 5) 64 154 ≤ (1014302606069954405801510214233) := by
  exact sumHi_le_add true (4:Fin 5) 64 32 122 (212480805670799192280162586497) (801821800399155213521347627736) companion_chunk_64 companion_suffix_96

theorem companion_suffix_32 : sumHi true (4:Fin 5) 32 186 ≤ (1219396599180075529392728731053) := by
  exact sumHi_le_add true (4:Fin 5) 32 32 154 (205093993110121123591218516820) (1014302606069954405801510214233) companion_chunk_32 companion_suffix_64

theorem companion_suffix_0 : sumHi true (4:Fin 5) 0 218 ≤ (1012057491664773881762554652450) := by
  exact sumHi_le_add true (4:Fin 5) 0 32 186 (-207339107515301647630174078603) (1219396599180075529392728731053) companion_chunk_0 companion_suffix_32

theorem companion_check : (totalGrid true (4:Fin 5)).hi ≤ rCompanionInteger * 10^24 := by
  apply totalGrid_le_of_parts true (4:Fin 5) (2644330277811649173696004) (1012057491664773881762554652450)
  · decide +kernel
  · exact companion_suffix_0
  · decide +kernel

theorem span_check :
    (spanExpr (4:Fin 5)).grid.hi ≤ rSpanInteger * 10^24 := by
  decide +kernel

end Section4Integration.Run2R4ScalarCertificates
