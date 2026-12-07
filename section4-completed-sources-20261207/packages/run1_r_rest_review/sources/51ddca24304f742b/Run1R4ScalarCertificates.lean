import Section4Integration.Run1RScalarExpressions

/-! Kernel-checked outward rational bounds for original Run1 cell 1, group 4.
The actual R carrier includes the full upper +4/5 ramp and closed-left fee. -/
namespace Section4Integration.Run1R4ScalarCertificates
open Section4Integration.Run1RScalarExpressions
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

def rDiagonalNumerator : ℤ := 107631034548
def rCompanionInteger : ℤ := 954937
def rSpanInteger : ℤ := 18253865

theorem diagonal_chunk_0 : sumHi false (4:Fin 5) 0 32 ≤ (-17175344633834319542475) := by
  decide +kernel

theorem diagonal_chunk_32 : sumHi false (4:Fin 5) 32 32 ≤ (16915510578355873381500) := by
  decide +kernel

theorem diagonal_chunk_64 : sumHi false (4:Fin 5) 64 32 ≤ (16620670944474691683128) := by
  decide +kernel

theorem diagonal_chunk_96 : sumHi false (4:Fin 5) 96 32 ≤ (16336884048893451248570) := by
  decide +kernel

theorem diagonal_chunk_128 : sumHi false (4:Fin 5) 128 32 ≤ (16063495569910843020641) := by
  decide +kernel

theorem diagonal_chunk_160 : sumHi false (4:Fin 5) 160 32 ≤ (15799904462105749651189) := by
  decide +kernel

theorem diagonal_chunk_192 : sumHi false (4:Fin 5) 192 26 ≤ (43069672946461575865006) := by
  decide +kernel

theorem diagonal_suffix_160 : sumHi false (4:Fin 5) 160 58 ≤ (58869577408567325516195) := by
  exact sumHi_le_add false (4:Fin 5) 160 32 26 (15799904462105749651189) (43069672946461575865006) diagonal_chunk_160 diagonal_chunk_192

theorem diagonal_suffix_128 : sumHi false (4:Fin 5) 128 90 ≤ (74933072978478168536836) := by
  exact sumHi_le_add false (4:Fin 5) 128 32 58 (16063495569910843020641) (58869577408567325516195) diagonal_chunk_128 diagonal_suffix_160

theorem diagonal_suffix_96 : sumHi false (4:Fin 5) 96 122 ≤ (91269957027371619785406) := by
  exact sumHi_le_add false (4:Fin 5) 96 32 90 (16336884048893451248570) (74933072978478168536836) diagonal_chunk_96 diagonal_suffix_128

theorem diagonal_suffix_64 : sumHi false (4:Fin 5) 64 154 ≤ (107890627971846311468534) := by
  exact sumHi_le_add false (4:Fin 5) 64 32 122 (16620670944474691683128) (91269957027371619785406) diagonal_chunk_64 diagonal_suffix_96

theorem diagonal_suffix_32 : sumHi false (4:Fin 5) 32 186 ≤ (124806138550202184850034) := by
  exact sumHi_le_add false (4:Fin 5) 32 32 154 (16915510578355873381500) (107890627971846311468534) diagonal_chunk_32 diagonal_suffix_64

theorem diagonal_suffix_0 : sumHi false (4:Fin 5) 0 218 ≤ (107630793916367865307559) := by
  exact sumHi_le_add false (4:Fin 5) 0 32 186 (-17175344633834319542475) (124806138550202184850034) diagonal_chunk_0 diagonal_suffix_32

theorem diagonal_check : (totalGrid false (4:Fin 5)).hi ≤ rDiagonalNumerator * 10^12 := by
  apply totalGrid_le_of_parts false (4:Fin 5) (240631288071646509) (107630793916367865307559)
  · decide +kernel
  · exact diagonal_suffix_0
  · decide +kernel

theorem companion_chunk_0 : sumHi true (4:Fin 5) 0 32 ≤ (-195430352352561021833253095159) := by
  decide +kernel

theorem companion_chunk_32 : sumHi true (4:Fin 5) 32 32 ≤ (193523460301801823260471197755) := by
  decide +kernel

theorem companion_chunk_64 : sumHi true (4:Fin 5) 64 32 ≤ (200475099346642399438990897969) := by
  decide +kernel

theorem companion_chunk_96 : sumHi true (4:Fin 5) 96 32 ≤ (204365718313160102455273738454) := by
  decide +kernel

theorem companion_chunk_128 : sumHi true (4:Fin 5) 128 32 ≤ (203809270266394836321453405961) := by
  decide +kernel

theorem companion_chunk_160 : sumHi true (4:Fin 5) 160 32 ≤ (196981387392224884150620579305) := by
  decide +kernel

theorem companion_chunk_192 : sumHi true (4:Fin 5) 192 26 ≤ (151209252897389279631538238771) := by
  decide +kernel

theorem companion_suffix_160 : sumHi true (4:Fin 5) 160 58 ≤ (348190640289614163782158818076) := by
  exact sumHi_le_add true (4:Fin 5) 160 32 26 (196981387392224884150620579305) (151209252897389279631538238771) companion_chunk_160 companion_chunk_192

theorem companion_suffix_128 : sumHi true (4:Fin 5) 128 90 ≤ (551999910556009000103612224037) := by
  exact sumHi_le_add true (4:Fin 5) 128 32 58 (203809270266394836321453405961) (348190640289614163782158818076) companion_chunk_128 companion_suffix_160

theorem companion_suffix_96 : sumHi true (4:Fin 5) 96 122 ≤ (756365628869169102558885962491) := by
  exact sumHi_le_add true (4:Fin 5) 96 32 90 (204365718313160102455273738454) (551999910556009000103612224037) companion_chunk_96 companion_suffix_128

theorem companion_suffix_64 : sumHi true (4:Fin 5) 64 154 ≤ (956840728215811501997876860460) := by
  exact sumHi_le_add true (4:Fin 5) 64 32 122 (200475099346642399438990897969) (756365628869169102558885962491) companion_chunk_64 companion_suffix_96

theorem companion_suffix_32 : sumHi true (4:Fin 5) 32 186 ≤ (1150364188517613325258348058215) := by
  exact sumHi_le_add true (4:Fin 5) 32 32 154 (193523460301801823260471197755) (956840728215811501997876860460) companion_chunk_32 companion_suffix_64

theorem companion_suffix_0 : sumHi true (4:Fin 5) 0 218 ≤ (954933836165052303425094963056) := by
  exact sumHi_le_add true (4:Fin 5) 0 32 186 (-195430352352561021833253095159) (1150364188517613325258348058215) companion_chunk_0 companion_suffix_32

theorem companion_check : (totalGrid true (4:Fin 5)).hi ≤ rCompanionInteger * 10^24 := by
  apply totalGrid_le_of_parts true (4:Fin 5) (2644330277811649173696004) (954933836165052303425094963056)
  · decide +kernel
  · exact companion_suffix_0
  · decide +kernel

theorem span_check :
    (spanExpr (4:Fin 5)).grid.hi ≤ rSpanInteger * 10^24 := by
  decide +kernel

end Section4Integration.Run1R4ScalarCertificates
