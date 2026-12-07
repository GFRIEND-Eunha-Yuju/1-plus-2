import Section4Integration.Run1RScalarExpressions

/-! Kernel-checked outward rational bounds for original Run1 cell 1, group 3.
The actual R carrier includes the full upper +4/5 ramp and closed-left fee. -/
namespace Section4Integration.Run1R3ScalarCertificates
open Section4Integration.Run1RScalarExpressions
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

def rDiagonalNumerator : ℤ := 171947153183
def rCompanionInteger : ℤ := 4823027
def rSpanInteger : ℤ := 63800537

theorem diagonal_chunk_0 : sumHi false (3:Fin 5) 0 32 ≤ (-17175344633834319542475) := by
  decide +kernel

theorem diagonal_chunk_32 : sumHi false (3:Fin 5) 32 32 ≤ (16915510578355873381500) := by
  decide +kernel

theorem diagonal_chunk_64 : sumHi false (3:Fin 5) 64 32 ≤ (16620670944474691683128) := by
  decide +kernel

theorem diagonal_chunk_96 : sumHi false (3:Fin 5) 96 32 ≤ (16336884048893451248570) := by
  decide +kernel

theorem diagonal_chunk_128 : sumHi false (3:Fin 5) 128 32 ≤ (16063495569910843020641) := by
  decide +kernel

theorem diagonal_chunk_160 : sumHi false (3:Fin 5) 160 32 ≤ (15799904462105749651189) := by
  decide +kernel

theorem diagonal_chunk_192 : sumHi false (3:Fin 5) 192 32 ≤ (15545556660105003647163) := by
  decide +kernel

theorem diagonal_chunk_224 : sumHi false (3:Fin 5) 224 32 ≤ (15299940057939887502287) := by
  decide +kernel

theorem diagonal_chunk_256 : sumHi false (3:Fin 5) 256 32 ≤ (15062580366054572816100) := by
  decide +kernel

theorem diagonal_chunk_288 : sumHi false (3:Fin 5) 288 32 ≤ (14833037595514771932555) := by
  decide +kernel

theorem diagonal_chunk_320 : sumHi false (3:Fin 5) 320 32 ≤ (14610903009202672277906) := by
  decide +kernel

theorem diagonal_chunk_352 : sumHi false (3:Fin 5) 352 8 ≤ (32033773892041591612257) := by
  decide +kernel

theorem diagonal_suffix_320 : sumHi false (3:Fin 5) 320 40 ≤ (46644676901244263890163) := by
  exact sumHi_le_add false (3:Fin 5) 320 32 8 (14610903009202672277906) (32033773892041591612257) diagonal_chunk_320 diagonal_chunk_352

theorem diagonal_suffix_288 : sumHi false (3:Fin 5) 288 72 ≤ (61477714496759035822718) := by
  exact sumHi_le_add false (3:Fin 5) 288 32 40 (14833037595514771932555) (46644676901244263890163) diagonal_chunk_288 diagonal_suffix_320

theorem diagonal_suffix_256 : sumHi false (3:Fin 5) 256 104 ≤ (76540294862813608638818) := by
  exact sumHi_le_add false (3:Fin 5) 256 32 72 (15062580366054572816100) (61477714496759035822718) diagonal_chunk_256 diagonal_suffix_288

theorem diagonal_suffix_224 : sumHi false (3:Fin 5) 224 136 ≤ (91840234920753496141105) := by
  exact sumHi_le_add false (3:Fin 5) 224 32 104 (15299940057939887502287) (76540294862813608638818) diagonal_chunk_224 diagonal_suffix_256

theorem diagonal_suffix_192 : sumHi false (3:Fin 5) 192 168 ≤ (107385791580858499788268) := by
  exact sumHi_le_add false (3:Fin 5) 192 32 136 (15545556660105003647163) (91840234920753496141105) diagonal_chunk_192 diagonal_suffix_224

theorem diagonal_suffix_160 : sumHi false (3:Fin 5) 160 200 ≤ (123185696042964249439457) := by
  exact sumHi_le_add false (3:Fin 5) 160 32 168 (15799904462105749651189) (107385791580858499788268) diagonal_chunk_160 diagonal_suffix_192

theorem diagonal_suffix_128 : sumHi false (3:Fin 5) 128 232 ≤ (139249191612875092460098) := by
  exact sumHi_le_add false (3:Fin 5) 128 32 200 (16063495569910843020641) (123185696042964249439457) diagonal_chunk_128 diagonal_suffix_160

theorem diagonal_suffix_96 : sumHi false (3:Fin 5) 96 264 ≤ (155586075661768543708668) := by
  exact sumHi_le_add false (3:Fin 5) 96 32 232 (16336884048893451248570) (139249191612875092460098) diagonal_chunk_96 diagonal_suffix_128

theorem diagonal_suffix_64 : sumHi false (3:Fin 5) 64 296 ≤ (172206746606243235391796) := by
  exact sumHi_le_add false (3:Fin 5) 64 32 264 (16620670944474691683128) (155586075661768543708668) diagonal_chunk_64 diagonal_suffix_96

theorem diagonal_suffix_32 : sumHi false (3:Fin 5) 32 328 ≤ (189122257184599108773296) := by
  exact sumHi_le_add false (3:Fin 5) 32 32 296 (16915510578355873381500) (172206746606243235391796) diagonal_chunk_32 diagonal_suffix_64

theorem diagonal_suffix_0 : sumHi false (3:Fin 5) 0 360 ≤ (171946912550764789230821) := by
  exact sumHi_le_add false (3:Fin 5) 0 32 328 (-17175344633834319542475) (189122257184599108773296) diagonal_chunk_0 diagonal_suffix_32

theorem diagonal_check : (totalGrid false (3:Fin 5)).hi ≤ rDiagonalNumerator * 10^12 := by
  apply totalGrid_le_of_parts false (3:Fin 5) (240631288071646509) (171946912550764789230821)
  · decide +kernel
  · exact diagonal_suffix_0
  · decide +kernel

theorem companion_chunk_0 : sumHi true (3:Fin 5) 0 32 ≤ (-489940934698353958842413021223) := by
  decide +kernel

theorem companion_chunk_32 : sumHi true (3:Fin 5) 32 32 ≤ (411986011646985494874445485279) := by
  decide +kernel

theorem companion_chunk_64 : sumHi true (3:Fin 5) 64 32 ≤ (443711700553027069441935417399) := by
  decide +kernel

theorem companion_chunk_96 : sumHi true (3:Fin 5) 96 32 ≤ (475283811134960587977842142024) := by
  decide +kernel

theorem companion_chunk_128 : sumHi true (3:Fin 5) 128 32 ≤ (505663439034676216374050417983) := by
  decide +kernel

theorem companion_chunk_160 : sumHi true (3:Fin 5) 160 32 ≤ (533415366520011441432007430056) := by
  decide +kernel

theorem companion_chunk_192 : sumHi true (3:Fin 5) 192 32 ≤ (556587382941148216666913856482) := by
  decide +kernel

theorem companion_chunk_224 : sumHi true (3:Fin 5) 224 32 ≤ (572555394826038149906376073673) := by
  decide +kernel

theorem companion_chunk_256 : sumHi true (3:Fin 5) 256 32 ≤ (577824873718256987709935079338) := by
  decide +kernel

theorem companion_chunk_288 : sumHi true (3:Fin 5) 288 32 ≤ (567776606933431032197675250828) := by
  decide +kernel

theorem companion_chunk_320 : sumHi true (3:Fin 5) 320 32 ≤ (536341429207419685217284853047) := by
  decide +kernel

theorem companion_chunk_352 : sumHi true (3:Fin 5) 352 8 ≤ (131815518659321693999999477777) := by
  decide +kernel

theorem companion_suffix_320 : sumHi true (3:Fin 5) 320 40 ≤ (668156947866741379217284330824) := by
  exact sumHi_le_add true (3:Fin 5) 320 32 8 (536341429207419685217284853047) (131815518659321693999999477777) companion_chunk_320 companion_chunk_352

theorem companion_suffix_288 : sumHi true (3:Fin 5) 288 72 ≤ (1235933554800172411414959581652) := by
  exact sumHi_le_add true (3:Fin 5) 288 32 40 (567776606933431032197675250828) (668156947866741379217284330824) companion_chunk_288 companion_suffix_320

theorem companion_suffix_256 : sumHi true (3:Fin 5) 256 104 ≤ (1813758428518429399124894660990) := by
  exact sumHi_le_add true (3:Fin 5) 256 32 72 (577824873718256987709935079338) (1235933554800172411414959581652) companion_chunk_256 companion_suffix_288

theorem companion_suffix_224 : sumHi true (3:Fin 5) 224 136 ≤ (2386313823344467549031270734663) := by
  exact sumHi_le_add true (3:Fin 5) 224 32 104 (572555394826038149906376073673) (1813758428518429399124894660990) companion_chunk_224 companion_suffix_256

theorem companion_suffix_192 : sumHi true (3:Fin 5) 192 168 ≤ (2942901206285615765698184591145) := by
  exact sumHi_le_add true (3:Fin 5) 192 32 136 (556587382941148216666913856482) (2386313823344467549031270734663) companion_chunk_192 companion_suffix_224

theorem companion_suffix_160 : sumHi true (3:Fin 5) 160 200 ≤ (3476316572805627207130192021201) := by
  exact sumHi_le_add true (3:Fin 5) 160 32 168 (533415366520011441432007430056) (2942901206285615765698184591145) companion_chunk_160 companion_suffix_192

theorem companion_suffix_128 : sumHi true (3:Fin 5) 128 232 ≤ (3981980011840303423504242439184) := by
  exact sumHi_le_add true (3:Fin 5) 128 32 200 (505663439034676216374050417983) (3476316572805627207130192021201) companion_chunk_128 companion_suffix_160

theorem companion_suffix_96 : sumHi true (3:Fin 5) 96 264 ≤ (4457263822975264011482084581208) := by
  exact sumHi_le_add true (3:Fin 5) 96 32 232 (475283811134960587977842142024) (3981980011840303423504242439184) companion_chunk_96 companion_suffix_128

theorem companion_suffix_64 : sumHi true (3:Fin 5) 64 296 ≤ (4900975523528291080924019998607) := by
  exact sumHi_le_add true (3:Fin 5) 64 32 264 (443711700553027069441935417399) (4457263822975264011482084581208) companion_chunk_64 companion_suffix_96

theorem companion_suffix_32 : sumHi true (3:Fin 5) 32 328 ≤ (5312961535175276575798465483886) := by
  exact sumHi_le_add true (3:Fin 5) 32 32 296 (411986011646985494874445485279) (4900975523528291080924019998607) companion_chunk_32 companion_suffix_64

theorem companion_suffix_0 : sumHi true (3:Fin 5) 0 360 ≤ (4823020600476922616956052462663) := by
  exact sumHi_le_add true (3:Fin 5) 0 32 328 (-489940934698353958842413021223) (5312961535175276575798465483886) companion_chunk_0 companion_suffix_32

theorem companion_check : (totalGrid true (3:Fin 5)).hi ≤ rCompanionInteger * 10^24 := by
  apply totalGrid_le_of_parts true (3:Fin 5) (6087621481089907132019096) (4823020600476922616956052462663)
  · decide +kernel
  · exact companion_suffix_0
  · decide +kernel

theorem span_check :
    (spanExpr (3:Fin 5)).grid.hi ≤ rSpanInteger * 10^24 := by
  decide +kernel

end Section4Integration.Run1R3ScalarCertificates
