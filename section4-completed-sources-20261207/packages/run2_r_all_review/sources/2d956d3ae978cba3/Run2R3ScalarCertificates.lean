import Section4Integration.Run2RScalarExpressions

/-! Kernel-checked outward rational bounds for original Run1 source index2, group 3.
The actual R carrier includes the full upper +4/5 ramp and closed-left fee. -/
namespace Section4Integration.Run2R3ScalarCertificates
open Section4Integration.Run2RScalarExpressions
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

def rDiagonalNumerator : ℤ := 171247689630
def rCompanionInteger : ℤ := 5113126
def rSpanInteger : ℤ := 67915318

theorem diagonal_chunk_0 : sumHi false (3:Fin 5) 0 32 ≤ (-17118601640117117516055) := by
  decide +kernel

theorem diagonal_chunk_32 : sumHi false (3:Fin 5) 32 32 ≤ (16840726472625450795584) := by
  decide +kernel

theorem diagonal_chunk_64 : sumHi false (3:Fin 5) 64 32 ≤ (16548714565149608973308) := by
  decide +kernel

theorem diagonal_chunk_96 : sumHi false (3:Fin 5) 96 32 ≤ (16267586412521970696213) := by
  decide +kernel

theorem diagonal_chunk_128 : sumHi false (3:Fin 5) 128 32 ≤ (15996701693159388460170) := by
  decide +kernel

theorem diagonal_chunk_160 : sumHi false (3:Fin 5) 160 32 ≤ (15735471638447934891130) := by
  decide +kernel

theorem diagonal_chunk_192 : sumHi false (3:Fin 5) 192 32 ≤ (15483353103858652033435) := by
  decide +kernel

theorem diagonal_chunk_224 : sumHi false (3:Fin 5) 224 32 ≤ (15239843798001708509964) := by
  decide +kernel

theorem diagonal_chunk_256 : sumHi false (3:Fin 5) 256 32 ≤ (15004478315623948913573) := by
  decide +kernel

theorem diagonal_chunk_288 : sumHi false (3:Fin 5) 288 32 ≤ (14776824750952562144078) := by
  decide +kernel

theorem diagonal_chunk_320 : sumHi false (3:Fin 5) 320 32 ≤ (14556481747644339161649) := by
  decide +kernel

theorem diagonal_chunk_352 : sumHi false (3:Fin 5) 352 8 ≤ (31915882719271457186797) := by
  decide +kernel

theorem diagonal_suffix_320 : sumHi false (3:Fin 5) 320 40 ≤ (46472364466915796348446) := by
  exact sumHi_le_add false (3:Fin 5) 320 32 8 (14556481747644339161649) (31915882719271457186797) diagonal_chunk_320 diagonal_chunk_352

theorem diagonal_suffix_288 : sumHi false (3:Fin 5) 288 72 ≤ (61249189217868358492524) := by
  exact sumHi_le_add false (3:Fin 5) 288 32 40 (14776824750952562144078) (46472364466915796348446) diagonal_chunk_288 diagonal_suffix_320

theorem diagonal_suffix_256 : sumHi false (3:Fin 5) 256 104 ≤ (76253667533492307406097) := by
  exact sumHi_le_add false (3:Fin 5) 256 32 72 (15004478315623948913573) (61249189217868358492524) diagonal_chunk_256 diagonal_suffix_288

theorem diagonal_suffix_224 : sumHi false (3:Fin 5) 224 136 ≤ (91493511331494015916061) := by
  exact sumHi_le_add false (3:Fin 5) 224 32 104 (15239843798001708509964) (76253667533492307406097) diagonal_chunk_224 diagonal_suffix_256

theorem diagonal_suffix_192 : sumHi false (3:Fin 5) 192 168 ≤ (106976864435352667949496) := by
  exact sumHi_le_add false (3:Fin 5) 192 32 136 (15483353103858652033435) (91493511331494015916061) diagonal_chunk_192 diagonal_suffix_224

theorem diagonal_suffix_160 : sumHi false (3:Fin 5) 160 200 ≤ (122712336073800602840626) := by
  exact sumHi_le_add false (3:Fin 5) 160 32 168 (15735471638447934891130) (106976864435352667949496) diagonal_chunk_160 diagonal_suffix_192

theorem diagonal_suffix_128 : sumHi false (3:Fin 5) 128 232 ≤ (138709037766959991300796) := by
  exact sumHi_le_add false (3:Fin 5) 128 32 200 (15996701693159388460170) (122712336073800602840626) diagonal_chunk_128 diagonal_suffix_160

theorem diagonal_suffix_96 : sumHi false (3:Fin 5) 96 264 ≤ (154976624179481961997009) := by
  exact sumHi_le_add false (3:Fin 5) 96 32 232 (16267586412521970696213) (138709037766959991300796) diagonal_chunk_96 diagonal_suffix_128

theorem diagonal_suffix_64 : sumHi false (3:Fin 5) 64 296 ≤ (171525338744631570970317) := by
  exact sumHi_le_add false (3:Fin 5) 64 32 264 (16548714565149608973308) (154976624179481961997009) diagonal_chunk_64 diagonal_suffix_96

theorem diagonal_suffix_32 : sumHi false (3:Fin 5) 32 328 ≤ (188366065217257021765901) := by
  exact sumHi_le_add false (3:Fin 5) 32 32 296 (16840726472625450795584) (171525338744631570970317) diagonal_chunk_32 diagonal_suffix_64

theorem diagonal_suffix_0 : sumHi false (3:Fin 5) 0 360 ≤ (171247463577139904249846) := by
  exact sumHi_le_add false (3:Fin 5) 0 32 328 (-17118601640117117516055) (188366065217257021765901) diagonal_chunk_0 diagonal_suffix_32

theorem diagonal_check : (totalGrid false (3:Fin 5)).hi ≤ rDiagonalNumerator * 10^12 := by
  apply totalGrid_le_of_parts false (3:Fin 5) (226052175336137249) (171247463577139904249846)
  · decide +kernel
  · exact diagonal_suffix_0
  · decide +kernel

theorem companion_chunk_0 : sumHi true (3:Fin 5) 0 32 ≤ (-519745357376266655912481349499) := by
  decide +kernel

theorem companion_chunk_32 : sumHi true (3:Fin 5) 32 32 ≤ (436618273787474403317387525071) := by
  decide +kernel

theorem companion_chunk_64 : sumHi true (3:Fin 5) 64 32 ≤ (470284093453212127311414486481) := by
  decide +kernel

theorem companion_chunk_96 : sumHi true (3:Fin 5) 96 32 ≤ (503791202736650087473886569015) := by
  decide +kernel

theorem companion_chunk_128 : sumHi true (3:Fin 5) 128 32 ≤ (536037989457234162974802971274) := by
  decide +kernel

theorem companion_chunk_160 : sumHi true (3:Fin 5) 160 32 ≤ (565502352443453364604768512028) := by
  decide +kernel

theorem companion_chunk_192 : sumHi true (3:Fin 5) 192 32 ≤ (590113628741676980695824381323) := by
  decide +kernel

theorem companion_chunk_224 : sumHi true (3:Fin 5) 224 32 ≤ (607088205662952876176239130409) := by
  decide +kernel

theorem companion_chunk_256 : sumHi true (3:Fin 5) 256 32 ≤ (612718783133346608393002352913) := by
  decide +kernel

theorem companion_chunk_288 : sumHi true (3:Fin 5) 288 32 ≤ (602104509139932620542408535168) := by
  decide +kernel

theorem companion_chunk_320 : sumHi true (3:Fin 5) 320 32 ≤ (568805720519017524412574432318) := by
  decide +kernel

theorem companion_chunk_352 : sumHi true (3:Fin 5) 352 8 ≤ (139799797573998501247855788116) := by
  decide +kernel

theorem companion_suffix_320 : sumHi true (3:Fin 5) 320 40 ≤ (708605518093016025660430220434) := by
  exact sumHi_le_add true (3:Fin 5) 320 32 8 (568805720519017524412574432318) (139799797573998501247855788116) companion_chunk_320 companion_chunk_352

theorem companion_suffix_288 : sumHi true (3:Fin 5) 288 72 ≤ (1310710027232948646202838755602) := by
  exact sumHi_le_add true (3:Fin 5) 288 32 40 (602104509139932620542408535168) (708605518093016025660430220434) companion_chunk_288 companion_suffix_320

theorem companion_suffix_256 : sumHi true (3:Fin 5) 256 104 ≤ (1923428810366295254595841108515) := by
  exact sumHi_le_add true (3:Fin 5) 256 32 72 (612718783133346608393002352913) (1310710027232948646202838755602) companion_chunk_256 companion_suffix_288

theorem companion_suffix_224 : sumHi true (3:Fin 5) 224 136 ≤ (2530517016029248130772080238924) := by
  exact sumHi_le_add true (3:Fin 5) 224 32 104 (607088205662952876176239130409) (1923428810366295254595841108515) companion_chunk_224 companion_suffix_256

theorem companion_suffix_192 : sumHi true (3:Fin 5) 192 168 ≤ (3120630644770925111467904620247) := by
  exact sumHi_le_add true (3:Fin 5) 192 32 136 (590113628741676980695824381323) (2530517016029248130772080238924) companion_chunk_192 companion_suffix_224

theorem companion_suffix_160 : sumHi true (3:Fin 5) 160 200 ≤ (3686132997214378476072673132275) := by
  exact sumHi_le_add true (3:Fin 5) 160 32 168 (565502352443453364604768512028) (3120630644770925111467904620247) companion_chunk_160 companion_suffix_192

theorem companion_suffix_128 : sumHi true (3:Fin 5) 128 232 ≤ (4222170986671612639047476103549) := by
  exact sumHi_le_add true (3:Fin 5) 128 32 200 (536037989457234162974802971274) (3686132997214378476072673132275) companion_chunk_128 companion_suffix_160

theorem companion_suffix_96 : sumHi true (3:Fin 5) 96 264 ≤ (4725962189408262726521362672564) := by
  exact sumHi_le_add true (3:Fin 5) 96 32 232 (503791202736650087473886569015) (4222170986671612639047476103549) companion_chunk_96 companion_suffix_128

theorem companion_suffix_64 : sumHi true (3:Fin 5) 64 296 ≤ (5196246282861474853832777159045) := by
  exact sumHi_le_add true (3:Fin 5) 64 32 264 (470284093453212127311414486481) (4725962189408262726521362672564) companion_chunk_64 companion_suffix_96

theorem companion_suffix_32 : sumHi true (3:Fin 5) 32 328 ≤ (5632864556648949257150164684116) := by
  exact sumHi_le_add true (3:Fin 5) 32 32 296 (436618273787474403317387525071) (5196246282861474853832777159045) companion_chunk_32 companion_suffix_64

theorem companion_suffix_0 : sumHi true (3:Fin 5) 0 360 ≤ (5113119199272682601237683334617) := by
  exact sumHi_le_add true (3:Fin 5) 0 32 328 (-519745357376266655912481349499) (5632864556648949257150164684116) companion_chunk_0 companion_suffix_32

theorem companion_check : (totalGrid true (3:Fin 5)).hi ≤ rCompanionInteger * 10^24 := by
  apply totalGrid_le_of_parts true (3:Fin 5) (6087621481089907132019096) (5113119199272682601237683334617)
  · decide +kernel
  · exact companion_suffix_0
  · decide +kernel

theorem span_check :
    (spanExpr (3:Fin 5)).grid.hi ≤ rSpanInteger * 10^24 := by
  decide +kernel

end Section4Integration.Run2R3ScalarCertificates
