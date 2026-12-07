import Section4Integration.Run2RScalarExpressions

/-! Kernel-checked outward rational bounds for original Run1 source index2, group 2.
The actual R carrier includes the full upper +4/5 ramp and closed-left fee. -/
namespace Section4Integration.Run2R2ScalarCertificates
open Section4Integration.Run2RScalarExpressions
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

def rDiagonalNumerator : ℤ := 272470540990
def rCompanionInteger : ℤ := 45918052
def rSpanInteger : ℤ := 482259951

theorem diagonal_chunk_0 : sumHi false (2:Fin 5) 0 32 ≤ (-17118601640117117516055) := by
  decide +kernel

theorem diagonal_chunk_32 : sumHi false (2:Fin 5) 32 32 ≤ (16840726472625450795584) := by
  decide +kernel

theorem diagonal_chunk_64 : sumHi false (2:Fin 5) 64 32 ≤ (16548714565149608973308) := by
  decide +kernel

theorem diagonal_chunk_96 : sumHi false (2:Fin 5) 96 32 ≤ (16267586412521970696213) := by
  decide +kernel

theorem diagonal_chunk_128 : sumHi false (2:Fin 5) 128 32 ≤ (15996701693159388460170) := by
  decide +kernel

theorem diagonal_chunk_160 : sumHi false (2:Fin 5) 160 32 ≤ (15735471638447934891130) := by
  decide +kernel

theorem diagonal_chunk_192 : sumHi false (2:Fin 5) 192 32 ≤ (15483353103858652033435) := by
  decide +kernel

theorem diagonal_chunk_224 : sumHi false (2:Fin 5) 224 32 ≤ (15239843798001708509964) := by
  decide +kernel

theorem diagonal_chunk_256 : sumHi false (2:Fin 5) 256 32 ≤ (15004478315623948913573) := by
  decide +kernel

theorem diagonal_chunk_288 : sumHi false (2:Fin 5) 288 32 ≤ (14776824750952562144078) := by
  decide +kernel

theorem diagonal_chunk_320 : sumHi false (2:Fin 5) 320 32 ≤ (14556481747644339161649) := by
  decide +kernel

theorem diagonal_chunk_352 : sumHi false (2:Fin 5) 352 32 ≤ (14343075890737517766485) := by
  decide +kernel

theorem diagonal_chunk_384 : sumHi false (2:Fin 5) 384 32 ≤ (14136259376449498097499) := by
  decide +kernel

theorem diagonal_chunk_416 : sumHi false (2:Fin 5) 416 32 ≤ (13935707914719023171332) := by
  decide +kernel

theorem diagonal_chunk_448 : sumHi false (2:Fin 5) 448 32 ≤ (13741118831488064460387) := by
  decide +kernel

theorem diagonal_chunk_480 : sumHi false (2:Fin 5) 480 32 ≤ (13552209345549045481813) := by
  decide +kernel

theorem diagonal_chunk_512 : sumHi false (2:Fin 5) 512 32 ≤ (13368714999983938854136) := by
  decide +kernel

theorem diagonal_chunk_544 : sumHi false (2:Fin 5) 544 32 ≤ (13190388231789352440253) := by
  decide +kernel

theorem diagonal_chunk_576 : sumHi false (2:Fin 5) 576 28 ≤ (36871259489006709084855) := by
  decide +kernel

theorem diagonal_suffix_544 : sumHi false (2:Fin 5) 544 60 ≤ (50061647720796061525108) := by
  exact sumHi_le_add false (2:Fin 5) 544 32 28 (13190388231789352440253) (36871259489006709084855) diagonal_chunk_544 diagonal_chunk_576

theorem diagonal_suffix_512 : sumHi false (2:Fin 5) 512 92 ≤ (63430362720780000379244) := by
  exact sumHi_le_add false (2:Fin 5) 512 32 60 (13368714999983938854136) (50061647720796061525108) diagonal_chunk_512 diagonal_suffix_544

theorem diagonal_suffix_480 : sumHi false (2:Fin 5) 480 124 ≤ (76982572066329045861057) := by
  exact sumHi_le_add false (2:Fin 5) 480 32 92 (13552209345549045481813) (63430362720780000379244) diagonal_chunk_480 diagonal_suffix_512

theorem diagonal_suffix_448 : sumHi false (2:Fin 5) 448 156 ≤ (90723690897817110321444) := by
  exact sumHi_le_add false (2:Fin 5) 448 32 124 (13741118831488064460387) (76982572066329045861057) diagonal_chunk_448 diagonal_suffix_480

theorem diagonal_suffix_416 : sumHi false (2:Fin 5) 416 188 ≤ (104659398812536133492776) := by
  exact sumHi_le_add false (2:Fin 5) 416 32 156 (13935707914719023171332) (90723690897817110321444) diagonal_chunk_416 diagonal_suffix_448

theorem diagonal_suffix_384 : sumHi false (2:Fin 5) 384 220 ≤ (118795658188985631590275) := by
  exact sumHi_le_add false (2:Fin 5) 384 32 188 (14136259376449498097499) (104659398812536133492776) diagonal_chunk_384 diagonal_suffix_416

theorem diagonal_suffix_352 : sumHi false (2:Fin 5) 352 252 ≤ (133138734079723149356760) := by
  exact sumHi_le_add false (2:Fin 5) 352 32 220 (14343075890737517766485) (118795658188985631590275) diagonal_chunk_352 diagonal_suffix_384

theorem diagonal_suffix_320 : sumHi false (2:Fin 5) 320 284 ≤ (147695215827367488518409) := by
  exact sumHi_le_add false (2:Fin 5) 320 32 252 (14556481747644339161649) (133138734079723149356760) diagonal_chunk_320 diagonal_suffix_352

theorem diagonal_suffix_288 : sumHi false (2:Fin 5) 288 316 ≤ (162472040578320050662487) := by
  exact sumHi_le_add false (2:Fin 5) 288 32 284 (14776824750952562144078) (147695215827367488518409) diagonal_chunk_288 diagonal_suffix_320

theorem diagonal_suffix_256 : sumHi false (2:Fin 5) 256 348 ≤ (177476518893943999576060) := by
  exact sumHi_le_add false (2:Fin 5) 256 32 316 (15004478315623948913573) (162472040578320050662487) diagonal_chunk_256 diagonal_suffix_288

theorem diagonal_suffix_224 : sumHi false (2:Fin 5) 224 380 ≤ (192716362691945708086024) := by
  exact sumHi_le_add false (2:Fin 5) 224 32 348 (15239843798001708509964) (177476518893943999576060) diagonal_chunk_224 diagonal_suffix_256

theorem diagonal_suffix_192 : sumHi false (2:Fin 5) 192 412 ≤ (208199715795804360119459) := by
  exact sumHi_le_add false (2:Fin 5) 192 32 380 (15483353103858652033435) (192716362691945708086024) diagonal_chunk_192 diagonal_suffix_224

theorem diagonal_suffix_160 : sumHi false (2:Fin 5) 160 444 ≤ (223935187434252295010589) := by
  exact sumHi_le_add false (2:Fin 5) 160 32 412 (15735471638447934891130) (208199715795804360119459) diagonal_chunk_160 diagonal_suffix_192

theorem diagonal_suffix_128 : sumHi false (2:Fin 5) 128 476 ≤ (239931889127411683470759) := by
  exact sumHi_le_add false (2:Fin 5) 128 32 444 (15996701693159388460170) (223935187434252295010589) diagonal_chunk_128 diagonal_suffix_160

theorem diagonal_suffix_96 : sumHi false (2:Fin 5) 96 508 ≤ (256199475539933654166972) := by
  exact sumHi_le_add false (2:Fin 5) 96 32 476 (16267586412521970696213) (239931889127411683470759) diagonal_chunk_96 diagonal_suffix_128

theorem diagonal_suffix_64 : sumHi false (2:Fin 5) 64 540 ≤ (272748190105083263140280) := by
  exact sumHi_le_add false (2:Fin 5) 64 32 508 (16548714565149608973308) (256199475539933654166972) diagonal_chunk_64 diagonal_suffix_96

theorem diagonal_suffix_32 : sumHi false (2:Fin 5) 32 572 ≤ (289588916577708713935864) := by
  exact sumHi_le_add false (2:Fin 5) 32 32 540 (16840726472625450795584) (272748190105083263140280) diagonal_chunk_32 diagonal_suffix_64

theorem diagonal_suffix_0 : sumHi false (2:Fin 5) 0 604 ≤ (272470314937591596419809) := by
  exact sumHi_le_add false (2:Fin 5) 0 32 572 (-17118601640117117516055) (289588916577708713935864) diagonal_chunk_0 diagonal_suffix_32

theorem diagonal_check : (totalGrid false (2:Fin 5)).hi ≤ rDiagonalNumerator * 10^12 := by
  apply totalGrid_le_of_parts false (2:Fin 5) (226052175336137249) (272470314937591596419809)
  · decide +kernel
  · exact diagonal_suffix_0
  · decide +kernel

theorem companion_chunk_0 : sumHi true (2:Fin 5) 0 32 ≤ (-1689224641840351731208334678997) := by
  decide +kernel

theorem companion_chunk_32 : sumHi true (2:Fin 5) 32 32 ≤ (1303336939484977989598755237284) := by
  decide +kernel

theorem companion_chunk_64 : sumHi true (2:Fin 5) 64 32 ≤ (1435379075912469599853699784901) := by
  decide +kernel

theorem companion_chunk_96 : sumHi true (2:Fin 5) 96 32 ≤ (1578813085683502001634514904356) := by
  decide +kernel

theorem companion_chunk_128 : sumHi true (2:Fin 5) 128 32 ≤ (1733916982398709675344130733729) := by
  decide +kernel

theorem companion_chunk_160 : sumHi true (2:Fin 5) 160 32 ≤ (1900715261051336508643983603969) := by
  decide +kernel

theorem companion_chunk_192 : sumHi true (2:Fin 5) 192 32 ≤ (2078871155383019032978468500165) := by
  decide +kernel

theorem companion_chunk_224 : sumHi true (2:Fin 5) 224 32 ≤ (2267545094860458721554568734523) := by
  decide +kernel

theorem companion_chunk_256 : sumHi true (2:Fin 5) 256 32 ≤ (2465209633256581680048221848008) := by
  decide +kernel

theorem companion_chunk_288 : sumHi true (2:Fin 5) 288 32 ≤ (2669408417732489828264981743261) := by
  decide +kernel

theorem companion_chunk_320 : sumHi true (2:Fin 5) 320 32 ≤ (2876443320847541882630463272919) := by
  decide +kernel

theorem companion_chunk_352 : sumHi true (2:Fin 5) 352 32 ≤ (3080969465163067922193100859662) := by
  decide +kernel

theorem companion_chunk_384 : sumHi true (2:Fin 5) 384 32 ≤ (3275472272634906091596069543404) := by
  decide +kernel

theorem companion_chunk_416 : sumHi true (2:Fin 5) 416 32 ≤ (3449593539759984180161464308779) := by
  decide +kernel

theorem companion_chunk_448 : sumHi true (2:Fin 5) 448 32 ≤ (3589264455488007449077780113587) := by
  decide +kernel

theorem companion_chunk_480 : sumHi true (2:Fin 5) 480 32 ≤ (3675591908796390506285233245096) := by
  decide +kernel

theorem companion_chunk_512 : sumHi true (2:Fin 5) 512 32 ≤ (3683429697371434443323690970021) := by
  decide +kernel

theorem companion_chunk_544 : sumHi true (2:Fin 5) 544 32 ≤ (3579547483268253735250797798275) := by
  decide +kernel

theorem companion_chunk_576 : sumHi true (2:Fin 5) 576 28 ≤ (2963749328241030777502046679031) := by
  decide +kernel

theorem companion_suffix_544 : sumHi true (2:Fin 5) 544 60 ≤ (6543296811509284512752844477306) := by
  exact sumHi_le_add true (2:Fin 5) 544 32 28 (3579547483268253735250797798275) (2963749328241030777502046679031) companion_chunk_544 companion_chunk_576

theorem companion_suffix_512 : sumHi true (2:Fin 5) 512 92 ≤ (10226726508880718956076535447327) := by
  exact sumHi_le_add true (2:Fin 5) 512 32 60 (3683429697371434443323690970021) (6543296811509284512752844477306) companion_chunk_512 companion_suffix_544

theorem companion_suffix_480 : sumHi true (2:Fin 5) 480 124 ≤ (13902318417677109462361768692423) := by
  exact sumHi_le_add true (2:Fin 5) 480 32 92 (3675591908796390506285233245096) (10226726508880718956076535447327) companion_chunk_480 companion_suffix_512

theorem companion_suffix_448 : sumHi true (2:Fin 5) 448 156 ≤ (17491582873165116911439548806010) := by
  exact sumHi_le_add true (2:Fin 5) 448 32 124 (3589264455488007449077780113587) (13902318417677109462361768692423) companion_chunk_448 companion_suffix_480

theorem companion_suffix_416 : sumHi true (2:Fin 5) 416 188 ≤ (20941176412925101091601013114789) := by
  exact sumHi_le_add true (2:Fin 5) 416 32 156 (3449593539759984180161464308779) (17491582873165116911439548806010) companion_chunk_416 companion_suffix_448

theorem companion_suffix_384 : sumHi true (2:Fin 5) 384 220 ≤ (24216648685560007183197082658193) := by
  exact sumHi_le_add true (2:Fin 5) 384 32 188 (3275472272634906091596069543404) (20941176412925101091601013114789) companion_chunk_384 companion_suffix_416

theorem companion_suffix_352 : sumHi true (2:Fin 5) 352 252 ≤ (27297618150723075105390183517855) := by
  exact sumHi_le_add true (2:Fin 5) 352 32 220 (3080969465163067922193100859662) (24216648685560007183197082658193) companion_chunk_352 companion_suffix_384

theorem companion_suffix_320 : sumHi true (2:Fin 5) 320 284 ≤ (30174061471570616988020646790774) := by
  exact sumHi_le_add true (2:Fin 5) 320 32 252 (2876443320847541882630463272919) (27297618150723075105390183517855) companion_chunk_320 companion_suffix_352

theorem companion_suffix_288 : sumHi true (2:Fin 5) 288 316 ≤ (32843469889303106816285628534035) := by
  exact sumHi_le_add true (2:Fin 5) 288 32 284 (2669408417732489828264981743261) (30174061471570616988020646790774) companion_chunk_288 companion_suffix_320

theorem companion_suffix_256 : sumHi true (2:Fin 5) 256 348 ≤ (35308679522559688496333850382043) := by
  exact sumHi_le_add true (2:Fin 5) 256 32 316 (2465209633256581680048221848008) (32843469889303106816285628534035) companion_chunk_256 companion_suffix_288

theorem companion_suffix_224 : sumHi true (2:Fin 5) 224 380 ≤ (37576224617420147217888419116566) := by
  exact sumHi_le_add true (2:Fin 5) 224 32 348 (2267545094860458721554568734523) (35308679522559688496333850382043) companion_chunk_224 companion_suffix_256

theorem companion_suffix_192 : sumHi true (2:Fin 5) 192 412 ≤ (39655095772803166250866887616731) := by
  exact sumHi_le_add true (2:Fin 5) 192 32 380 (2078871155383019032978468500165) (37576224617420147217888419116566) companion_chunk_192 companion_suffix_224

theorem companion_suffix_160 : sumHi true (2:Fin 5) 160 444 ≤ (41555811033854502759510871220700) := by
  exact sumHi_le_add true (2:Fin 5) 160 32 412 (1900715261051336508643983603969) (39655095772803166250866887616731) companion_chunk_160 companion_suffix_192

theorem companion_suffix_128 : sumHi true (2:Fin 5) 128 476 ≤ (43289728016253212434855001954429) := by
  exact sumHi_le_add true (2:Fin 5) 128 32 444 (1733916982398709675344130733729) (41555811033854502759510871220700) companion_chunk_128 companion_suffix_160

theorem companion_suffix_96 : sumHi true (2:Fin 5) 96 508 ≤ (44868541101936714436489516858785) := by
  exact sumHi_le_add true (2:Fin 5) 96 32 476 (1578813085683502001634514904356) (43289728016253212434855001954429) companion_chunk_96 companion_suffix_128

theorem companion_suffix_64 : sumHi true (2:Fin 5) 64 540 ≤ (46303920177849184036343216643686) := by
  exact sumHi_le_add true (2:Fin 5) 64 32 508 (1435379075912469599853699784901) (44868541101936714436489516858785) companion_chunk_64 companion_suffix_96

theorem companion_suffix_32 : sumHi true (2:Fin 5) 32 572 ≤ (47607257117334162025941971880970) := by
  exact sumHi_le_add true (2:Fin 5) 32 32 540 (1303336939484977989598755237284) (46303920177849184036343216643686) companion_chunk_32 companion_suffix_64

theorem companion_suffix_0 : sumHi true (2:Fin 5) 0 604 ≤ (45918032475493810294733637201973) := by
  exact sumHi_le_add true (2:Fin 5) 0 32 572 (-1689224641840351731208334678997) (47607257117334162025941971880970) companion_chunk_0 companion_suffix_32

theorem companion_check : (totalGrid true (2:Fin 5)).hi ≤ rCompanionInteger * 10^24 := by
  apply totalGrid_le_of_parts true (2:Fin 5) (18977693954621194886466522) (45918032475493810294733637201973)
  · decide +kernel
  · exact companion_suffix_0
  · decide +kernel

theorem span_check :
    (spanExpr (2:Fin 5)).grid.hi ≤ rSpanInteger * 10^24 := by
  decide +kernel

end Section4Integration.Run2R2ScalarCertificates
