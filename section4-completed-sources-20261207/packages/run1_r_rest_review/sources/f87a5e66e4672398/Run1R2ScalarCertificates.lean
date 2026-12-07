import Section4Integration.Run1RScalarExpressions

/-! Kernel-checked outward rational bounds for original Run1 cell 1, group 2.
The actual R carrier includes the full upper +4/5 ramp and closed-left fee. -/
namespace Section4Integration.Run1R2ScalarCertificates
open Section4Integration.Run1RScalarExpressions
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

def rDiagonalNumerator : ℤ := 273510936588
def rCompanionInteger : ℤ := 43296209
def rSpanInteger : ℤ := 453041298

theorem diagonal_chunk_0 : sumHi false (2:Fin 5) 0 32 ≤ (-17175344633834319542475) := by
  decide +kernel

theorem diagonal_chunk_32 : sumHi false (2:Fin 5) 32 32 ≤ (16915510578355873381500) := by
  decide +kernel

theorem diagonal_chunk_64 : sumHi false (2:Fin 5) 64 32 ≤ (16620670944474691683128) := by
  decide +kernel

theorem diagonal_chunk_96 : sumHi false (2:Fin 5) 96 32 ≤ (16336884048893451248570) := by
  decide +kernel

theorem diagonal_chunk_128 : sumHi false (2:Fin 5) 128 32 ≤ (16063495569910843020641) := by
  decide +kernel

theorem diagonal_chunk_160 : sumHi false (2:Fin 5) 160 32 ≤ (15799904462105749651189) := by
  decide +kernel

theorem diagonal_chunk_192 : sumHi false (2:Fin 5) 192 32 ≤ (15545556660105003647163) := by
  decide +kernel

theorem diagonal_chunk_224 : sumHi false (2:Fin 5) 224 32 ≤ (15299940057939887502287) := by
  decide +kernel

theorem diagonal_chunk_256 : sumHi false (2:Fin 5) 256 32 ≤ (15062580366054572816100) := by
  decide +kernel

theorem diagonal_chunk_288 : sumHi false (2:Fin 5) 288 32 ≤ (14833037595514771932555) := by
  decide +kernel

theorem diagonal_chunk_320 : sumHi false (2:Fin 5) 320 32 ≤ (14610903009202672277906) := by
  decide +kernel

theorem diagonal_chunk_352 : sumHi false (2:Fin 5) 352 32 ≤ (14395796435233781355406) := by
  decide +kernel

theorem diagonal_chunk_384 : sumHi false (2:Fin 5) 384 32 ≤ (14187363872120328756941) := by
  decide +kernel

theorem diagonal_chunk_416 : sumHi false (2:Fin 5) 416 32 ≤ (13985275336605022097134) := by
  decide +kernel

theorem diagonal_chunk_448 : sumHi false (2:Fin 5) 448 32 ≤ (13789222918619235425747) := by
  decide +kernel

theorem diagonal_chunk_480 : sumHi false (2:Fin 5) 480 32 ≤ (13598919016530685350471) := by
  decide +kernel

theorem diagonal_chunk_512 : sumHi false (2:Fin 5) 512 32 ≤ (13414094731590790654005) := by
  decide +kernel

theorem diagonal_chunk_544 : sumHi false (2:Fin 5) 544 32 ≤ (13234498404398897272783) := by
  decide +kernel

theorem diagonal_chunk_576 : sumHi false (2:Fin 5) 576 28 ≤ (36992386582673657574672) := by
  decide +kernel

theorem diagonal_suffix_544 : sumHi false (2:Fin 5) 544 60 ≤ (50226884987072554847455) := by
  exact sumHi_le_add false (2:Fin 5) 544 32 28 (13234498404398897272783) (36992386582673657574672) diagonal_chunk_544 diagonal_chunk_576

theorem diagonal_suffix_512 : sumHi false (2:Fin 5) 512 92 ≤ (63640979718663345501460) := by
  exact sumHi_le_add false (2:Fin 5) 512 32 60 (13414094731590790654005) (50226884987072554847455) diagonal_chunk_512 diagonal_suffix_544

theorem diagonal_suffix_480 : sumHi false (2:Fin 5) 480 124 ≤ (77239898735194030851931) := by
  exact sumHi_le_add false (2:Fin 5) 480 32 92 (13598919016530685350471) (63640979718663345501460) diagonal_chunk_480 diagonal_suffix_512

theorem diagonal_suffix_448 : sumHi false (2:Fin 5) 448 156 ≤ (91029121653813266277678) := by
  exact sumHi_le_add false (2:Fin 5) 448 32 124 (13789222918619235425747) (77239898735194030851931) diagonal_chunk_448 diagonal_suffix_480

theorem diagonal_suffix_416 : sumHi false (2:Fin 5) 416 188 ≤ (105014396990418288374812) := by
  exact sumHi_le_add false (2:Fin 5) 416 32 156 (13985275336605022097134) (91029121653813266277678) diagonal_chunk_416 diagonal_suffix_448

theorem diagonal_suffix_384 : sumHi false (2:Fin 5) 384 220 ≤ (119201760862538617131753) := by
  exact sumHi_le_add false (2:Fin 5) 384 32 188 (14187363872120328756941) (105014396990418288374812) diagonal_chunk_384 diagonal_suffix_416

theorem diagonal_suffix_352 : sumHi false (2:Fin 5) 352 252 ≤ (133597557297772398487159) := by
  exact sumHi_le_add false (2:Fin 5) 352 32 220 (14395796435233781355406) (119201760862538617131753) diagonal_chunk_352 diagonal_suffix_384

theorem diagonal_suffix_320 : sumHi false (2:Fin 5) 320 284 ≤ (148208460306975070765065) := by
  exact sumHi_le_add false (2:Fin 5) 320 32 252 (14610903009202672277906) (133597557297772398487159) diagonal_chunk_320 diagonal_suffix_352

theorem diagonal_suffix_288 : sumHi false (2:Fin 5) 288 316 ≤ (163041497902489842697620) := by
  exact sumHi_le_add false (2:Fin 5) 288 32 284 (14833037595514771932555) (148208460306975070765065) diagonal_chunk_288 diagonal_suffix_320

theorem diagonal_suffix_256 : sumHi false (2:Fin 5) 256 348 ≤ (178104078268544415513720) := by
  exact sumHi_le_add false (2:Fin 5) 256 32 316 (15062580366054572816100) (163041497902489842697620) diagonal_chunk_256 diagonal_suffix_288

theorem diagonal_suffix_224 : sumHi false (2:Fin 5) 224 380 ≤ (193404018326484303016007) := by
  exact sumHi_le_add false (2:Fin 5) 224 32 348 (15299940057939887502287) (178104078268544415513720) diagonal_chunk_224 diagonal_suffix_256

theorem diagonal_suffix_192 : sumHi false (2:Fin 5) 192 412 ≤ (208949574986589306663170) := by
  exact sumHi_le_add false (2:Fin 5) 192 32 380 (15545556660105003647163) (193404018326484303016007) diagonal_chunk_192 diagonal_suffix_224

theorem diagonal_suffix_160 : sumHi false (2:Fin 5) 160 444 ≤ (224749479448695056314359) := by
  exact sumHi_le_add false (2:Fin 5) 160 32 412 (15799904462105749651189) (208949574986589306663170) diagonal_chunk_160 diagonal_suffix_192

theorem diagonal_suffix_128 : sumHi false (2:Fin 5) 128 476 ≤ (240812975018605899335000) := by
  exact sumHi_le_add false (2:Fin 5) 128 32 444 (16063495569910843020641) (224749479448695056314359) diagonal_chunk_128 diagonal_suffix_160

theorem diagonal_suffix_96 : sumHi false (2:Fin 5) 96 508 ≤ (257149859067499350583570) := by
  exact sumHi_le_add false (2:Fin 5) 96 32 476 (16336884048893451248570) (240812975018605899335000) diagonal_chunk_96 diagonal_suffix_128

theorem diagonal_suffix_64 : sumHi false (2:Fin 5) 64 540 ≤ (273770530011974042266698) := by
  exact sumHi_le_add false (2:Fin 5) 64 32 508 (16620670944474691683128) (257149859067499350583570) diagonal_chunk_64 diagonal_suffix_96

theorem diagonal_suffix_32 : sumHi false (2:Fin 5) 32 572 ≤ (290686040590329915648198) := by
  exact sumHi_le_add false (2:Fin 5) 32 32 540 (16915510578355873381500) (273770530011974042266698) diagonal_chunk_32 diagonal_suffix_64

theorem diagonal_suffix_0 : sumHi false (2:Fin 5) 0 604 ≤ (273510695956495596105723) := by
  exact sumHi_le_add false (2:Fin 5) 0 32 572 (-17175344633834319542475) (290686040590329915648198) diagonal_chunk_0 diagonal_suffix_32

theorem diagonal_check : (totalGrid false (2:Fin 5)).hi ≤ rDiagonalNumerator * 10^12 := by
  apply totalGrid_le_of_parts false (2:Fin 5) (240631288071646509) (273510695956495596105723)
  · decide +kernel
  · exact diagonal_suffix_0
  · decide +kernel

theorem companion_chunk_0 : sumHi true (2:Fin 5) 0 32 ≤ (-1592428024296803146680206895713) := by
  decide +kernel

theorem companion_chunk_32 : sumHi true (2:Fin 5) 32 32 ≤ (1229807669283997807551645528968) := by
  decide +kernel

theorem companion_chunk_64 : sumHi true (2:Fin 5) 64 32 ≤ (1354275818621421107975254032975) := by
  decide +kernel

theorem companion_chunk_96 : sumHi true (2:Fin 5) 96 32 ≤ (1489474492288824696180776012130) := by
  decide +kernel

theorem companion_chunk_128 : sumHi true (2:Fin 5) 128 32 ≤ (1635664325441337715692807056235) := by
  decide +kernel

theorem companion_chunk_160 : sumHi true (2:Fin 5) 160 32 ≤ (1792866896320010438566951494639) := by
  decide +kernel

theorem companion_chunk_192 : sumHi true (2:Fin 5) 192 32 ≤ (1960763184293785421803938577103) := by
  decide +kernel

theorem companion_chunk_224 : sumHi true (2:Fin 5) 224 32 ≤ (2138560186228082488498832774295) := by
  decide +kernel

theorem companion_chunk_256 : sumHi true (2:Fin 5) 256 32 ≤ (2324816527380937454729302295862) := by
  decide +kernel

theorem companion_chunk_288 : sumHi true (2:Fin 5) 288 32 ≤ (2517215357484538218701985318769) := by
  decide +kernel

theorem companion_chunk_320 : sumHi true (2:Fin 5) 320 32 ≤ (2712269577036504252613472889498) := by
  decide +kernel

theorem companion_chunk_352 : sumHi true (2:Fin 5) 352 32 ≤ (2904940302065537166218170055591) := by
  decide +kernel

theorem companion_chunk_384 : sumHi true (2:Fin 5) 384 32 ≤ (3088144204451411608584552286957) := by
  decide +kernel

theorem companion_chunk_416 : sumHi true (2:Fin 5) 416 32 ≤ (3252118649465573159902296768083) := by
  decide +kernel

theorem companion_chunk_448 : sumHi true (2:Fin 5) 448 32 ≤ (3383604998099893128386544993769) := by
  decide +kernel

theorem companion_chunk_480 : sumHi true (2:Fin 5) 480 32 ≤ (3464799546743636035432390664732) := by
  decide +kernel

theorem companion_chunk_512 : sumHi true (2:Fin 5) 512 32 ≤ (3472007701417050823822342149502) := by
  decide +kernel

theorem companion_chunk_544 : sumHi true (2:Fin 5) 544 32 ≤ (3373919313923996471202306424449) := by
  decide +kernel

theorem companion_chunk_576 : sumHi true (2:Fin 5) 576 28 ≤ (2793368476324958117684017454143) := by
  decide +kernel

theorem companion_suffix_544 : sumHi true (2:Fin 5) 544 60 ≤ (6167287790248954588886323878592) := by
  exact sumHi_le_add true (2:Fin 5) 544 32 28 (3373919313923996471202306424449) (2793368476324958117684017454143) companion_chunk_544 companion_chunk_576

theorem companion_suffix_512 : sumHi true (2:Fin 5) 512 92 ≤ (9639295491666005412708666028094) := by
  exact sumHi_le_add true (2:Fin 5) 512 32 60 (3472007701417050823822342149502) (6167287790248954588886323878592) companion_chunk_512 companion_suffix_544

theorem companion_suffix_480 : sumHi true (2:Fin 5) 480 124 ≤ (13104095038409641448141056692826) := by
  exact sumHi_le_add true (2:Fin 5) 480 32 92 (3464799546743636035432390664732) (9639295491666005412708666028094) companion_chunk_480 companion_suffix_512

theorem companion_suffix_448 : sumHi true (2:Fin 5) 448 156 ≤ (16487700036509534576527601686595) := by
  exact sumHi_le_add true (2:Fin 5) 448 32 124 (3383604998099893128386544993769) (13104095038409641448141056692826) companion_chunk_448 companion_suffix_480

theorem companion_suffix_416 : sumHi true (2:Fin 5) 416 188 ≤ (19739818685975107736429898454678) := by
  exact sumHi_le_add true (2:Fin 5) 416 32 156 (3252118649465573159902296768083) (16487700036509534576527601686595) companion_chunk_416 companion_suffix_448

theorem companion_suffix_384 : sumHi true (2:Fin 5) 384 220 ≤ (22827962890426519345014450741635) := by
  exact sumHi_le_add true (2:Fin 5) 384 32 188 (3088144204451411608584552286957) (19739818685975107736429898454678) companion_chunk_384 companion_suffix_416

theorem companion_suffix_352 : sumHi true (2:Fin 5) 352 252 ≤ (25732903192492056511232620797226) := by
  exact sumHi_le_add true (2:Fin 5) 352 32 220 (2904940302065537166218170055591) (22827962890426519345014450741635) companion_chunk_352 companion_suffix_384

theorem companion_suffix_320 : sumHi true (2:Fin 5) 320 284 ≤ (28445172769528560763846093686724) := by
  exact sumHi_le_add true (2:Fin 5) 320 32 252 (2712269577036504252613472889498) (25732903192492056511232620797226) companion_chunk_320 companion_suffix_352

theorem companion_suffix_288 : sumHi true (2:Fin 5) 288 316 ≤ (30962388127013098982548079005493) := by
  exact sumHi_le_add true (2:Fin 5) 288 32 284 (2517215357484538218701985318769) (28445172769528560763846093686724) companion_chunk_288 companion_suffix_320

theorem companion_suffix_256 : sumHi true (2:Fin 5) 256 348 ≤ (33287204654394036437277381301355) := by
  exact sumHi_le_add true (2:Fin 5) 256 32 316 (2324816527380937454729302295862) (30962388127013098982548079005493) companion_chunk_256 companion_suffix_288

theorem companion_suffix_224 : sumHi true (2:Fin 5) 224 380 ≤ (35425764840622118925776214075650) := by
  exact sumHi_le_add true (2:Fin 5) 224 32 348 (2138560186228082488498832774295) (33287204654394036437277381301355) companion_chunk_224 companion_suffix_256

theorem companion_suffix_192 : sumHi true (2:Fin 5) 192 412 ≤ (37386528024915904347580152652753) := by
  exact sumHi_le_add true (2:Fin 5) 192 32 380 (1960763184293785421803938577103) (35425764840622118925776214075650) companion_chunk_192 companion_suffix_224

theorem companion_suffix_160 : sumHi true (2:Fin 5) 160 444 ≤ (39179394921235914786147104147392) := by
  exact sumHi_le_add true (2:Fin 5) 160 32 412 (1792866896320010438566951494639) (37386528024915904347580152652753) companion_chunk_160 companion_suffix_192

theorem companion_suffix_128 : sumHi true (2:Fin 5) 128 476 ≤ (40815059246677252501839911203627) := by
  exact sumHi_le_add true (2:Fin 5) 128 32 444 (1635664325441337715692807056235) (39179394921235914786147104147392) companion_chunk_128 companion_suffix_160

theorem companion_suffix_96 : sumHi true (2:Fin 5) 96 508 ≤ (42304533738966077198020687215757) := by
  exact sumHi_le_add true (2:Fin 5) 96 32 476 (1489474492288824696180776012130) (40815059246677252501839911203627) companion_chunk_96 companion_suffix_128

theorem companion_suffix_64 : sumHi true (2:Fin 5) 64 540 ≤ (43658809557587498305995941248732) := by
  exact sumHi_le_add true (2:Fin 5) 64 32 508 (1354275818621421107975254032975) (42304533738966077198020687215757) companion_chunk_64 companion_suffix_96

theorem companion_suffix_32 : sumHi true (2:Fin 5) 32 572 ≤ (44888617226871496113547586777700) := by
  exact sumHi_le_add true (2:Fin 5) 32 32 540 (1229807669283997807551645528968) (43658809557587498305995941248732) companion_chunk_32 companion_suffix_64

theorem companion_suffix_0 : sumHi true (2:Fin 5) 0 604 ≤ (43296189202574692966867379881987) := by
  exact sumHi_le_add true (2:Fin 5) 0 32 572 (-1592428024296803146680206895713) (44888617226871496113547586777700) companion_chunk_0 companion_suffix_32

theorem companion_check : (totalGrid true (2:Fin 5)).hi ≤ rCompanionInteger * 10^24 := by
  apply totalGrid_le_of_parts true (2:Fin 5) (18977693954621194886466522) (43296189202574692966867379881987)
  · decide +kernel
  · exact companion_suffix_0
  · decide +kernel

theorem span_check :
    (spanExpr (2:Fin 5)).grid.hi ≤ rSpanInteger * 10^24 := by
  decide +kernel

end Section4Integration.Run1R2ScalarCertificates
