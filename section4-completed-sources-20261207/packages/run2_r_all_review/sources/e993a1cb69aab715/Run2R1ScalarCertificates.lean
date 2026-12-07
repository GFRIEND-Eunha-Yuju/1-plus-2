import Section4Integration.Run2RScalarExpressions

/-! Kernel-checked outward rational bounds for original Run1 source index2, group 1.
The actual R carrier includes the full upper +4/5 ramp and closed-left fee. -/
namespace Section4Integration.Run2R1ScalarCertificates
open Section4Integration.Run2RScalarExpressions
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

def rDiagonalNumerator : ℤ := 375778347888
def rCompanionInteger : ℤ := 413137899
def rSpanInteger : ℤ := 4199881927

theorem diagonal_chunk_0 : sumHi false (1:Fin 5) 0 32 ≤ (-17118601640117117516055) := by
  decide +kernel

theorem diagonal_chunk_32 : sumHi false (1:Fin 5) 32 32 ≤ (16840726472625450795584) := by
  decide +kernel

theorem diagonal_chunk_64 : sumHi false (1:Fin 5) 64 32 ≤ (16548714565149608973308) := by
  decide +kernel

theorem diagonal_chunk_96 : sumHi false (1:Fin 5) 96 32 ≤ (16267586412521970696213) := by
  decide +kernel

theorem diagonal_chunk_128 : sumHi false (1:Fin 5) 128 32 ≤ (15996701693159388460170) := by
  decide +kernel

theorem diagonal_chunk_160 : sumHi false (1:Fin 5) 160 32 ≤ (15735471638447934891130) := by
  decide +kernel

theorem diagonal_chunk_192 : sumHi false (1:Fin 5) 192 32 ≤ (15483353103858652033435) := by
  decide +kernel

theorem diagonal_chunk_224 : sumHi false (1:Fin 5) 224 32 ≤ (15239843798001708509964) := by
  decide +kernel

theorem diagonal_chunk_256 : sumHi false (1:Fin 5) 256 32 ≤ (15004478315623948913573) := by
  decide +kernel

theorem diagonal_chunk_288 : sumHi false (1:Fin 5) 288 32 ≤ (14776824750952562144078) := by
  decide +kernel

theorem diagonal_chunk_320 : sumHi false (1:Fin 5) 320 32 ≤ (14556481747644339161649) := by
  decide +kernel

theorem diagonal_chunk_352 : sumHi false (1:Fin 5) 352 32 ≤ (14343075890737517766485) := by
  decide +kernel

theorem diagonal_chunk_384 : sumHi false (1:Fin 5) 384 32 ≤ (14136259376449498097499) := by
  decide +kernel

theorem diagonal_chunk_416 : sumHi false (1:Fin 5) 416 32 ≤ (13935707914719023171332) := by
  decide +kernel

theorem diagonal_chunk_448 : sumHi false (1:Fin 5) 448 32 ≤ (13741118831488064460387) := by
  decide +kernel

theorem diagonal_chunk_480 : sumHi false (1:Fin 5) 480 32 ≤ (13552209345549045481813) := by
  decide +kernel

theorem diagonal_chunk_512 : sumHi false (1:Fin 5) 512 32 ≤ (13368714999983938854136) := by
  decide +kernel

theorem diagonal_chunk_544 : sumHi false (1:Fin 5) 544 32 ≤ (13190388231789352440253) := by
  decide +kernel

theorem diagonal_chunk_576 : sumHi false (1:Fin 5) 576 32 ≤ (13016997065823328120212) := by
  decide +kernel

theorem diagonal_chunk_608 : sumHi false (1:Fin 5) 608 32 ≤ (12848323921096480909980) := by
  decide +kernel

theorem diagonal_chunk_640 : sumHi false (1:Fin 5) 640 32 ≤ (12684164518890155468641) := by
  decide +kernel

theorem diagonal_chunk_672 : sumHi false (1:Fin 5) 672 32 ≤ (12524326883358122736400) := by
  decide +kernel

theorem diagonal_chunk_704 : sumHi false (1:Fin 5) 704 32 ≤ (12368630426243552467393) := by
  decide +kernel

theorem diagonal_chunk_736 : sumHi false (1:Fin 5) 736 32 ≤ (12216905108174776844734) := by
  decide +kernel

theorem diagonal_chunk_768 : sumHi false (1:Fin 5) 768 32 ≤ (12068990669727107274332) := by
  decide +kernel

theorem diagonal_chunk_800 : sumHi false (1:Fin 5) 800 32 ≤ (11924735926076922672631) := by
  decide +kernel

theorem diagonal_chunk_832 : sumHi false (1:Fin 5) 832 32 ≤ (11783998119644140010629) := by
  decide +kernel

theorem diagonal_chunk_864 : sumHi false (1:Fin 5) 864 16 ≤ (28741993748054895696734) := by
  decide +kernel

theorem diagonal_suffix_832 : sumHi false (1:Fin 5) 832 48 ≤ (40525991867699035707363) := by
  exact sumHi_le_add false (1:Fin 5) 832 32 16 (11783998119644140010629) (28741993748054895696734) diagonal_chunk_832 diagonal_chunk_864

theorem diagonal_suffix_800 : sumHi false (1:Fin 5) 800 80 ≤ (52450727793775958379994) := by
  exact sumHi_le_add false (1:Fin 5) 800 32 48 (11924735926076922672631) (40525991867699035707363) diagonal_chunk_800 diagonal_suffix_832

theorem diagonal_suffix_768 : sumHi false (1:Fin 5) 768 112 ≤ (64519718463503065654326) := by
  exact sumHi_le_add false (1:Fin 5) 768 32 80 (12068990669727107274332) (52450727793775958379994) diagonal_chunk_768 diagonal_suffix_800

theorem diagonal_suffix_736 : sumHi false (1:Fin 5) 736 144 ≤ (76736623571677842499060) := by
  exact sumHi_le_add false (1:Fin 5) 736 32 112 (12216905108174776844734) (64519718463503065654326) diagonal_chunk_736 diagonal_suffix_768

theorem diagonal_suffix_704 : sumHi false (1:Fin 5) 704 176 ≤ (89105253997921394966453) := by
  exact sumHi_le_add false (1:Fin 5) 704 32 144 (12368630426243552467393) (76736623571677842499060) diagonal_chunk_704 diagonal_suffix_736

theorem diagonal_suffix_672 : sumHi false (1:Fin 5) 672 208 ≤ (101629580881279517702853) := by
  exact sumHi_le_add false (1:Fin 5) 672 32 176 (12524326883358122736400) (89105253997921394966453) diagonal_chunk_672 diagonal_suffix_704

theorem diagonal_suffix_640 : sumHi false (1:Fin 5) 640 240 ≤ (114313745400169673171494) := by
  exact sumHi_le_add false (1:Fin 5) 640 32 208 (12684164518890155468641) (101629580881279517702853) diagonal_chunk_640 diagonal_suffix_672

theorem diagonal_suffix_608 : sumHi false (1:Fin 5) 608 272 ≤ (127162069321266154081474) := by
  exact sumHi_le_add false (1:Fin 5) 608 32 240 (12848323921096480909980) (114313745400169673171494) diagonal_chunk_608 diagonal_suffix_640

theorem diagonal_suffix_576 : sumHi false (1:Fin 5) 576 304 ≤ (140179066387089482201686) := by
  exact sumHi_le_add false (1:Fin 5) 576 32 272 (13016997065823328120212) (127162069321266154081474) diagonal_chunk_576 diagonal_suffix_608

theorem diagonal_suffix_544 : sumHi false (1:Fin 5) 544 336 ≤ (153369454618878834641939) := by
  exact sumHi_le_add false (1:Fin 5) 544 32 304 (13190388231789352440253) (140179066387089482201686) diagonal_chunk_544 diagonal_suffix_576

theorem diagonal_suffix_512 : sumHi false (1:Fin 5) 512 368 ≤ (166738169618862773496075) := by
  exact sumHi_le_add false (1:Fin 5) 512 32 336 (13368714999983938854136) (153369454618878834641939) diagonal_chunk_512 diagonal_suffix_544

theorem diagonal_suffix_480 : sumHi false (1:Fin 5) 480 400 ≤ (180290378964411818977888) := by
  exact sumHi_le_add false (1:Fin 5) 480 32 368 (13552209345549045481813) (166738169618862773496075) diagonal_chunk_480 diagonal_suffix_512

theorem diagonal_suffix_448 : sumHi false (1:Fin 5) 448 432 ≤ (194031497795899883438275) := by
  exact sumHi_le_add false (1:Fin 5) 448 32 400 (13741118831488064460387) (180290378964411818977888) diagonal_chunk_448 diagonal_suffix_480

theorem diagonal_suffix_416 : sumHi false (1:Fin 5) 416 464 ≤ (207967205710618906609607) := by
  exact sumHi_le_add false (1:Fin 5) 416 32 432 (13935707914719023171332) (194031497795899883438275) diagonal_chunk_416 diagonal_suffix_448

theorem diagonal_suffix_384 : sumHi false (1:Fin 5) 384 496 ≤ (222103465087068404707106) := by
  exact sumHi_le_add false (1:Fin 5) 384 32 464 (14136259376449498097499) (207967205710618906609607) diagonal_chunk_384 diagonal_suffix_416

theorem diagonal_suffix_352 : sumHi false (1:Fin 5) 352 528 ≤ (236446540977805922473591) := by
  exact sumHi_le_add false (1:Fin 5) 352 32 496 (14343075890737517766485) (222103465087068404707106) diagonal_chunk_352 diagonal_suffix_384

theorem diagonal_suffix_320 : sumHi false (1:Fin 5) 320 560 ≤ (251003022725450261635240) := by
  exact sumHi_le_add false (1:Fin 5) 320 32 528 (14556481747644339161649) (236446540977805922473591) diagonal_chunk_320 diagonal_suffix_352

theorem diagonal_suffix_288 : sumHi false (1:Fin 5) 288 592 ≤ (265779847476402823779318) := by
  exact sumHi_le_add false (1:Fin 5) 288 32 560 (14776824750952562144078) (251003022725450261635240) diagonal_chunk_288 diagonal_suffix_320

theorem diagonal_suffix_256 : sumHi false (1:Fin 5) 256 624 ≤ (280784325792026772692891) := by
  exact sumHi_le_add false (1:Fin 5) 256 32 592 (15004478315623948913573) (265779847476402823779318) diagonal_chunk_256 diagonal_suffix_288

theorem diagonal_suffix_224 : sumHi false (1:Fin 5) 224 656 ≤ (296024169590028481202855) := by
  exact sumHi_le_add false (1:Fin 5) 224 32 624 (15239843798001708509964) (280784325792026772692891) diagonal_chunk_224 diagonal_suffix_256

theorem diagonal_suffix_192 : sumHi false (1:Fin 5) 192 688 ≤ (311507522693887133236290) := by
  exact sumHi_le_add false (1:Fin 5) 192 32 656 (15483353103858652033435) (296024169590028481202855) diagonal_chunk_192 diagonal_suffix_224

theorem diagonal_suffix_160 : sumHi false (1:Fin 5) 160 720 ≤ (327242994332335068127420) := by
  exact sumHi_le_add false (1:Fin 5) 160 32 688 (15735471638447934891130) (311507522693887133236290) diagonal_chunk_160 diagonal_suffix_192

theorem diagonal_suffix_128 : sumHi false (1:Fin 5) 128 752 ≤ (343239696025494456587590) := by
  exact sumHi_le_add false (1:Fin 5) 128 32 720 (15996701693159388460170) (327242994332335068127420) diagonal_chunk_128 diagonal_suffix_160

theorem diagonal_suffix_96 : sumHi false (1:Fin 5) 96 784 ≤ (359507282438016427283803) := by
  exact sumHi_le_add false (1:Fin 5) 96 32 752 (16267586412521970696213) (343239696025494456587590) diagonal_chunk_96 diagonal_suffix_128

theorem diagonal_suffix_64 : sumHi false (1:Fin 5) 64 816 ≤ (376055997003166036257111) := by
  exact sumHi_le_add false (1:Fin 5) 64 32 784 (16548714565149608973308) (359507282438016427283803) diagonal_chunk_64 diagonal_suffix_96

theorem diagonal_suffix_32 : sumHi false (1:Fin 5) 32 848 ≤ (392896723475791487052695) := by
  exact sumHi_le_add false (1:Fin 5) 32 32 816 (16840726472625450795584) (376055997003166036257111) diagonal_chunk_32 diagonal_suffix_64

theorem diagonal_suffix_0 : sumHi false (1:Fin 5) 0 880 ≤ (375778121835674369536640) := by
  exact sumHi_le_add false (1:Fin 5) 0 32 848 (-17118601640117117516055) (392896723475791487052695) diagonal_chunk_0 diagonal_suffix_32

theorem diagonal_check : (totalGrid false (1:Fin 5)).hi ≤ rDiagonalNumerator * 10^12 := by
  apply totalGrid_le_of_parts false (1:Fin 5) (226052175336137249) (375778121835674369536640)
  · decide +kernel
  · exact diagonal_suffix_0
  · decide +kernel

theorem companion_chunk_0 : sumHi true (1:Fin 5) 0 32 ≤ (-5379921808152660727841931905393) := by
  decide +kernel

theorem companion_chunk_32 : sumHi true (1:Fin 5) 32 32 ≤ (4038573875683480256918763453292) := by
  decide +kernel

theorem companion_chunk_64 : sumHi true (1:Fin 5) 64 32 ≤ (4481077233154786873570328760909) := by
  decide +kernel

theorem companion_chunk_96 : sumHi true (1:Fin 5) 96 32 ≤ (4971424411403057833676166524349) := by
  decide +kernel

theorem companion_chunk_128 : sumHi true (1:Fin 5) 128 32 ≤ (5514247320563279877309056821713) := by
  decide +kernel

theorem companion_chunk_160 : sumHi true (1:Fin 5) 160 32 ≤ (6114451286194190813472610382509) := by
  decide +kernel

theorem companion_chunk_192 : sumHi true (1:Fin 5) 192 32 ≤ (6777171465594802963127731370094) := by
  decide +kernel

theorem companion_chunk_224 : sumHi true (1:Fin 5) 224 32 ≤ (7507703400027744620250002433142) := by
  decide +kernel

theorem companion_chunk_256 : sumHi true (1:Fin 5) 256 32 ≤ (8311398942158909688622893411366) := by
  decide +kernel

theorem companion_chunk_288 : sumHi true (1:Fin 5) 288 32 ≤ (9193516219863768696656636903660) := by
  decide +kernel

theorem companion_chunk_320 : sumHi true (1:Fin 5) 320 32 ≤ (10159008990180901844336989080241) := by
  decide +kernel

theorem companion_chunk_352 : sumHi true (1:Fin 5) 352 32 ≤ (11212236499930288425839627061667) := by
  decide +kernel

theorem companion_chunk_384 : sumHi true (1:Fin 5) 384 32 ≤ (12356569546310086713883803226461) := by
  decide +kernel

theorem companion_chunk_416 : sumHi true (1:Fin 5) 416 32 ≤ (13593861495159194134366090231509) := by
  decide +kernel

theorem companion_chunk_448 : sumHi true (1:Fin 5) 448 32 ≤ (14923744150385547717903106981001) := by
  decide +kernel

theorem companion_chunk_480 : sumHi true (1:Fin 5) 480 32 ≤ (16342697045013989644088670350767) := by
  decide +kernel

theorem companion_chunk_512 : sumHi true (1:Fin 5) 512 32 ≤ (17842824266719689456781238506178) := by
  decide +kernel

theorem companion_chunk_544 : sumHi true (1:Fin 5) 544 32 ≤ (19410254477730773321671133805238) := by
  decide +kernel

theorem companion_chunk_576 : sumHi true (1:Fin 5) 576 32 ≤ (21023056243896670804418633652675) := by
  decide +kernel

theorem companion_chunk_608 : sumHi true (1:Fin 5) 608 32 ≤ (22648530753382176168013531687633) := by
  decide +kernel

theorem companion_chunk_640 : sumHi true (1:Fin 5) 640 32 ≤ (24239705702009678248335764039434) := by
  decide +kernel

theorem companion_chunk_672 : sumHi true (1:Fin 5) 672 32 ≤ (25730805282353925960477935885716) := by
  decide +kernel

theorem companion_chunk_704 : sumHi true (1:Fin 5) 704 32 ≤ (27031408948834658311806603121464) := by
  decide +kernel

theorem companion_chunk_736 : sumHi true (1:Fin 5) 736 32 ≤ (28018932261543241603341710893921) := by
  decide +kernel

theorem companion_chunk_768 : sumHi true (1:Fin 5) 768 32 ≤ (28528961949591649434705172192270) := by
  decide +kernel

theorem companion_chunk_800 : sumHi true (1:Fin 5) 800 32 ≤ (28342848408216791695737031829273) := by
  decide +kernel

theorem companion_chunk_832 : sumHi true (1:Fin 5) 832 32 ≤ (27171794544061691346290778322615) := by
  decide +kernel

theorem companion_chunk_864 : sumHi true (1:Fin 5) 864 16 ≤ (13030955712728539866308304893271) := by
  decide +kernel

theorem companion_suffix_832 : sumHi true (1:Fin 5) 832 48 ≤ (40202750256790231212599083215886) := by
  exact sumHi_le_add true (1:Fin 5) 832 32 16 (27171794544061691346290778322615) (13030955712728539866308304893271) companion_chunk_832 companion_chunk_864

theorem companion_suffix_800 : sumHi true (1:Fin 5) 800 80 ≤ (68545598665007022908336115045159) := by
  exact sumHi_le_add true (1:Fin 5) 800 32 48 (28342848408216791695737031829273) (40202750256790231212599083215886) companion_chunk_800 companion_suffix_832

theorem companion_suffix_768 : sumHi true (1:Fin 5) 768 112 ≤ (97074560614598672343041287237429) := by
  exact sumHi_le_add true (1:Fin 5) 768 32 80 (28528961949591649434705172192270) (68545598665007022908336115045159) companion_chunk_768 companion_suffix_800

theorem companion_suffix_736 : sumHi true (1:Fin 5) 736 144 ≤ (125093492876141913946382998131350) := by
  exact sumHi_le_add true (1:Fin 5) 736 32 112 (28018932261543241603341710893921) (97074560614598672343041287237429) companion_chunk_736 companion_suffix_768

theorem companion_suffix_704 : sumHi true (1:Fin 5) 704 176 ≤ (152124901824976572258189601252814) := by
  exact sumHi_le_add true (1:Fin 5) 704 32 144 (27031408948834658311806603121464) (125093492876141913946382998131350) companion_chunk_704 companion_suffix_736

theorem companion_suffix_672 : sumHi true (1:Fin 5) 672 208 ≤ (177855707107330498218667537138530) := by
  exact sumHi_le_add true (1:Fin 5) 672 32 176 (25730805282353925960477935885716) (152124901824976572258189601252814) companion_chunk_672 companion_suffix_704

theorem companion_suffix_640 : sumHi true (1:Fin 5) 640 240 ≤ (202095412809340176467003301177964) := by
  exact sumHi_le_add true (1:Fin 5) 640 32 208 (24239705702009678248335764039434) (177855707107330498218667537138530) companion_chunk_640 companion_suffix_672

theorem companion_suffix_608 : sumHi true (1:Fin 5) 608 272 ≤ (224743943562722352635016832865597) := by
  exact sumHi_le_add true (1:Fin 5) 608 32 240 (22648530753382176168013531687633) (202095412809340176467003301177964) companion_chunk_608 companion_suffix_640

theorem companion_suffix_576 : sumHi true (1:Fin 5) 576 304 ≤ (245766999806619023439435466518272) := by
  exact sumHi_le_add true (1:Fin 5) 576 32 272 (21023056243896670804418633652675) (224743943562722352635016832865597) companion_chunk_576 companion_suffix_608

theorem companion_suffix_544 : sumHi true (1:Fin 5) 544 336 ≤ (265177254284349796761106600323510) := by
  exact sumHi_le_add true (1:Fin 5) 544 32 304 (19410254477730773321671133805238) (245766999806619023439435466518272) companion_chunk_544 companion_suffix_576

theorem companion_suffix_512 : sumHi true (1:Fin 5) 512 368 ≤ (283020078551069486217887838829688) := by
  exact sumHi_le_add true (1:Fin 5) 512 32 336 (17842824266719689456781238506178) (265177254284349796761106600323510) companion_chunk_512 companion_suffix_544

theorem companion_suffix_480 : sumHi true (1:Fin 5) 480 400 ≤ (299362775596083475861976509180455) := by
  exact sumHi_le_add true (1:Fin 5) 480 32 368 (16342697045013989644088670350767) (283020078551069486217887838829688) companion_chunk_480 companion_suffix_512

theorem companion_suffix_448 : sumHi true (1:Fin 5) 448 432 ≤ (314286519746469023579879616161456) := by
  exact sumHi_le_add true (1:Fin 5) 448 32 400 (14923744150385547717903106981001) (299362775596083475861976509180455) companion_chunk_448 companion_suffix_480

theorem companion_suffix_416 : sumHi true (1:Fin 5) 416 464 ≤ (327880381241628217714245706392965) := by
  exact sumHi_le_add true (1:Fin 5) 416 32 432 (13593861495159194134366090231509) (314286519746469023579879616161456) companion_chunk_416 companion_suffix_448

theorem companion_suffix_384 : sumHi true (1:Fin 5) 384 496 ≤ (340236950787938304428129509619426) := by
  exact sumHi_le_add true (1:Fin 5) 384 32 464 (12356569546310086713883803226461) (327880381241628217714245706392965) companion_chunk_384 companion_suffix_416

theorem companion_suffix_352 : sumHi true (1:Fin 5) 352 528 ≤ (351449187287868592853969136681093) := by
  exact sumHi_le_add true (1:Fin 5) 352 32 496 (11212236499930288425839627061667) (340236950787938304428129509619426) companion_chunk_352 companion_suffix_384

theorem companion_suffix_320 : sumHi true (1:Fin 5) 320 560 ≤ (361608196278049494698306125761334) := by
  exact sumHi_le_add true (1:Fin 5) 320 32 528 (10159008990180901844336989080241) (351449187287868592853969136681093) companion_chunk_320 companion_suffix_352

theorem companion_suffix_288 : sumHi true (1:Fin 5) 288 592 ≤ (370801712497913263394962762664994) := by
  exact sumHi_le_add true (1:Fin 5) 288 32 560 (9193516219863768696656636903660) (361608196278049494698306125761334) companion_chunk_288 companion_suffix_320

theorem companion_suffix_256 : sumHi true (1:Fin 5) 256 624 ≤ (379113111440072173083585656076360) := by
  exact sumHi_le_add true (1:Fin 5) 256 32 592 (8311398942158909688622893411366) (370801712497913263394962762664994) companion_chunk_256 companion_suffix_288

theorem companion_suffix_224 : sumHi true (1:Fin 5) 224 656 ≤ (386620814840099917703835658509502) := by
  exact sumHi_le_add true (1:Fin 5) 224 32 624 (7507703400027744620250002433142) (379113111440072173083585656076360) companion_chunk_224 companion_suffix_256

theorem companion_suffix_192 : sumHi true (1:Fin 5) 192 688 ≤ (393397986305694720666963389879596) := by
  exact sumHi_le_add true (1:Fin 5) 192 32 656 (6777171465594802963127731370094) (386620814840099917703835658509502) companion_chunk_192 companion_suffix_224

theorem companion_suffix_160 : sumHi true (1:Fin 5) 160 720 ≤ (399512437591888911480436000262105) := by
  exact sumHi_le_add true (1:Fin 5) 160 32 688 (6114451286194190813472610382509) (393397986305694720666963389879596) companion_chunk_160 companion_suffix_192

theorem companion_suffix_128 : sumHi true (1:Fin 5) 128 752 ≤ (405026684912452191357745057083818) := by
  exact sumHi_le_add true (1:Fin 5) 128 32 720 (5514247320563279877309056821713) (399512437591888911480436000262105) companion_chunk_128 companion_suffix_160

theorem companion_suffix_96 : sumHi true (1:Fin 5) 96 784 ≤ (409998109323855249191421223608167) := by
  exact sumHi_le_add true (1:Fin 5) 96 32 752 (4971424411403057833676166524349) (405026684912452191357745057083818) companion_chunk_96 companion_suffix_128

theorem companion_suffix_64 : sumHi true (1:Fin 5) 64 816 ≤ (414479186557010036064991552369076) := by
  exact sumHi_le_add true (1:Fin 5) 64 32 784 (4481077233154786873570328760909) (409998109323855249191421223608167) companion_chunk_64 companion_suffix_96

theorem companion_suffix_32 : sumHi true (1:Fin 5) 32 848 ≤ (418517760432693516321910315822368) := by
  exact sumHi_le_add true (1:Fin 5) 32 32 816 (4038573875683480256918763453292) (414479186557010036064991552369076) companion_chunk_32 companion_suffix_64

theorem companion_suffix_0 : sumHi true (1:Fin 5) 0 880 ≤ (413137838624540855594068383916975) := by
  exact sumHi_le_add true (1:Fin 5) 0 32 848 (-5379921808152660727841931905393) (418517760432693516321910315822368) companion_chunk_0 companion_suffix_32

theorem companion_check : (totalGrid true (1:Fin 5)).hi ≤ rCompanionInteger * 10^24 := by
  apply totalGrid_le_of_parts true (1:Fin 5) (59656871333943580998365022) (413137838624540855594068383916975)
  · decide +kernel
  · exact companion_suffix_0
  · decide +kernel

theorem span_check :
    (spanExpr (1:Fin 5)).grid.hi ≤ rSpanInteger * 10^24 := by
  decide +kernel

end Section4Integration.Run2R1ScalarCertificates
