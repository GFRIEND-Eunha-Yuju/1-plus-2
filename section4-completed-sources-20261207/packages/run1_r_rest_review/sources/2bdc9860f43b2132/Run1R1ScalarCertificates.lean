import Section4Integration.Run1RScalarExpressions

/-! Kernel-checked outward rational bounds for original Run1 cell 1, group 1.
The actual R carrier includes the full upper +4/5 ramp and closed-left fee. -/
namespace Section4Integration.Run1R1ScalarCertificates
open Section4Integration.Run1RScalarExpressions
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

def rDiagonalNumerator : ℤ := 377129833960
def rCompanionInteger : ℤ := 389403679
def rSpanInteger : ℤ := 3945423945

theorem diagonal_chunk_0 : sumHi false (1:Fin 5) 0 32 ≤ (-17175344633834319542475) := by
  decide +kernel

theorem diagonal_chunk_32 : sumHi false (1:Fin 5) 32 32 ≤ (16915510578355873381500) := by
  decide +kernel

theorem diagonal_chunk_64 : sumHi false (1:Fin 5) 64 32 ≤ (16620670944474691683128) := by
  decide +kernel

theorem diagonal_chunk_96 : sumHi false (1:Fin 5) 96 32 ≤ (16336884048893451248570) := by
  decide +kernel

theorem diagonal_chunk_128 : sumHi false (1:Fin 5) 128 32 ≤ (16063495569910843020641) := by
  decide +kernel

theorem diagonal_chunk_160 : sumHi false (1:Fin 5) 160 32 ≤ (15799904462105749651189) := by
  decide +kernel

theorem diagonal_chunk_192 : sumHi false (1:Fin 5) 192 32 ≤ (15545556660105003647163) := by
  decide +kernel

theorem diagonal_chunk_224 : sumHi false (1:Fin 5) 224 32 ≤ (15299940057939887502287) := by
  decide +kernel

theorem diagonal_chunk_256 : sumHi false (1:Fin 5) 256 32 ≤ (15062580366054572816100) := by
  decide +kernel

theorem diagonal_chunk_288 : sumHi false (1:Fin 5) 288 32 ≤ (14833037595514771932555) := by
  decide +kernel

theorem diagonal_chunk_320 : sumHi false (1:Fin 5) 320 32 ≤ (14610903009202672277906) := by
  decide +kernel

theorem diagonal_chunk_352 : sumHi false (1:Fin 5) 352 32 ≤ (14395796435233781355406) := by
  decide +kernel

theorem diagonal_chunk_384 : sumHi false (1:Fin 5) 384 32 ≤ (14187363872120328756941) := by
  decide +kernel

theorem diagonal_chunk_416 : sumHi false (1:Fin 5) 416 32 ≤ (13985275336605022097134) := by
  decide +kernel

theorem diagonal_chunk_448 : sumHi false (1:Fin 5) 448 32 ≤ (13789222918619235425747) := by
  decide +kernel

theorem diagonal_chunk_480 : sumHi false (1:Fin 5) 480 32 ≤ (13598919016530685350471) := by
  decide +kernel

theorem diagonal_chunk_512 : sumHi false (1:Fin 5) 512 32 ≤ (13414094731590790654005) := by
  decide +kernel

theorem diagonal_chunk_544 : sumHi false (1:Fin 5) 544 32 ≤ (13234498404398897272783) := by
  decide +kernel

theorem diagonal_chunk_576 : sumHi false (1:Fin 5) 576 32 ≤ (13059894278956566030775) := by
  decide +kernel

theorem diagonal_chunk_608 : sumHi false (1:Fin 5) 608 32 ≤ (12890061281909916254080) := by
  decide +kernel

theorem diagonal_chunk_640 : sumHi false (1:Fin 5) 640 32 ≤ (12724791906128904496069) := by
  decide +kernel

theorem diagonal_chunk_672 : sumHi false (1:Fin 5) 672 32 ≤ (12563891189007965095032) := by
  decide +kernel

theorem diagonal_chunk_704 : sumHi false (1:Fin 5) 704 32 ≤ (12407175776891134581877) := by
  decide +kernel

theorem diagonal_chunk_736 : sumHi false (1:Fin 5) 736 32 ≤ (12254473067888487634565) := by
  decide +kernel

theorem diagonal_chunk_768 : sumHi false (1:Fin 5) 768 32 ≤ (12105620426098910706414) := by
  decide +kernel

theorem diagonal_chunk_800 : sumHi false (1:Fin 5) 800 32 ≤ (11960464460912684586274) := by
  decide +kernel

theorem diagonal_chunk_832 : sumHi false (1:Fin 5) 832 32 ≤ (11818860365653323563968) := by
  decide +kernel

theorem diagonal_chunk_864 : sumHi false (1:Fin 5) 864 16 ≤ (28826051200566712734947) := by
  decide +kernel

theorem diagonal_suffix_832 : sumHi false (1:Fin 5) 832 48 ≤ (40644911566220036298915) := by
  exact sumHi_le_add false (1:Fin 5) 832 32 16 (11818860365653323563968) (28826051200566712734947) diagonal_chunk_832 diagonal_chunk_864

theorem diagonal_suffix_800 : sumHi false (1:Fin 5) 800 80 ≤ (52605376027132720885189) := by
  exact sumHi_le_add false (1:Fin 5) 800 32 48 (11960464460912684586274) (40644911566220036298915) diagonal_chunk_800 diagonal_suffix_832

theorem diagonal_suffix_768 : sumHi false (1:Fin 5) 768 112 ≤ (64710996453231631591603) := by
  exact sumHi_le_add false (1:Fin 5) 768 32 80 (12105620426098910706414) (52605376027132720885189) diagonal_chunk_768 diagonal_suffix_800

theorem diagonal_suffix_736 : sumHi false (1:Fin 5) 736 144 ≤ (76965469521120119226168) := by
  exact sumHi_le_add false (1:Fin 5) 736 32 112 (12254473067888487634565) (64710996453231631591603) diagonal_chunk_736 diagonal_suffix_768

theorem diagonal_suffix_704 : sumHi false (1:Fin 5) 704 176 ≤ (89372645298011253808045) := by
  exact sumHi_le_add false (1:Fin 5) 704 32 144 (12407175776891134581877) (76965469521120119226168) diagonal_chunk_704 diagonal_suffix_736

theorem diagonal_suffix_672 : sumHi false (1:Fin 5) 672 208 ≤ (101936536487019218903077) := by
  exact sumHi_le_add false (1:Fin 5) 672 32 176 (12563891189007965095032) (89372645298011253808045) diagonal_chunk_672 diagonal_suffix_704

theorem diagonal_suffix_640 : sumHi false (1:Fin 5) 640 240 ≤ (114661328393148123399146) := by
  exact sumHi_le_add false (1:Fin 5) 640 32 208 (12724791906128904496069) (101936536487019218903077) diagonal_chunk_640 diagonal_suffix_672

theorem diagonal_suffix_608 : sumHi false (1:Fin 5) 608 272 ≤ (127551389675058039653226) := by
  exact sumHi_le_add false (1:Fin 5) 608 32 240 (12890061281909916254080) (114661328393148123399146) diagonal_chunk_608 diagonal_suffix_640

theorem diagonal_suffix_576 : sumHi false (1:Fin 5) 576 304 ≤ (140611283954014605684001) := by
  exact sumHi_le_add false (1:Fin 5) 576 32 272 (13059894278956566030775) (127551389675058039653226) diagonal_chunk_576 diagonal_suffix_608

theorem diagonal_suffix_544 : sumHi false (1:Fin 5) 544 336 ≤ (153845782358413502956784) := by
  exact sumHi_le_add false (1:Fin 5) 544 32 304 (13234498404398897272783) (140611283954014605684001) diagonal_chunk_544 diagonal_suffix_576

theorem diagonal_suffix_512 : sumHi false (1:Fin 5) 512 368 ≤ (167259877090004293610789) := by
  exact sumHi_le_add false (1:Fin 5) 512 32 336 (13414094731590790654005) (153845782358413502956784) diagonal_chunk_512 diagonal_suffix_544

theorem diagonal_suffix_480 : sumHi false (1:Fin 5) 480 400 ≤ (180858796106534978961260) := by
  exact sumHi_le_add false (1:Fin 5) 480 32 368 (13598919016530685350471) (167259877090004293610789) diagonal_chunk_480 diagonal_suffix_512

theorem diagonal_suffix_448 : sumHi false (1:Fin 5) 448 432 ≤ (194648019025154214387007) := by
  exact sumHi_le_add false (1:Fin 5) 448 32 400 (13789222918619235425747) (180858796106534978961260) diagonal_chunk_448 diagonal_suffix_480

theorem diagonal_suffix_416 : sumHi false (1:Fin 5) 416 464 ≤ (208633294361759236484141) := by
  exact sumHi_le_add false (1:Fin 5) 416 32 432 (13985275336605022097134) (194648019025154214387007) diagonal_chunk_416 diagonal_suffix_448

theorem diagonal_suffix_384 : sumHi false (1:Fin 5) 384 496 ≤ (222820658233879565241082) := by
  exact sumHi_le_add false (1:Fin 5) 384 32 464 (14187363872120328756941) (208633294361759236484141) diagonal_chunk_384 diagonal_suffix_416

theorem diagonal_suffix_352 : sumHi false (1:Fin 5) 352 528 ≤ (237216454669113346596488) := by
  exact sumHi_le_add false (1:Fin 5) 352 32 496 (14395796435233781355406) (222820658233879565241082) diagonal_chunk_352 diagonal_suffix_384

theorem diagonal_suffix_320 : sumHi false (1:Fin 5) 320 560 ≤ (251827357678316018874394) := by
  exact sumHi_le_add false (1:Fin 5) 320 32 528 (14610903009202672277906) (237216454669113346596488) diagonal_chunk_320 diagonal_suffix_352

theorem diagonal_suffix_288 : sumHi false (1:Fin 5) 288 592 ≤ (266660395273830790806949) := by
  exact sumHi_le_add false (1:Fin 5) 288 32 560 (14833037595514771932555) (251827357678316018874394) diagonal_chunk_288 diagonal_suffix_320

theorem diagonal_suffix_256 : sumHi false (1:Fin 5) 256 624 ≤ (281722975639885363623049) := by
  exact sumHi_le_add false (1:Fin 5) 256 32 592 (15062580366054572816100) (266660395273830790806949) diagonal_chunk_256 diagonal_suffix_288

theorem diagonal_suffix_224 : sumHi false (1:Fin 5) 224 656 ≤ (297022915697825251125336) := by
  exact sumHi_le_add false (1:Fin 5) 224 32 624 (15299940057939887502287) (281722975639885363623049) diagonal_chunk_224 diagonal_suffix_256

theorem diagonal_suffix_192 : sumHi false (1:Fin 5) 192 688 ≤ (312568472357930254772499) := by
  exact sumHi_le_add false (1:Fin 5) 192 32 656 (15545556660105003647163) (297022915697825251125336) diagonal_chunk_192 diagonal_suffix_224

theorem diagonal_suffix_160 : sumHi false (1:Fin 5) 160 720 ≤ (328368376820036004423688) := by
  exact sumHi_le_add false (1:Fin 5) 160 32 688 (15799904462105749651189) (312568472357930254772499) diagonal_chunk_160 diagonal_suffix_192

theorem diagonal_suffix_128 : sumHi false (1:Fin 5) 128 752 ≤ (344431872389946847444329) := by
  exact sumHi_le_add false (1:Fin 5) 128 32 720 (16063495569910843020641) (328368376820036004423688) diagonal_chunk_128 diagonal_suffix_160

theorem diagonal_suffix_96 : sumHi false (1:Fin 5) 96 784 ≤ (360768756438840298692899) := by
  exact sumHi_le_add false (1:Fin 5) 96 32 752 (16336884048893451248570) (344431872389946847444329) diagonal_chunk_96 diagonal_suffix_128

theorem diagonal_suffix_64 : sumHi false (1:Fin 5) 64 816 ≤ (377389427383314990376027) := by
  exact sumHi_le_add false (1:Fin 5) 64 32 784 (16620670944474691683128) (360768756438840298692899) diagonal_chunk_64 diagonal_suffix_96

theorem diagonal_suffix_32 : sumHi false (1:Fin 5) 32 848 ≤ (394304937961670863757527) := by
  exact sumHi_le_add false (1:Fin 5) 32 32 816 (16915510578355873381500) (377389427383314990376027) diagonal_chunk_32 diagonal_suffix_64

theorem diagonal_suffix_0 : sumHi false (1:Fin 5) 0 880 ≤ (377129593327836544215052) := by
  exact sumHi_le_add false (1:Fin 5) 0 32 848 (-17175344633834319542475) (394304937961670863757527) diagonal_chunk_0 diagonal_suffix_32

theorem diagonal_check : (totalGrid false (1:Fin 5)).hi ≤ rDiagonalNumerator * 10^12 := by
  apply totalGrid_le_of_parts false (1:Fin 5) (240631288071646509) (377129593327836544215052)
  · decide +kernel
  · exact diagonal_suffix_0
  · decide +kernel

theorem companion_chunk_0 : sumHi true (1:Fin 5) 0 32 ≤ (-5071707924952107274479451189735) := by
  decide +kernel

theorem companion_chunk_32 : sumHi true (1:Fin 5) 32 32 ≤ (3810732822651541197465956306738) := by
  decide +kernel

theorem companion_chunk_64 : sumHi true (1:Fin 5) 64 32 ≤ (4227882569104098640344198272274) := by
  decide +kernel

theorem companion_chunk_96 : sumHi true (1:Fin 5) 96 32 ≤ (4690111470849695525867037907578) := by
  decide +kernel

theorem companion_chunk_128 : sumHi true (1:Fin 5) 128 32 ≤ (5201781319067140380460495661182) := by
  decide +kernel

theorem companion_chunk_160 : sumHi true (1:Fin 5) 160 32 ≤ (5767511126334760760902694088341) := by
  decide +kernel

theorem companion_chunk_192 : sumHi true (1:Fin 5) 192 32 ≤ (6392135980084407639590410618866) := by
  decide +kernel

theorem companion_chunk_224 : sumHi true (1:Fin 5) 224 32 ≤ (7080641529612539245963545360156) := by
  decide +kernel

theorem companion_chunk_256 : sumHi true (1:Fin 5) 256 32 ≤ (7838065852042884049160702900089) := by
  decide +kernel

theorem companion_chunk_288 : sumHi true (1:Fin 5) 288 32 ≤ (8669358015071017194091386085947) := by
  decide +kernel

theorem companion_chunk_320 : sumHi true (1:Fin 5) 320 32 ≤ (9579179539874806196275810418613) := by
  decide +kernel

theorem companion_chunk_352 : sumHi true (1:Fin 5) 352 32 ≤ (10571630977346997010913895996687) := by
  decide +kernel

theorem companion_chunk_384 : sumHi true (1:Fin 5) 384 32 ≤ (11649880703753992178374555229110) := by
  decide +kernel

theorem companion_chunk_416 : sumHi true (1:Fin 5) 416 32 ≤ (12815666510680277966856894016296) := by
  decide +kernel

theorem companion_chunk_448 : sumHi true (1:Fin 5) 448 32 ≤ (14068632216897201128159470005904) := by
  decide +kernel

theorem companion_chunk_480 : sumHi true (1:Fin 5) 480 32 ≤ (15405450867334237358117380510134) := by
  decide +kernel

theorem companion_chunk_512 : sumHi true (1:Fin 5) 512 32 ≤ (16818672470494879092340621839843) := by
  decide +kernel

theorem companion_chunk_544 : sumHi true (1:Fin 5) 544 32 ≤ (18295216849990337320079327645737) := by
  decide +kernel

theorem companion_chunk_576 : sumHi true (1:Fin 5) 576 32 ≤ (19814410015870645099893469555179) := by
  decide +kernel

theorem companion_chunk_608 : sumHi true (1:Fin 5) 608 32 ≤ (21345434181802366429595444985134) := by
  decide +kernel

theorem companion_chunk_640 : sumHi true (1:Fin 5) 640 32 ≤ (22844025489300092027114834720404) := by
  decide +kernel

theorem companion_chunk_672 : sumHi true (1:Fin 5) 672 32 ≤ (24248207515662351389693505934605) := by
  decide +kernel

theorem companion_chunk_704 : sumHi true (1:Fin 5) 704 32 ≤ (25472790018852060365096459927156) := by
  decide +kernel

theorem companion_chunk_736 : sumHi true (1:Fin 5) 736 32 ≤ (26402287646350772372805727694661) := by
  decide +kernel

theorem companion_chunk_768 : sumHi true (1:Fin 5) 768 32 ≤ (26881818093162863745786087263490) := by
  decide +kernel

theorem companion_chunk_800 : sumHi true (1:Fin 5) 800 32 ≤ (26705417814852069547131861572448) := by
  decide +kernel

theorem companion_chunk_832 : sumHi true (1:Fin 5) 832 32 ≤ (25601058722604879739683155216783) := by
  decide +kernel

theorem companion_chunk_864 : sumHi true (1:Fin 5) 864 16 ≤ (12277326612908673756743280793660) := by
  decide +kernel

theorem companion_suffix_832 : sumHi true (1:Fin 5) 832 48 ≤ (37878385335513553496426436010443) := by
  exact sumHi_le_add true (1:Fin 5) 832 32 16 (25601058722604879739683155216783) (12277326612908673756743280793660) companion_chunk_832 companion_chunk_864

theorem companion_suffix_800 : sumHi true (1:Fin 5) 800 80 ≤ (64583803150365623043558297582891) := by
  exact sumHi_le_add true (1:Fin 5) 800 32 48 (26705417814852069547131861572448) (37878385335513553496426436010443) companion_chunk_800 companion_suffix_832

theorem companion_suffix_768 : sumHi true (1:Fin 5) 768 112 ≤ (91465621243528486789344384846381) := by
  exact sumHi_le_add true (1:Fin 5) 768 32 80 (26881818093162863745786087263490) (64583803150365623043558297582891) companion_chunk_768 companion_suffix_800

theorem companion_suffix_736 : sumHi true (1:Fin 5) 736 144 ≤ (117867908889879259162150112541042) := by
  exact sumHi_le_add true (1:Fin 5) 736 32 112 (26402287646350772372805727694661) (91465621243528486789344384846381) companion_chunk_736 companion_suffix_768

theorem companion_suffix_704 : sumHi true (1:Fin 5) 704 176 ≤ (143340698908731319527246572468198) := by
  exact sumHi_le_add true (1:Fin 5) 704 32 144 (25472790018852060365096459927156) (117867908889879259162150112541042) companion_chunk_704 companion_suffix_736

theorem companion_suffix_672 : sumHi true (1:Fin 5) 672 208 ≤ (167588906424393670916940078402803) := by
  exact sumHi_le_add true (1:Fin 5) 672 32 176 (24248207515662351389693505934605) (143340698908731319527246572468198) companion_chunk_672 companion_suffix_704

theorem companion_suffix_640 : sumHi true (1:Fin 5) 640 240 ≤ (190432931913693762944054913123207) := by
  exact sumHi_le_add true (1:Fin 5) 640 32 208 (22844025489300092027114834720404) (167588906424393670916940078402803) companion_chunk_640 companion_suffix_672

theorem companion_suffix_608 : sumHi true (1:Fin 5) 608 272 ≤ (211778366095496129373650358108341) := by
  exact sumHi_le_add true (1:Fin 5) 608 32 240 (21345434181802366429595444985134) (190432931913693762944054913123207) companion_chunk_608 companion_suffix_640

theorem companion_suffix_576 : sumHi true (1:Fin 5) 576 304 ≤ (231592776111366774473543827663520) := by
  exact sumHi_le_add true (1:Fin 5) 576 32 272 (19814410015870645099893469555179) (211778366095496129373650358108341) companion_chunk_576 companion_suffix_608

theorem companion_suffix_544 : sumHi true (1:Fin 5) 544 336 ≤ (249887992961357111793623155309257) := by
  exact sumHi_le_add true (1:Fin 5) 544 32 304 (18295216849990337320079327645737) (231592776111366774473543827663520) companion_chunk_544 companion_suffix_576

theorem companion_suffix_512 : sumHi true (1:Fin 5) 512 368 ≤ (266706665431851990885963777149100) := by
  exact sumHi_le_add true (1:Fin 5) 512 32 336 (16818672470494879092340621839843) (249887992961357111793623155309257) companion_chunk_512 companion_suffix_544

theorem companion_suffix_480 : sumHi true (1:Fin 5) 480 400 ≤ (282112116299186228244081157659234) := by
  exact sumHi_le_add true (1:Fin 5) 480 32 368 (15405450867334237358117380510134) (266706665431851990885963777149100) companion_chunk_480 companion_suffix_512

theorem companion_suffix_448 : sumHi true (1:Fin 5) 448 432 ≤ (296180748516083429372240627665138) := by
  exact sumHi_le_add true (1:Fin 5) 448 32 400 (14068632216897201128159470005904) (282112116299186228244081157659234) companion_chunk_448 companion_suffix_480

theorem companion_suffix_416 : sumHi true (1:Fin 5) 416 464 ≤ (308996415026763707339097521681434) := by
  exact sumHi_le_add true (1:Fin 5) 416 32 432 (12815666510680277966856894016296) (296180748516083429372240627665138) companion_chunk_416 companion_suffix_448

theorem companion_suffix_384 : sumHi true (1:Fin 5) 384 496 ≤ (320646295730517699517472076910544) := by
  exact sumHi_le_add true (1:Fin 5) 384 32 464 (11649880703753992178374555229110) (308996415026763707339097521681434) companion_chunk_384 companion_suffix_416

theorem companion_suffix_352 : sumHi true (1:Fin 5) 352 528 ≤ (331217926707864696528385972907231) := by
  exact sumHi_le_add true (1:Fin 5) 352 32 496 (10571630977346997010913895996687) (320646295730517699517472076910544) companion_chunk_352 companion_suffix_384

theorem companion_suffix_320 : sumHi true (1:Fin 5) 320 560 ≤ (340797106247739502724661783325844) := by
  exact sumHi_le_add true (1:Fin 5) 320 32 528 (9579179539874806196275810418613) (331217926707864696528385972907231) companion_chunk_320 companion_suffix_352

theorem companion_suffix_288 : sumHi true (1:Fin 5) 288 592 ≤ (349466464262810519918753169411791) := by
  exact sumHi_le_add true (1:Fin 5) 288 32 560 (8669358015071017194091386085947) (340797106247739502724661783325844) companion_chunk_288 companion_suffix_320

theorem companion_suffix_256 : sumHi true (1:Fin 5) 256 624 ≤ (357304530114853403967913872311880) := by
  exact sumHi_le_add true (1:Fin 5) 256 32 592 (7838065852042884049160702900089) (349466464262810519918753169411791) companion_chunk_256 companion_suffix_288

theorem companion_suffix_224 : sumHi true (1:Fin 5) 224 656 ≤ (364385171644465943213877417672036) := by
  exact sumHi_le_add true (1:Fin 5) 224 32 624 (7080641529612539245963545360156) (357304530114853403967913872311880) companion_chunk_224 companion_suffix_256

theorem companion_suffix_192 : sumHi true (1:Fin 5) 192 688 ≤ (370777307624550350853467828290902) := by
  exact sumHi_le_add true (1:Fin 5) 192 32 656 (6392135980084407639590410618866) (364385171644465943213877417672036) companion_chunk_192 companion_suffix_224

theorem companion_suffix_160 : sumHi true (1:Fin 5) 160 720 ≤ (376544818750885111614370522379243) := by
  exact sumHi_le_add true (1:Fin 5) 160 32 688 (5767511126334760760902694088341) (370777307624550350853467828290902) companion_chunk_160 companion_suffix_192

theorem companion_suffix_128 : sumHi true (1:Fin 5) 128 752 ≤ (381746600069952251994831018040425) := by
  exact sumHi_le_add true (1:Fin 5) 128 32 720 (5201781319067140380460495661182) (376544818750885111614370522379243) companion_chunk_128 companion_suffix_160

theorem companion_suffix_96 : sumHi true (1:Fin 5) 96 784 ≤ (386436711540801947520698055948003) := by
  exact sumHi_le_add true (1:Fin 5) 96 32 752 (4690111470849695525867037907578) (381746600069952251994831018040425) companion_chunk_96 companion_suffix_128

theorem companion_suffix_64 : sumHi true (1:Fin 5) 64 816 ≤ (390664594109906046161042254220277) := by
  exact sumHi_le_add true (1:Fin 5) 64 32 784 (4227882569104098640344198272274) (386436711540801947520698055948003) companion_chunk_64 companion_suffix_96

theorem companion_suffix_32 : sumHi true (1:Fin 5) 32 848 ≤ (394475326932557587358508210527015) := by
  exact sumHi_le_add true (1:Fin 5) 32 32 816 (3810732822651541197465956306738) (390664594109906046161042254220277) companion_chunk_32 companion_suffix_64

theorem companion_suffix_0 : sumHi true (1:Fin 5) 0 880 ≤ (389403619007605480084028759337280) := by
  exact sumHi_le_add true (1:Fin 5) 0 32 848 (-5071707924952107274479451189735) (394475326932557587358508210527015) companion_chunk_0 companion_suffix_32

theorem companion_check : (totalGrid true (1:Fin 5)).hi ≤ rCompanionInteger * 10^24 := by
  apply totalGrid_le_of_parts true (1:Fin 5) (59656871333943580998365022) (389403619007605480084028759337280)
  · decide +kernel
  · exact companion_suffix_0
  · decide +kernel

theorem span_check :
    (spanExpr (1:Fin 5)).grid.hi ≤ rSpanInteger * 10^24 := by
  decide +kernel

end Section4Integration.Run1R1ScalarCertificates
