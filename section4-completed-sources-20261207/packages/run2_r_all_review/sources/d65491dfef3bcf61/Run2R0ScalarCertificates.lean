import Section4Integration.Run2RScalarExpressions

/-! Kernel-checked outward rational bounds for original Run1 source index2, group 0.
The actual R carrier includes the full upper +4/5 ramp and closed-left fee. -/
namespace Section4Integration.Run2R0ScalarCertificates
open Section4Integration.Run2RScalarExpressions
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

def rDiagonalNumerator : ℤ := 486757489996
def rCompanionInteger : ℤ := 5097740852
def rSpanInteger : ℤ := 55376442687

theorem diagonal_chunk_0 : sumHi false (0:Fin 5) 0 32 ≤ (-17118601640117117516055) := by
  decide +kernel

theorem diagonal_chunk_32 : sumHi false (0:Fin 5) 32 32 ≤ (16840726472625450795584) := by
  decide +kernel

theorem diagonal_chunk_64 : sumHi false (0:Fin 5) 64 32 ≤ (16548714565149608973308) := by
  decide +kernel

theorem diagonal_chunk_96 : sumHi false (0:Fin 5) 96 32 ≤ (16267586412521970696213) := by
  decide +kernel

theorem diagonal_chunk_128 : sumHi false (0:Fin 5) 128 32 ≤ (15996701693159388460170) := by
  decide +kernel

theorem diagonal_chunk_160 : sumHi false (0:Fin 5) 160 32 ≤ (15735471638447934891130) := by
  decide +kernel

theorem diagonal_chunk_192 : sumHi false (0:Fin 5) 192 32 ≤ (15483353103858652033435) := by
  decide +kernel

theorem diagonal_chunk_224 : sumHi false (0:Fin 5) 224 32 ≤ (15239843798001708509964) := by
  decide +kernel

theorem diagonal_chunk_256 : sumHi false (0:Fin 5) 256 32 ≤ (15004478315623948913573) := by
  decide +kernel

theorem diagonal_chunk_288 : sumHi false (0:Fin 5) 288 32 ≤ (14776824750952562144078) := by
  decide +kernel

theorem diagonal_chunk_320 : sumHi false (0:Fin 5) 320 32 ≤ (14556481747644339161649) := by
  decide +kernel

theorem diagonal_chunk_352 : sumHi false (0:Fin 5) 352 32 ≤ (14343075890737517766485) := by
  decide +kernel

theorem diagonal_chunk_384 : sumHi false (0:Fin 5) 384 32 ≤ (14136259376449498097499) := by
  decide +kernel

theorem diagonal_chunk_416 : sumHi false (0:Fin 5) 416 32 ≤ (13935707914719023171332) := by
  decide +kernel

theorem diagonal_chunk_448 : sumHi false (0:Fin 5) 448 32 ≤ (13741118831488064460387) := by
  decide +kernel

theorem diagonal_chunk_480 : sumHi false (0:Fin 5) 480 32 ≤ (13552209345549045481813) := by
  decide +kernel

theorem diagonal_chunk_512 : sumHi false (0:Fin 5) 512 32 ≤ (13368714999983938854136) := by
  decide +kernel

theorem diagonal_chunk_544 : sumHi false (0:Fin 5) 544 32 ≤ (13190388231789352440253) := by
  decide +kernel

theorem diagonal_chunk_576 : sumHi false (0:Fin 5) 576 32 ≤ (13016997065823328120212) := by
  decide +kernel

theorem diagonal_chunk_608 : sumHi false (0:Fin 5) 608 32 ≤ (12848323921096480909980) := by
  decide +kernel

theorem diagonal_chunk_640 : sumHi false (0:Fin 5) 640 32 ≤ (12684164518890155468641) := by
  decide +kernel

theorem diagonal_chunk_672 : sumHi false (0:Fin 5) 672 32 ≤ (12524326883358122736400) := by
  decide +kernel

theorem diagonal_chunk_704 : sumHi false (0:Fin 5) 704 32 ≤ (12368630426243552467393) := by
  decide +kernel

theorem diagonal_chunk_736 : sumHi false (0:Fin 5) 736 32 ≤ (12216905108174776844734) := by
  decide +kernel

theorem diagonal_chunk_768 : sumHi false (0:Fin 5) 768 32 ≤ (12068990669727107274332) := by
  decide +kernel

theorem diagonal_chunk_800 : sumHi false (0:Fin 5) 800 32 ≤ (11924735926076922672631) := by
  decide +kernel

theorem diagonal_chunk_832 : sumHi false (0:Fin 5) 832 32 ≤ (11783998119644140010629) := by
  decide +kernel

theorem diagonal_chunk_864 : sumHi false (0:Fin 5) 864 32 ≤ (11646642325631045828229) := by
  decide +kernel

theorem diagonal_chunk_896 : sumHi false (0:Fin 5) 896 32 ≤ (11512540905827386873647) := by
  decide +kernel

theorem diagonal_chunk_928 : sumHi false (0:Fin 5) 928 32 ≤ (11381573006469756358507) := by
  decide +kernel

theorem diagonal_chunk_960 : sumHi false (0:Fin 5) 960 32 ≤ (11253624096322576311307) := by
  decide +kernel

theorem diagonal_chunk_992 : sumHi false (0:Fin 5) 992 32 ≤ (11128585541492412929894) := by
  decide +kernel

theorem diagonal_chunk_1024 : sumHi false (0:Fin 5) 1024 32 ≤ (11006354213800407606645) := by
  decide +kernel

theorem diagonal_chunk_1056 : sumHi false (0:Fin 5) 1056 32 ≤ (10886832129822246908991) := by
  decide +kernel

theorem diagonal_chunk_1088 : sumHi false (0:Fin 5) 1088 32 ≤ (10769926117963966567774) := by
  decide +kernel

theorem diagonal_chunk_1120 : sumHi false (0:Fin 5) 1120 32 ≤ (10655547511177342474295) := by
  decide +kernel

theorem diagonal_chunk_1152 : sumHi false (0:Fin 5) 1152 32 ≤ (10543611863132786088811) := by
  decide +kernel

theorem diagonal_chunk_1184 : sumHi false (0:Fin 5) 1184 26 ≤ (28935898143893302167723) := by
  decide +kernel

theorem diagonal_suffix_1152 : sumHi false (0:Fin 5) 1152 58 ≤ (39479510007026088256534) := by
  exact sumHi_le_add false (0:Fin 5) 1152 32 26 (10543611863132786088811) (28935898143893302167723) diagonal_chunk_1152 diagonal_chunk_1184

theorem diagonal_suffix_1120 : sumHi false (0:Fin 5) 1120 90 ≤ (50135057518203430730829) := by
  exact sumHi_le_add false (0:Fin 5) 1120 32 58 (10655547511177342474295) (39479510007026088256534) diagonal_chunk_1120 diagonal_suffix_1152

theorem diagonal_suffix_1088 : sumHi false (0:Fin 5) 1088 122 ≤ (60904983636167397298603) := by
  exact sumHi_le_add false (0:Fin 5) 1088 32 90 (10769926117963966567774) (50135057518203430730829) diagonal_chunk_1088 diagonal_suffix_1120

theorem diagonal_suffix_1056 : sumHi false (0:Fin 5) 1056 154 ≤ (71791815765989644207594) := by
  exact sumHi_le_add false (0:Fin 5) 1056 32 122 (10886832129822246908991) (60904983636167397298603) diagonal_chunk_1056 diagonal_suffix_1088

theorem diagonal_suffix_1024 : sumHi false (0:Fin 5) 1024 186 ≤ (82798169979790051814239) := by
  exact sumHi_le_add false (0:Fin 5) 1024 32 154 (11006354213800407606645) (71791815765989644207594) diagonal_chunk_1024 diagonal_suffix_1056

theorem diagonal_suffix_992 : sumHi false (0:Fin 5) 992 218 ≤ (93926755521282464744133) := by
  exact sumHi_le_add false (0:Fin 5) 992 32 186 (11128585541492412929894) (82798169979790051814239) diagonal_chunk_992 diagonal_suffix_1024

theorem diagonal_suffix_960 : sumHi false (0:Fin 5) 960 250 ≤ (105180379617605041055440) := by
  exact sumHi_le_add false (0:Fin 5) 960 32 218 (11253624096322576311307) (93926755521282464744133) diagonal_chunk_960 diagonal_suffix_992

theorem diagonal_suffix_928 : sumHi false (0:Fin 5) 928 282 ≤ (116561952624074797413947) := by
  exact sumHi_le_add false (0:Fin 5) 928 32 250 (11381573006469756358507) (105180379617605041055440) diagonal_chunk_928 diagonal_suffix_960

theorem diagonal_suffix_896 : sumHi false (0:Fin 5) 896 314 ≤ (128074493529902184287594) := by
  exact sumHi_le_add false (0:Fin 5) 896 32 282 (11512540905827386873647) (116561952624074797413947) diagonal_chunk_896 diagonal_suffix_928

theorem diagonal_suffix_864 : sumHi false (0:Fin 5) 864 346 ≤ (139721135855533230115823) := by
  exact sumHi_le_add false (0:Fin 5) 864 32 314 (11646642325631045828229) (128074493529902184287594) diagonal_chunk_864 diagonal_suffix_896

theorem diagonal_suffix_832 : sumHi false (0:Fin 5) 832 378 ≤ (151505133975177370126452) := by
  exact sumHi_le_add false (0:Fin 5) 832 32 346 (11783998119644140010629) (139721135855533230115823) diagonal_chunk_832 diagonal_suffix_864

theorem diagonal_suffix_800 : sumHi false (0:Fin 5) 800 410 ≤ (163429869901254292799083) := by
  exact sumHi_le_add false (0:Fin 5) 800 32 378 (11924735926076922672631) (151505133975177370126452) diagonal_chunk_800 diagonal_suffix_832

theorem diagonal_suffix_768 : sumHi false (0:Fin 5) 768 442 ≤ (175498860570981400073415) := by
  exact sumHi_le_add false (0:Fin 5) 768 32 410 (12068990669727107274332) (163429869901254292799083) diagonal_chunk_768 diagonal_suffix_800

theorem diagonal_suffix_736 : sumHi false (0:Fin 5) 736 474 ≤ (187715765679156176918149) := by
  exact sumHi_le_add false (0:Fin 5) 736 32 442 (12216905108174776844734) (175498860570981400073415) diagonal_chunk_736 diagonal_suffix_768

theorem diagonal_suffix_704 : sumHi false (0:Fin 5) 704 506 ≤ (200084396105399729385542) := by
  exact sumHi_le_add false (0:Fin 5) 704 32 474 (12368630426243552467393) (187715765679156176918149) diagonal_chunk_704 diagonal_suffix_736

theorem diagonal_suffix_672 : sumHi false (0:Fin 5) 672 538 ≤ (212608722988757852121942) := by
  exact sumHi_le_add false (0:Fin 5) 672 32 506 (12524326883358122736400) (200084396105399729385542) diagonal_chunk_672 diagonal_suffix_704

theorem diagonal_suffix_640 : sumHi false (0:Fin 5) 640 570 ≤ (225292887507648007590583) := by
  exact sumHi_le_add false (0:Fin 5) 640 32 538 (12684164518890155468641) (212608722988757852121942) diagonal_chunk_640 diagonal_suffix_672

theorem diagonal_suffix_608 : sumHi false (0:Fin 5) 608 602 ≤ (238141211428744488500563) := by
  exact sumHi_le_add false (0:Fin 5) 608 32 570 (12848323921096480909980) (225292887507648007590583) diagonal_chunk_608 diagonal_suffix_640

theorem diagonal_suffix_576 : sumHi false (0:Fin 5) 576 634 ≤ (251158208494567816620775) := by
  exact sumHi_le_add false (0:Fin 5) 576 32 602 (13016997065823328120212) (238141211428744488500563) diagonal_chunk_576 diagonal_suffix_608

theorem diagonal_suffix_544 : sumHi false (0:Fin 5) 544 666 ≤ (264348596726357169061028) := by
  exact sumHi_le_add false (0:Fin 5) 544 32 634 (13190388231789352440253) (251158208494567816620775) diagonal_chunk_544 diagonal_suffix_576

theorem diagonal_suffix_512 : sumHi false (0:Fin 5) 512 698 ≤ (277717311726341107915164) := by
  exact sumHi_le_add false (0:Fin 5) 512 32 666 (13368714999983938854136) (264348596726357169061028) diagonal_chunk_512 diagonal_suffix_544

theorem diagonal_suffix_480 : sumHi false (0:Fin 5) 480 730 ≤ (291269521071890153396977) := by
  exact sumHi_le_add false (0:Fin 5) 480 32 698 (13552209345549045481813) (277717311726341107915164) diagonal_chunk_480 diagonal_suffix_512

theorem diagonal_suffix_448 : sumHi false (0:Fin 5) 448 762 ≤ (305010639903378217857364) := by
  exact sumHi_le_add false (0:Fin 5) 448 32 730 (13741118831488064460387) (291269521071890153396977) diagonal_chunk_448 diagonal_suffix_480

theorem diagonal_suffix_416 : sumHi false (0:Fin 5) 416 794 ≤ (318946347818097241028696) := by
  exact sumHi_le_add false (0:Fin 5) 416 32 762 (13935707914719023171332) (305010639903378217857364) diagonal_chunk_416 diagonal_suffix_448

theorem diagonal_suffix_384 : sumHi false (0:Fin 5) 384 826 ≤ (333082607194546739126195) := by
  exact sumHi_le_add false (0:Fin 5) 384 32 794 (14136259376449498097499) (318946347818097241028696) diagonal_chunk_384 diagonal_suffix_416

theorem diagonal_suffix_352 : sumHi false (0:Fin 5) 352 858 ≤ (347425683085284256892680) := by
  exact sumHi_le_add false (0:Fin 5) 352 32 826 (14343075890737517766485) (333082607194546739126195) diagonal_chunk_352 diagonal_suffix_384

theorem diagonal_suffix_320 : sumHi false (0:Fin 5) 320 890 ≤ (361982164832928596054329) := by
  exact sumHi_le_add false (0:Fin 5) 320 32 858 (14556481747644339161649) (347425683085284256892680) diagonal_chunk_320 diagonal_suffix_352

theorem diagonal_suffix_288 : sumHi false (0:Fin 5) 288 922 ≤ (376758989583881158198407) := by
  exact sumHi_le_add false (0:Fin 5) 288 32 890 (14776824750952562144078) (361982164832928596054329) diagonal_chunk_288 diagonal_suffix_320

theorem diagonal_suffix_256 : sumHi false (0:Fin 5) 256 954 ≤ (391763467899505107111980) := by
  exact sumHi_le_add false (0:Fin 5) 256 32 922 (15004478315623948913573) (376758989583881158198407) diagonal_chunk_256 diagonal_suffix_288

theorem diagonal_suffix_224 : sumHi false (0:Fin 5) 224 986 ≤ (407003311697506815621944) := by
  exact sumHi_le_add false (0:Fin 5) 224 32 954 (15239843798001708509964) (391763467899505107111980) diagonal_chunk_224 diagonal_suffix_256

theorem diagonal_suffix_192 : sumHi false (0:Fin 5) 192 1018 ≤ (422486664801365467655379) := by
  exact sumHi_le_add false (0:Fin 5) 192 32 986 (15483353103858652033435) (407003311697506815621944) diagonal_chunk_192 diagonal_suffix_224

theorem diagonal_suffix_160 : sumHi false (0:Fin 5) 160 1050 ≤ (438222136439813402546509) := by
  exact sumHi_le_add false (0:Fin 5) 160 32 1018 (15735471638447934891130) (422486664801365467655379) diagonal_chunk_160 diagonal_suffix_192

theorem diagonal_suffix_128 : sumHi false (0:Fin 5) 128 1082 ≤ (454218838132972791006679) := by
  exact sumHi_le_add false (0:Fin 5) 128 32 1050 (15996701693159388460170) (438222136439813402546509) diagonal_chunk_128 diagonal_suffix_160

theorem diagonal_suffix_96 : sumHi false (0:Fin 5) 96 1114 ≤ (470486424545494761702892) := by
  exact sumHi_le_add false (0:Fin 5) 96 32 1082 (16267586412521970696213) (454218838132972791006679) diagonal_chunk_96 diagonal_suffix_128

theorem diagonal_suffix_64 : sumHi false (0:Fin 5) 64 1146 ≤ (487035139110644370676200) := by
  exact sumHi_le_add false (0:Fin 5) 64 32 1114 (16548714565149608973308) (470486424545494761702892) diagonal_chunk_64 diagonal_suffix_96

theorem diagonal_suffix_32 : sumHi false (0:Fin 5) 32 1178 ≤ (503875865583269821471784) := by
  exact sumHi_le_add false (0:Fin 5) 32 32 1146 (16840726472625450795584) (487035139110644370676200) diagonal_chunk_32 diagonal_suffix_64

theorem diagonal_suffix_0 : sumHi false (0:Fin 5) 0 1210 ≤ (486757263943152703955729) := by
  exact sumHi_le_add false (0:Fin 5) 0 32 1178 (-17118601640117117516055) (503875865583269821471784) diagonal_chunk_0 diagonal_suffix_32

theorem diagonal_check : (totalGrid false (0:Fin 5)).hi ≤ rDiagonalNumerator * 10^12 := by
  apply totalGrid_le_of_parts false (0:Fin 5) (226052175336137249) (486757263943152703955729)
  · decide +kernel
  · exact diagonal_suffix_0
  · decide +kernel

theorem companion_chunk_0 : sumHi true (0:Fin 5) 0 32 ≤ (-20088526866714390159470439190916) := by
  decide +kernel

theorem companion_chunk_32 : sumHi true (0:Fin 5) 32 32 ≤ (14939365250103649009475653293529) := by
  decide +kernel

theorem companion_chunk_64 : sumHi true (0:Fin 5) 64 32 ≤ (16619155570052844501588357130782) := by
  decide +kernel

theorem companion_chunk_96 : sumHi true (0:Fin 5) 96 32 ≤ (18492062344715914552526248363594) := by
  decide +kernel

theorem companion_chunk_128 : sumHi true (0:Fin 5) 128 32 ≤ (20580069150242106190561514703593) := by
  decide +kernel

theorem companion_chunk_160 : sumHi true (0:Fin 5) 160 32 ≤ (22907532978341714793811665709990) := by
  decide +kernel

theorem companion_chunk_192 : sumHi true (0:Fin 5) 192 32 ≤ (25501396346519493826247734997653) := by
  decide +kernel

theorem companion_chunk_224 : sumHi true (0:Fin 5) 224 32 ≤ (28391405172844949073126945143063) := by
  decide +kernel

theorem companion_chunk_256 : sumHi true (0:Fin 5) 256 32 ≤ (31610327509671137266785376001158) := by
  decide +kernel

theorem companion_chunk_288 : sumHi true (0:Fin 5) 288 32 ≤ (35194166150432994452238084363929) := by
  decide +kernel

theorem companion_chunk_320 : sumHi true (0:Fin 5) 320 32 ≤ (39182355370640986815322908086747) := by
  decide +kernel

theorem companion_chunk_352 : sumHi true (0:Fin 5) 352 32 ≤ (43617928446635184916722491742333) := by
  decide +kernel

theorem companion_chunk_384 : sumHi true (0:Fin 5) 384 32 ≤ (48547637866968692504482625318993) := by
  decide +kernel

theorem companion_chunk_416 : sumHi true (0:Fin 5) 416 32 ≤ (54022003995205322154426946712706) := by
  decide +kernel

theorem companion_chunk_448 : sumHi true (0:Fin 5) 448 32 ≤ (60095259954569980775455782337007) := by
  decide +kernel

theorem companion_chunk_480 : sumHi true (0:Fin 5) 480 32 ≤ (66825150166484026709426339083819) := by
  decide +kernel

theorem companion_chunk_512 : sumHi true (0:Fin 5) 512 32 ≤ (74272526624819834060227641984580) := by
  decide +kernel

theorem companion_chunk_544 : sumHi true (0:Fin 5) 544 32 ≤ (82500669780489933321124131145451) := by
  decide +kernel

theorem companion_chunk_576 : sumHi true (0:Fin 5) 576 32 ≤ (91574238767571428432603373075273) := by
  decide +kernel

theorem companion_chunk_608 : sumHi true (0:Fin 5) 608 32 ≤ (101557727245118590351108278651018) := by
  decide +kernel

theorem companion_chunk_640 : sumHi true (0:Fin 5) 640 32 ≤ (112513264600450701190076862347053) := by
  decide +kernel

theorem companion_chunk_672 : sumHi true (0:Fin 5) 672 32 ≤ (124497555417585223042267910078564) := by
  decide +kernel

theorem companion_chunk_704 : sumHi true (0:Fin 5) 704 32 ≤ (137557690098241725403845745687108) := by
  decide +kernel

theorem companion_chunk_736 : sumHi true (0:Fin 5) 736 32 ≤ (151725482684383553750227954627936) := by
  decide +kernel

theorem companion_chunk_768 : sumHi true (0:Fin 5) 768 32 ≤ (167009893618416801795543224425286) := by
  decide +kernel

theorem companion_chunk_800 : sumHi true (0:Fin 5) 800 32 ≤ (183386969457872063395611517815740) := by
  decide +kernel

theorem companion_chunk_832 : sumHi true (0:Fin 5) 832 32 ≤ (200786570872185598267731964264195) := by
  decide +kernel

theorem companion_chunk_864 : sumHi true (0:Fin 5) 864 32 ≤ (219074954947125642352541392952626) := by
  decide +kernel

theorem companion_chunk_896 : sumHi true (0:Fin 5) 896 32 ≤ (238032015613912598081184143989722) := by
  decide +kernel

theorem companion_chunk_928 : sumHi true (0:Fin 5) 928 32 ≤ (257321651232948548471479380467689) := by
  decide +kernel

theorem companion_chunk_960 : sumHi true (0:Fin 5) 960 32 ≤ (276453301017397341070762102499325) := by
  decide +kernel

theorem companion_chunk_992 : sumHi true (0:Fin 5) 992 32 ≤ (294732146610983297436265359284844) := by
  decide +kernel

theorem companion_chunk_1024 : sumHi true (0:Fin 5) 1024 32 ≤ (311194779270698596443468315897110) := by
  decide +kernel

theorem companion_chunk_1056 : sumHi true (0:Fin 5) 1056 32 ≤ (324526245361318907986508345121883) := by
  decide +kernel

theorem companion_chunk_1088 : sumHi true (0:Fin 5) 1088 32 ≤ (332953250485358818793657957444300) := by
  decide +kernel

theorem companion_chunk_1120 : sumHi true (0:Fin 5) 1120 32 ≤ (334106858292531894426547496637641) := by
  decide +kernel

theorem companion_chunk_1152 : sumHi true (0:Fin 5) 1152 32 ≤ (324846178097701547188574615498716) := by
  decide +kernel

theorem companion_chunk_1184 : sumHi true (0:Fin 5) 1184 26 ≤ (250679369860091912145419026155965) := by
  decide +kernel

theorem companion_suffix_1152 : sumHi true (0:Fin 5) 1152 58 ≤ (575525547957793459333993641654681) := by
  exact sumHi_le_add true (0:Fin 5) 1152 32 26 (324846178097701547188574615498716) (250679369860091912145419026155965) companion_chunk_1152 companion_chunk_1184

theorem companion_suffix_1120 : sumHi true (0:Fin 5) 1120 90 ≤ (909632406250325353760541138292322) := by
  exact sumHi_le_add true (0:Fin 5) 1120 32 58 (334106858292531894426547496637641) (575525547957793459333993641654681) companion_chunk_1120 companion_suffix_1152

theorem companion_suffix_1088 : sumHi true (0:Fin 5) 1088 122 ≤ (1242585656735684172554199095736622) := by
  exact sumHi_le_add true (0:Fin 5) 1088 32 90 (332953250485358818793657957444300) (909632406250325353760541138292322) companion_chunk_1088 companion_suffix_1120

theorem companion_suffix_1056 : sumHi true (0:Fin 5) 1056 154 ≤ (1567111902097003080540707440858505) := by
  exact sumHi_le_add true (0:Fin 5) 1056 32 122 (324526245361318907986508345121883) (1242585656735684172554199095736622) companion_chunk_1056 companion_suffix_1088

theorem companion_suffix_1024 : sumHi true (0:Fin 5) 1024 186 ≤ (1878306681367701676984175756755615) := by
  exact sumHi_le_add true (0:Fin 5) 1024 32 154 (311194779270698596443468315897110) (1567111902097003080540707440858505) companion_chunk_1024 companion_suffix_1056

theorem companion_suffix_992 : sumHi true (0:Fin 5) 992 218 ≤ (2173038827978684974420441116040459) := by
  exact sumHi_le_add true (0:Fin 5) 992 32 186 (294732146610983297436265359284844) (1878306681367701676984175756755615) companion_chunk_992 companion_suffix_1024

theorem companion_suffix_960 : sumHi true (0:Fin 5) 960 250 ≤ (2449492128996082315491203218539784) := by
  exact sumHi_le_add true (0:Fin 5) 960 32 218 (276453301017397341070762102499325) (2173038827978684974420441116040459) companion_chunk_960 companion_suffix_992

theorem companion_suffix_928 : sumHi true (0:Fin 5) 928 282 ≤ (2706813780229030863962682599007473) := by
  exact sumHi_le_add true (0:Fin 5) 928 32 250 (257321651232948548471479380467689) (2449492128996082315491203218539784) companion_chunk_928 companion_suffix_960

theorem companion_suffix_896 : sumHi true (0:Fin 5) 896 314 ≤ (2944845795842943462043866742997195) := by
  exact sumHi_le_add true (0:Fin 5) 896 32 282 (238032015613912598081184143989722) (2706813780229030863962682599007473) companion_chunk_896 companion_suffix_928

theorem companion_suffix_864 : sumHi true (0:Fin 5) 864 346 ≤ (3163920750790069104396408135949821) := by
  exact sumHi_le_add true (0:Fin 5) 864 32 314 (219074954947125642352541392952626) (2944845795842943462043866742997195) companion_chunk_864 companion_suffix_896

theorem companion_suffix_832 : sumHi true (0:Fin 5) 832 378 ≤ (3364707321662254702664140100214016) := by
  exact sumHi_le_add true (0:Fin 5) 832 32 346 (200786570872185598267731964264195) (3163920750790069104396408135949821) companion_chunk_832 companion_suffix_864

theorem companion_suffix_800 : sumHi true (0:Fin 5) 800 410 ≤ (3548094291120126766059751618029756) := by
  exact sumHi_le_add true (0:Fin 5) 800 32 378 (183386969457872063395611517815740) (3364707321662254702664140100214016) companion_chunk_800 companion_suffix_832

theorem companion_suffix_768 : sumHi true (0:Fin 5) 768 442 ≤ (3715104184738543567855294842455042) := by
  exact sumHi_le_add true (0:Fin 5) 768 32 410 (167009893618416801795543224425286) (3548094291120126766059751618029756) companion_chunk_768 companion_suffix_800

theorem companion_suffix_736 : sumHi true (0:Fin 5) 736 474 ≤ (3866829667422927121605522797082978) := by
  exact sumHi_le_add true (0:Fin 5) 736 32 442 (151725482684383553750227954627936) (3715104184738543567855294842455042) companion_chunk_736 companion_suffix_768

theorem companion_suffix_704 : sumHi true (0:Fin 5) 704 506 ≤ (4004387357521168847009368542770086) := by
  exact sumHi_le_add true (0:Fin 5) 704 32 474 (137557690098241725403845745687108) (3866829667422927121605522797082978) companion_chunk_704 companion_suffix_736

theorem companion_suffix_672 : sumHi true (0:Fin 5) 672 538 ≤ (4128884912938754070051636452848650) := by
  exact sumHi_le_add true (0:Fin 5) 672 32 506 (124497555417585223042267910078564) (4004387357521168847009368542770086) companion_chunk_672 companion_suffix_704

theorem companion_suffix_640 : sumHi true (0:Fin 5) 640 570 ≤ (4241398177539204771241713315195703) := by
  exact sumHi_le_add true (0:Fin 5) 640 32 538 (112513264600450701190076862347053) (4128884912938754070051636452848650) companion_chunk_640 companion_suffix_672

theorem companion_suffix_608 : sumHi true (0:Fin 5) 608 602 ≤ (4342955904784323361592821593846721) := by
  exact sumHi_le_add true (0:Fin 5) 608 32 570 (101557727245118590351108278651018) (4241398177539204771241713315195703) companion_chunk_608 companion_suffix_640

theorem companion_suffix_576 : sumHi true (0:Fin 5) 576 634 ≤ (4434530143551894790025424966921994) := by
  exact sumHi_le_add true (0:Fin 5) 576 32 602 (91574238767571428432603373075273) (4342955904784323361592821593846721) companion_chunk_576 companion_suffix_608

theorem companion_suffix_544 : sumHi true (0:Fin 5) 544 666 ≤ (4517030813332384723346549098067445) := by
  exact sumHi_le_add true (0:Fin 5) 544 32 634 (82500669780489933321124131145451) (4434530143551894790025424966921994) companion_chunk_544 companion_suffix_576

theorem companion_suffix_512 : sumHi true (0:Fin 5) 512 698 ≤ (4591303339957204557406776740052025) := by
  exact sumHi_le_add true (0:Fin 5) 512 32 666 (74272526624819834060227641984580) (4517030813332384723346549098067445) companion_chunk_512 companion_suffix_544

theorem companion_suffix_480 : sumHi true (0:Fin 5) 480 730 ≤ (4658128490123688584116203079135844) := by
  exact sumHi_le_add true (0:Fin 5) 480 32 698 (66825150166484026709426339083819) (4591303339957204557406776740052025) companion_chunk_480 companion_suffix_512

theorem companion_suffix_448 : sumHi true (0:Fin 5) 448 762 ≤ (4718223750078258564891658861472851) := by
  exact sumHi_le_add true (0:Fin 5) 448 32 730 (60095259954569980775455782337007) (4658128490123688584116203079135844) companion_chunk_448 companion_suffix_480

theorem companion_suffix_416 : sumHi true (0:Fin 5) 416 794 ≤ (4772245754073463887046085808185557) := by
  exact sumHi_le_add true (0:Fin 5) 416 32 762 (54022003995205322154426946712706) (4718223750078258564891658861472851) companion_chunk_416 companion_suffix_448

theorem companion_suffix_384 : sumHi true (0:Fin 5) 384 826 ≤ (4820793391940432579550568433504550) := by
  exact sumHi_le_add true (0:Fin 5) 384 32 794 (48547637866968692504482625318993) (4772245754073463887046085808185557) companion_chunk_384 companion_suffix_416

theorem companion_suffix_352 : sumHi true (0:Fin 5) 352 858 ≤ (4864411320387067764467290925246883) := by
  exact sumHi_le_add true (0:Fin 5) 352 32 826 (43617928446635184916722491742333) (4820793391940432579550568433504550) companion_chunk_352 companion_suffix_384

theorem companion_suffix_320 : sumHi true (0:Fin 5) 320 890 ≤ (4903593675757708751282613833333630) := by
  exact sumHi_le_add true (0:Fin 5) 320 32 858 (39182355370640986815322908086747) (4864411320387067764467290925246883) companion_chunk_320 companion_suffix_352

theorem companion_suffix_288 : sumHi true (0:Fin 5) 288 922 ≤ (4938787841908141745734851917697559) := by
  exact sumHi_le_add true (0:Fin 5) 288 32 890 (35194166150432994452238084363929) (4903593675757708751282613833333630) companion_chunk_288 companion_suffix_320

theorem companion_suffix_256 : sumHi true (0:Fin 5) 256 954 ≤ (4970398169417812883001637293698717) := by
  exact sumHi_le_add true (0:Fin 5) 256 32 922 (31610327509671137266785376001158) (4938787841908141745734851917697559) companion_chunk_256 companion_suffix_288

theorem companion_suffix_224 : sumHi true (0:Fin 5) 224 986 ≤ (4998789574590657832074764238841780) := by
  exact sumHi_le_add true (0:Fin 5) 224 32 954 (28391405172844949073126945143063) (4970398169417812883001637293698717) companion_chunk_224 companion_suffix_256

theorem companion_suffix_192 : sumHi true (0:Fin 5) 192 1018 ≤ (5024290970937177325901011973839433) := by
  exact sumHi_le_add true (0:Fin 5) 192 32 986 (25501396346519493826247734997653) (4998789574590657832074764238841780) companion_chunk_192 companion_suffix_224

theorem companion_suffix_160 : sumHi true (0:Fin 5) 160 1050 ≤ (5047198503915519040694823639549423) := by
  exact sumHi_le_add true (0:Fin 5) 160 32 1018 (22907532978341714793811665709990) (5024290970937177325901011973839433) companion_chunk_160 companion_suffix_192

theorem companion_suffix_128 : sumHi true (0:Fin 5) 128 1082 ≤ (5067778573065761146885385154253016) := by
  exact sumHi_le_add true (0:Fin 5) 128 32 1050 (20580069150242106190561514703593) (5047198503915519040694823639549423) companion_chunk_128 companion_suffix_160

theorem companion_suffix_96 : sumHi true (0:Fin 5) 96 1114 ≤ (5086270635410477061437911402616610) := by
  exact sumHi_le_add true (0:Fin 5) 96 32 1082 (18492062344715914552526248363594) (5067778573065761146885385154253016) companion_chunk_96 companion_suffix_128

theorem companion_suffix_64 : sumHi true (0:Fin 5) 64 1146 ≤ (5102889790980529905939499759747392) := by
  exact sumHi_le_add true (0:Fin 5) 64 32 1114 (16619155570052844501588357130782) (5086270635410477061437911402616610) companion_chunk_64 companion_suffix_96

theorem companion_suffix_32 : sumHi true (0:Fin 5) 32 1178 ≤ (5117829156230633554948975413040921) := by
  exact sumHi_le_add true (0:Fin 5) 32 32 1146 (14939365250103649009475653293529) (5102889790980529905939499759747392) companion_chunk_32 companion_suffix_64

theorem companion_suffix_0 : sumHi true (0:Fin 5) 0 1210 ≤ (5097740629363919164789504973850005) := by
  exact sumHi_le_add true (0:Fin 5) 0 32 1178 (-20088526866714390159470439190916) (5117829156230633554948975413040921) companion_chunk_0 companion_suffix_32

theorem companion_check : (totalGrid true (0:Fin 5)).hi ≤ rCompanionInteger * 10^24 := by
  apply totalGrid_le_of_parts true (0:Fin 5) (221776364540013837168066382) (5097740629363919164789504973850005)
  · decide +kernel
  · exact companion_suffix_0
  · decide +kernel

theorem span_check :
    (spanExpr (0:Fin 5)).grid.hi ≤ rSpanInteger * 10^24 := by
  decide +kernel

end Section4Integration.Run2R0ScalarCertificates
