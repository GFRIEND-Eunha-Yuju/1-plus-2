import Section4Integration.Run1RScalarExpressions

/-! Kernel-checked outward rational bounds for original Run1 cell 1, group 0.
The actual R carrier includes the full upper +4/5 ramp and closed-left fee. -/
namespace Section4Integration.Run1R0ScalarCertificates
open Section4Integration.Run1RScalarExpressions
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

def rDiagonalNumerator : ℤ := 488407599821
def rCompanionInteger : ℤ := 4803036551
def rSpanInteger : ℤ := 52021353632

theorem diagonal_chunk_0 : sumHi false (0:Fin 5) 0 32 ≤ (-17175344633834319542475) := by
  decide +kernel

theorem diagonal_chunk_32 : sumHi false (0:Fin 5) 32 32 ≤ (16915510578355873381500) := by
  decide +kernel

theorem diagonal_chunk_64 : sumHi false (0:Fin 5) 64 32 ≤ (16620670944474691683128) := by
  decide +kernel

theorem diagonal_chunk_96 : sumHi false (0:Fin 5) 96 32 ≤ (16336884048893451248570) := by
  decide +kernel

theorem diagonal_chunk_128 : sumHi false (0:Fin 5) 128 32 ≤ (16063495569910843020641) := by
  decide +kernel

theorem diagonal_chunk_160 : sumHi false (0:Fin 5) 160 32 ≤ (15799904462105749651189) := by
  decide +kernel

theorem diagonal_chunk_192 : sumHi false (0:Fin 5) 192 32 ≤ (15545556660105003647163) := by
  decide +kernel

theorem diagonal_chunk_224 : sumHi false (0:Fin 5) 224 32 ≤ (15299940057939887502287) := by
  decide +kernel

theorem diagonal_chunk_256 : sumHi false (0:Fin 5) 256 32 ≤ (15062580366054572816100) := by
  decide +kernel

theorem diagonal_chunk_288 : sumHi false (0:Fin 5) 288 32 ≤ (14833037595514771932555) := by
  decide +kernel

theorem diagonal_chunk_320 : sumHi false (0:Fin 5) 320 32 ≤ (14610903009202672277906) := by
  decide +kernel

theorem diagonal_chunk_352 : sumHi false (0:Fin 5) 352 32 ≤ (14395796435233781355406) := by
  decide +kernel

theorem diagonal_chunk_384 : sumHi false (0:Fin 5) 384 32 ≤ (14187363872120328756941) := by
  decide +kernel

theorem diagonal_chunk_416 : sumHi false (0:Fin 5) 416 32 ≤ (13985275336605022097134) := by
  decide +kernel

theorem diagonal_chunk_448 : sumHi false (0:Fin 5) 448 32 ≤ (13789222918619235425747) := by
  decide +kernel

theorem diagonal_chunk_480 : sumHi false (0:Fin 5) 480 32 ≤ (13598919016530685350471) := by
  decide +kernel

theorem diagonal_chunk_512 : sumHi false (0:Fin 5) 512 32 ≤ (13414094731590790654005) := by
  decide +kernel

theorem diagonal_chunk_544 : sumHi false (0:Fin 5) 544 32 ≤ (13234498404398897272783) := by
  decide +kernel

theorem diagonal_chunk_576 : sumHi false (0:Fin 5) 576 32 ≤ (13059894278956566030775) := by
  decide +kernel

theorem diagonal_chunk_608 : sumHi false (0:Fin 5) 608 32 ≤ (12890061281909916254080) := by
  decide +kernel

theorem diagonal_chunk_640 : sumHi false (0:Fin 5) 640 32 ≤ (12724791906128904496069) := by
  decide +kernel

theorem diagonal_chunk_672 : sumHi false (0:Fin 5) 672 32 ≤ (12563891189007965095032) := by
  decide +kernel

theorem diagonal_chunk_704 : sumHi false (0:Fin 5) 704 32 ≤ (12407175776891134581877) := by
  decide +kernel

theorem diagonal_chunk_736 : sumHi false (0:Fin 5) 736 32 ≤ (12254473067888487634565) := by
  decide +kernel

theorem diagonal_chunk_768 : sumHi false (0:Fin 5) 768 32 ≤ (12105620426098910706414) := by
  decide +kernel

theorem diagonal_chunk_800 : sumHi false (0:Fin 5) 800 32 ≤ (11960464460912684586274) := by
  decide +kernel

theorem diagonal_chunk_832 : sumHi false (0:Fin 5) 832 32 ≤ (11818860365653323563968) := by
  decide +kernel

theorem diagonal_chunk_864 : sumHi false (0:Fin 5) 864 32 ≤ (11680671310343642105678) := by
  decide +kernel

theorem diagonal_chunk_896 : sumHi false (0:Fin 5) 896 32 ≤ (11545767883854787272819) := by
  decide +kernel

theorem diagonal_chunk_928 : sumHi false (0:Fin 5) 928 32 ≤ (11414027581125557805627) := by
  decide +kernel

theorem diagonal_chunk_960 : sumHi false (0:Fin 5) 960 32 ≤ (11285334331527905569986) := by
  decide +kernel

theorem diagonal_chunk_992 : sumHi false (0:Fin 5) 992 32 ≤ (11159578064807315601196) := by
  decide +kernel

theorem diagonal_chunk_1024 : sumHi false (0:Fin 5) 1024 32 ≤ (11036654311347358974705) := by
  decide +kernel

theorem diagonal_chunk_1056 : sumHi false (0:Fin 5) 1056 32 ≤ (10916463833799195206668) := by
  decide +kernel

theorem diagonal_chunk_1088 : sumHi false (0:Fin 5) 1088 32 ≤ (10798912287381884020197) := by
  decide +kernel

theorem diagonal_chunk_1120 : sumHi false (0:Fin 5) 1120 32 ≤ (10683909906400470421148) := by
  decide +kernel

theorem diagonal_chunk_1152 : sumHi false (0:Fin 5) 1152 32 ≤ (10571371214748107534306) := by
  decide +kernel

theorem diagonal_chunk_1184 : sumHi false (0:Fin 5) 1184 26 ≤ (29011126336682824826419) := by
  decide +kernel

theorem diagonal_suffix_1152 : sumHi false (0:Fin 5) 1152 58 ≤ (39582497551430932360725) := by
  exact sumHi_le_add false (0:Fin 5) 1152 32 26 (10571371214748107534306) (29011126336682824826419) diagonal_chunk_1152 diagonal_chunk_1184

theorem diagonal_suffix_1120 : sumHi false (0:Fin 5) 1120 90 ≤ (50266407457831402781873) := by
  exact sumHi_le_add false (0:Fin 5) 1120 32 58 (10683909906400470421148) (39582497551430932360725) diagonal_chunk_1120 diagonal_suffix_1152

theorem diagonal_suffix_1088 : sumHi false (0:Fin 5) 1088 122 ≤ (61065319745213286802070) := by
  exact sumHi_le_add false (0:Fin 5) 1088 32 90 (10798912287381884020197) (50266407457831402781873) diagonal_chunk_1088 diagonal_suffix_1120

theorem diagonal_suffix_1056 : sumHi false (0:Fin 5) 1056 154 ≤ (71981783579012482008738) := by
  exact sumHi_le_add false (0:Fin 5) 1056 32 122 (10916463833799195206668) (61065319745213286802070) diagonal_chunk_1056 diagonal_suffix_1088

theorem diagonal_suffix_1024 : sumHi false (0:Fin 5) 1024 186 ≤ (83018437890359840983443) := by
  exact sumHi_le_add false (0:Fin 5) 1024 32 154 (11036654311347358974705) (71981783579012482008738) diagonal_chunk_1024 diagonal_suffix_1056

theorem diagonal_suffix_992 : sumHi false (0:Fin 5) 992 218 ≤ (94178015955167156584639) := by
  exact sumHi_le_add false (0:Fin 5) 992 32 186 (11159578064807315601196) (83018437890359840983443) diagonal_chunk_992 diagonal_suffix_1024

theorem diagonal_suffix_960 : sumHi false (0:Fin 5) 960 250 ≤ (105463350286695062154625) := by
  exact sumHi_le_add false (0:Fin 5) 960 32 218 (11285334331527905569986) (94178015955167156584639) diagonal_chunk_960 diagonal_suffix_992

theorem diagonal_suffix_928 : sumHi false (0:Fin 5) 928 282 ≤ (116877377867820619960252) := by
  exact sumHi_le_add false (0:Fin 5) 928 32 250 (11414027581125557805627) (105463350286695062154625) diagonal_chunk_928 diagonal_suffix_960

theorem diagonal_suffix_896 : sumHi false (0:Fin 5) 896 314 ≤ (128423145751675407233071) := by
  exact sumHi_le_add false (0:Fin 5) 896 32 282 (11545767883854787272819) (116877377867820619960252) diagonal_chunk_896 diagonal_suffix_928

theorem diagonal_suffix_864 : sumHi false (0:Fin 5) 864 346 ≤ (140103817062019049338749) := by
  exact sumHi_le_add false (0:Fin 5) 864 32 314 (11680671310343642105678) (128423145751675407233071) diagonal_chunk_864 diagonal_suffix_896

theorem diagonal_suffix_832 : sumHi false (0:Fin 5) 832 378 ≤ (151922677427672372902717) := by
  exact sumHi_le_add false (0:Fin 5) 832 32 346 (11818860365653323563968) (140103817062019049338749) diagonal_chunk_832 diagonal_suffix_864

theorem diagonal_suffix_800 : sumHi false (0:Fin 5) 800 410 ≤ (163883141888585057488991) := by
  exact sumHi_le_add false (0:Fin 5) 800 32 378 (11960464460912684586274) (151922677427672372902717) diagonal_chunk_800 diagonal_suffix_832

theorem diagonal_suffix_768 : sumHi false (0:Fin 5) 768 442 ≤ (175988762314683968195405) := by
  exact sumHi_le_add false (0:Fin 5) 768 32 410 (12105620426098910706414) (163883141888585057488991) diagonal_chunk_768 diagonal_suffix_800

theorem diagonal_suffix_736 : sumHi false (0:Fin 5) 736 474 ≤ (188243235382572455829970) := by
  exact sumHi_le_add false (0:Fin 5) 736 32 442 (12254473067888487634565) (175988762314683968195405) diagonal_chunk_736 diagonal_suffix_768

theorem diagonal_suffix_704 : sumHi false (0:Fin 5) 704 506 ≤ (200650411159463590411847) := by
  exact sumHi_le_add false (0:Fin 5) 704 32 474 (12407175776891134581877) (188243235382572455829970) diagonal_chunk_704 diagonal_suffix_736

theorem diagonal_suffix_672 : sumHi false (0:Fin 5) 672 538 ≤ (213214302348471555506879) := by
  exact sumHi_le_add false (0:Fin 5) 672 32 506 (12563891189007965095032) (200650411159463590411847) diagonal_chunk_672 diagonal_suffix_704

theorem diagonal_suffix_640 : sumHi false (0:Fin 5) 640 570 ≤ (225939094254600460002948) := by
  exact sumHi_le_add false (0:Fin 5) 640 32 538 (12724791906128904496069) (213214302348471555506879) diagonal_chunk_640 diagonal_suffix_672

theorem diagonal_suffix_608 : sumHi false (0:Fin 5) 608 602 ≤ (238829155536510376257028) := by
  exact sumHi_le_add false (0:Fin 5) 608 32 570 (12890061281909916254080) (225939094254600460002948) diagonal_chunk_608 diagonal_suffix_640

theorem diagonal_suffix_576 : sumHi false (0:Fin 5) 576 634 ≤ (251889049815466942287803) := by
  exact sumHi_le_add false (0:Fin 5) 576 32 602 (13059894278956566030775) (238829155536510376257028) diagonal_chunk_576 diagonal_suffix_608

theorem diagonal_suffix_544 : sumHi false (0:Fin 5) 544 666 ≤ (265123548219865839560586) := by
  exact sumHi_le_add false (0:Fin 5) 544 32 634 (13234498404398897272783) (251889049815466942287803) diagonal_chunk_544 diagonal_suffix_576

theorem diagonal_suffix_512 : sumHi false (0:Fin 5) 512 698 ≤ (278537642951456630214591) := by
  exact sumHi_le_add false (0:Fin 5) 512 32 666 (13414094731590790654005) (265123548219865839560586) diagonal_chunk_512 diagonal_suffix_544

theorem diagonal_suffix_480 : sumHi false (0:Fin 5) 480 730 ≤ (292136561967987315565062) := by
  exact sumHi_le_add false (0:Fin 5) 480 32 698 (13598919016530685350471) (278537642951456630214591) diagonal_chunk_480 diagonal_suffix_512

theorem diagonal_suffix_448 : sumHi false (0:Fin 5) 448 762 ≤ (305925784886606550990809) := by
  exact sumHi_le_add false (0:Fin 5) 448 32 730 (13789222918619235425747) (292136561967987315565062) diagonal_chunk_448 diagonal_suffix_480

theorem diagonal_suffix_416 : sumHi false (0:Fin 5) 416 794 ≤ (319911060223211573087943) := by
  exact sumHi_le_add false (0:Fin 5) 416 32 762 (13985275336605022097134) (305925784886606550990809) diagonal_chunk_416 diagonal_suffix_448

theorem diagonal_suffix_384 : sumHi false (0:Fin 5) 384 826 ≤ (334098424095331901844884) := by
  exact sumHi_le_add false (0:Fin 5) 384 32 794 (14187363872120328756941) (319911060223211573087943) diagonal_chunk_384 diagonal_suffix_416

theorem diagonal_suffix_352 : sumHi false (0:Fin 5) 352 858 ≤ (348494220530565683200290) := by
  exact sumHi_le_add false (0:Fin 5) 352 32 826 (14395796435233781355406) (334098424095331901844884) diagonal_chunk_352 diagonal_suffix_384

theorem diagonal_suffix_320 : sumHi false (0:Fin 5) 320 890 ≤ (363105123539768355478196) := by
  exact sumHi_le_add false (0:Fin 5) 320 32 858 (14610903009202672277906) (348494220530565683200290) diagonal_chunk_320 diagonal_suffix_352

theorem diagonal_suffix_288 : sumHi false (0:Fin 5) 288 922 ≤ (377938161135283127410751) := by
  exact sumHi_le_add false (0:Fin 5) 288 32 890 (14833037595514771932555) (363105123539768355478196) diagonal_chunk_288 diagonal_suffix_320

theorem diagonal_suffix_256 : sumHi false (0:Fin 5) 256 954 ≤ (393000741501337700226851) := by
  exact sumHi_le_add false (0:Fin 5) 256 32 922 (15062580366054572816100) (377938161135283127410751) diagonal_chunk_256 diagonal_suffix_288

theorem diagonal_suffix_224 : sumHi false (0:Fin 5) 224 986 ≤ (408300681559277587729138) := by
  exact sumHi_le_add false (0:Fin 5) 224 32 954 (15299940057939887502287) (393000741501337700226851) diagonal_chunk_224 diagonal_suffix_256

theorem diagonal_suffix_192 : sumHi false (0:Fin 5) 192 1018 ≤ (423846238219382591376301) := by
  exact sumHi_le_add false (0:Fin 5) 192 32 986 (15545556660105003647163) (408300681559277587729138) diagonal_chunk_192 diagonal_suffix_224

theorem diagonal_suffix_160 : sumHi false (0:Fin 5) 160 1050 ≤ (439646142681488341027490) := by
  exact sumHi_le_add false (0:Fin 5) 160 32 1018 (15799904462105749651189) (423846238219382591376301) diagonal_chunk_160 diagonal_suffix_192

theorem diagonal_suffix_128 : sumHi false (0:Fin 5) 128 1082 ≤ (455709638251399184048131) := by
  exact sumHi_le_add false (0:Fin 5) 128 32 1050 (16063495569910843020641) (439646142681488341027490) diagonal_chunk_128 diagonal_suffix_160

theorem diagonal_suffix_96 : sumHi false (0:Fin 5) 96 1114 ≤ (472046522300292635296701) := by
  exact sumHi_le_add false (0:Fin 5) 96 32 1082 (16336884048893451248570) (455709638251399184048131) diagonal_chunk_96 diagonal_suffix_128

theorem diagonal_suffix_64 : sumHi false (0:Fin 5) 64 1146 ≤ (488667193244767326979829) := by
  exact sumHi_le_add false (0:Fin 5) 64 32 1114 (16620670944474691683128) (472046522300292635296701) diagonal_chunk_64 diagonal_suffix_96

theorem diagonal_suffix_32 : sumHi false (0:Fin 5) 32 1178 ≤ (505582703823123200361329) := by
  exact sumHi_le_add false (0:Fin 5) 32 32 1146 (16915510578355873381500) (488667193244767326979829) diagonal_chunk_32 diagonal_suffix_64

theorem diagonal_suffix_0 : sumHi false (0:Fin 5) 0 1210 ≤ (488407359189288880818854) := by
  exact sumHi_le_add false (0:Fin 5) 0 32 1178 (-17175344633834319542475) (505582703823123200361329) diagonal_chunk_0 diagonal_suffix_32

theorem diagonal_check : (totalGrid false (0:Fin 5)).hi ≤ rDiagonalNumerator * 10^12 := by
  apply totalGrid_le_of_parts false (0:Fin 5) (240631288071646509) (488407359189288880818854)
  · decide +kernel
  · exact diagonal_suffix_0
  · decide +kernel

theorem companion_chunk_0 : sumHi true (0:Fin 5) 0 32 ≤ (-18937747765350182552064718440584) := by
  decide +kernel

theorem companion_chunk_32 : sumHi true (0:Fin 5) 32 32 ≤ (14096542537167333911727145216981) := by
  decide +kernel

theorem companion_chunk_64 : sumHi true (0:Fin 5) 64 32 ≤ (15680121775361967738255521862235) := by
  decide +kernel

theorem companion_chunk_96 : sumHi true (0:Fin 5) 96 32 ≤ (17445670415968651008817018879314) := by
  decide +kernel

theorem companion_chunk_128 : sumHi true (0:Fin 5) 128 32 ≤ (19413894664654177627937104457232) := by
  decide +kernel

theorem companion_chunk_160 : sumHi true (0:Fin 5) 160 32 ≤ (21607735775812572220449261529998) := by
  decide +kernel

theorem companion_chunk_192 : sumHi true (0:Fin 5) 192 32 ≤ (24052569600994302539000010647802) := by
  decide +kernel

theorem companion_chunk_224 : sumHi true (0:Fin 5) 224 32 ≤ (26776411562069599979556625726188) := by
  decide +kernel

theorem companion_chunk_256 : sumHi true (0:Fin 5) 256 32 ≤ (29810122417946637611283168321336) := by
  decide +kernel

theorem companion_chunk_288 : sumHi true (0:Fin 5) 288 32 ≤ (33187608236284809524824140432017) := by
  decide +kernel

theorem companion_chunk_320 : sumHi true (0:Fin 5) 320 32 ≤ (36946005390019477689013581968792) := by
  decide +kernel

theorem companion_chunk_352 : sumHi true (0:Fin 5) 352 32 ≤ (41125837992263746804340950399658) := by
  decide +kernel

theorem companion_chunk_384 : sumHi true (0:Fin 5) 384 32 ≤ (45771130730220714308462944338375) := by
  decide +kernel

theorem companion_chunk_416 : sumHi true (0:Fin 5) 416 32 ≤ (50929454261467668627546041816841) := by
  decide +kernel

theorem companion_chunk_448 : sumHi true (0:Fin 5) 448 32 ≤ (56651872813227591736969243430547) := by
  decide +kernel

theorem companion_chunk_480 : sumHi true (0:Fin 5) 480 32 ≤ (62992753889556454264339292991295) := by
  decide +kernel

theorem companion_chunk_512 : sumHi true (0:Fin 5) 512 32 ≤ (70009387419761952847796389622508) := by
  decide +kernel

theorem companion_chunk_544 : sumHi true (0:Fin 5) 544 32 ≤ (77761345478089824120229508514967) := by
  decide +kernel

theorem companion_chunk_576 : sumHi true (0:Fin 5) 576 32 ≤ (86309492853785822345671155967677) := by
  decide +kernel

theorem companion_chunk_608 : sumHi true (0:Fin 5) 608 32 ≤ (95714531955302394634152138502530) := by
  decide +kernel

theorem companion_chunk_640 : sumHi true (0:Fin 5) 640 32 ≤ (106034931137955201130770118863898) := by
  decide +kernel

theorem companion_chunk_672 : sumHi true (0:Fin 5) 672 32 ≤ (117324041439717340156658811638371) := by
  decide +kernel

theorem companion_chunk_704 : sumHi true (0:Fin 5) 704 32 ≤ (129626150202353912530883574595282) := by
  decide +kernel

theorem companion_chunk_736 : sumHi true (0:Fin 5) 736 32 ≤ (142971147710553540426263517265841) := by
  decide +kernel

theorem companion_chunk_768 : sumHi true (0:Fin 5) 768 32 ≤ (157367390420771555020874741018289) := by
  decide +kernel

theorem companion_chunk_800 : sumHi true (0:Fin 5) 800 32 ≤ (172792225990101353243632831972674) := by
  decide +kernel

theorem companion_chunk_832 : sumHi true (0:Fin 5) 832 32 ≤ (189179494033988831166534002610437) := by
  decide +kernel

theorem companion_chunk_864 : sumHi true (0:Fin 5) 864 32 ≤ (206403123263045515827487337665184) := by
  decide +kernel

theorem companion_chunk_896 : sumHi true (0:Fin 5) 896 32 ≤ (224255698801792578860707037956362) := by
  decide +kernel

theorem companion_chunk_928 : sumHi true (0:Fin 5) 928 32 ≤ (242420558324022261767833039381335) := by
  decide +kernel

theorem companion_chunk_960 : sumHi true (0:Fin 5) 960 32 ≤ (260435573345246424952204883511428) := by
  decide +kernel

theorem companion_chunk_992 : sumHi true (0:Fin 5) 992 32 ≤ (277646258620144507374012778199715) := by
  decide +kernel

theorem companion_chunk_1024 : sumHi true (0:Fin 5) 1024 32 ≤ (293145197543425142195943927192061) := by
  decide +kernel

theorem companion_chunk_1056 : sumHi true (0:Fin 5) 1056 32 ≤ (305693935791604373208539016448689) := by
  decide +kernel

theorem companion_chunk_1088 : sumHi true (0:Fin 5) 1088 32 ≤ (313622429513543797961754829066978) := by
  decide +kernel

theorem companion_chunk_1120 : sumHi true (0:Fin 5) 1120 32 ≤ (314699774877686919474140684490307) := by
  decide +kernel

theorem companion_chunk_1152 : sumHi true (0:Fin 5) 1152 32 ≤ (305968212017962361523920042955178) := by
  decide +kernel

theorem companion_chunk_1184 : sumHi true (0:Fin 5) 1184 26 ≤ (236105444067986289874817212927682) := by
  decide +kernel

theorem companion_suffix_1152 : sumHi true (0:Fin 5) 1152 58 ≤ (542073656085948651398737255882860) := by
  exact sumHi_le_add true (0:Fin 5) 1152 32 26 (305968212017962361523920042955178) (236105444067986289874817212927682) companion_chunk_1152 companion_chunk_1184

theorem companion_suffix_1120 : sumHi true (0:Fin 5) 1120 90 ≤ (856773430963635570872877940373167) := by
  exact sumHi_le_add true (0:Fin 5) 1120 32 58 (314699774877686919474140684490307) (542073656085948651398737255882860) companion_chunk_1120 companion_suffix_1152

theorem companion_suffix_1088 : sumHi true (0:Fin 5) 1088 122 ≤ (1170395860477179368834632769440145) := by
  exact sumHi_le_add true (0:Fin 5) 1088 32 90 (313622429513543797961754829066978) (856773430963635570872877940373167) companion_chunk_1088 companion_suffix_1120

theorem companion_suffix_1056 : sumHi true (0:Fin 5) 1056 154 ≤ (1476089796268783742043171785888834) := by
  exact sumHi_le_add true (0:Fin 5) 1056 32 122 (305693935791604373208539016448689) (1170395860477179368834632769440145) companion_chunk_1056 companion_suffix_1088

theorem companion_suffix_1024 : sumHi true (0:Fin 5) 1024 186 ≤ (1769234993812208884239115713080895) := by
  exact sumHi_le_add true (0:Fin 5) 1024 32 154 (293145197543425142195943927192061) (1476089796268783742043171785888834) companion_chunk_1024 companion_suffix_1056

theorem companion_suffix_992 : sumHi true (0:Fin 5) 992 218 ≤ (2046881252432353391613128491280610) := by
  exact sumHi_le_add true (0:Fin 5) 992 32 186 (277646258620144507374012778199715) (1769234993812208884239115713080895) companion_chunk_992 companion_suffix_1024

theorem companion_suffix_960 : sumHi true (0:Fin 5) 960 250 ≤ (2307316825777599816565333374792038) := by
  exact sumHi_le_add true (0:Fin 5) 960 32 218 (260435573345246424952204883511428) (2046881252432353391613128491280610) companion_chunk_960 companion_suffix_992

theorem companion_suffix_928 : sumHi true (0:Fin 5) 928 282 ≤ (2549737384101622078333166414173373) := by
  exact sumHi_le_add true (0:Fin 5) 928 32 250 (242420558324022261767833039381335) (2307316825777599816565333374792038) companion_chunk_928 companion_suffix_960

theorem companion_suffix_896 : sumHi true (0:Fin 5) 896 314 ≤ (2773993082903414657193873452129735) := by
  exact sumHi_le_add true (0:Fin 5) 896 32 282 (224255698801792578860707037956362) (2549737384101622078333166414173373) companion_chunk_896 companion_suffix_928

theorem companion_suffix_864 : sumHi true (0:Fin 5) 864 346 ≤ (2980396206166460173021360789794919) := by
  exact sumHi_le_add true (0:Fin 5) 864 32 314 (206403123263045515827487337665184) (2773993082903414657193873452129735) companion_chunk_864 companion_suffix_896

theorem companion_suffix_832 : sumHi true (0:Fin 5) 832 378 ≤ (3169575700200449004187894792405356) := by
  exact sumHi_le_add true (0:Fin 5) 832 32 346 (189179494033988831166534002610437) (2980396206166460173021360789794919) companion_chunk_832 companion_suffix_864

theorem companion_suffix_800 : sumHi true (0:Fin 5) 800 410 ≤ (3342367926190550357431527624378030) := by
  exact sumHi_le_add true (0:Fin 5) 800 32 378 (172792225990101353243632831972674) (3169575700200449004187894792405356) companion_chunk_800 companion_suffix_832

theorem companion_suffix_768 : sumHi true (0:Fin 5) 768 442 ≤ (3499735316611321912452402365396319) := by
  exact sumHi_le_add true (0:Fin 5) 768 32 410 (157367390420771555020874741018289) (3342367926190550357431527624378030) companion_chunk_768 companion_suffix_800

theorem companion_suffix_736 : sumHi true (0:Fin 5) 736 474 ≤ (3642706464321875452878665882662160) := by
  exact sumHi_le_add true (0:Fin 5) 736 32 442 (142971147710553540426263517265841) (3499735316611321912452402365396319) companion_chunk_736 companion_suffix_768

theorem companion_suffix_704 : sumHi true (0:Fin 5) 704 506 ≤ (3772332614524229365409549457257442) := by
  exact sumHi_le_add true (0:Fin 5) 704 32 474 (129626150202353912530883574595282) (3642706464321875452878665882662160) companion_chunk_704 companion_suffix_736

theorem companion_suffix_672 : sumHi true (0:Fin 5) 672 538 ≤ (3889656655963946705566208268895813) := by
  exact sumHi_le_add true (0:Fin 5) 672 32 506 (117324041439717340156658811638371) (3772332614524229365409549457257442) companion_chunk_672 companion_suffix_704

theorem companion_suffix_640 : sumHi true (0:Fin 5) 640 570 ≤ (3995691587101901906696978387759711) := by
  exact sumHi_le_add true (0:Fin 5) 640 32 538 (106034931137955201130770118863898) (3889656655963946705566208268895813) companion_chunk_640 companion_suffix_672

theorem companion_suffix_608 : sumHi true (0:Fin 5) 608 602 ≤ (4091406119057204301331130526262241) := by
  exact sumHi_le_add true (0:Fin 5) 608 32 570 (95714531955302394634152138502530) (3995691587101901906696978387759711) companion_chunk_608 companion_suffix_640

theorem companion_suffix_576 : sumHi true (0:Fin 5) 576 634 ≤ (4177715611910990123676801682229918) := by
  exact sumHi_le_add true (0:Fin 5) 576 32 602 (86309492853785822345671155967677) (4091406119057204301331130526262241) companion_chunk_576 companion_suffix_608

theorem companion_suffix_544 : sumHi true (0:Fin 5) 544 666 ≤ (4255476957389079947797031190744885) := by
  exact sumHi_le_add true (0:Fin 5) 544 32 634 (77761345478089824120229508514967) (4177715611910990123676801682229918) companion_chunk_544 companion_suffix_576

theorem companion_suffix_512 : sumHi true (0:Fin 5) 512 698 ≤ (4325486344808841900644827580367393) := by
  exact sumHi_le_add true (0:Fin 5) 512 32 666 (70009387419761952847796389622508) (4255476957389079947797031190744885) companion_chunk_512 companion_suffix_544

theorem companion_suffix_480 : sumHi true (0:Fin 5) 480 730 ≤ (4388479098698398354909166873358688) := by
  exact sumHi_le_add true (0:Fin 5) 480 32 698 (62992753889556454264339292991295) (4325486344808841900644827580367393) companion_chunk_480 companion_suffix_512

theorem companion_suffix_448 : sumHi true (0:Fin 5) 448 762 ≤ (4445130971511625946646136116789235) := by
  exact sumHi_le_add true (0:Fin 5) 448 32 730 (56651872813227591736969243430547) (4388479098698398354909166873358688) companion_chunk_448 companion_suffix_480

theorem companion_suffix_416 : sumHi true (0:Fin 5) 416 794 ≤ (4496060425773093615273682158606076) := by
  exact sumHi_le_add true (0:Fin 5) 416 32 762 (50929454261467668627546041816841) (4445130971511625946646136116789235) companion_chunk_416 companion_suffix_448

theorem companion_suffix_384 : sumHi true (0:Fin 5) 384 826 ≤ (4541831556503314329582145102944451) := by
  exact sumHi_le_add true (0:Fin 5) 384 32 794 (45771130730220714308462944338375) (4496060425773093615273682158606076) companion_chunk_384 companion_suffix_416

theorem companion_suffix_352 : sumHi true (0:Fin 5) 352 858 ≤ (4582957394495578076386486053344109) := by
  exact sumHi_le_add true (0:Fin 5) 352 32 826 (41125837992263746804340950399658) (4541831556503314329582145102944451) companion_chunk_352 companion_suffix_384

theorem companion_suffix_320 : sumHi true (0:Fin 5) 320 890 ≤ (4619903399885597554075499635312901) := by
  exact sumHi_le_add true (0:Fin 5) 320 32 858 (36946005390019477689013581968792) (4582957394495578076386486053344109) companion_chunk_320 companion_suffix_352

theorem companion_suffix_288 : sumHi true (0:Fin 5) 288 922 ≤ (4653091008121882363600323775744918) := by
  exact sumHi_le_add true (0:Fin 5) 288 32 890 (33187608236284809524824140432017) (4619903399885597554075499635312901) companion_chunk_288 companion_suffix_320

theorem companion_suffix_256 : sumHi true (0:Fin 5) 256 954 ≤ (4682901130539829001211606944066254) := by
  exact sumHi_le_add true (0:Fin 5) 256 32 922 (29810122417946637611283168321336) (4653091008121882363600323775744918) companion_chunk_256 companion_suffix_288

theorem companion_suffix_224 : sumHi true (0:Fin 5) 224 986 ≤ (4709677542101898601191163569792442) := by
  exact sumHi_le_add true (0:Fin 5) 224 32 954 (26776411562069599979556625726188) (4682901130539829001211606944066254) companion_chunk_224 companion_suffix_256

theorem companion_suffix_192 : sumHi true (0:Fin 5) 192 1018 ≤ (4733730111702892903730163580440244) := by
  exact sumHi_le_add true (0:Fin 5) 192 32 986 (24052569600994302539000010647802) (4709677542101898601191163569792442) companion_chunk_192 companion_suffix_224

theorem companion_suffix_160 : sumHi true (0:Fin 5) 160 1050 ≤ (4755337847478705475950612841970242) := by
  exact sumHi_le_add true (0:Fin 5) 160 32 1018 (21607735775812572220449261529998) (4733730111702892903730163580440244) companion_chunk_160 companion_suffix_192

theorem companion_suffix_128 : sumHi true (0:Fin 5) 128 1082 ≤ (4774751742143359653578549946427474) := by
  exact sumHi_le_add true (0:Fin 5) 128 32 1050 (19413894664654177627937104457232) (4755337847478705475950612841970242) companion_chunk_128 companion_suffix_160

theorem companion_suffix_96 : sumHi true (0:Fin 5) 96 1114 ≤ (4792197412559328304587366965306788) := by
  exact sumHi_le_add true (0:Fin 5) 96 32 1082 (17445670415968651008817018879314) (4774751742143359653578549946427474) companion_chunk_96 companion_suffix_128

theorem companion_suffix_64 : sumHi true (0:Fin 5) 64 1146 ≤ (4807877534334690272325622487169023) := by
  exact sumHi_le_add true (0:Fin 5) 64 32 1114 (15680121775361967738255521862235) (4792197412559328304587366965306788) companion_chunk_64 companion_suffix_96

theorem companion_suffix_32 : sumHi true (0:Fin 5) 32 1178 ≤ (4821974076871857606237349632386004) := by
  exact sumHi_le_add true (0:Fin 5) 32 32 1146 (14096542537167333911727145216981) (4807877534334690272325622487169023) companion_chunk_32 companion_suffix_64

theorem companion_suffix_0 : sumHi true (0:Fin 5) 0 1210 ≤ (4803036329106507423685284913945420) := by
  exact sumHi_le_add true (0:Fin 5) 0 32 1178 (-18937747765350182552064718440584) (4821974076871857606237349632386004) companion_chunk_0 companion_suffix_32

theorem companion_check : (totalGrid true (0:Fin 5)).hi ≤ rCompanionInteger * 10^24 := by
  apply totalGrid_le_of_parts true (0:Fin 5) (221776364540013837168066382) (4803036329106507423685284913945420)
  · decide +kernel
  · exact companion_suffix_0
  · decide +kernel

theorem span_check :
    (spanExpr (0:Fin 5)).grid.hi ≤ rSpanInteger * 10^24 := by
  decide +kernel

end Section4Integration.Run1R0ScalarCertificates
