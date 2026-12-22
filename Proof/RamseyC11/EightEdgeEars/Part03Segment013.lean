module
import all RamseyC11.EightEdgeEars.Part01
import all RamseyC11.CliqueEarChecking

import all RamseyC11.EightEdgeEars.Part03Segment012


section
namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 8192
set_option maxHeartbeats 0

open ExactPathReplay TrianglePathBank

private def group25_pathCells0 : List (Option (WordWitness 10)) := [
  none, some w1774, some w5312, some w3, some w1301, some w84, some w132, some w2559, some w152, some w5094, none, none,
  none, some w2, some w1300, some w83, some w131, none, some w151, none, none, none, none, none,
  some w19413, none, none, some w1956, none, some w5093, none, none, none, none, some w5320, none,
  none, none, none, some w135, none, none, none, none, none, some w5325, none, some w11710,
  some w31767, some w11760, none, none, none, none, none, none, some w5332, none, none, some w1254,
  none, none, none, none, none, none, none, some w5340, none, some w1679, none, none,
  none, none, none, none, none, none, some w5625, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w291, some w2805, some w245, some w3660, some w290,
  some w2985, some w7980, none, none, some w5796, some w51, some w2884, some w258, some w708, some w292, some w1201, none,
  none, none, none, some w134, some w11298, some w1311, some w1742, some w4791, none, some w7981, none, none,
  none, none, some w6102, some w9236, none, none, none, some w474, none, none, none, none,
  none, some w6113, some w5818, some w18666, some w13068, some w2217, none, none, none, none, none, none,
  some w6469, some w7915, some w28267, some w2082, none, none, none, none, none, none, none, some w6134,
  some w5278, some w4823, none, none, none, none, none, none, none, none, some w6142, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w5207, none, none, some w14631, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w17538
]
private def group25_pathWords0 : PathTable 10 := ⟨#[
  0, 178365221425, 250272516385, 298089816865, 371322364705, 434991899425, 508224447265, 581519970865, 654820287265,
  705825378865, 0, 0, 0, 298089816850, 371322364690, 434991899410, 508224447250, 0,
  654820287250, 0, 0, 0, 0, 0, 371385340435, 0, 0,
  581519970835, 0, 705825378835, 0, 0, 0, 0, 371390026660, 0,
  0, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444682287685, 0, 588967987045, 627394774885, 700391638885, 0, 0, 0, 0,
  0, 0, 517846836310, 0, 0, 700391650390, 0, 0, 0,
  0, 0, 0, 0, 588967986535, 0, 700391638375, 0, 0,
  0, 0, 0, 0, 0, 0, 627394762360, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611505, 23211582241, 27188110113, 31764025905, 36344996641,
  40926267953, 44114086177, 0, 0, 15642032274, 18630613554, 23211582226, 27188110098, 31764027954,
  36344996626, 40926267954, 0, 0, 0, 0, 18630611475, 23207645715, 27186991635,
  31764025875, 36344998179, 0, 44114086179, 0, 0, 0, 0, 23211877284,
  27792642980, 0, 0, 0, 43798525524, 0, 0, 0, 0,
  0, 27792652869, 32365427269, 36813031269, 39212173157, 43774478149, 0, 0, 0,
  0, 0, 0, 32365585494, 36810499158, 39212173430, 43798525014, 0, 0,
  0, 0, 0, 0, 0, 36813030759, 39212172647, 43798512999, 0,
  0, 0, 0, 0, 0, 0, 0, 39252678264, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450484513, 0, 0,
  2269811249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2300656197
]⟩

private def group25_seed0 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451868697095, group25_pathWords0, 3, [0, 4, 7]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group25_pathWords0.checked 18451868697095 = true from checked_of_cells (cells := group25_pathCells0) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group25_pathCells1 : List (Option (WordWitness 10)) := [
  none, some w1774, some w5312, some w1235, none, some w1262, none, some w2559, some w152, some w5094, none, none,
  none, some w1234, none, some w1261, none, none, some w151, none, none, none, none, none,
  none, some w10399, none, some w1956, none, some w5093, none, none, none, none, some w5320, some w30711,
  some w19546, some w9448, none, some w135, none, none, none, none, none, some w5325, none, none,
  none, none, none, none, none, none, none, none, some w5332, none, some w19726, some w8749,
  none, none, none, none, none, none, none, some w5340, none, none, none, none,
  none, none, none, none, none, none, some w5625, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w291, some w14, some w3059, some w1976, some w290,
  some w2985, some w141, none, none, some w5796, some w2249, some w15, some w3151, some w1975, some w292, some w1201, some w142,
  none, none, none, some w134, none, some w26870, some w2808, some w4791, none, some w7981, none, none,
  none, none, some w6102, some w9235, some w27218, some w15182, none, some w474, none, none, none, none,
  none, some w6113, some w5818, none, none, some w588, none, none, none, none, none, none,
  some w6469, some w7915, some w18801, some w10341, none, none, none, none, none, none, none, some w6134,
  some w5278, some w4821, none, none, none, none, none, none, none, none, some w6142, some w1485,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1411, none, none, none, some w25272, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w12648
]
private def group25_pathWords1 : PathTable 10 := ⟨#[
  0, 178365221425, 250272516385, 320385471265, 0, 444690879265, 0, 581519970865, 654820287265,
  705825378865, 0, 0, 0, 320385471250, 0, 444690879250, 0, 0,
  654820287250, 0, 0, 0, 0, 0, 0, 444617888275, 0,
  581519970835, 0, 705825378835, 0, 0, 0, 0, 371390026660, 444616223140,
  508292109220, 581518305700, 0, 700391650900, 0, 0, 0, 0, 0,
  444682287685, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517846836310, 0, 627394762870, 705768364150, 0, 0, 0,
  0, 0, 0, 0, 588967986535, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 627394762360, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611505, 23211909921, 27788616481, 32374018849, 36344996641,
  40926267953, 45507564321, 0, 0, 15642032274, 20024091954, 23211909906, 27788616466, 32374018834,
  36344996626, 40926267954, 45507564306, 0, 0, 0, 18630611475, 0, 27788618019,
  31764156947, 36344998179, 0, 44114086179, 0, 0, 0, 0, 23211877284,
  27792642900, 31768257444, 36344900004, 0, 43798525524, 0, 0, 0, 0,
  0, 27792652869, 32365427269, 0, 0, 43774478181, 0, 0, 0,
  0, 0, 0, 32365585494, 36810499158, 39252678774, 45400414326, 0, 0,
  0, 0, 0, 0, 0, 36813030759, 39212172647, 43774477671, 0,
  0, 0, 0, 0, 0, 0, 0, 39252678264, 45400413816,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1703519009, 0,
  0, 0, 2757268017, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2735904854
]⟩

private def group25_seed1 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451885212423, group25_pathWords1, 3, [0, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group25_pathWords1.checked 18451885212423 = true from checked_of_cells (cells := group25_pathCells1) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group25_pathCells2 : List (Option (WordWitness 10)) := [
  none, some w1774, some w1, some w383, some w415, some w387, some w3870, some w2559, some w152, some w11, none, none,
  none, some w382, none, some w386, none, none, some w151, none, none, none, none, none,
  some w195, some w10399, some w2511, some w1956, none, some w0, none, none, none, none, some w7, none,
  some w112, none, none, some w135, none, none, none, none, none, some w4, none, some w127,
  none, none, none, none, none, none, none, none, some w5, none, some w559, some w1254,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w495, none, none, none, none, none,
  none, none, none, none, none, some w887, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w12801, some w202, some w3059, some w2254, some w290,
  some w79, some w41, none, none, some w17, some w3969, some w203, some w3151, some w2253, some w292, some w1201, none,
  none, none, none, some w9208, some w11299, some w3391, some w2808, some w4791, some w16, some w92, none, none,
  none, none, some w73, some w406, some w956, none, none, some w474, none, none, none, none,
  none, some w87, some w21, some w1066, some w896, some w2217, none, none, none, none, none, none,
  some w96, some w23, some w13130, some w2082, none, none, none, none, none, none, none, some w115,
  some w35, some w13168, none, none, none, none, none, none, none, none, some w5034, some w3854,
  none, none, none, none, none, none, none, none, none, some w4381, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w7781, none, none,
  none, some w5792, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w14762
]
private def group25_pathWords2 : PathTable 10 := ⟨#[
  0, 178365221425, 251665994785, 306646197025, 371390562865, 443548279585, 508292645425, 581519970865, 654820287265,
  728121033265, 0, 0, 0, 306646197010, 0, 443548279570, 0, 0,
  654820287250, 0, 0, 0, 0, 0, 371390562835, 444617888275, 508292645395,
  581519970835, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  508292641060, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249437270, 700391650390, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249436760, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386338185,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 19165385265, 22675039009, 27788616481, 31231419169, 36344996641,
  40926265905, 45507564577, 0, 0, 15729124674, 19165387314, 22675038994, 27788616466, 31231419154,
  36344996626, 40926267954, 0, 0, 0, 0, 19165385235, 23207776787, 27256308243,
  31764156947, 36344998179, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27256303908, 31768290084, 0, 0, 43798525524, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946724709, 41390589797, 43774478149, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41391781974, 43798525014, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774477639, 0,
  0, 0, 0, 0, 0, 0, 0, 41391781464, 43774146136,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793212809, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1736786451, 0, 0, 0, 2844082707, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2737076310
]⟩

private def group25_seed2 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451885474327, group25_pathWords2, 3, [2, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group25_pathWords2.checked 18451885474327 = true from checked_of_cells (cells := group25_pathCells2) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group25_pathCells3 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w19415, none, some w132, some w2091, some w152, some w2620, none, none,
  some w26, some w2, some w19414, none, some w131, some w2090, some w151, some w2619, none, none, none, none,
  some w195, none, none, none, none, some w0, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, none, none,
  some w650, some w3576, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w2805, some w15033, some w1108, some w290,
  some w79, some w41, none, none, some w613, some w121, some w2884, some w15032, some w1157, some w292, some w124, some w88,
  none, none, none, none, some w1598, some w554, none, none, some w16, some w93, none, none,
  none, none, some w656, some w82, none, none, none, none, none, none, none, none,
  none, some w773, some w86, none, some w6936, some w1542, none, none, none, none, none, none,
  some w832, some w90, some w1873, some w10347, none, none, none, none, none, none, none, some w870,
  some w113, some w795, none, none, none, none, none, none, none, none, some w972, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w11046, none, some w1840, none,
  none, none, none, some w1760, none, none, none, none, some w9982, none, none, none,
  none, some w12682, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w12652
]
private def group25_pathWords3 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371385340705, 0, 508224447265, 581519971105, 654820287265,
  705825379105, 0, 0, 251665994770, 298089816850, 371385340690, 0, 508224447250, 581519971090,
  654820287250, 705825379090, 0, 0, 0, 0, 371390562835, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 662265169765, 726689679205, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211582241, 27787957025, 31764026145, 36344996641,
  40926265905, 45507564577, 0, 0, 15442793490, 18630611730, 23211582226, 27787957010, 31764026130,
  36344996626, 40926265650, 45507564562, 0, 0, 0, 0, 23211910163, 27793179155,
  0, 0, 40926265875, 45507564563, 0, 0, 0, 0, 23211880980,
  27793175060, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27792712005, 32373940549, 0, 39494911845, 43789879141, 0, 0, 0,
  0, 0, 0, 32366531670, 36946711638, 41391573110, 45418104950, 0, 0,
  0, 0, 0, 0, 0, 36828169575, 41391572327, 45418104167, 0,
  0, 0, 0, 0, 0, 0, 0, 39494899320, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 965174594, 0, 1450742546, 0,
  0, 0, 0, 2844222786, 0, 0, 0, 0, 1450721811,
  0, 0, 0, 0, 2757130387, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2736031589
]⟩

private def group25_seed3 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18452405305887, group25_pathWords3, 3, [1, 2, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group25_pathWords3.checked 18452405305887 = true from checked_of_cells (cells := group25_pathCells3) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group25_pathCells4 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w592, none, some w132, some w2091, some w152, some w13, none, none,
  none, some w2, some w591, none, some w131, some w2090, some w151, some w12, none, none, none, none,
  some w195, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, none,
  some w196, some w1425, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w2805, some w1142, some w1108, some w290,
  some w80, some w41, none, none, some w17, some w121, some w2884, some w1128, some w1157, some w292, some w85, some w204,
  none, none, none, none, some w1024, some w554, none, none, some w16, some w92, none, none,
  none, none, some w156, some w22, none, none, none, none, none, none, none, none,
  none, some w191, some w21, none, some w3065, some w734, none, none, none, none, none, none,
  some w222, some w23, some w882, some w4181, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1021, some w3810, some w1760, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1991, some w427, none, none, none, none, none, none, none, none,
  none, some w1549
]
private def group25_pathWords4 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390563105, 0, 508224447265, 581519971105, 654820287265,
  728121033505, 0, 0, 0, 298089816850, 371390563090, 0, 508224447250, 581519971090,
  654820287250, 728121033490, 0, 0, 0, 0, 371390562835, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 726673950565, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211582241, 27793179425, 31764026145, 36344996641,
  40926266145, 45507564577, 0, 0, 15729124674, 18630611730, 23211582226, 27793179410, 31764026130,
  36344996626, 40926266130, 45507564594, 0, 0, 0, 0, 23211910179, 27793179155,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 0, 39479183205, 43774150501, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 41390590070, 45417121910, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2271560466, 2557891634, 2844222786, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2468632184,
  2737067640, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2739234697
]⟩

private def group25_seed4 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18452405305911, group25_pathWords4, 3, [1, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group25_pathWords4.checked 18452405305911 = true from checked_of_cells (cells := group25_pathCells4) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group25_pathCells5 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1713, some w1927, none, some w1752, some w152, some w11, none, none,
  some w26, some w2, some w1712, some w1926, none, some w1751, some w151, some w50, none, none, none, none,
  some w195, none, none, none, none, some w0, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, none, some w2265,
  none, some w825, none, none, none, none, none, none, some w34, none, none, some w457,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w2250, some w1790, some w320, some w1765,
  some w3167, some w1772, none, none, some w17, some w51, some w2331, some w1762, some w328, some w1743, some w3290, some w1748,
  none, none, none, none, some w280, some w554, none, none, some w16, some w93, none, none,
  none, none, some w201, some w82, none, none, none, none, none, none, none, none,
  none, some w239, some w86, some w2391, some w5853, some w739, none, none, none, none, none, none,
  some w232, some w90, some w761, some w1434, none, none, none, none, none, none, none, some w268,
  some w113, none, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w7774, none,
  none, none, none, some w8445, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w4761
]
private def group25_pathWords5 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390194465, 435043201825, 0, 591167648545, 654820287265,
  728121033265, 0, 0, 251665994770, 298089816850, 371390194450, 435043201810, 0, 591167648530,
  654820287250, 728121033010, 0, 0, 0, 0, 371390562835, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 591164159845, 0, 700638136165, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 22726341409, 27189080865, 31764095777, 36848431905,
  41411834657, 45438366497, 0, 0, 15729124674, 18630613554, 22726341394, 27189080850, 31764095762,
  36848431890, 41411834642, 45438366482, 0, 0, 0, 0, 23211885075, 27793179155,
  0, 0, 40926265875, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36844943205, 41408345957, 45507354949, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 40922911830, 45507351638, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1419277074, 0,
  0, 0, 0, 2757128978, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844209477
]⟩

private def group25_seed5 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18453462401567, group25_pathWords5, 3, [1, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group25_pathWords5.checked 18453462401567 = true from checked_of_cells (cells := group25_pathCells5) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group25_pathCells6 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w592, some w1927, none, some w1752, some w152, some w13, none, none,
  none, some w2, some w591, some w1926, none, some w1751, some w151, some w12, none, none, none, none,
  some w195, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, some w2265,
  none, some w178, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w139, some w1156, some w1142, some w320, some w1765,
  some w80, some w1772, none, none, some w17, some w51, some w1174, some w1128, some w328, some w1743, some w85, some w1748,
  none, none, none, none, some w280, some w554, none, none, some w16, some w92, none, none,
  none, none, some w73, some w22, none, none, none, none, none, none, none, none,
  none, some w87, some w21, some w2391, some w5853, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w523, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w7774, some w11093,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1614
]
private def group25_pathWords6 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390563105, 435043201825, 0, 591167648545, 654820287265,
  728121033505, 0, 0, 0, 298089816850, 371390563090, 435043201810, 0, 591167648530,
  654820287250, 728121033490, 0, 0, 0, 0, 371390562835, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591164159845, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 23211885345, 27793179425, 31764095777, 36848431905,
  40926266145, 45438366497, 0, 0, 15729124674, 18630613554, 23211885330, 27793179410, 31764095762,
  36848431890, 40926266130, 45438366482, 0, 0, 0, 0, 23211885075, 27793179155,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36844943205, 41408345957, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1419277074, 1737048850,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737073477
]⟩

private def group25_seed6 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18453462401591, group25_pathWords6, 3, [1, 4, 5]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group25_pathWords6.checked 18453462401591 = true from checked_of_cells (cells := group25_pathCells6) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group25_pathCells7 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w15529, some w1927, none, some w1752, some w152, some w11, none, none,
  none, some w2, some w15528, some w1926, none, some w1751, some w151, none, none, none, none, none,
  some w195, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w211, some w2265,
  none, some w1913, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w617, some w599, some w340, some w12820, some w1790, some w320, some w15237,
  some w3167, some w1772, none, none, some w17, some w359, some w12819, some w1762, some w328, some w15236, some w3290, some w1748,
  none, none, none, none, some w280, some w554, none, none, some w16, some w445, none, none,
  none, none, some w73, some w22, none, none, none, none, none, none, none, none,
  none, some w87, some w21, some w871, some w4803, some w189, none, none, none, none, none, none,
  some w321, some w23, some w181, some w1487, none, none, none, none, none, none, none, some w376,
  some w35, none, none, none, none, none, none, none, none, none, some w509, some w37,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w5482, none, none, none, none, some w14818, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1539
]
private def group25_pathWords7 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 370618692385, 435043201825, 0, 591167648545, 654820287265,
  728121033265, 0, 0, 0, 298089816850, 370618692370, 435043201810, 0, 591167648530,
  654820287250, 0, 0, 0, 0, 0, 371390562835, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 591164159845, 0, 728117617765, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 15729124385, 18916942625, 23162549025, 27189080865, 31764095777, 36948046625,
  41411834657, 45438366497, 0, 0, 15729124674, 18916942610, 23162549010, 27189080850, 31764095762,
  36948046610, 41411834642, 45438366482, 0, 0, 0, 0, 23211885075, 27793179155,
  0, 0, 40926265875, 45507559955, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650213, 40922850405, 45507351109, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 40922850390, 45507351110, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1419277089, 0, 0,
  0, 0, 2839966497, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844209733
]⟩

private def group25_seed7 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18453462409751, group25_pathWords7, 3, [0, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group25_pathWords7.checked 18453462409751 = true from checked_of_cells (cells := group25_pathCells7) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group25_pathCells8 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1713, some w84, none, some w70, some w152, some w11, none, none,
  some w26, some w2, some w1712, some w83, none, some w69, some w151, some w50, none, none, none, none,
  some w195, none, none, none, none, some w0, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, none, some w694,
  none, some w825, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w2745, some w3396, some w320, some w290,
  some w79, some w41, none, none, some w17, some w51, some w2744, some w3395, some w328, some w292, some w124, some w88,
  none, none, none, none, some w280, some w554, none, none, some w16, some w93, none, none,
  none, none, some w201, some w82, none, none, none, none, none, none, none, none,
  none, some w239, some w86, some w2601, some w1948, some w3172, none, none, none, none, none, none,
  some w232, some w90, none, some w1770, none, none, none, none, none, none, none, some w268,
  some w113, none, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w4532, none, some w5484, none,
  none, none, none, some w4325, none, none, none, none, some w8387, none, none, none,
  none, some w6085, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w7815
]
private def group25_pathWords8 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390194465, 434991899425, 0, 581519909665, 654820287265,
  728121033265, 0, 0, 251665994770, 298089816850, 371390194450, 434991899410, 0, 581519909650,
  654820287250, 728121033010, 0, 0, 0, 0, 371390562835, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 591147386725, 0, 700638136165, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23207715617, 27792810785, 31764095777, 36344996641,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23207715602, 27792810770, 31764095762,
  36344996626, 40926265650, 45507564562, 0, 0, 0, 0, 23211885075, 27793179155,
  0, 0, 40926265875, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36946659173, 41391572837, 43776575333, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 0, 43789883510, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 983069714, 0, 1450484498, 0,
  0, 0, 0, 2844213554, 0, 0, 0, 0, 1450742803,
  0, 0, 0, 0, 2844213779, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2736867173
]⟩

private def group25_seed8 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18453462532639, group25_pathWords8, 3, [1, 2, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group25_pathWords8.checked 18453462532639 = true from checked_of_cells (cells := group25_pathCells8) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group25_pathCells9 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w592, some w84, none, some w70, some w152, some w13, none, none,
  none, some w2, some w591, some w83, none, some w69, some w151, some w12, none, none, none, none,
  some w195, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, some w127,
  none, some w178, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w139, some w1156, some w1142, some w320, some w290,
  some w80, some w41, none, none, some w17, some w51, some w1174, some w1128, some w328, some w292, some w85, some w204,
  none, none, none, none, some w280, some w554, none, none, some w16, some w92, none, none,
  none, none, some w73, some w22, none, none, none, none, none, none, none, none,
  none, some w87, some w21, some w1066, some w896, some w1168, none, none, none, none, none, none,
  some w96, some w23, none, some w918, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w5484, some w11093,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1614
]
private def group25_pathWords9 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390563105, 434991899425, 0, 581519909665, 654820287265,
  728121033505, 0, 0, 0, 298089816850, 371390563090, 434991899410, 0, 581519909650,
  654820287250, 728121033490, 0, 0, 0, 0, 371390562835, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 23211885345, 27793179425, 31764095777, 36344996641,
  40926266145, 45507564577, 0, 0, 15729124674, 18630613554, 23211885330, 27793179410, 31764095762,
  36344996626, 40926266130, 45507564594, 0, 0, 0, 0, 23211885075, 27793179155,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946724709, 41390589797, 43793352549, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 43774154870, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1450484498, 1737048850,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737073477
]⟩

private def group25_seed9 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18453462532663, group25_pathWords9, 3, [1, 4, 5]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group25_pathWords9.checked 18453462532663 = true from checked_of_cells (cells := group25_pathCells9) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group25_pathCells10 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w592, none, some w132, some w70, some w152, some w13, none, none,
  none, some w2, some w591, none, some w131, some w69, some w151, some w12, none, none, none, none,
  some w195, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, none,
  some w196, some w178, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w139, some w1156, some w1142, some w320, some w290,
  some w80, some w41, none, none, some w17, some w51, some w1174, some w1128, some w328, some w292, some w85, some w204,
  none, none, none, none, some w280, some w554, none, none, some w16, some w92, none, none,
  none, none, some w73, some w22, none, none, none, none, none, none, none, none,
  none, some w87, some w21, none, some w1484, some w734, none, none, none, none, none, none,
  some w96, some w23, some w882, some w918, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w4307, none,
  none, none, some w3810, some w1760, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w8438, some w6419, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1549
]
private def group25_pathWords10 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390563105, 0, 508224447265, 581519909665, 654820287265,
  728121033505, 0, 0, 0, 298089816850, 371390563090, 0, 508224447250, 581519909650,
  654820287250, 728121033490, 0, 0, 0, 0, 371390562835, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 23211885345, 27793179425, 31764095777, 36344996641,
  40926266145, 45507564577, 0, 0, 15729124674, 18630613554, 23211885330, 27793179410, 31764095762,
  36344996626, 40926266130, 45507564594, 0, 0, 0, 0, 23211885075, 27793179155,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 41391785829, 43774150501, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390590070, 43774154870, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1450722066, 0,
  0, 0, 2557891634, 2844222786, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2587133797, 2737080165, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2739234697
]⟩

private def group25_seed10 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18453479047735, group25_pathWords10, 3, [1, 4, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group25_pathWords10.checked 18453479047735 = true from checked_of_cells (cells := group25_pathCells10) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group25_pathCells11 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1713, some w84, some w132, some w70, some w152, some w11, none, none,
  none, some w2, some w1712, some w83, some w131, some w69, some w151, none, none, none, none, none,
  some w195, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, some w127,
  some w196, some w178, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w139, some w2805, some w3396, some w320, some w290,
  some w79, some w41, none, none, some w17, some w51, some w2884, some w3395, some w328, some w292, some w1201, none,
  none, none, none, none, some w280, some w554, none, none, some w16, some w92, none, none,
  none, none, some w73, some w22, none, none, none, none, none, none, none, none,
  none, some w87, some w21, some w1066, some w896, some w734, none, none, none, none, none, none,
  some w96, some w23, some w882, some w918, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w5207, none, none, none, some w7805, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w8436
]
private def group25_pathWords11 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390194465, 434991899425, 508224447265, 581519909665, 654820287265,
  728121033265, 0, 0, 0, 298089816850, 371390194450, 434991899410, 508224447250, 581519909650,
  654820287250, 0, 0, 0, 0, 0, 371390562835, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 662249441125, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 23211582241, 27792810785, 31764095777, 36344996641,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211582226, 27792810770, 31764095762,
  36344996626, 40926267954, 0, 0, 0, 0, 0, 23211885075, 27793179155,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946724709, 41390589797, 43774150501, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390590070, 43774154870, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450484513, 0, 0,
  0, 2557780769, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2586986341
]⟩

private def group25_seed11 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18453479309847, group25_pathWords11, 3, [0, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group25_pathWords11.checked 18453479309847 = true from checked_of_cells (cells := group25_pathCells11) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group25_pathCells12 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w592, some w299, some w4848, some w70, some w152, some w13, none, none,
  none, some w2, some w591, some w298, some w4847, some w69, some w151, some w12, none, none, none, none,
  some w195, none, some w2511, none, none, some w0, none, none, none, none, some w7, none,
  some w112, none, none, none, none, none, none, none, none, some w4, none, none,
  none, some w178, none, none, none, none, none, none, some w5, none, some w129, none,
  none, none, none, none, none, none, none, some w6, none, some w888, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w139, some w1156, some w5807, some w7346, some w290,
  some w80, some w41, none, none, some w17, some w51, some w1174, some w5806, some w7345, some w292, some w85, some w204,
  none, none, none, none, some w280, some w3391, some w2599, none, some w16, some w92, none, none,
  none, none, some w73, some w406, some w956, none, none, none, none, none, none, none,
  none, some w87, some w21, none, none, some w1168, none, none, none, none, none, none,
  some w96, some w23, some w1710, some w5579, none, none, none, none, none, none, none, some w115,
  some w35, some w10327, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w8408, none, none, some w3519, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w351
]
private def group25_pathWords12 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390563105, 444617827105, 508292645665, 581519909665, 654820287265,
  728121033505, 0, 0, 0, 298089816850, 371390563090, 444617827090, 508292645650, 581519909650,
  654820287250, 728121033490, 0, 0, 0, 0, 371390562835, 0, 508292645395,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  508292641060, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386477415, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 23211885345, 27256308513, 31768265505, 36344996641,
  40926266145, 45507564577, 0, 0, 15729124674, 18630613554, 23211885330, 27256308498, 31768265490,
  36344996626, 40926266130, 45507564594, 0, 0, 0, 0, 23211885075, 27256308243,
  31768265235, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27256303908, 31768290084, 0, 0, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 0, 43793352549, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41391773814, 43774154838, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43793352039, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2023375634, 0, 0, 2844082962, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2735883623
]⟩

private def group25_seed12 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18453495824951, group25_pathWords12, 3, [1, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group25_pathWords12.checked 18453495824951 = true from checked_of_cells (cells := group25_pathCells12) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group25_pathCells13 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1713, some w299, some w15586, some w70, some w152, some w11, none, none,
  none, some w2, some w1712, some w298, some w15585, some w69, some w151, none, none, none, none, none,
  some w195, none, some w2511, none, none, some w0, none, none, none, none, some w7, none,
  some w112, none, none, none, none, none, none, none, none, some w4, none, none,
  some w196, some w178, none, none, none, none, none, none, some w5, none, some w129, none,
  none, none, none, none, none, none, none, some w6, some w2617, some w888, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w139, some w2805, some w3059, some w12910, some w290,
  some w79, some w41, none, none, some w17, some w51, some w2884, some w3151, some w12909, some w292, some w1201, none,
  none, none, none, none, some w280, some w3391, some w2599, none, some w16, some w92, none, none,
  none, none, some w73, some w406, some w956, none, none, none, none, none, none, none,
  none, some w87, some w21, none, some w1484, some w734, none, none, none, none, none, none,
  some w96, some w23, some w4608, some w5579, none, none, none, none, none, none, none, some w115,
  some w35, some w7413, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1814, none, none, some w3267, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w351
]
private def group25_pathWords13 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390194465, 444617827105, 508292277025, 581519909665, 654820287265,
  728121033265, 0, 0, 0, 298089816850, 371390194450, 444617827090, 508292277010, 581519909650,
  654820287250, 0, 0, 0, 0, 0, 371390562835, 0, 508292645395,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  508292641060, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249440615, 700386477415, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 23211582241, 27788616481, 31767962401, 36344996641,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211582226, 27788616466, 31767962386,
  36344996626, 40926267954, 0, 0, 0, 0, 0, 23211885075, 27256308243,
  31768265235, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27256303908, 31768290084, 0, 0, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 41391785829, 43774150501, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390590038, 43774154838, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774149991, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1985258273,
  0, 0, 2844082737, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2735883623
]⟩

private def group25_seed13 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18453512602135, group25_pathWords13, 3, [0, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group25_pathWords13.checked 18453512602135 = true from checked_of_cells (cells := group25_pathCells13) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group25_pathCells14 : List (Option (WordWitness 10)) := [
  none, some w1774, some w1, some w3, some w1713, none, none, some w70, some w152, some w11, none, none,
  none, some w2, some w1712, none, none, some w69, some w151, none, none, none, none, none,
  some w195, none, none, some w1956, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w135, none, none, none, none, none, some w4, some w211, none,
  none, some w1680, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w1381, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w14874, some w599, some w340, some w14, some w3396, some w320, some w290,
  some w4605, some w41, none, none, some w17, some w359, some w15, some w3395, some w328, some w292, some w4604, none,
  none, none, none, some w134, some w280, some w554, some w2808, some w1574, some w16, some w445, none, none,
  none, none, some w73, some w22, none, none, none, some w474, none, none, none, none,
  none, some w87, some w21, some w871, none, some w3069, none, none, none, none, none, none,
  some w321, some w23, none, some w918, none, none, none, none, none, none, none, some w376,
  some w35, some w2346, none, none, none, none, none, none, none, none, some w509, some w13167,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w7792, some w193, some w1843, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w4756, some w2589, none, none, none, none, none, none, none, none,
  none, some w4126
]
private def group25_pathWords14 : PathTable 10 := ⟨#[
  0, 178365221425, 251665994785, 298089816865, 371390194465, 0, 0, 581519909665, 654820287265,
  728121033265, 0, 0, 0, 298089816850, 371390194450, 0, 0, 581519909650,
  654820287250, 0, 0, 0, 0, 0, 371390562835, 0, 0,
  581519970835, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 0, 0, 700391650885, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700391380600, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11147823665, 15729124385, 18916942625, 23211909921, 27792810785, 31764095777, 36344996641,
  40926225185, 45507564577, 0, 0, 15729124674, 18916942610, 23211909906, 27792810770, 31764095762,
  36344996626, 40926225170, 0, 0, 0, 0, 18630611475, 23211885075, 27793179155,
  31764156947, 36344992275, 40926265875, 45507559955, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 0, 43798525524, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650213, 0, 43798525509, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 0, 43774154870, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 43774461287, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 43774461560,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2271519521, 2557891617, 2844222497, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586986104,
  2735883896, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737072009
]⟩

private def group25_seed14 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18453999149591, group25_pathWords14, 3, [0, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group25_pathWords14.checked 18453999149591 = true from checked_of_cells (cells := group25_pathCells14) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group25_pathCells15 : List (Option (WordWitness 10)) := [
  none, some w1774, some w1, some w3, some w1713, some w84, none, some w70, some w152, some w11, none, none,
  none, some w2, some w1712, some w83, none, some w69, some w151, none, none, none, none, none,
  some w195, none, none, some w1956, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w135, none, none, none, none, none, some w4, none, some w127,
  none, some w178, none, none, none, none, none, none, some w5, none, none, some w1254,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w1381, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w291, some w2745, some w3396, some w320, some w290,
  some w79, some w41, none, none, some w17, some w51, some w2744, some w3395, some w328, some w292, some w1201, none,
  none, none, none, some w134, some w280, some w554, some w2808, some w1574, some w16, some w92, none, none,
  none, none, some w73, some w22, none, none, none, some w474, none, none, none, none,
  none, some w87, some w21, some w1066, some w896, some w2217, none, none, none, none, none, none,
  some w96, some w23, none, some w2082, none, none, none, none, none, none, none, some w115,
  some w35, some w2346, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w23723, none, none, none,
  none, some w6085, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w9160
]
private def group25_pathWords15 : PathTable 10 := ⟨#[
  0, 178365221425, 251665994785, 298089816865, 371390194465, 434991899425, 0, 581519909665, 654820287265,
  728121033265, 0, 0, 0, 298089816850, 371390194450, 434991899410, 0, 581519909650,
  654820287250, 0, 0, 0, 0, 0, 371390562835, 0, 0,
  581519970835, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 700391650390, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700391380600, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611505, 23207715617, 27792810785, 31764095777, 36344996641,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23207715602, 27792810770, 31764095762,
  36344996626, 40926267954, 0, 0, 0, 0, 18630611475, 23211885075, 27793179155,
  31764156947, 36344992275, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 0, 43798525524, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946724709, 41390589797, 43774478149, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 43798525014, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774461287, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1450480147,
  0, 0, 0, 0, 2844213779, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2737407813
]⟩

private def group25_seed15 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18453999403543, group25_pathWords15, 3, [2, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group25_pathWords15.checked 18453999403543 = true from checked_of_cells (cells := group25_pathCells15) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group25_pathCells16 : List (Option (WordWitness 10)) := [
  none, some w1774, some w1, some w3, some w1713, some w299, some w15586, some w70, some w152, some w11, none, none,
  none, some w2, some w1712, some w298, some w15585, some w69, some w151, none, none, none, none, none,
  some w195, some w10399, some w2511, some w1956, none, some w0, none, none, none, none, some w7, none,
  some w112, none, none, some w135, none, none, none, none, none, some w4, none, none,
  none, some w178, none, none, none, none, none, none, some w5, none, some w129, some w7499,
  none, none, none, none, none, none, none, some w6, none, some w888, none, none,
  none, none, none, none, none, none, some w8, some w1381, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w291, some w14, some w3059, some w320, some w290,
  some w79, some w41, none, none, some w17, some w51, some w15, some w3151, some w328, some w292, some w1201, none,
  none, none, none, some w134, some w280, some w3391, some w2599, some w1574, some w16, some w92, none, none,
  none, none, some w73, some w406, some w956, none, none, some w474, none, none, none, none,
  none, some w87, some w21, none, none, some w588, none, none, none, none, none, none,
  some w96, some w23, some w1710, some w5579, none, none, none, none, none, none, none, some w115,
  some w35, some w2346, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w6852
]
private def group25_pathWords16 : PathTable 10 := ⟨#[
  0, 178365221425, 251665994785, 298089816865, 371390194465, 444617827105, 508292277025, 581519909665, 654820287265,
  728121033265, 0, 0, 0, 298089816850, 371390194450, 444617827090, 508292277010, 581519909650,
  654820287250, 0, 0, 0, 0, 0, 371390562835, 444617888275, 508292645395,
  581519970835, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  508292641060, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 700391381110, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386477415, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700391380600, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611505, 23211909921, 27788616481, 31764095777, 36344996641,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27788616466, 31764095762,
  36344996626, 40926267954, 0, 0, 0, 0, 18630611475, 23211885075, 27256308243,
  31768265235, 36344992275, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27256303908, 31768290084, 0, 0, 43798525524, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 0, 43774478181, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41391773814, 43774154838, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774461287, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2023375379
]⟩

private def group25_seed16 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18454032695831, group25_pathWords16, 3, [2, 6]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group25_pathWords16.checked 18454032695831 = true from checked_of_cells (cells := group25_pathCells16) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group25_pathCells17 : List (Option (WordWitness 10)) := [
  none, some w19335, some w1, some w3, some w415, some w2004, some w4027, some w4030, some w152, some w11, none, none,
  none, some w2, none, some w2003, none, none, some w151, none, none, none, none, none,
  some w195, none, some w3082, some w2401, none, some w0, none, none, none, none, some w7, none,
  some w72, some w172, none, some w3730, none, none, none, none, none, some w4, none, none,
  some w3089, none, none, none, none, none, none, none, some w19580, none, none, some w301,
  none, none, none, none, none, none, none, some w19669, none, none, none, none,
  none, none, none, none, none, none, some w19738, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w5520, some w14, some w1233, some w4349, some w290,
  some w79, some w41, none, none, some w17, some w51, some w15, some w9239, some w4348, some w292, some w1201, none,
  none, none, none, some w3387, some w1024, some w368, some w4784, some w4797, some w16, some w92, none, none,
  none, none, some w73, some w22, some w622, some w1284, some w6940, some w6961, none, none, none, none,
  none, some w87, some w21, some w5552, some w6492, some w6512, none, none, none, none, none, none,
  some w18487, some w18686, none, some w1377, none, none, none, none, none, none, none, some w18687,
  some w18823, some w1161, none, none, none, none, none, none, none, none, some w18824, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w6385,
  none, none, some w1814, some w10019, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w515, some w7797, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1230
]
private def group25_pathWords17 : PathTable 10 := ⟨#[
  0, 165231807025, 251665994785, 298089816865, 371390562865, 444685656865, 517984313905, 581525193265, 654820287265,
  728121033265, 0, 0, 0, 298089816850, 0, 444685656850, 0, 0,
  654820287250, 0, 0, 0, 0, 0, 371390562835, 0, 517984313875,
  581525193235, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 581525188900, 0, 700388444500, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 654816918085, 0, 0, 0, 0, 0,
  0, 0, 517900742950, 0, 0, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 589830492775, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 641194862200, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18681913905, 23211909921, 27792851505, 32368796449, 36344996641,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27792853554, 32368796434,
  36344996626, 40926267954, 0, 0, 0, 0, 18681913875, 23211910179, 27792851475,
  31769379347, 36947976723, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 31769375012, 36345324324, 40926057380, 43795319124, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36341627461, 40926067269, 43774277781, 0, 0, 0,
  0, 0, 0, 32368796454, 36864405798, 0, 43793094774, 0, 0,
  0, 0, 0, 0, 0, 36864406119, 40074678887, 43774138759, 0,
  0, 0, 0, 0, 0, 0, 0, 40074684024, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1167619617, 0, 0, 1985258273,
  2304025377, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2023371044, 2309170772, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309165671
]⟩

private def group25_seed17 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18455609756183, group25_pathWords17, 3, [0, 3, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 37
  validPaths := (show group25_pathWords17.checked 18455609756183 = true from checked_of_cells (cells := group25_pathCells17) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group25_pathCells18 : List (Option (WordWitness 10)) := [
  none, some w19330, some w1, some w19372, some w415, some w2004, some w2180, some w4030, some w2228, some w11, none, none,
  none, some w19371, none, some w2003, some w2179, none, some w2227, none, none, none, none, none,
  some w195, none, none, some w2401, none, some w0, none, none, none, none, some w7, none,
  none, some w172, none, some w2056, none, none, none, none, none, some w4, none, none,
  some w2366, none, none, none, none, none, none, none, some w5, none, none, some w2231,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w19891, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w18159, some w14, some w3829, some w4349, some w290,
  some w79, some w3296, none, none, some w17, some w18160, some w15, some w3828, some w4348, some w292, some w5037, some w3295,
  none, none, none, none, some w1024, some w368, some w4784, some w7912, some w16, some w92, none, none,
  none, none, some w73, some w22, some w3532, some w1284, some w3285, some w4624, none, none, none, none,
  none, some w87, some w21, none, some w6505, some w4826, none, none, none, none, none, none,
  some w96, some w23, some w4172, some w192, none, none, none, none, none, none, none, some w115,
  some w170, some w619, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w19129, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, some w14584, none, none, some w25275, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2657, none, none, some w1308, none, none, none, none,
  none, none, none, none, none, some w351
]
private def group25_pathWords18 : PathTable 10 := ⟨#[
  0, 157459839025, 251665994785, 320334168865, 371390562865, 444685656865, 508226536225, 581525193265, 662589375265,
  728121033265, 0, 0, 0, 320334168850, 0, 444685656850, 508226536210, 0,
  662589375250, 0, 0, 0, 0, 0, 371390562835, 0, 0,
  581525193235, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 581525188900, 0, 727300190500, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662533539685, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 727260936310, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 704931984985,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 20020885553, 23211909921, 27190199073, 32368796449, 36344996641,
  40926265905, 44114084641, 0, 0, 15729124674, 20020885554, 23211909906, 27190199058, 32368796434,
  36344996626, 41411835954, 44114084626, 0, 0, 0, 0, 23211910179, 27792851475,
  31769379347, 36345324579, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 31769243940, 36345324324, 40105423140, 45456261924, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 41408497509, 44058249061, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40066168950, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44060669529, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 1985577761,
  0, 0, 2757329697, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2016486486, 0, 0, 2843944022, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2735883623
]⟩

private def group25_seed18 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18455618142743, group25_pathWords18, 3, [0, 5, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 37
  validPaths := (show group25_pathWords18.checked 18455618142743 = true from checked_of_cells (cells := group25_pathCells18) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group25_pathCells19 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w4400, some w2004, none, some w2091, some w152, some w2620, none, none,
  some w26, some w2, some w15536, some w2003, none, some w2090, some w151, some w2619, none, none, none, none,
  some w195, none, none, some w2401, none, some w0, none, none, none, none, some w27, none,
  none, some w689, none, none, none, none, none, none, none, some w31, none, none,
  none, some w3327, none, none, none, none, none, none, some w34, none, none, some w1170,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w8497, some w3833, some w290,
  some w79, some w41, none, none, some w613, some w121, some w15, some w18352, some w3661, some w292, some w124, some w88,
  none, none, none, none, some w1598, some w368, some w4784, some w15183, some w16, some w93, none, none,
  none, none, some w656, some w82, some w1332, some w6478, none, none, none, none, none, none,
  none, some w773, some w86, none, none, some w29414, none, none, none, none, none, none,
  some w832, some w90, none, some w6177, none, none, none, none, none, none, none, some w870,
  some w113, some w795, none, none, none, none, none, none, none, none, some w972, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w11046, none, none, none,
  none, some w8412, none, some w1760, none, none, none, none, none, none, none, some w1223,
  none, some w12682, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1141
]
private def group25_pathWords19 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390129185, 444685656865, 0, 581519971105, 654820287265,
  705825379105, 0, 0, 251665994770, 298089816850, 371390129170, 444685656850, 0, 581519971090,
  654820287250, 705825379090, 0, 0, 0, 0, 371390562835, 0, 0,
  581525193235, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 581525189140, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 704932054885, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 700637878390, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27792745505, 31764157217, 36344996641,
  40926265905, 45507564577, 0, 0, 15442793490, 18630611730, 23211909906, 27792745490, 31764157202,
  36344996626, 40926265650, 45507564562, 0, 0, 0, 0, 23211910163, 27792851475,
  31769379347, 36345324563, 40926265875, 45507564563, 0, 0, 0, 0, 23211880980,
  27793175060, 31769375252, 36345295380, 0, 0, 0, 0, 0, 0,
  0, 27792712005, 32373940549, 0, 0, 44043962213, 0, 0, 0,
  0, 0, 0, 32366531670, 36946711638, 0, 44058253430, 0, 0,
  0, 0, 0, 0, 0, 36828169575, 41391572327, 45418104167, 0,
  0, 0, 0, 0, 0, 0, 0, 39494899320, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 965174594, 0, 0, 0,
  0, 2271580946, 0, 2844222786, 0, 0, 0, 0, 0,
  0, 0, 2271560211, 0, 2757130387, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2736019064
]⟩

private def group25_seed19 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18456683495967, group25_pathWords19, 3, [1, 2, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group25_pathWords19.checked 18456683495967 = true from checked_of_cells (cells := group25_pathCells19) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group25_pathCells20 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w592, some w2004, none, some w6204, some w152, some w13, none, none,
  none, some w2, some w591, some w2003, none, some w6203, some w151, some w12, none, none, none, none,
  some w195, none, none, some w2401, none, some w0, none, none, none, none, some w7, none,
  none, some w172, none, none, none, none, none, none, none, some w4, none, none,
  none, some w3327, none, none, none, none, none, none, some w5, none, none, some w301,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w1025, some w9255, some w290,
  some w80, some w41, none, none, some w17, some w121, some w15, some w1043, some w9254, some w292, some w85, some w204,
  none, none, none, none, some w1024, some w368, some w4784, some w7912, some w16, some w92, none, none,
  none, none, some w156, some w22, some w622, some w2336, none, none, none, none, none, none,
  none, some w191, some w21, none, none, some w8612, none, none, none, none, none, none,
  some w222, some w23, none, some w6177, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1021, some w3810, some w1760, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1991, some w427, none, none, none, none, none, none, none, none,
  none, some w1549
]
private def group25_pathWords20 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390563105, 444685656865, 0, 581525193505, 654820287265,
  728121033505, 0, 0, 0, 298089816850, 371390563090, 444685656850, 0, 581525193490,
  654820287250, 728121033490, 0, 0, 0, 0, 371390562835, 0, 0,
  581525193235, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 581525188900, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 704932054885, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27792851745, 31769379617, 36344996641,
  40926266145, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 27792851730, 31769379602,
  36344996626, 40926266130, 45507564594, 0, 0, 0, 0, 23211910179, 27792851475,
  31769379347, 36345324579, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 31769375012, 36345295140, 0, 0, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 0, 0, 44060739429, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 0, 44058253430, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2271560466, 2557891634, 2844222786, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2468632184,
  2737067640, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2739234697
]⟩

private def group25_seed20 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18456683495991, group25_pathWords20, 3, [1, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group25_pathWords20.checked 18456683495991 = true from checked_of_cells (cells := group25_pathCells20) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group25_pathCells21 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1713, some w2004, none, some w9450, some w152, some w11, none, none,
  some w26, some w2, some w1712, some w2003, none, some w9449, some w151, some w50, none, none, none, none,
  some w195, none, none, some w2401, none, some w0, none, none, none, none, some w27, none,
  none, some w689, none, none, none, none, none, none, none, some w31, none, none,
  none, some w825, none, none, none, none, none, none, some w34, none, none, some w1170,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w7015, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w14, some w3396, some w4349, some w290,
  some w79, some w41, none, none, some w17, some w51, some w15, some w3395, some w4348, some w292, some w124, some w88,
  none, none, none, none, some w280, some w368, some w4784, some w3403, some w16, some w93, none, none,
  none, none, some w201, some w82, some w1332, some w3988, none, none, none, none, none, none,
  none, some w239, some w86, none, none, some w3172, none, none, none, none, none, none,
  some w232, some w90, none, some w1770, none, none, none, none, none, none, none, some w268,
  some w113, some w8602, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w14651, none, some w1760, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1141
]
private def group25_pathWords21 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390194465, 444685656865, 0, 581524824865, 654820287265,
  728121033265, 0, 0, 251665994770, 298089816850, 371390194450, 444685656850, 0, 581524824850,
  654820287250, 728121033010, 0, 0, 0, 0, 371390562835, 0, 0,
  581525193235, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 581525189140, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 700638136165, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 700637878390, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 700638123640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211909921, 27792810785, 32368796449, 36344996641,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27792810770, 32368796434,
  36344996626, 40926265650, 45507564562, 0, 0, 0, 0, 23211885075, 27792851475,
  31769379347, 36345299475, 40926265875, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 31769375252, 36345324308, 0, 0, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 0, 0, 43776575333, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 0, 43789883510, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 43789882727, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2304025362, 0, 2844222786, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2736019064
]⟩

private def group25_seed21 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18457757237791, group25_pathWords21, 3, [1, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group25_pathWords21.checked 18457757237791 = true from checked_of_cells (cells := group25_pathCells21) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group25_pathCells22 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w592, some w2004, none, some w6204, some w152, some w13, none, none,
  none, some w2, some w591, some w2003, none, some w6203, some w151, some w12, none, none, none, none,
  some w195, none, none, some w2401, none, some w0, none, none, none, none, some w7, none,
  none, some w172, none, none, none, none, none, none, none, some w4, none, none,
  none, some w178, none, none, none, none, none, none, some w5, none, none, some w301,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w2404, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w139, some w1156, some w1025, some w9255, some w7911,
  some w80, some w41, none, none, some w17, some w51, some w1174, some w1043, some w9254, some w8537, some w85, some w204,
  none, none, none, none, some w280, some w368, some w4784, some w3403, some w16, some w92, none, none,
  none, none, some w73, some w22, some w622, some w1284, none, none, none, none, none, none,
  none, some w87, some w21, none, none, some w1168, none, none, none, none, none, none,
  some w96, some w23, none, some w918, none, none, none, none, none, none, none, some w115,
  some w35, some w5040, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1021, some w3810, some w1760, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1868, some w427, none, none, none, none, none, none, none, none,
  none, some w1549
]
private def group25_pathWords22 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390563105, 444685656865, 0, 581525193505, 654820287265,
  728121033505, 0, 0, 0, 298089816850, 371390563090, 444685656850, 0, 581525193490,
  654820287250, 728121033490, 0, 0, 0, 0, 371390562835, 0, 0,
  581525193235, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 581525188900, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386465400, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 23211885345, 27792851745, 31769379617, 36345299745,
  40926266145, 45507564577, 0, 0, 15729124674, 18630613554, 23211885330, 27792851730, 31769379602,
  36345299730, 40926266130, 45507564594, 0, 0, 0, 0, 23211885075, 27792851475,
  31769379347, 36345299475, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 31769375012, 36345324324, 0, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 0, 43793352549, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 43774154870, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774154087, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2271560466, 2557891634, 2844222786, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2587121272,
  2737067640, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2739234697
]⟩

private def group25_seed22 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18457757237815, group25_pathWords22, 3, [1, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group25_pathWords22.checked 18457757237815 = true from checked_of_cells (cells := group25_pathCells22) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group25_pathCells23 : List (Option (WordWitness 10)) := [
  none, some w1488, some w1, some w1235, some w415, some w1262, some w2089, some w10428, some w152, some w11, none, none,
  some w26, some w1234, some w769, some w1261, some w2088, some w10427, some w151, some w50, none, none, none, none,
  some w195, none, none, none, none, some w0, none, none, none, none, some w27, none,
  none, none, none, some w397, none, none, none, none, none, some w1471, none, some w13373,
  none, none, none, none, none, none, none, none, some w1492, none, none, none,
  none, none, none, none, none, none, none, some w1493, none, some w13466, none, none,
  none, none, none, none, none, none, some w1530, none, none, none, none, none,
  none, none, none, none, none, some w1563, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w3524, some w14, some w1764, some w12923, some w290,
  some w79, some w141, none, none, some w17, some w2249, some w15, some w2076, some w12922, some w292, some w124, some w142,
  none, none, none, none, some w1598, some w554, some w297, some w5016, some w16, some w93, none, none,
  none, none, some w201, some w82, some w7891, some w1272, some w684, some w1276, none, none, none, none,
  none, some w7876, some w12921, some w27803, none, none, none, none, none, none, none, none,
  some w7895, some w2602, none, none, none, none, none, none, none, none, none, some w8556,
  some w2345, some w29413, none, none, none, none, none, none, none, none, some w8588, some w2347,
  none, none, none, none, none, none, none, none, none, some w8611, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w11111, none, none, some w3649, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w17823
]
private def group25_pathWords23 : PathTable 10 := ⟨#[
  0, 157463045425, 251665994785, 320385471265, 371390562865, 444690879265, 517918204705, 581592961825, 654820287265,
  728121033265, 0, 0, 251665994770, 320385471250, 371390562610, 444690879250, 517918204690, 581592961810,
  654820287250, 728121033010, 0, 0, 0, 0, 371390562835, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 728121029140, 0, 0, 0, 0, 0,
  444690866485, 0, 581592949045, 0, 0, 0, 0, 0, 0,
  0, 0, 517984097110, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591164159335, 0, 704931785095, 0, 0,
  0, 0, 0, 0, 0, 0, 662533527160, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 704931784585,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 20024091953, 23211909921, 27793179185, 31837147937, 36344996641,
  40926265905, 45507564321, 0, 0, 15729124674, 20024091954, 23211909906, 27793178930, 31837147922,
  36344996626, 40926265650, 45507564306, 0, 0, 0, 0, 23211910163, 27793179155,
  32369885715, 36349559315, 40926265875, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 32369881620, 36349555220, 40926261780, 45507564308, 0, 0, 0, 0,
  0, 27793178933, 31837135157, 36349559093, 0, 0, 0, 0, 0,
  0, 0, 0, 32374002518, 36947759958, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36947703143, 41408345447, 44043692423, 0,
  0, 0, 0, 0, 0, 0, 0, 41407436408, 44058236536,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44043691913, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2023117586, 0, 0, 2841985330, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2753639783
]⟩

private def group25_seed23 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18459904721695, group25_pathWords23, 3, [1, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group25_pathWords23.checked 18459904721695 = true from checked_of_cells (cells := group25_pathCells23) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group25_pathCells24 : List (Option (WordWitness 10)) := [
  none, some w1488, some w1, some w1235, some w592, some w1262, some w2089, some w10428, some w152, some w13, none, none,
  none, some w1234, some w591, some w1261, some w2088, some w10427, some w151, some w12, none, none, none, none,
  some w195, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w67, none, none, none, none, none, some w1471, none, some w13373,
  none, none, none, none, none, none, none, none, some w1492, none, none, none,
  none, none, none, none, none, none, none, some w1493, none, some w13466, none, none,
  none, none, none, none, none, none, some w1530, none, none, none, none, none,
  none, none, none, none, none, some w1563, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3524, some w14, some w1142, some w902, some w7367,
  some w80, some w141, none, none, some w17, some w2249, some w15, some w1128, some w917, some w7366, some w85, some w142,
  none, none, none, none, some w1024, some w554, some w297, some w5016, some w16, some w92, none, none,
  none, none, some w73, some w22, some w1792, some w503, some w162, some w365, none, none, none, none,
  none, some w3529, some w12921, some w18634, none, none, none, none, none, none, none, none,
  some w3533, some w2602, none, none, none, none, none, none, none, none, none, some w4167,
  some w2345, some w19128, none, none, none, none, none, none, none, none, some w4376, some w2347,
  none, none, none, none, none, none, none, none, none, some w4621, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w11107, some w1021, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w24471
]
private def group25_pathWords24 : PathTable 10 := ⟨#[
  0, 157463045425, 251665994785, 320385471265, 371390563105, 444690879265, 517918204705, 581592961825, 654820287265,
  728121033505, 0, 0, 0, 320385471250, 371390563090, 444690879250, 517918204690, 581592961810,
  654820287250, 728121033490, 0, 0, 0, 0, 371390562835, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690866485, 0, 581592949045, 0, 0, 0, 0, 0, 0,
  0, 0, 517984097110, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591164159335, 0, 704931785095, 0, 0,
  0, 0, 0, 0, 0, 0, 662533527160, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 704931784585,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 20024091953, 23211909921, 27793179425, 32369885985, 36349559585,
  40926266145, 45507564321, 0, 0, 15729124674, 20024091954, 23211909906, 27793179410, 32369885970,
  36349559570, 40926266130, 45507564306, 0, 0, 0, 0, 23211910179, 27793179155,
  32369885715, 36349559315, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32369881380, 36349554980, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793179189, 31837135157, 36349559349, 0, 0, 0, 0, 0,
  0, 0, 0, 32374006614, 36947759958, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36947768679, 41408345447, 44060469639, 0,
  0, 0, 0, 0, 0, 0, 0, 41408484984, 44058236536,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44060469129, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1989821202, 2271560466, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309240167
]⟩

private def group25_seed24 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18459904721719, group25_pathWords24, 3, [1, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group25_pathWords24.checked 18459904721719 = true from checked_of_cells (cells := group25_pathCells24) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group25_pathCells25 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w15540, some w84, some w2089, some w666, some w152, some w11, none, none,
  none, some w2, some w15539, some w83, some w2088, some w665, some w151, none, none, none, none, none,
  some w195, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, some w68,
  none, some w1544, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w139, some w3526, some w15056, some w3157, some w290,
  some w79, some w41, none, none, some w17, some w51, some w3525, some w15055, some w3156, some w292, some w1201, none,
  none, none, none, none, some w2970, some w554, some w297, some w5016, some w16, some w92, none, none,
  none, none, some w73, some w22, none, some w503, none, none, none, none, none, none,
  none, some w87, some w532, some w1188, some w896, some w10326, none, none, none, none, none, none,
  some w96, some w23, none, some w7968, none, none, none, none, none, none, none, some w115,
  some w35, some w1747, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w5484, none,
  none, some w2243, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w631
]
private def group25_pathWords25 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371924968225, 434991899425, 517918204705, 580985135905, 654820287265,
  728121033265, 0, 0, 0, 298089816850, 371924968210, 434991899410, 517918204690, 580985135890,
  654820287250, 0, 0, 0, 0, 0, 371390562835, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 700386347365, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 22672941857, 28327584545, 31229322017, 36344996641,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 22672941842, 28327584530, 31229322002,
  36344996626, 40926267954, 0, 0, 0, 0, 0, 23245308435, 27793179155,
  32369885715, 36349559315, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36349554980, 0, 0, 0, 0, 0, 0,
  0, 27793175109, 31837065797, 36349555269, 41390589797, 43793221989, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 43774146710, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43793082759, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1450484498, 0,
  0, 2271847186, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309165637
]⟩

private def group25_seed25 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18459904983575, group25_pathWords25, 3, [1, 4, 7]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group25_pathWords25.checked 18459904983575 = true from checked_of_cells (cells := group25_pathCells25) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group25_pathCells26 : List (Option (WordWitness 10)) := [
  none, some w796, some w1, some w469, some w19439, none, some w19573, none, some w152, some w13, none, none,
  none, some w468, some w19438, none, some w19572, none, some w151, some w12, none, none, none, none,
  some w13309, none, some w13346, none, none, some w0, none, none, none, none, some w287, none,
  some w288, none, none, none, none, none, none, none, none, some w4, none, some w68,
  none, none, none, none, none, none, none, none, some w5, none, some w129, none,
  none, none, none, none, none, none, none, some w6, none, some w810, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w528, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w6442, some w2385, some w5807, some w902, some w18569,
  some w80, some w41, none, none, some w17, some w3523, some w2384, some w5806, some w917, some w18568, some w85, some w204,
  none, none, none, none, some w14985, some w3391, some w297, some w15157, some w16, some w92, none, none,
  none, none, some w4992, some w406, some w6467, some w3838, none, none, none, none, none, none,
  none, some w87, some w532, some w1188, none, none, none, none, none, none, none, none,
  some w96, some w23, some w1710, some w1069, none, none, none, none, none, none, none, some w115,
  some w35, some w19093, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w6174, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w11107, none, none, some w4322, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w351
]
private def group25_pathWords26 : PathTable 10 := ⟨#[
  0, 156102990385, 251665994785, 298624590625, 379946943265, 0, 516849025825, 0, 654820287265,
  728121033505, 0, 0, 0, 298624590610, 379946943250, 0, 516849025810, 0,
  654820287250, 728121033490, 0, 0, 0, 0, 379946942995, 0, 516849025555,
  0, 0, 728121033235, 0, 0, 0, 0, 379946938660, 0,
  516849021220, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386216295, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386215785,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18664036913, 23746683681, 27256308513, 32369885985, 35812688673,
  40926266145, 45507564577, 0, 0, 15729124674, 18664036914, 23746683666, 27256308498, 32369885970,
  35812688658, 40926266130, 45507564594, 0, 0, 0, 0, 23746683939, 27256308243,
  32369885715, 35812688403, 40926265875, 45507564579, 0, 0, 0, 0, 23746683684,
  27256303908, 32303063844, 35812684068, 0, 0, 0, 0, 0, 0,
  0, 27793175109, 31837065797, 36349555269, 0, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41391773814, 43774138486, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43793090919, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793090409, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1989821202, 0, 0, 2841985810, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2735883623
]⟩

private def group25_seed26 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18459938275895, group25_pathWords26, 3, [1, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group25_pathWords26.checked 18459938275895 = true from checked_of_cells (cells := group25_pathCells26) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group25_pathCells27 : List (Option (WordWitness 10)) := [
  none, some w1488, some w1, some w1235, some w15544, some w1262, some w2089, some w10428, some w152, some w11, none, none,
  none, some w1234, none, some w1261, some w2088, some w10427, some w151, none, none, none, none, none,
  some w13309, none, some w13346, none, none, some w0, none, none, none, none, some w287, none,
  some w288, none, none, some w67, none, none, none, none, none, some w1471, none, some w13373,
  none, none, none, none, none, none, none, none, some w1492, none, some w11752, none,
  none, none, none, none, none, none, none, some w1493, none, some w32643, none, none,
  none, none, none, none, none, none, some w1530, none, none, none, none, none,
  none, none, none, none, none, some w32642, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3524, some w2385, some w3059, some w12923, some w290,
  some w79, some w141, none, none, some w17, some w2249, some w2384, some w3151, some w12922, some w292, some w1201, some w142,
  none, none, none, none, some w14985, some w3391, some w297, some w15157, some w16, some w92, none, none,
  none, none, some w4992, some w406, some w1792, some w3838, some w162, some w365, none, none, none, none,
  none, some w3529, some w12921, some w18634, none, none, none, none, none, none, none, none,
  some w3533, some w2602, some w13147, some w11588, none, none, none, none, none, none, none, some w4167,
  some w2345, some w29428, none, none, none, none, none, none, none, none, some w4376, some w2347,
  none, none, none, none, none, none, none, none, none, some w29427, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w17282, none, none,
  some w11111, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w2428
]
private def group25_pathWords27 : PathTable 10 := ⟨#[
  0, 157463045425, 251665994785, 320385471265, 379946943025, 444690879265, 517918204705, 581592961825, 654820287265,
  728121033265, 0, 0, 0, 320385471250, 0, 444690879250, 517918204690, 581592961810,
  654820287250, 0, 0, 0, 0, 0, 379946942995, 0, 516849025555,
  0, 0, 728121033235, 0, 0, 0, 0, 379946938660, 0,
  516849021220, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690866485, 0, 581592949045, 0, 0, 0, 0, 0, 0,
  0, 0, 517984097110, 0, 662533527670, 0, 0, 0, 0,
  0, 0, 0, 0, 591164159335, 0, 704931793255, 0, 0,
  0, 0, 0, 0, 0, 0, 662533527160, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 704931792745,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 20024091953, 23746683681, 27788616481, 31837147937, 36344996641,
  40926265905, 45507564321, 0, 0, 15729124674, 20024091954, 23746683666, 27788616466, 31837147922,
  36344996626, 40926267954, 45507564306, 0, 0, 0, 0, 23746683939, 27256308243,
  32369885715, 35812688403, 40926265875, 45507564579, 0, 0, 0, 0, 23746683684,
  27256303908, 32369881380, 35812684068, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793179189, 31837135157, 36349559349, 0, 0, 0, 0, 0,
  0, 0, 0, 32374006614, 36947759958, 41408485494, 44058237046, 0, 0,
  0, 0, 0, 0, 0, 36947768679, 41408345447, 44060477799, 0,
  0, 0, 0, 0, 0, 0, 0, 41408484984, 44058236536,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44060477289, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1251365650, 0, 0,
  2023117586, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1989816612
]⟩

private def group25_seed27 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18459938276119, group25_pathWords27, 3, [1, 3, 6]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group25_pathWords27.checked 18459938276119 = true from checked_of_cells (cells := group25_pathCells27) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group25_pathCells28 : List (Option (WordWitness 10)) := [
  none, some w1774, some w5312, some w1235, none, some w1262, some w2089, some w10428, some w152, some w5094, none, none,
  none, some w1234, none, some w1261, some w2088, some w10427, some w151, none, none, none, none, none,
  none, none, none, some w1956, none, some w5093, none, none, none, none, some w5320, none,
  none, some w9448, none, some w135, none, none, none, none, none, some w5325, none, some w31427,
  none, none, none, none, none, none, none, none, some w5332, none, none, some w8749,
  none, none, none, none, none, none, none, some w5340, none, none, none, none,
  none, none, none, none, none, none, some w5625, some w32657, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w291, some w14, some w11335, some w12923, some w290,
  some w2985, some w141, none, none, some w5796, some w2249, some w15, some w4998, some w12922, some w292, some w1201, some w142,
  none, none, none, some w134, none, none, some w2808, some w4791, none, some w7981, none, none,
  none, none, some w6102, some w9235, some w12907, some w27788, none, some w474, none, none, none, none,
  none, some w6113, some w27253, some w27789, none, some w588, none, none, none, none, none, none,
  some w6469, some w7915, none, some w19132, none, none, none, none, none, none, none, some w6134,
  some w5278, some w29439, none, none, none, none, none, none, none, none, some w6142, some w1485,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w10022, none, some w25267, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w5790
]
private def group25_pathWords28 : PathTable 10 := ⟨#[
  0, 178365221425, 250272516385, 320385471265, 0, 444690879265, 517918204705, 581592961825, 654820287265,
  705825378865, 0, 0, 0, 320385471250, 0, 444690879250, 517918204690, 581592961810,
  654820287250, 0, 0, 0, 0, 0, 0, 0, 0,
  581519970835, 0, 705825378835, 0, 0, 0, 0, 371390026660, 0,
  0, 581518305700, 0, 700391650900, 0, 0, 0, 0, 0,
  444682287685, 0, 581584370245, 0, 0, 0, 0, 0, 0,
  0, 0, 517846836310, 0, 0, 705768364150, 0, 0, 0,
  0, 0, 0, 0, 588967986535, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 627394762360, 705768363640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611505, 23211909921, 27793179953, 31837147937, 36344996641,
  40926267953, 45507564321, 0, 0, 15642032274, 20024091954, 23211909906, 27793179954, 31837147922,
  36344996626, 40926267954, 45507564306, 0, 0, 0, 18630611475, 0, 0,
  31764156947, 36344998179, 0, 44114086179, 0, 0, 0, 0, 23211877284,
  27792642900, 31762491812, 36349023060, 0, 43798525524, 0, 0, 0, 0,
  0, 27792652869, 31828556357, 36349033029, 0, 43774478181, 0, 0, 0,
  0, 0, 0, 32365585494, 36810499158, 0, 44110616694, 0, 0,
  0, 0, 0, 0, 0, 36813030759, 39212172647, 44110522727, 0,
  0, 0, 0, 0, 0, 0, 0, 39252678264, 45400413816,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2309247777, 0, 2757136945, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2837665400
]⟩

private def group25_seed28 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18460441592583, group25_pathWords28, 3, [0, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group25_pathWords28.checked 18460441592583 = true from checked_of_cells (cells := group25_pathCells28) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group25_pathCells29 : List (Option (WordWitness 10)) := [
  none, some w1774, some w1, some w469, some w15544, some w15563, some w2089, some w2559, some w152, some w11, none, none,
  none, some w468, none, none, some w2088, none, some w151, none, none, none, none, none,
  some w13309, some w10399, some w13346, some w1956, none, some w0, none, none, none, none, some w287, none,
  some w288, none, none, some w135, none, none, none, none, none, some w4, none, some w68,
  none, none, none, none, none, none, none, none, some w5, none, some w129, none,
  none, none, none, none, none, none, none, some w6, none, some w810, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w528, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w9207, some w2385, some w3059, some w2974, some w290,
  some w79, some w41, none, none, some w17, some w3523, some w2384, some w3151, some w2973, some w292, some w1201, none,
  none, none, none, some w9206, some w14985, some w3391, some w297, some w15157, some w16, some w92, none, none,
  none, none, some w4992, some w406, some w6467, some w3838, none, some w474, none, none, none, none,
  none, some w87, some w532, some w1188, none, some w588, none, none, none, none, none, none,
  some w96, some w23, some w1710, some w1069, none, none, none, none, none, none, none, some w115,
  some w35, some w4821, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w6174, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w17436, none,
  none, some w4321, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w351
]
private def group25_pathWords29 : PathTable 10 := ⟨#[
  0, 178365221425, 251665994785, 298624590625, 379946943025, 444617888305, 517918204705, 581519970865, 654820287265,
  728121033265, 0, 0, 0, 298624590610, 0, 0, 517918204690, 0,
  654820287250, 0, 0, 0, 0, 0, 379946942995, 444617888275, 516849025555,
  581519970835, 0, 728121033235, 0, 0, 0, 0, 379946938660, 0,
  516849021220, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386216295, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386215785,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18664034865, 23746683681, 27788616481, 32303063841, 36344996641,
  40926265905, 45507564577, 0, 0, 15729124674, 18664036914, 23746683666, 27788616466, 32303063826,
  36344996626, 40926267954, 0, 0, 0, 0, 18664034835, 23746683939, 27256308243,
  32369885715, 35812688403, 40926265875, 45507564579, 0, 0, 0, 0, 23746683684,
  27256303908, 32303063844, 35812684068, 0, 43798525524, 0, 0, 0, 0,
  0, 27793175109, 31837065797, 36349555269, 0, 43774478181, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41391773814, 43774138486, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774477671, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793090409, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1989820947, 0, 0, 2841985555, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2735883623
]⟩

private def group25_seed29 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18460475146775, group25_pathWords29, 3, [2, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group25_pathWords29.checked 18460475146775 = true from checked_of_cells (cells := group25_pathCells29) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group25_pathCells30 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1713, none, some w2089, some w70, some w152, some w11, none, none,
  some w26, some w2, some w1712, none, some w2088, some w69, some w151, some w50, none, none, none, none,
  some w195, none, none, none, none, some w0, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, none, some w846,
  none, some w825, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w1017, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w14, some w3396, some w320, some w290,
  some w79, some w41, none, none, some w17, some w51, some w15, some w3395, some w328, some w292, some w124, some w88,
  none, none, none, none, some w280, some w554, some w297, some w5016, some w16, some w93, none, none,
  none, none, some w201, some w82, none, some w1272, none, none, none, none, none, none,
  none, some w239, some w1402, some w2978, none, some w3172, none, none, none, none, none, none,
  some w232, some w90, none, some w1770, none, none, none, none, none, none, none, some w268,
  some w113, some w3548, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w23748, none,
  none, some w2243, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1686
]
private def group25_pathWords30 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390194465, 0, 517918204705, 581519909665, 654820287265,
  728121033265, 0, 0, 251665994770, 298089816850, 371390194450, 0, 517918204690, 581519909650,
  654820287250, 728121033010, 0, 0, 0, 0, 371390562835, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 581592883525, 0, 700638136165, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700637866375, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211909921, 27792810785, 31764095777, 36344996641,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27792810770, 31764095762,
  36344996626, 40926265650, 45507564562, 0, 0, 0, 0, 23211885075, 27793179155,
  32369885715, 36349559315, 40926265875, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 0, 36349555220, 0, 0, 0, 0, 0, 0,
  0, 27793174853, 31837069637, 36349555013, 0, 43776575333, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 0, 43789883510, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 43776305543, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1452581650, 0,
  0, 2271847186, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309169477
]⟩

private def group25_seed30 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18462052205087, group25_pathWords30, 3, [1, 4, 7]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group25_pathWords30.checked 18462052205087 = true from checked_of_cells (cells := group25_pathCells30) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group25_pathCells31 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w592, none, some w2089, some w70, some w152, some w13, none, none,
  none, some w2, some w591, none, some w2088, some w69, some w151, some w12, none, none, none, none,
  some w195, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, some w68,
  none, some w178, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w139, some w1156, some w1142, some w902, some w7367,
  some w80, some w41, none, none, some w17, some w51, some w1174, some w1128, some w917, some w7366, some w85, some w204,
  none, none, none, none, some w280, some w554, some w297, some w5016, some w16, some w92, none, none,
  none, none, some w73, some w22, none, some w503, none, none, none, none, none, none,
  none, some w87, some w532, some w1188, none, some w1168, none, none, none, none, none, none,
  some w96, some w23, none, some w918, none, none, none, none, none, none, none, some w115,
  some w35, some w1747, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w17330, none,
  none, some w1021, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w631
]
private def group25_pathWords31 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390563105, 0, 517918204705, 581519909665, 654820287265,
  728121033505, 0, 0, 0, 298089816850, 371390563090, 0, 517918204690, 581519909650,
  654820287250, 728121033490, 0, 0, 0, 0, 371390562835, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 23211885345, 27793179425, 32369885985, 36349559585,
  40926266145, 45507564577, 0, 0, 15729124674, 18630613554, 23211885330, 27793179410, 32369885970,
  36349559570, 40926266130, 45507564594, 0, 0, 0, 0, 23211885075, 27793179155,
  32369885715, 36349559315, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36349554980, 0, 0, 0, 0, 0, 0,
  0, 27793175109, 31837065797, 36349555269, 0, 43793352549, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 43774154870, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43793082759, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1452950290, 0,
  0, 2271560466, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309165637
]⟩

private def group25_seed31 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18462052205111, group25_pathWords31, 3, [1, 4, 7]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group25_pathWords31.checked 18462052205111 = true from checked_of_cells (cells := group25_pathCells31) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group25_pathCells32 : List (Option (WordWitness 10)) := [
  none, some w1774, some w1, some w3, some w1713, none, some w2089, some w70, some w152, some w11, none, none,
  none, some w2, some w1712, none, some w2088, some w69, some w151, none, none, none, none, none,
  some w195, none, none, some w1956, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w135, none, none, none, none, none, some w4, none, some w68,
  none, some w178, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, some w1381, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w291, some w14, some w3396, some w320, some w290,
  some w79, some w41, none, none, some w17, some w51, some w15, some w3395, some w328, some w292, some w1201, none,
  none, none, none, some w134, some w280, some w554, some w297, some w5016, some w16, some w92, none, none,
  none, none, some w73, some w22, none, some w503, none, some w474, none, none, none, none,
  none, some w87, some w532, some w1188, none, some w588, none, none, none, none, none, none,
  some w96, some w23, none, some w918, none, none, none, none, none, none, none, some w115,
  some w35, some w2346, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1223,
  none, some w4321, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group25_pathWords32 : PathTable 10 := ⟨#[
  0, 178365221425, 251665994785, 298089816865, 371390194465, 0, 517918204705, 581519909665, 654820287265,
  728121033265, 0, 0, 0, 298089816850, 371390194450, 0, 517918204690, 581519909650,
  654820287250, 0, 0, 0, 0, 0, 371390562835, 0, 0,
  581519970835, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700391380600, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611505, 23211909921, 27792810785, 31764095777, 36344996641,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27792810770, 31764095762,
  36344996626, 40926267954, 0, 0, 0, 0, 18630611475, 23211885075, 27793179155,
  32369885715, 36349559315, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36349554980, 0, 43798525524, 0, 0, 0, 0,
  0, 27793175109, 31837065797, 36349555269, 0, 43774478181, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 43774154870, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774461287, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2271560211, 0, 2841985555, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group25_seed32 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18462589075991, group25_pathWords32, 3, [2, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group25_pathWords32.checked 18462589075991 = true from checked_of_cells (cells := group25_pathCells32) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group25_pathCells33 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, none, some w2093, some w152, some w11, none, none,
  some w26, some w2, some w136, none, none, some w2092, some w151, some w50, none, none, none, none,
  some w195, none, none, none, none, some w0, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, some w833, some w9455,
  none, none, none, none, none, none, none, none, some w34, some w1058, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w1291, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w535, none, none, none, none, none, some w290,
  some w3674, some w41, none, none, none, none, none, none, none, some w292, some w3673, some w88,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w1768, some w114,
  none, none, none, none, none, none, none, none, none, some w1647, none, none,
  none, none, none, none, none, none, none, none, none, some w9088, none, none,
  none, none, none, some w7792, some w14680, some w1181, none, none, none, none, none, none,
  none, some w11121, some w17633, some w2436, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w14707, some w10063, none, none, none, none, none, none, none, none,
  none, some w17777
]
private def group25_pathWords33 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 0, 590395777825, 654820287265,
  728121033265, 0, 0, 251665994770, 298089816850, 362514326290, 0, 0, 590395777810,
  654820287250, 728121033010, 0, 0, 0, 0, 371390562835, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 517983048805, 582407558245, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 582407558230, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 700637865880, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 0, 0, 0, 0, 0, 36344996641,
  40639963937, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  36344996626, 40639963922, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572600, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866617, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 610769457, 0, 0, 0, 0, 0,
  2271519521, 2539954977, 2843104289, 0, 0, 0, 0, 0, 0,
  0, 2271519506, 2539954962, 2843104274, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586920568,
  2736866936, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736866937
]⟩

private def group25_seed33 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18468494664223, group25_pathWords33, 2, [0, 1, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group25_pathWords33.checked 18468494664223 = true from checked_of_cells (cells := group25_pathCells33) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group25_pathCells34 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w592, none, none, some w2093, some w152, some w13, none, none,
  none, some w2, some w591, none, none, some w2092, some w151, some w12, none, none, none, none,
  some w195, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w211, some w2695,
  none, none, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, none, none, none, none, none, some w914,
  some w80, some w982, none, none, none, none, none, none, none, some w988, some w85, some w1015,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w509, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, some w9088, none, none,
  none, none, none, some w250, some w2327, some w10091, none, none, none, none, none, none,
  none, some w1021, some w6067, some w11221, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w4756, some w2589, none, none, none, none, none, none, none, none,
  none, some w14749
]
private def group25_pathWords34 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390563105, 0, 0, 590395777825, 654820287265,
  728121033505, 0, 0, 0, 298089816850, 371390563090, 0, 0, 590395777810,
  654820287250, 728121033490, 0, 0, 0, 0, 371390562835, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 582407496805, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 0, 0, 0, 0, 0, 36899734305,
  40926266145, 45489668897, 0, 0, 0, 0, 0, 0, 0,
  36899734290, 40926266130, 45489668882, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 610769457, 0, 0, 0, 0, 0,
  2271560481, 2539995937, 2843099937, 0, 0, 0, 0, 0, 0,
  0, 2271560466, 2539995922, 2843099922, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586986104,
  2735883896, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735883897
]⟩

private def group25_seed34 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18468494664247, group25_pathWords34, 2, [0, 1, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group25_pathWords34.checked 18468494664247 = true from checked_of_cells (cells := group25_pathCells34) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group25_pathCells35 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w592, some w5063, none, some w2093, some w152, some w13, none, none,
  none, some w2, some w591, some w5062, none, some w2092, some w151, some w12, none, none, none, none,
  some w195, some w2552, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, none, none, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, none, none, none, none, none, some w914,
  some w80, some w982, none, none, none, none, none, none, none, some w988, some w85, some w1015,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, some w12443, none, none,
  none, none, none, some w250, some w2327, some w8456, none, none, none, none, none, none,
  none, some w1021, some w6067, some w17921, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w5499, some w2018, none, none, none, none, none, none, none, none,
  none, some w11175
]
private def group25_pathWords35 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390563105, 435815072545, 0, 590395777825, 654820287265,
  728121033505, 0, 0, 0, 298089816850, 371390563090, 435815072530, 0, 590395777810,
  654820287250, 728121033490, 0, 0, 0, 0, 371390562835, 435815072275, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 0, 0, 0, 0, 0, 36899734305,
  40926266145, 45489668897, 0, 0, 0, 0, 0, 0, 0,
  36899734290, 40926266130, 45489668882, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609720881, 0, 0, 0, 0, 0,
  2271560481, 2539995937, 2843034401, 0, 0, 0, 0, 0, 0,
  0, 2271560466, 2539995922, 2843034386, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586985848,
  2735883640, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735883641
]⟩

private def group25_seed35 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18468495180343, group25_pathWords35, 2, [0, 1, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group25_pathWords35.checked 18468495180343 = true from checked_of_cells (cells := group25_pathCells35) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group25_pathCells36 : List (Option (WordWitness 10)) := [
  none, some w1774, some w1, some w3, some w137, none, none, some w2093, some w152, some w11, none, none,
  none, some w2, some w136, none, none, some w2092, some w151, none, none, none, none, none,
  some w195, none, none, some w1956, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w135, none, none, none, none, none, some w4, some w211, some w2695,
  none, some w1680, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, some w488, none, some w2883, none, none, some w290,
  none, some w41, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w6103, none, none, some w362, none, some w381, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w649, none, some w3069, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w37,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w17231, none,
  some w2280, none, none, some w7792, none, some w1181, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w23669, none, none, some w1223,
  none, some w17923, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w631, none, some w14765, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2589
]
private def group25_pathWords36 : PathTable 10 := ⟨#[
  0, 178365221425, 251665994785, 298089816865, 362514326305, 0, 0, 590395777825, 654820287265,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 0, 590395777810,
  654820287250, 0, 0, 0, 0, 0, 371390562835, 0, 0,
  581519970835, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 582407496805, 0, 700391650885, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15728006177, 0, 22657213217, 0, 0, 36344996641,
  0, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 23212999187, 0,
  0, 36899734035, 0, 45489668627, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 36400468549, 0, 43798525509, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 983000097, 0, 1450812193, 0, 0,
  2271519521, 0, 2843104289, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1416073747,
  0, 0, 2271560211, 0, 2843099667, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309165637, 0, 2737403461, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2735883896
]⟩

private def group25_seed36 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18469031535127, group25_pathWords36, 2, [0, 2, 4, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group25_pathWords36.checked 18469031535127 = true from checked_of_cells (cells := group25_pathCells36) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group25_pathCells37 : List (Option (WordWitness 10)) := [
  none, some w1774, some w5312, some w3, none, some w2689, none, some w2093, some w152, some w5094, none, none,
  none, some w2, none, none, none, some w2092, some w151, none, none, none, none, none,
  none, some w2034, none, some w2045, none, some w5093, none, none, none, none, some w5320, none,
  none, some w97, none, some w135, none, none, none, none, none, some w5325, none, none,
  none, none, none, none, none, none, none, none, some w5332, some w31560, some w2266, none,
  none, none, none, none, none, none, none, some w5340, none, none, none, none,
  none, none, none, none, none, none, some w5625, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w14872, some w26044, some w369, some w14, some w3974, some w6464, some w290,
  some w3674, some w7980, none, none, some w5796, some w377, some w15, none, none, some w292, some w3673, none,
  none, none, none, some w134, some w3145, some w26754, some w2808, some w4360, some w6159, some w29458, none, none,
  none, none, some w26487, some w9236, none, some w407, some w343, some w474, none, none, none, none,
  none, some w26907, some w5818, some w28004, some w4366, some w588, none, none, none, none, none, none,
  some w27440, some w15160, some w18840, none, none, none, none, none, none, none, none, some w6134,
  some w5278, none, none, none, none, none, none, none, none, none, some w6142, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w9959, none,
  none, none, none, some w17516, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w24429
]
private def group25_pathWords37 : PathTable 10 := ⟨#[
  0, 178365221425, 250272516385, 298089816865, 0, 435043201585, 0, 590395777825, 654820287265,
  705825378865, 0, 0, 0, 298089816850, 0, 0, 0, 590395777810,
  654820287250, 0, 0, 0, 0, 0, 0, 435043201555, 0,
  591167648275, 0, 705825378835, 0, 0, 0, 0, 371390026660, 0,
  0, 591146415700, 0, 700391650900, 0, 0, 0, 0, 0,
  444682287685, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517846836310, 590324409430, 654748918870, 0, 0, 0, 0,
  0, 0, 0, 0, 588967986535, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 627394762360, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11129932337, 15642032417, 18630681377, 23211909921, 27190200097, 31764156977, 36344996641,
  40639963937, 44114086177, 0, 0, 15642032274, 18630681362, 23211909906, 0, 0,
  36344996626, 40639963922, 0, 0, 0, 0, 18630611475, 22726341139, 27190194707,
  31764156947, 36947978019, 41411834387, 44114088467, 0, 0, 0, 0, 23212463012,
  27792642980, 0, 36946736724, 41390601812, 43798525524, 0, 0, 0, 0,
  0, 27802024517, 32365427269, 36895275589, 40921807429, 43774478181, 0, 0, 0,
  0, 0, 0, 32515531862, 36273628246, 40568595542, 0, 0, 0,
  0, 0, 0, 0, 0, 36813030759, 39212172647, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 39252678264, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 977626913, 0, 0, 0, 0,
  2271562289, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2306233507
]⟩

private def group25_seed37 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18469031592455, group25_pathWords37, 3, [0, 2, 7]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group25_pathWords37.checked 18469031592455 = true from checked_of_cells (cells := group25_pathCells37) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group25_pathCells38 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1713, none, none, some w2093, some w152, some w11, none, none,
  some w26, some w2, some w1712, none, none, some w2092, some w151, some w50, none, none, none, none,
  some w195, none, none, none, none, some w0, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, none, none,
  none, some w825, none, none, none, none, none, none, some w34, some w1058, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w1291, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w12829, some w3396, some w320, some w290,
  some w3674, some w41, none, none, some w1740, some w377, some w12828, some w3395, some w328, some w292, some w3673, some w88,
  none, none, none, none, some w280, some w554, none, some w362, some w16, some w381, none, none,
  none, none, some w1900, some w82, none, none, none, none, none, none, none, none,
  none, some w2019, some w86, some w1978, none, some w3172, none, none, none, none, none, none,
  some w2121, some w90, none, some w1770, none, none, none, none, none, none, none, some w268,
  some w113, none, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w1647, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w23462, none, some w4309, none,
  none, none, none, some w2436, none, none, none, none, some w23735, none, none, none,
  none, some w4323, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w14757
]
private def group25_pathWords38 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390194465, 0, 0, 590395777825, 654820287265,
  728121033265, 0, 0, 251665994770, 298089816850, 371390194450, 0, 0, 590395777810,
  654820287250, 728121033010, 0, 0, 0, 0, 371390562835, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 700638136165, 0, 0, 0, 0,
  0, 0, 517983048790, 582407558230, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 700637865880, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23212630817, 27792810785, 31764095777, 36344996641,
  40639963937, 45507564577, 0, 0, 15728006162, 18630681362, 23212630802, 27792810770, 31764095762,
  36344996626, 40639963922, 45507564562, 0, 0, 0, 0, 23211885075, 27793179155,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212995092,
  27793175060, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27810537797, 32373940549, 36400472389, 0, 43776575333, 0, 0, 0,
  0, 0, 0, 32651744342, 36946711638, 0, 43789883510, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866617, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 983000386, 0, 1450812178, 0,
  0, 0, 0, 2843104274, 0, 0, 0, 0, 1450787347,
  0, 0, 0, 0, 2843104275, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2736035685
]⟩

private def group25_seed38 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18470642139679, group25_pathWords38, 3, [1, 2, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group25_pathWords38.checked 18470642139679 = true from checked_of_cells (cells := group25_pathCells38) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group25_pathCells39 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w592, none, none, some w2093, some w152, some w13, none, none,
  none, some w2, some w591, none, none, some w2092, some w151, some w12, none, none, none, none,
  some w195, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, none,
  none, some w178, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w1156, some w1142, some w320, some w914,
  some w80, some w982, none, none, some w17, some w377, some w1174, some w1128, some w328, some w988, some w85, some w1015,
  none, none, none, none, some w280, some w554, none, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, none, none, none, none, none, none, none, none,
  none, some w638, some w21, some w649, none, some w1168, none, none, none, none, none, none,
  some w693, some w23, none, some w918, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w250, some w2327, some w1181, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1868, some w427, none, none, none, none, none, none, none, none,
  none, some w2382
]
private def group25_pathWords39 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390563105, 0, 0, 590395777825, 654820287265,
  728121033505, 0, 0, 0, 298089816850, 371390563090, 0, 0, 590395777810,
  654820287250, 728121033490, 0, 0, 0, 0, 371390562835, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23211885345, 27793179425, 31764095777, 36899734305,
  40926266145, 45489668897, 0, 0, 15729124674, 18630681362, 23211885330, 27793179410, 31764095762,
  36899734290, 40926266130, 45489668882, 0, 0, 0, 0, 23211885075, 27793179155,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27810533957, 32373936709, 36400468549, 0, 43793352549, 0, 0, 0,
  0, 0, 0, 32651682902, 36946650198, 0, 43774154870, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2271560481, 2539995937, 2843104289, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2587121272,
  2737067640, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737067641
]⟩

private def group25_seed39 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18470642139703, group25_pathWords39, 3, [0, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group25_pathWords39.checked 18470642139703 = true from checked_of_cells (cells := group25_pathCells39) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group25_pathCells40 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1713, none, none, some w2093, some w152, some w11, none, none,
  none, some w2, some w1712, none, none, some w2092, some w151, none, none, none, none, none,
  some w195, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w211, some w2695,
  none, some w178, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w12829, some w3396, some w320, some w290,
  some w3674, some w41, none, none, some w17, some w377, some w12828, some w3395, some w328, some w292, some w3673, none,
  none, none, none, none, some w280, some w554, none, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, none, none, none, none, none, none, none, none,
  none, some w638, some w21, some w649, none, some w1168, none, none, none, none, none, none,
  some w321, some w4593, none, some w918, none, none, none, none, none, none, none, some w376,
  some w35, none, none, none, none, none, none, none, none, none, some w509, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w7792, some w14680, some w1181, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w4756, some w2589, none, none, none, none, none, none, none, none,
  none, some w14749
]
private def group25_pathWords40 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390194465, 0, 0, 590395777825, 654820287265,
  728121033265, 0, 0, 0, 298089816850, 371390194450, 0, 0, 590395777810,
  654820287250, 0, 0, 0, 0, 0, 371390562835, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 582407496805, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23212630817, 27792810785, 31764095777, 36344996641,
  40639963937, 45507564577, 0, 0, 15729124674, 18630681362, 23212630802, 27792810770, 31764095762,
  36344996626, 40639963922, 0, 0, 0, 0, 0, 23211885075, 27793179155,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27810533957, 32373936709, 36400468549, 0, 43793352549, 0, 0, 0,
  0, 0, 0, 32373936710, 36400468550, 0, 43774154870, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2271519521, 2539954977, 2843104289, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586986104,
  2735883896, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735883897
]⟩

private def group25_seed40 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18470642147863, group25_pathWords40, 3, [0, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group25_pathWords40.checked 18470642147863 = true from checked_of_cells (cells := group25_pathCells40) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group25_pathCells41 : List (Option (WordWitness 10)) := [
  none, some w1774, some w1, some w3, some w1713, none, none, some w2093, some w152, some w11, none, none,
  none, some w2, some w1712, none, none, some w2092, some w151, none, none, none, none, none,
  some w195, none, none, some w1956, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w135, none, none, none, none, none, some w4, none, none,
  none, some w178, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w1381, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w14872, some w488, some w369, some w12829, some w3396, some w320, some w290,
  some w3674, some w41, none, none, some w17, some w377, some w12828, some w3395, some w328, some w292, some w3673, none,
  none, none, none, some w134, some w280, some w554, some w2808, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, none, none, none, some w474, none, none, none, none,
  none, some w638, some w21, some w649, none, some w588, none, none, none, none, none, none,
  some w693, some w23, none, some w918, none, none, none, none, none, none, none, some w115,
  some w35, some w2346, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w786,
  some w2280, none, none, none, none, some w1181, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w4964, none, none, none, none, some w7818,
  none, none, none, none, none, none, none, none, none, some w4550
]
private def group25_pathWords41 : PathTable 10 := ⟨#[
  0, 178365221425, 251665994785, 298089816865, 371390194465, 0, 0, 590395777825, 654820287265,
  728121033265, 0, 0, 0, 298089816850, 371390194450, 0, 0, 590395777810,
  654820287250, 0, 0, 0, 0, 0, 371390562835, 0, 0,
  581519970835, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700391380600, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11129932337, 15728006177, 18630681377, 23212630817, 27792810785, 31764095777, 36344996641,
  40639963937, 45507564577, 0, 0, 15729124674, 18630681362, 23212630802, 27792810770, 31764095762,
  36344996626, 40639963922, 0, 0, 0, 0, 18630611475, 23211885075, 27793179155,
  31764156947, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 0, 0, 0, 43798525524, 0, 0, 0, 0,
  0, 27810533957, 32373936709, 36400468549, 0, 43774478181, 0, 0, 0,
  0, 0, 0, 32651682902, 36946650198, 0, 43774154870, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774461287, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164413217, 1450812193, 0, 0,
  0, 0, 2843104289, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450812196, 0, 0, 0, 0, 2737403476, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2737407845
]⟩

private def group25_seed41 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18471179010583, group25_pathWords41, 3, [0, 3, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group25_pathWords41.checked 18471179010583 = true from checked_of_cells (cells := group25_pathCells41) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group25_pathCells42 : List (Option (WordWitness 10)) := [
  none, some w24, some w30143, some w3, some w592, some w989, none, none, some w152, some w13, none, none,
  none, some w2, some w591, none, none, none, some w151, some w12, none, none, none, some w3301,
  none, some w3560, none, none, some w541, none, none, none, none, none, some w77, some w109,
  none, none, some w3881, some w1113, none, none, none, none, none, some w19502, none, none,
  none, none, none, none, none, none, none, none, some w19594, none, none, none,
  none, none, none, none, none, none, none, some w19699, none, none, none, none,
  none, none, none, none, none, none, some w19820, none, none, none, none, none,
  none, none, none, none, none, some w19892, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w5239, some w14, some w1142, some w1644, some w290,
  some w80, some w1037, none, none, some w25959, some w51, some w15, some w1128, none, some w292, some w85, some w204,
  none, none, none, some w5240, some w111, some w18355, some w5821, some w957, some w2079, some w176, none, none,
  none, none, some w264, some w168, some w352, some w7908, some w1554, some w2175, none, none, none, none,
  none, some w146, some w18505, none, none, none, none, none, none, none, none, none,
  some w159, some w18743, none, none, none, none, none, none, none, none, none, some w200,
  some w18985, none, none, none, none, none, none, none, none, none, some w234, some w19130,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2063, none, none, none, none,
  some w6410, none, none, none, none, none, none, none, none, none, some w6411
]
private def group25_pathWords42 : PathTable 10 := ⟨#[
  0, 182946518065, 226182522145, 298089816865, 371390563105, 444690810145, 0, 0, 654820287265,
  728121033505, 0, 0, 0, 298089816850, 371390563090, 0, 0, 0,
  654820287250, 728121033490, 0, 0, 0, 320385470995, 0, 444690878995, 0,
  0, 654820286995, 0, 0, 0, 0, 0, 371390554420, 444690797140,
  0, 0, 654820119460, 728121024820, 0, 0, 0, 0, 0,
  444690870565, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517984162390, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591165203815, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662550238840, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 705199171465,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 20024091937, 23211909921, 27793179425, 32373949729, 36344996641,
  40926266145, 45507564081, 0, 0, 14136407634, 18630613554, 23211909906, 27793179410, 0,
  36344996626, 40926266130, 45507564594, 0, 0, 0, 20024091939, 23211909651, 27793179939,
  32374018579, 36344996371, 40926267939, 45507564051, 0, 0, 0, 0, 23211909684,
  27793170740, 32373936724, 36344828836, 40926257460, 45507564084, 0, 0, 0, 0,
  0, 27793174821, 32374010149, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36947825238, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41409389927, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 44074948216,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1164413347, 0,
  0, 0, 0, 2557891091, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2557891124
]⟩

private def group25_seed42 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18588753740455, group25_pathWords42, 3, [2, 3, 8]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group25_pathWords42.checked 18588753740455 = true from checked_of_cells (cells := group25_pathCells42) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group25_pathCells43 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, some w152, none, none, none,
  some w26, some w2, some w769, some w5610, some w6200, none, some w151, some w50, none, none, none, some w6973,
  some w1010, some w5889, some w5893, none, none, some w56, none, none, none, none, some w27, some w344,
  some w401, none, some w8061, none, none, none, none, none, none, some w31, none, none,
  some w7485, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w436, some w6892, none, some w6460, some w6472, none, none, none,
  none, none, none, some w5801, none, some w6461, some w6127, none, none, none, none, none,
  none, none, none, some w82, some w895, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w479, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w2202, some w23629, none, some w312,
  some w3260, none, none, none, none, none, none, some w17285, none, some w7784, some w24150, none,
  none, none, none, none, none, none, none, some w1569, some w1685, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w11113
]
private def group25_pathWords43 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 654820287265,
  0, 0, 0, 251665994770, 298089816850, 371390562610, 444690878770, 517984313650, 0,
  654820287250, 728121033010, 0, 0, 0, 320385470755, 371390562595, 444690878755, 517984313635,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690800980,
  517983049300, 0, 654820058020, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 654815935045, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 15729124626, 20024091922, 0, 27793179922, 32374019602,
  0, 0, 0, 0, 0, 0, 20024091923, 0, 27793179923,
  32374019603, 0, 0, 0, 0, 0, 0, 0, 0,
  27793175060, 32373940564, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373940566, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 983070226, 1251505682, 0, 1737073426,
  1985258258, 0, 0, 0, 0, 0, 0, 1251505683, 0,
  1737073683, 2023376147, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073428, 2023371284, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023371286
]⟩

private def group25_seed43 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451314787919, group25_pathWords43, 2, [1, 2, 3, 5, 6]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group25_pathWords43.checked 18451314787919 = true from checked_of_cells (cells := group25_pathCells43) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group25_pathCells44 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w1235, some w592, some w1262, some w2361, none, some w9474, some w13, none, none,
  none, some w1234, some w591, some w1261, some w2360, none, none, some w12, none, none, none, some w25,
  none, none, none, none, some w541, none, none, none, none, none, some w77, some w490,
  some w265, none, some w6570, none, none, none, none, none, none, some w66, none, none,
  some w4860, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w942, none, some w2881, none, some w1142, some w1976, none,
  none, none, none, none, none, some w2880, none, some w1128, some w1975, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w168, some w1322, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w862, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w5479, none, some w17286,
  none, some w6049, some w7789, none, none, none, none, none, none, some w12478, none, some w14557,
  some w8408, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1841, some w1788, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w11112
]
private def group25_pathWords44 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 320385471265, 371390563105, 444690879265, 517984314145, 0, 654820198945,
  728121033505, 0, 0, 0, 320385471250, 371390563090, 444690879250, 517984314130, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 654820286995, 0, 0, 0, 0, 0, 371390554420, 444690731860,
  517981943380, 0, 654820184740, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 654817962565, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157361, 0, 20024091425, 0, 27793179425, 32374018849, 0,
  0, 0, 0, 0, 0, 20024091410, 0, 27793179410, 32374018834,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  27793170740, 32373871444, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373871446, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 714634801, 0, 1251505713, 0, 1737073201, 2023375649,
  0, 0, 0, 0, 0, 0, 1251505714, 0, 1737073714,
  2023375634, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073204, 2023366964, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023366966
]⟩

private def group25_seed44 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18313875837735, group25_pathWords44, 2, [0, 1, 3, 5, 6]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group25_pathWords44.checked 18313875837735 = true from checked_of_cells (cells := group25_pathCells44) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group25_pathCells45 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w592, none, some w431, none, some w152, some w13, none, none,
  none, some w2, some w591, none, none, none, some w151, some w12, none, none, none, some w25,
  some w11645, none, some w3082, none, some w541, none, none, none, none, none, some w77, none,
  some w72, none, none, none, none, none, none, none, none, some w66, some w19595, none,
  some w3089, some w154, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, some w25958, some w1501, some w14, none, some w5262, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w4139, some w111, none, some w6473, none, none, none, none, none,
  none, none, some w264, none, some w582, none, none, none, none, none, none, none,
  none, none, some w169, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w2655, some w14507,
  some w1786, none, some w7789, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w14508, some w2736, none, some w14583, none,
  none, none, none, none, none, none, some w1724, none, some w1788, none, none, none,
  none, none, none, none, none, none, some w4542
]
private def group25_pathWords45 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 371390563105, 0, 517983196705, 0, 654820287265,
  728121033505, 0, 0, 0, 298089816850, 371390563090, 0, 0, 0,
  654820287250, 728121033490, 0, 0, 0, 298089816595, 363621474835, 0, 517984313875,
  0, 654820286995, 0, 0, 0, 0, 0, 371390554420, 0,
  517982987860, 0, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 517984162405, 0, 654816918085, 728120824645, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 14136407585, 18162939425, 23211909921, 0, 32374019617, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 20024091155, 23211909651, 0,
  32374019619, 0, 0, 0, 0, 0, 0, 0, 23211909684,
  0, 32373941844, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 32373871429, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 983070241, 1251505697, 1450744353, 0, 2023375649,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1251505699, 1450744355,
  0, 1985258003, 0, 0, 0, 0, 0, 0, 0,
  1450744372, 0, 2023366964, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2023367493
]⟩

private def group25_seed45 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18588753742375, group25_pathWords45, 2, [0, 2, 3, 4, 6]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group25_pathWords45.checked 18588753742375 = true from checked_of_cells (cells := group25_pathCells45) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group25_pathCells46 : List (Option (WordWitness 10)) := [
  none, some w11628, some w19344, some w3, some w137, none, none, none, some w152, none, none, none,
  some w7438, some w2, some w136, some w5610, some w31157, none, some w151, some w8095, none, none, none, some w25,
  some w744, some w5889, some w31156, none, some w541, some w10483, none, none, none, none, some w19376, some w344,
  some w5072, none, some w13410, none, none, none, none, none, none, none, none, none,
  some w31945, none, none, none, none, none, none, none, some w4200, none, none, none,
  none, none, none, none, none, none, none, some w4648, none, none, none, none,
  none, none, none, none, none, none, some w4653, none, none, none, none, none,
  none, none, none, none, none, some w4657, none, none, none, none, none, none,
  none, none, none, none, none, some w18026, some w14895, some w340, some w14, none, none, some w290,
  some w4605, none, none, none, some w436, some w359, some w15, some w6460, some w27408, some w292, some w4604, some w8644,
  none, none, none, some w1463, some w111, some w6461, some w27409, some w957, some w7398, some w13264, none, none,
  none, none, some w18167, some w18354, some w895, some w11445, some w18899, none, none, none, none, none,
  none, some w400, none, some w27758, some w28602, none, none, none, none, none, none, none,
  some w18494, some w9314, none, none, none, none, none, none, none, none, none, some w18709,
  some w8583, none, none, none, none, none, none, none, none, none, some w18929, some w9380,
  none, none, none, none, none, none, none, none, none, some w19044, none, none,
  none, none, none, none, none, none, none, none, none, none, some w5480, some w7771,
  none, none, none, none, some w17673, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w9971, none, none, none, none,
  some w17672, none, none, none, none, none, none, none, none, none, some w17705
]
private def group25_pathWords46 : PathTable 10 := ⟨#[
  0, 153168077905, 217592587345, 298089816865, 362514326305, 0, 0, 0, 654820287265,
  0, 0, 0, 251665990930, 298089816850, 362514326290, 444690878770, 517984375090, 0,
  654820287250, 728120971570, 0, 0, 0, 298089816595, 362514326035, 444690878755, 517984375075,
  0, 654820286995, 728120971555, 0, 0, 0, 0, 348742322020, 444690800980,
  517983049060, 0, 654820061860, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 654819602965, 0, 0, 0, 0, 0,
  0, 0, 517983049030, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147390055, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265218680, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700638848905,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157137, 15729124433, 18916942625, 23211909921, 0, 0, 36344996641,
  40926225185, 0, 0, 0, 15729124626, 18916942610, 23211909906, 27793179922, 32374023442,
  36344996626, 40926225170, 45507560722, 0, 0, 0, 18916942355, 23211909651, 27793179923,
  32374023443, 36344996371, 40926224915, 45507560723, 0, 0, 0, 0, 21787936612,
  27793170772, 32373940564, 36946711908, 40926253732, 0, 0, 0, 0, 0,
  0, 27793175061, 0, 36344312341, 40926224917, 0, 0, 0, 0,
  0, 0, 0, 32373871942, 36946711878, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945613927, 41391576167, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41374008952, 43789928056,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43508852617, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 983070289, 1182308897, 0, 0, 0,
  0, 2557889057, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1182308899, 0,
  0, 0, 0, 2557887763, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2586973540
]⟩

private def group25_seed46 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18588753748551, group25_pathWords46, 3, [0, 2, 3, 8]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group25_pathWords46.checked 18588753748551 = true from checked_of_cells (cells := group25_pathCells46) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group25_pathCells47 : List (Option (WordWitness 10)) := [
  none, some w11629, some w5879, some w1235, some w137, some w1262, some w19597, none, some w152, some w2624, none, none,
  none, some w1234, some w136, some w1261, some w19596, none, some w151, some w2623, none, none, none, some w25,
  some w744, none, none, none, some w541, none, none, none, none, none, some w19377, some w490,
  some w5071, none, some w6570, none, none, none, none, none, none, none, none, none,
  some w31943, none, none, none, none, none, none, none, some w4852, none, none, none,
  none, none, none, none, none, none, none, some w5342, none, none, none, none,
  none, none, none, none, none, none, some w5351, none, none, none, none, none,
  none, none, none, none, none, some w5364, none, none, none, none, none, none,
  none, none, none, none, none, some w942, some w1090, some w340, some w14, some w11335, some w1976, some w18749,
  some w5032, some w141, none, none, some w11253, some w359, some w15, some w4998, some w1975, some w18748, some w4807, some w142,
  none, none, none, some w1463, some w111, none, none, some w957, some w7398, none, none, none,
  none, none, some w26347, some w12878, some w1322, some w9308, some w13113, none, none, none, none, none,
  none, some w752, none, some w27756, some w28603, none, none, none, none, none, none, none,
  some w27382, some w7922, none, none, none, none, none, none, none, none, none, some w28036,
  some w10283, none, none, none, none, none, none, none, none, none, some w28675, some w8593,
  none, none, none, none, none, none, none, none, none, some w29067, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w3257, some w829, none,
  none, none, some w24879, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w9100, none, none, none, some w24756, none,
  none, none, none, none, none, none, none, none, some w24731
]
private def group25_pathWords47 : PathTable 10 := ⟨#[
  0, 182946514225, 228815575585, 320385471265, 362514326305, 444690879265, 517984375585, 0, 654820287265,
  728120972065, 0, 0, 0, 320385471250, 362514326290, 444690879250, 517984375570, 0,
  654820287250, 728120972050, 0, 0, 0, 298089816595, 362514326035, 0, 0,
  0, 654820286995, 0, 0, 0, 0, 0, 356795385700, 444690731860,
  517981943140, 0, 654820184740, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 654819598645, 0, 0, 0, 0, 0,
  0, 0, 517981943110, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129695335, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982103160, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696109000585,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157361, 14335646241, 18916942625, 23211909921, 27793179953, 32374018849, 36948038433,
  40926204705, 45507564321, 0, 0, 14300973474, 18916942610, 23211909906, 27793179954, 32374018834,
  36948038418, 40926204690, 45507564306, 0, 0, 0, 18916942355, 23211909651, 0,
  0, 36344996371, 40926224915, 0, 0, 0, 0, 0, 22324807524,
  27793171284, 32373871444, 36945605988, 40926261924, 0, 0, 0, 0, 0,
  0, 27793170741, 0, 36344308021, 40926224949, 0, 0, 0, 0,
  0, 0, 0, 32373880134, 36945605958, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945744999, 41373881447, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376106104, 43506812536,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43542407049, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1182308914, 1450744370, 0,
  0, 0, 2588300050, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1403619172, 0, 0, 0, 2585867620, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2557889077
]⟩

private def group25_seed47 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18588753748743, group25_pathWords47, 3, [1, 3, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group25_pathWords47.checked 18588753748743 = true from checked_of_cells (cells := group25_pathCells47) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group25_pathCells48 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, some w137, none, none, none, some w152, none, none, none,
  some w26, some w2, some w136, none, some w6200, none, some w151, some w50, none, none, none, none,
  some w1010, none, some w5893, none, none, some w56, none, none, none, none, some w27, none,
  some w401, none, none, none, none, none, none, none, none, some w31, some w5334, none,
  some w7485, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w2876, some w130, some w340, some w14, none, none, some w290,
  some w4605, none, none, none, some w1478, some w359, some w15, some w2076, some w6472, some w292, some w4604, some w88,
  none, none, none, some w6891, some w1598, some w2288, some w6127, some w11451, some w123, some w93, none, none,
  none, none, some w201, some w82, some w2291, some w1109, some w13107, none, none, none, none, none,
  none, some w239, some w86, some w8550, some w10275, none, none, none, none, none, none, none,
  some w1420, some w90, none, none, none, none, none, none, none, none, none, some w1645,
  some w113, none, none, none, none, none, none, none, none, none, some w1768, some w114,
  none, none, none, none, none, none, none, none, none, some w1624, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w2202, none, some w829, none,
  none, none, none, none, none, none, none, none, some w8383
]
private def group25_pathWords48 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 362514326305, 0, 0, 0, 654820287265,
  0, 0, 0, 251665994770, 298089816850, 362514326290, 0, 517984313650, 0,
  654820287250, 728121033010, 0, 0, 0, 0, 371390562595, 0, 517984313635,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517983049300, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 517983049285, 0, 654815935045, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004865, 15729124673, 18916942625, 23211909921, 0, 0, 36344996641,
  40926225185, 0, 0, 0, 15729124370, 18916942610, 23211909906, 27793178930, 32374019602,
  36344996626, 40926225170, 45507564562, 0, 0, 0, 20024090915, 23211910163, 27793178915,
  32374019603, 36947976483, 40926265635, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 32373937748, 36946712148, 40925995940, 0, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36946712133, 40926001733, 0, 0, 0, 0,
  0, 0, 0, 32373940550, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946711655, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572600, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789870985, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 983070226, 0, 1450744370, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1416071587
]⟩

private def group25_seed48 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451314796047, group25_pathWords48, 3, [1, 2, 4]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group25_pathWords48.checked 18451314796047 = true from checked_of_cells (cells := group25_pathCells48) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group25_pathCells49 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w697, some w592, none, some w2361, none, some w2615, some w13, none, none,
  none, none, some w591, none, some w2360, none, none, some w12, none, none, none, some w25,
  some w744, none, none, none, some w541, none, none, none, none, none, some w77, none,
  some w265, none, none, none, none, none, none, none, none, some w66, some w6555, none,
  some w4860, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w2071, some w2439, some w2881, some w7312, some w1142, some w18508, some w2983,
  some w80, some w1275, none, none, some w183, some w2880, some w5525, some w1128, some w18507, some w2982, some w85, some w1349,
  none, none, none, some w1463, some w111, none, none, some w957, some w7398, none, none, none,
  none, none, some w264, some w168, some w1374, some w1143, some w8576, none, none, none, none, none,
  none, some w308, some w169, some w10230, some w9345, none, none, none, none, none, none, none,
  some w1847, some w174, none, none, none, none, none, none, none, none, none, some w1979,
  some w167, none, none, none, none, none, none, none, none, none, some w2171, some w161,
  none, none, none, none, none, none, none, none, none, some w2396, none, none,
  none, none, none, none, none, none, none, none, none, some w5479, none, none,
  some w1786, none, none, none, none, none, none, none, none, none, some w23668
]
private def group25_pathWords49 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816625, 371390563105, 0, 517984314145, 0, 654820287025,
  728121033505, 0, 0, 0, 0, 371390563090, 0, 517984314130, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 362514326035, 0, 0,
  0, 654820286995, 0, 0, 0, 0, 0, 371390554420, 0,
  517981943380, 0, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 517981943365, 0, 654817962565, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157105, 14067210785, 20024091425, 22657145377, 27793179425, 32374022945, 36947976993,
  40926266145, 45507560225, 0, 0, 14049315234, 20024091410, 23211910194, 27793179410, 32374022930,
  36947976978, 40926266130, 45507560210, 0, 0, 0, 18916942355, 23211909651, 0,
  0, 36344996371, 40926224915, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 32373880404, 36945606228, 40926122660, 0, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36945606213, 40926128709, 0, 0, 0, 0,
  0, 0, 0, 32373871430, 36945605718, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945605735, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373877880, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506755465, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 714634801, 0, 0, 1450744353, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1416071586
]⟩

private def group25_seed49 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18313875845671, group25_pathWords49, 3, [0, 1, 4]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group25_pathWords49.checked 18313875845671 = true from checked_of_cells (cells := group25_pathCells49) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group25_pathCells50 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, some w152, none, none, none,
  some w26, some w2, some w769, some w5610, none, some w5621, some w151, some w50, none, none, none, some w6973,
  some w1010, some w5889, none, some w5901, none, some w56, none, none, none, none, some w27, some w344,
  none, some w311, some w8061, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, some w7003, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w436, some w6892, some w15, some w6460, none, none, none, none,
  none, none, none, some w5801, some w1598, some w6461, none, none, none, none, none, none,
  none, none, some w201, some w82, none, none, none, none, none, none, none, none,
  none, some w400, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w11047, some w14505, some w17307, some w312,
  none, none, none, none, none, none, none, some w14504, some w17308, some w7784, none, none,
  none, none, none, none, none, none, some w23716, some w1569, none, none, none, none,
  none, none, none, none, none, some w5212
]
private def group25_pathWords50 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 654820287265,
  0, 0, 0, 251665994770, 298089816850, 371390562610, 444690878770, 0, 591167648050,
  654820287250, 728121033010, 0, 0, 0, 320385470755, 371390562595, 444690878755, 0,
  591167648035, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690800980,
  0, 591147398740, 654820058020, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 654733190230, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 15729124626, 20024091922, 23211909906, 27793179922, 0,
  0, 0, 0, 0, 0, 0, 20024091923, 23211910163, 27793179923,
  0, 0, 0, 0, 0, 0, 0, 0, 23211909908,
  27793175060, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793175061, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 977626898, 1251504434, 1420396306, 1737073426,
  0, 0, 0, 0, 0, 0, 0, 1251504419, 1420396307,
  1737073683, 0, 0, 0, 0, 0, 0, 0, 0,
  1450255268, 1737073428, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737073429
]⟩

private def group25_seed50 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451314819663, group25_pathWords50, 2, [1, 2, 3, 4, 5]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group25_pathWords50.checked 18451314819663 = true from checked_of_cells (cells := group25_pathCells50) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group25_pathCells51 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, some w152, none, none, none,
  some w26, some w2, some w769, some w6192, some w6200, some w5621, some w151, some w50, none, none, none, none,
  some w1010, some w5608, some w5893, some w5901, none, some w56, none, none, none, none, some w27, none,
  some w401, some w311, none, none, none, none, none, none, none, some w31, none, none,
  some w7485, none, none, none, none, none, none, none, some w34, none, some w7003, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w14, none, none, some w290,
  some w2985, none, none, none, none, some w7853, some w15, some w7322, some w6472, some w292, some w124, some w88,
  none, none, none, some w6891, some w1598, some w7865, some w6127, some w7380, some w123, some w93, none, none,
  none, none, some w201, some w82, some w2291, some w1109, some w928, none, none, none, none, none,
  none, some w239, some w86, some w9285, some w10275, none, none, none, none, none, none, none,
  some w232, some w90, some w11479, none, none, none, none, none, none, none, none, some w268,
  some w113, none, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w24473, some w398, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w24866
]
private def group25_pathWords51 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 654820287265,
  0, 0, 0, 251665994770, 298089816850, 371390562610, 435043201330, 517984313650, 591167648050,
  654820287250, 728121033010, 0, 0, 0, 0, 371390562595, 435043201315, 517984313635,
  591167648035, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517983049300, 591147398740, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 654815935045, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 654733190230, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211909921, 0, 0, 36344996641,
  40926267953, 0, 0, 0, 0, 20024090930, 23211909906, 27190200082, 32374019602,
  36344996626, 40926265650, 45507564562, 0, 0, 0, 20024090915, 23211910163, 27190200083,
  32374019603, 36947978003, 40926265635, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 32373937748, 36946712148, 41391584852, 0, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36340644421, 40926001733, 0, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 40920917078, 0, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2309248530, 2557891602, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2588238200
]⟩

private def group25_seed51 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451314820623, group25_pathWords51, 3, [1, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group25_pathWords51.checked 18451314820623 = true from checked_of_cells (cells := group25_pathCells51) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group25_pathCells52 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, some w137, none, none, none, some w152, none, none, none,
  some w26, some w2, some w136, some w6192, none, some w5621, some w151, some w50, none, none, none, none,
  some w1010, some w5608, none, some w5901, none, some w56, none, none, none, none, some w27, none,
  none, some w311, none, none, none, none, none, none, none, some w31, some w833, some w3310,
  some w31883, none, none, none, none, none, none, none, some w34, none, some w7003, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w2876, some w130, some w340, some w14, none, none, some w290,
  some w4605, none, none, none, some w1478, some w359, some w15, some w7322, none, some w292, some w4604, some w88,
  none, none, none, none, some w1598, some w7865, none, some w7380, some w123, some w93, none, none,
  none, none, some w201, some w82, none, some w1820, some w928, none, none, none, none, none,
  none, some w239, some w86, some w7927, some w6501, none, none, none, none, none, none, none,
  some w1420, some w90, some w28542, none, none, none, none, none, none, none, none, some w1645,
  some w113, none, none, none, none, none, none, none, none, none, some w1768, some w114,
  none, none, none, none, none, none, none, none, none, some w1624, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w17307, none,
  none, some w11121, some w398, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1686, some w17703, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w14707
]
private def group25_pathWords52 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 362514326305, 0, 0, 0, 654820287265,
  0, 0, 0, 251665994770, 298089816850, 362514326290, 435043201330, 0, 591167648050,
  654820287250, 728121033010, 0, 0, 0, 0, 371390562595, 435043201315, 0,
  591167648035, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 591147398740, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 517983048805, 591147398725, 654733190245, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 654733190230, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004865, 15729124673, 18916942625, 23211909921, 0, 0, 36344996641,
  40926225185, 0, 0, 0, 15729124370, 18916942610, 23211909906, 27190200082, 0,
  36344996626, 40926225170, 45507564562, 0, 0, 0, 0, 23211910163, 27190200083,
  0, 36947978003, 40926265635, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 0, 36946671188, 41391584852, 0, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36946671173, 41391584837, 0, 0, 0, 0,
  0, 0, 0, 32373940550, 36946711638, 40920824390, 0, 0, 0,
  0, 0, 0, 0, 0, 36946711655, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572600, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789870985, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1420396306, 0,
  0, 2271519506, 2557891602, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309169477, 2586932805, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586920568
]⟩

private def group25_seed52 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451314827791, group25_pathWords52, 3, [1, 4, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group25_pathWords52.checked 18451314827791 = true from checked_of_cells (cells := group25_pathCells52) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group25_pathCells53 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w1235, some w592, some w1262, none, some w1752, some w9474, some w13, none, none,
  none, some w1234, some w591, some w1261, none, some w1751, none, some w12, none, none, none, some w25,
  none, none, none, none, some w541, none, none, none, none, none, some w77, some w490,
  none, some w426, some w6570, none, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, none, some w5626, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w942, none, some w5236, some w2250, some w1142, none, none,
  none, none, none, none, none, some w2249, some w2331, some w1128, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w264, some w168, none, none, none, none, none, none, none, none,
  none, some w752, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w17203, none, some w12477,
  some w17317, some w23869, none, none, none, none, none, none, none, some w17283, some w11068, some w14557,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w23720, some w1841, none, none, none, none,
  none, none, none, none, none, some w5486
]
private def group25_pathWords53 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 320385471265, 371390563105, 444690879265, 0, 591167648545, 654820198945,
  728121033505, 0, 0, 0, 320385471250, 371390563090, 444690879250, 0, 591167648530,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 654820286995, 0, 0, 0, 0, 0, 371390554420, 444690731860,
  0, 591129704020, 654820184740, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 654765630550, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157361, 0, 18580281889, 22726341409, 27793179425, 0, 0,
  0, 0, 0, 0, 0, 20024091954, 22726341394, 27793179410, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793170741, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 709191473, 0, 1251504929, 1450396193, 1731545633, 0,
  0, 0, 0, 0, 0, 0, 1251504914, 1420396338, 1737073714,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450381988, 1737073204, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737073205
]⟩

private def group25_seed53 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18313875964711, group25_pathWords53, 2, [0, 1, 3, 4, 5]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group25_pathWords53.checked 18313875964711 = true from checked_of_cells (cells := group25_pathCells53) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group25_pathCells54 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w15514, some w592, some w1927, some w2361, some w1752, some w31911, some w13, none, none,
  none, none, some w591, some w1926, some w2360, some w1751, none, some w12, none, none, none, some w25,
  none, none, none, none, some w541, none, none, none, none, none, some w77, none,
  some w265, some w426, none, none, none, none, none, none, none, some w66, none, none,
  some w4860, none, none, none, none, none, none, none, some w74, none, some w5626, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2881, some w2250, some w1142, some w6923, some w2983,
  some w80, some w449, none, none, some w183, some w2880, some w2331, some w1128, some w4585, some w2982, some w85, some w204,
  none, none, none, some w158, some w111, none, none, some w957, some w2079, none, none, none,
  none, none, some w264, some w168, some w1374, some w1143, some w1226, none, none, none, none, none,
  none, some w308, some w169, some w7904, some w7940, none, none, none, none, none, none, none,
  some w336, some w174, some w8574, none, none, none, none, none, none, none, none, some w385,
  some w167, none, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w250, some w7810, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w24869
]
private def group25_pathWords54 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298021591585, 371390563105, 435043201825, 517984314145, 591167648545, 654771046945,
  728121033505, 0, 0, 0, 0, 371390563090, 435043201810, 517984314130, 591167648530,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 654820286995, 0, 0, 0, 0, 0, 371390554420, 0,
  517981943380, 591129704020, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 654817962565, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 654765630550, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 20024091425, 22726341409, 27793179425, 32374019633, 36947976993,
  40926266145, 45507564593, 0, 0, 14049315234, 20024091410, 22726341394, 27793179410, 32374019634,
  36947976978, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 0,
  0, 36344996371, 40926267939, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 32373880404, 36945606228, 41373890132, 0, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36342671941, 40922851909, 0, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 40922948694, 0, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2271560481, 2588238625, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2588238712
]⟩

private def group25_seed54 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18313875968551, group25_pathWords54, 3, [0, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group25_pathWords54.checked 18313875968551 = true from checked_of_cells (cells := group25_pathCells54) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group25_pathCells55 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w697, some w592, some w1927, none, some w1752, some w2615, some w13, none, none,
  none, none, some w591, some w1926, none, some w1751, none, some w12, none, none, none, some w25,
  some w744, none, none, none, some w541, none, none, none, none, none, some w77, none,
  none, some w426, none, none, none, none, none, none, none, some w66, some w1405, some w5343,
  some w31907, none, none, none, none, none, none, none, some w74, none, some w5626, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w2071, some w2439, some w209, some w2250, some w1142, none, some w15237,
  some w80, some w1275, none, none, some w183, none, some w2331, some w1128, none, some w15236, some w85, some w1349,
  none, none, none, some w1463, some w111, none, none, some w957, some w7398, none, none, none,
  none, none, some w264, some w168, none, some w1522, some w1226, none, none, none, none, none,
  none, some w308, some w169, some w13030, some w10285, none, none, none, none, none, none, none,
  some w1847, some w174, some w28560, none, none, none, none, none, none, none, none, some w1979,
  some w167, none, none, none, none, none, none, none, none, none, some w2171, some w161,
  none, none, none, none, none, none, none, none, none, some w2396, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w17317, none, none, some w250, some w4122, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2111, some w17691, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w7278
]
private def group25_pathWords55 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816625, 371390563105, 435043201825, 0, 591167648545, 654820287025,
  728121033505, 0, 0, 0, 0, 371390563090, 435043201810, 0, 591167648530,
  0, 728121033490, 0, 0, 0, 298089816595, 362514326035, 0, 0,
  0, 654820286995, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 591129704020, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 517981942885, 591129704005, 654765630565, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 654765630550, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157105, 14067210785, 18630613537, 22726341409, 27793179425, 0, 36948046625,
  40926266145, 45507560225, 0, 0, 14049315234, 0, 22726341394, 27793179410, 0,
  36948046610, 40926266130, 45507560210, 0, 0, 0, 18916942355, 23211909651, 0,
  0, 36344996371, 40926224915, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 0, 36945753684, 41373890132, 0, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36945753669, 41373890117, 0, 0, 0, 0,
  0, 0, 0, 32373871430, 36945605718, 40922851910, 0, 0, 0,
  0, 0, 0, 0, 0, 36945605735, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373877880, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506755465, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450396193, 0, 0,
  2271560481, 2557887265, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309100357, 2586015301, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586003064
]⟩

private def group25_seed55 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18313875972647, group25_pathWords55, 3, [0, 4, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group25_pathWords55.checked 18313875972647 = true from checked_of_cells (cells := group25_pathCells55) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group25_pathCells56 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w592, some w797, none, some w721, some w152, some w13, none, none,
  none, some w2, some w591, none, none, none, some w151, some w12, none, none, none, some w25,
  none, some w2034, none, some w2045, some w541, none, none, none, none, none, some w77, none,
  none, some w97, none, none, none, none, none, none, none, some w66, none, some w15652,
  none, none, none, none, none, none, none, none, some w74, none, some w2266, some w758,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w209, some w14, some w1142, none, some w290,
  some w80, some w449, none, none, some w183, some w51, some w15, some w1128, none, some w292, some w85, some w204,
  none, none, none, some w158, some w3145, some w18287, none, some w957, some w6159, none, none, none,
  none, none, some w264, some w168, none, some w407, some w343, none, none, none, none, none,
  none, some w308, some w169, some w284, some w4366, some w1100, none, none, none, none, none, none,
  some w336, some w174, some w1175, some w1875, none, none, none, none, none, none, none, some w385,
  some w167, none, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2524,
  some w12487, none, none, some w250, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1724, none, none, some w11132, none, none,
  none, none, none, none, none, none, none, some w2111
]
private def group25_pathWords56 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 371390563105, 434926880545, 0, 591149754145, 654820287265,
  728121033505, 0, 0, 0, 298089816850, 371390563090, 0, 0, 0,
  654820287250, 728121033490, 0, 0, 0, 298089816595, 0, 435043201555, 0,
  591167648275, 654820286995, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 591146415700, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 591165204325, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 654748918870, 728116573270, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613537, 23211909921, 27793179425, 0, 36344996641,
  40926266145, 45507564593, 0, 0, 14049315234, 18630613554, 23211909906, 27793179410, 0,
  36344996626, 40926266130, 45507564594, 0, 0, 0, 18630613539, 22726341139, 27190200099,
  0, 36344996371, 41411834387, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 0, 36946736724, 41390601812, 0, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36946650981, 40921807429, 45507285829, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 40921805910, 45507294294, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1135183649, 1420396321, 0, 0,
  2271560481, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450744372, 0, 0, 2309125716, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309100357
]⟩

private def group25_seed56 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18588753805863, group25_pathWords56, 3, [0, 3, 4, 7]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group25_pathWords56.checked 18588753805863 = true from checked_of_cells (cells := group25_pathCells56) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group25_pathCells57 : List (Option (WordWitness 10)) := [
  none, some w19327, some w30131, some w3, none, some w84, none, none, some w152, none, none, none,
  some w8662, some w2, some w19401, some w83, some w6200, none, some w151, some w9508, none, none, none, some w25,
  some w19400, some w322, some w5893, none, some w541, some w15778, none, none, none, none, some w30372, none,
  some w401, none, none, none, none, none, none, none, none, some w30496, none, some w5620,
  some w13407, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w5083, none, none, none, none,
  none, none, none, none, none, none, some w5357, none, none, none, none, none,
  none, none, none, none, none, some w5368, none, none, none, none, none, none,
  none, none, none, none, none, some w18024, some w12777, some w209, some w202, some w2251, none, some w290,
  some w3850, none, none, none, none, some w7853, some w203, some w692, some w6472, some w292, some w13104, some w11627,
  none, none, none, some w6891, some w1120, some w1789, some w6127, some w957, some w18883, some w13260, none, none,
  none, none, some w26437, some w26606, some w2890, some w1109, some w15299, none, none, none, none, none,
  none, some w26605, some w18499, some w15220, some w9354, none, none, none, none, none, none, none,
  none, none, some w28586, none, none, none, none, none, none, none, none, some w13027,
  some w7955, none, none, none, none, none, none, none, none, none, some w15316, some w8603,
  none, none, none, none, none, none, none, none, none, some w15369, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w12494, none, none, none,
  some w17668, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w24761
]
private def group25_pathWords57 : PathTable 10 := ⟨#[
  0, 153168069985, 217592579425, 298089816865, 0, 434991899425, 0, 0, 654820287265,
  0, 0, 0, 251665864210, 298089816850, 363621474610, 434991899410, 517984313650, 0,
  654820287250, 728118944050, 0, 0, 0, 298089816595, 363621474595, 434991899155, 517984313635,
  0, 654820286995, 728118944035, 0, 0, 0, 0, 369688746100, 0,
  517983049300, 0, 0, 0, 0, 0, 0, 0, 0,
  417461798725, 0, 591147394885, 654815996485, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147394375, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265287800, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700639954825,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434149217, 15729116513, 18630613537, 22675039009, 27186993697, 0, 36344996641,
  40926267937, 0, 0, 0, 0, 20024090930, 22675038994, 27186993714, 32374019602,
  36344996626, 40924176690, 45507434002, 0, 0, 0, 20024090915, 22675038739, 27186993699,
  32374019603, 36344996371, 40924176675, 45507434003, 0, 0, 0, 0, 23105017972,
  26091362420, 32373872212, 36946712148, 40925999780, 0, 0, 0, 0, 0,
  0, 26082903877, 32373940581, 36945618757, 41391580997, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 40924492310, 0, 0, 0,
  0, 0, 0, 0, 0, 36945618247, 41391580487, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41374078072, 43789997176,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43509958537, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1450484243,
  0, 0, 0, 2557780499, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2585880389
]⟩

private def group25_seed57 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18588754003463, group25_pathWords57, 3, [2, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group25_pathWords57.checked 18588754003463 = true from checked_of_cells (cells := group25_pathCells57) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group25_pathCells58 : List (Option (WordWitness 10)) := [
  none, some w883, some w3177, some w3, some w3555, some w84, some w2361, none, some w152, some w208, none, none,
  none, some w2, some w3554, some w83, some w2360, none, some w151, some w207, none, none, none, some w25,
  none, some w322, none, none, some w541, none, none, none, none, none, some w11648, none,
  some w265, none, none, none, none, none, none, none, none, some w10393, none, some w1059,
  some w4860, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w798, none, none, none, none,
  none, none, none, none, none, none, some w1511, none, none, none, none, none,
  none, none, none, none, none, some w1779, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2881, some w202, some w2251, some w6923, some w2983,
  some w1646, some w8641, none, none, some w8470, some w2880, some w203, some w692, some w4585, some w2982, some w1621, some w3692,
  none, none, none, some w158, some w1120, some w1789, none, some w957, some w2079, none, none, none,
  none, none, some w14970, some w14991, some w1374, some w1143, some w8576, none, none, none, none, none,
  none, some w14992, some w11379, some w18717, some w7948, none, none, none, none, none, none, none,
  none, none, some w28584, none, none, none, none, none, none, none, none, some w7924,
  some w7400, none, none, none, none, none, none, none, none, none, some w9348, some w7962,
  none, none, none, none, none, none, none, none, none, some w9371, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w5484, none,
  none, none, some w17719, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w24770
]
private def group25_pathWords58 : PathTable 10 := ⟨#[
  0, 182946387505, 233345423905, 298089816865, 363621475105, 434991899425, 517984314145, 0, 654820287265,
  728118944545, 0, 0, 0, 298089816850, 363621475090, 434991899410, 517984314130, 0,
  654820287250, 728118944530, 0, 0, 0, 298089816595, 0, 434991899155, 0,
  0, 654820286995, 0, 0, 0, 0, 0, 370192062580, 0,
  517981943380, 0, 0, 0, 0, 0, 0, 0, 0,
  425514862405, 0, 591129700165, 654817962565, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129699655, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982172280, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696110106505,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 20024091425, 22675039009, 27186993697, 32374019633, 36947976993,
  40924177185, 45507434033, 0, 0, 14584088994, 20024091410, 22675038994, 27186993714, 32374019634,
  36947976978, 40924177170, 45507434034, 0, 0, 0, 18630613539, 22675038739, 27186993699,
  0, 36344996371, 40926267939, 0, 0, 0, 0, 0, 23138572404,
  26594678900, 32373880404, 36945606228, 40926122660, 0, 0, 0, 0, 0,
  0, 26619774789, 32373871461, 36945749829, 41373886277, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 40924487990, 0, 0, 0,
  0, 0, 0, 0, 0, 36945749319, 41373885767, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376175224, 43506881656,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43543512969, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1450484498, 0,
  0, 0, 2588238610, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2586011461
]⟩

private def group25_seed58 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18588754006535, group25_pathWords58, 3, [1, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group25_pathWords58.checked 18588754006535 = true from checked_of_cells (cells := group25_pathCells58) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group25_pathCells59 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w84, none, none, some w152, none, none, none,
  some w26, some w2, some w769, some w83, none, some w5621, some w151, some w50, none, none, none, none,
  some w1010, some w5608, none, some w5901, none, some w56, none, none, none, none, some w27, none,
  none, some w311, none, none, none, none, none, none, none, some w31, none, some w694,
  none, none, none, none, none, none, none, none, some w34, some w3001, some w7003, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w202, some w2075, none, some w290,
  some w2985, none, none, none, none, some w51, some w203, some w7322, none, some w292, some w124, some w88,
  none, none, none, none, some w1598, some w7865, none, some w7380, some w123, some w93, none, none,
  none, none, some w201, some w82, none, some w1820, some w928, none, none, none, none, none,
  none, some w239, some w86, some w4164, some w10268, none, none, none, none, none, none, none,
  some w232, some w90, some w9355, none, none, none, none, none, none, none, none, some w268,
  some w113, none, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w6857, some w1165, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w6070
]
private def group25_pathWords59 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 434991899425, 0, 0, 654820287265,
  0, 0, 0, 251665994770, 298089816850, 371390562610, 434991899410, 0, 591167648050,
  654820287250, 728121033010, 0, 0, 0, 0, 371390562595, 435043201315, 0,
  591167648035, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 591147398740, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 591147386725, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591147398230, 654733190230, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 22675039009, 27186993713, 0, 36344996641,
  40926267953, 0, 0, 0, 0, 18630613554, 22675038994, 27190200082, 0,
  36344996626, 40926265650, 45507564562, 0, 0, 0, 0, 23211910163, 27190200083,
  0, 36947978003, 40926265635, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 0, 36946671188, 41391584852, 0, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36946712389, 40920824389, 0, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 41391584342, 0, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309166166, 2586973270, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586973304
]⟩

private def group25_seed59 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451315081743, group25_pathWords59, 3, [5, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group25_pathWords59.checked 18451315081743 = true from checked_of_cells (cells := group25_pathCells59) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group25_pathCells60 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w697, some w592, some w1927, none, some w1752, some w2615, some w13, none, none,
  none, none, some w591, some w1926, none, some w1751, none, some w12, none, none, none, some w25,
  none, some w322, none, none, some w541, none, none, none, none, none, some w77, none,
  none, some w426, none, none, none, none, none, none, none, some w66, none, some w967,
  none, none, none, none, none, none, none, none, some w74, some w3435, some w5626, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w209, some w2250, some w1142, none, some w7364,
  some w80, some w449, none, none, some w183, none, some w2331, some w1128, none, some w15235, some w85, some w204,
  none, none, none, some w158, some w1120, some w1789, none, some w957, some w2079, none, none, none,
  none, none, some w264, some w168, none, some w1522, some w1226, none, none, none, none, none,
  none, some w308, some w169, some w5833, some w7940, none, none, none, none, none, none, none,
  some w336, some w174, some w8579, none, none, none, none, none, none, none, none, some w385,
  some w167, none, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w3957, some w1670, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w4318
]
private def group25_pathWords60 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816625, 371390563105, 435043201825, 0, 591167648545, 654820287025,
  728121033505, 0, 0, 0, 0, 371390563090, 435043201810, 0, 591167648530,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 434991899155, 0,
  0, 654820286995, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 591129704020, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 591129692005, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 591129703510, 654765630550, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613537, 22726341409, 27793179425, 0, 36344996401,
  40926266145, 45507564593, 0, 0, 14049315234, 0, 22726341394, 27793179410, 0,
  36947978034, 40926266130, 45507564594, 0, 0, 0, 18630613539, 22675038739, 27186993699,
  0, 36344996371, 40926267939, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 0, 36945753684, 41373890132, 0, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36945606469, 40922851909, 0, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 41373889622, 0, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309108822, 2585867350, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2585867384
]⟩

private def group25_seed60 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18313876226599, group25_pathWords60, 3, [5, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group25_pathWords60.checked 18313876226599 = true from checked_of_cells (cells := group25_pathCells60) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group25_pathCells61 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, some w152, none, none, none,
  some w26, some w2, some w769, some w8672, none, none, some w151, some w50, none, none, none, some w6973,
  some w1010, some w9428, none, none, none, some w56, none, none, none, none, some w27, some w782,
  none, none, some w8061, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w906, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1477, some w273, some w15, some w303, none, none, none, none,
  none, none, none, some w5801, some w1598, some w11321, none, none, none, none, none, none,
  none, none, some w1582, some w82, none, none, none, none, none, none, none, none,
  none, some w400, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w9091, some w23624, some w7778, some w7259,
  none, none, none, none, none, none, none, some w23625, some w23766, some w7784, none, none,
  none, none, none, none, none, none, some w12506, some w1569, none, none, none, none,
  none, none, none, none, none, some w5212
]
private def group25_pathWords61 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 654820287265,
  0, 0, 0, 251665994770, 298089816850, 371390562610, 435815072050, 0, 0,
  654820287250, 728121033010, 0, 0, 0, 320385470755, 371390562595, 435815072035, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 435815068180,
  0, 0, 654820058020, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591147386230, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 15729120274, 18648507154, 23211909906, 27238441746, 0,
  0, 0, 0, 0, 0, 0, 20024091923, 23211910163, 27238442003,
  0, 0, 0, 0, 0, 0, 0, 0, 23498207764,
  27793175060, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793175061, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 983069970, 1251505426, 1468637970, 1733600018,
  0, 0, 0, 0, 0, 0, 0, 1251505427, 1468638227,
  1737073683, 0, 0, 0, 0, 0, 0, 0, 0,
  1468637972, 1737073428, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737073429
]⟩

private def group25_seed61 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451315311183, group25_pathWords61, 2, [1, 2, 3, 4, 5]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group25_pathWords61.checked 18451315311183 = true from checked_of_cells (cells := group25_pathCells61) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group25_pathCells62 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w1235, some w592, some w5063, none, none, some w9474, some w13, none, none,
  none, some w1234, some w591, some w5062, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, some w541, none, none, none, none, none, some w77, some w1162,
  none, none, some w6570, none, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, some w1245, none, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1500, none, some w11286, some w6454, some w1142, none, none,
  none, none, none, none, none, some w11285, some w6453, some w1128, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1599, some w168, none, none, none, none, none, none, none, none,
  none, some w752, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w14456, none, some w4305,
  some w1786, some w23874, none, none, none, none, none, none, none, some w23628, some w23768, some w14557,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w7257, some w1841, none, none, none, none,
  none, none, none, none, none, some w5486
]
private def group25_pathWords62 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 320385471265, 371390563105, 435815072545, 0, 0, 654820198945,
  728121033505, 0, 0, 0, 320385471250, 371390563090, 435815072530, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 654820286995, 0, 0, 0, 0, 0, 371390554420, 435815063860,
  0, 0, 654820184740, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 591129691510, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434153009, 0, 20024087329, 23498212129, 27793179425, 0, 0,
  0, 0, 0, 0, 0, 20024087314, 23498212114, 27793179410, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23498203444,
  27793170740, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793170741, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 714634545, 0, 1165531681, 1450744353, 1733511713, 0,
  0, 0, 0, 0, 0, 0, 1251505458, 1468638258, 1737073714,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1468637748, 1737073204, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737073205
]⟩

private def group25_seed62 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18313876357927, group25_pathWords62, 2, [0, 1, 3, 4, 5]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group25_pathWords62.checked 18313876357927 = true from checked_of_cells (cells := group25_pathCells62) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group25_pathCells63 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, some w152, none, none, none,
  some w26, some w2, some w769, some w8672, none, some w5621, some w151, some w50, none, none, none, none,
  some w1010, some w9428, none, some w5901, none, some w56, none, none, none, none, some w27, some w782,
  none, some w311, none, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w906, some w7003, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w4763, some w130, some w274, some w14, some w302, none, some w290,
  some w4602, none, none, none, some w1477, some w273, some w15, some w303, none, some w292, some w5030, some w88,
  none, none, none, none, some w1598, some w11321, none, some w7380, some w123, some w93, none, none,
  none, none, some w1582, some w82, none, some w1820, some w928, none, none, none, none, none,
  none, some w239, some w86, some w958, some w10268, none, none, none, none, none, none, none,
  some w232, some w90, some w11479, none, none, none, none, none, none, none, none, some w1552,
  some w113, none, none, none, none, none, none, none, none, none, some w1745, some w114,
  none, none, none, none, none, none, none, none, none, some w1602, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w7259,
  none, some w17511, some w398, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w6857, some w1165, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w24793
]
private def group25_pathWords63 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 654820287265,
  0, 0, 0, 251665994770, 298089816850, 371390562610, 435815072050, 0, 591167648050,
  654820287250, 728121033010, 0, 0, 0, 0, 371390562595, 435815072035, 0,
  591167648035, 0, 728121032995, 0, 0, 0, 0, 371390558740, 435815068180,
  0, 591147398740, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591147386230, 654733190230, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004609, 15729124673, 18648507169, 23211909921, 27238441761, 0, 36344996641,
  40925176609, 0, 0, 0, 15729120274, 18648507154, 23211909906, 27238441746, 0,
  36344996626, 40925176594, 45507564562, 0, 0, 0, 0, 23211910163, 27238442003,
  0, 36947978003, 40926265635, 45507564563, 0, 0, 0, 0, 23498207764,
  27793175060, 0, 36946671188, 41391584852, 0, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36946712421, 40920824389, 0, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 40920917078, 0, 0, 0,
  0, 0, 0, 0, 0, 36946711639, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572344, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866889, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1733600018,
  0, 2270470930, 2557891602, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309166166, 2586973270, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586920312
]⟩

private def group25_seed63 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451315343887, group25_pathWords63, 3, [1, 5, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group25_pathWords63.checked 18451315343887 = true from checked_of_cells (cells := group25_pathCells63) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

def batch73 : Array (CliqueBoxSeed 10 3 7 8 (by decide)) :=
  #[group25_seed0, group25_seed1, group25_seed2, group25_seed3, group25_seed4, group25_seed5, group25_seed6, group25_seed7, group25_seed8, group25_seed9, group25_seed10, group25_seed11, group25_seed12, group25_seed13, group25_seed14, group25_seed15, group25_seed16, group25_seed17, group25_seed18, group25_seed19, group25_seed20, group25_seed21, group25_seed22, group25_seed23, group25_seed24, group25_seed25, group25_seed26, group25_seed27, group25_seed28, group25_seed29, group25_seed30, group25_seed31, group25_seed32, group25_seed33, group25_seed34, group25_seed35, group25_seed36, group25_seed37, group25_seed38, group25_seed39, group25_seed40, group25_seed41, group25_seed42, group25_seed43, group25_seed44, group25_seed45, group25_seed46, group25_seed47, group25_seed48, group25_seed49, group25_seed50, group25_seed51, group25_seed52, group25_seed53, group25_seed54, group25_seed55, group25_seed56, group25_seed57, group25_seed58, group25_seed59, group25_seed60, group25_seed61, group25_seed62, group25_seed63]

end RamseyC11.CliqueProfiles.Ear3Length8
end

section
namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 8192
set_option maxHeartbeats 0

open ExactPathReplay TrianglePathBank

private def group26_pathCells0 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w697, some w592, some w5063, none, some w1752, some w2615, some w13, none, none,
  none, none, some w591, some w5062, none, some w1751, none, some w12, none, none, none, some w25,
  none, none, none, none, some w541, none, none, none, none, none, some w77, some w1162,
  none, some w426, none, none, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, some w1245, some w5626, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1500, some w1899, some w209, some w6454, some w1142, none, some w11453,
  some w80, some w973, none, none, some w183, none, some w6453, some w1128, none, some w11452, some w85, some w993,
  none, none, none, some w1052, some w111, some w1121, none, some w957, some w9343, none, none, none,
  none, none, some w1599, some w168, none, some w1522, some w1226, none, none, none, none, none,
  none, some w308, some w169, some w1218, some w7940, none, none, none, none, none, none, none,
  some w336, some w174, some w8574, none, none, none, none, none, none, none, none, some w1521,
  some w167, none, none, none, none, none, none, none, none, none, some w1622, some w161,
  none, none, none, none, none, none, none, none, none, some w1822, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w23833, none, some w250, some w2738, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w3957, some w1670, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w8435
]
private def group26_pathWords0 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816625, 371390563105, 435815072545, 0, 591167648545, 654820287025,
  728121033505, 0, 0, 0, 0, 371390563090, 435815072530, 0, 591167648530,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 654820286995, 0, 0, 0, 0, 0, 371390554420, 435815063860,
  0, 591129704020, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 591129691510, 654765630550, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434153009, 14050433569, 18630613537, 23498212129, 27793179425, 0, 36947981089,
  40926266145, 45507494689, 0, 0, 14049315234, 0, 23498212114, 27793179410, 0,
  36947981074, 40926266130, 45507494674, 0, 0, 0, 18648506899, 23211909651, 27238441491,
  0, 36344996371, 40925176339, 0, 0, 0, 0, 0, 23498203444,
  27793170740, 0, 36945753684, 41373890132, 0, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36945606501, 40922851909, 0, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 40922948694, 0, 0, 0,
  0, 0, 0, 0, 0, 36945605719, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373877624, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751369, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1702054433, 0,
  2271560481, 2557821729, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309108822, 2585867350, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586002808
]⟩

private def group26_seed0 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18313876488743, group26_pathWords0, 3, [0, 5, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group26_pathWords0.checked 18313876488743 = true from checked_of_cells (cells := group26_pathCells0) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group26_pathCells1 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w592, some w5063, none, none, some w152, some w13, none, none,
  none, some w2, some w591, some w5062, none, none, some w151, some w12, none, none, none, some w25,
  none, some w322, none, none, some w541, none, none, none, none, none, some w77, some w1162,
  none, none, none, none, none, none, none, none, none, some w66, none, some w967,
  none, none, none, none, none, none, none, none, some w74, some w8705, none, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1500, none, some w274, some w6454, some w1142, none, none,
  none, none, none, none, none, some w273, some w6453, some w1128, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1599, some w168, none, none, none, none, none, none, none, none,
  none, some w308, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w6834, none, some w2110,
  some w5207, some w4312, none, none, none, none, none, none, none, some w3375, some w5484, some w7259,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w7257, some w1841, none, none, none, none,
  none, none, none, none, none, some w1614
]
private def group26_pathWords1 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 371390563105, 435815072545, 0, 0, 654820287265,
  728121033505, 0, 0, 0, 298089816850, 371390563090, 435815072530, 0, 0,
  654820287250, 728121033490, 0, 0, 0, 298089816595, 0, 434991899155, 0,
  0, 654820286995, 0, 0, 0, 0, 0, 371390554420, 435815063860,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 591129692005, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 591129691990, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434153009, 0, 18648507169, 23498212129, 27793179425, 0, 0,
  0, 0, 0, 0, 0, 18648507154, 23498212114, 27793179410, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23498203444,
  27793170740, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793171269, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 714634289, 0, 1200202529, 1450484513, 1733600033, 0,
  0, 0, 0, 0, 0, 0, 1200202514, 1450484498, 1733600018,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1468637748, 1737073204, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737073477
]⟩

private def group26_seed1 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18588754526759, group26_pathWords1, 2, [0, 1, 3, 4, 5]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group26_pathWords1.checked 18588754526759 = true from checked_of_cells (cells := group26_pathCells1) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group26_pathCells2 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, some w152, none, none, none,
  some w26, some w2, some w769, some w5610, some w6552, none, some w151, some w50, none, none, none, some w6973,
  some w1010, some w5889, some w6199, none, some w6217, some w56, none, none, none, none, some w27, some w344,
  none, none, some w598, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w6211, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w971, some w130, some w139, some w14, none, none, some w290,
  some w2985, none, none, none, some w436, some w6892, some w15, some w6460, some w7344, some w292, some w6950, some w88,
  none, none, none, some w5801, some w1598, some w6461, some w6465, none, some w6160, some w93, none, none,
  none, none, some w201, some w82, some w895, some w12989, some w2986, some w1009, none, none, none, none,
  none, some w400, some w86, none, some w1057, none, none, none, none, none, none, none,
  some w479, some w90, some w7392, none, none, none, none, none, none, none, none, some w662,
  some w113, none, none, none, none, none, none, none, none, none, some w711, some w114,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w3260, none, some w398, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w6071
]
private def group26_pathWords2 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 654820287265,
  0, 0, 0, 251665994770, 298089816850, 371390562610, 444690878770, 508226535730, 0,
  654820287250, 728121033010, 0, 0, 0, 320385470755, 371390562595, 444690878755, 508226535715,
  0, 662589374755, 728121032995, 0, 0, 0, 0, 371390558740, 444690800980,
  0, 0, 662265427540, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 653140837735, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004881, 15729124673, 18630613553, 23211909921, 0, 0, 36344996641,
  40926267953, 0, 0, 0, 15729124626, 20024091922, 23211909906, 27793179922, 31764158482,
  36344996626, 41411835922, 45507564562, 0, 0, 0, 20024091923, 23211910163, 27793179923,
  31764158483, 0, 41411835923, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 32373940564, 36344767396, 41390995028, 43790136916, 0, 0, 0, 0,
  0, 27793175061, 32373940549, 0, 41391589221, 0, 0, 0, 0,
  0, 0, 0, 32373940566, 36946711638, 40821302358, 0, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1985258258, 0, 2557891602, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586973543
]⟩

private def group26_seed2 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451316884047, group26_pathWords2, 3, [1, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group26_pathWords2.checked 18451316884047 = true from checked_of_cells (cells := group26_pathCells2) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group26_pathCells3 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, some w152, none, none, none,
  some w26, some w2, some w769, none, some w6200, none, some w151, some w50, none, none, none, none,
  some w1010, none, some w5893, none, some w6217, some w56, none, none, none, none, some w27, none,
  some w401, none, some w598, none, none, none, none, none, none, some w31, none, none,
  some w7485, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w6211, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w9193, some w130, some w139, some w14, none, none, some w290,
  some w2985, none, none, none, some w7304, some w7853, some w15, some w2076, some w6472, some w292, some w6950, some w88,
  none, none, none, some w6891, some w1598, some w2288, some w6127, some w11451, some w6160, some w93, none, none,
  none, none, some w201, some w82, some w2291, some w1109, some w2986, some w1009, none, none, none, none,
  none, some w239, some w86, some w9285, some w10275, none, none, none, none, none, none, none,
  some w232, some w90, some w7392, none, none, none, none, none, none, none, none, some w268,
  some w113, none, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w23727, none, none, none, some w6072, none,
  none, none, none, none, none, none, none, none, some w14683
]
private def group26_pathWords3 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 654820287265,
  0, 0, 0, 251665994770, 298089816850, 371390562610, 0, 517984313650, 0,
  654820287250, 728121033010, 0, 0, 0, 0, 371390562595, 0, 517984313635,
  0, 662589374755, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517983049300, 0, 662265427540, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 654815935045, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 653140837735, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9567561601, 15729124673, 18630613553, 23211909921, 0, 0, 36344996641,
  40926267953, 0, 0, 0, 15642032146, 20024090930, 23211909906, 27793178930, 32374019602,
  36344996626, 41411835922, 45507564562, 0, 0, 0, 20024090915, 23211910163, 27793178915,
  32374019603, 36947976483, 41411835923, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 32373937748, 36946712148, 41390995028, 43790136916, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36340644421, 40926001733, 0, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 40821302358, 0, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450709924, 0, 0, 0, 2586973780, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2551331397
]⟩

private def group26_seed3 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451316885007, group26_pathWords3, 3, [3, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group26_pathWords3.checked 18451316885007 = true from checked_of_cells (cells := group26_pathCells3) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group26_pathCells4 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, some w137, none, none, none, some w152, none, none, none,
  some w26, some w2, some w136, none, some w6552, none, some w151, some w50, none, none, none, none,
  some w1010, none, some w6199, none, some w6217, some w56, none, none, none, none, some w27, none,
  none, none, some w598, none, none, none, none, none, none, some w31, some w833, none,
  some w5910, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w6211, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1478, none, some w15, none, some w7344, none, some w4604, none,
  none, none, none, none, some w1598, none, some w6465, none, some w6160, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w86, none, some w18955, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w28444, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w23433, none, some w23713, none,
  some w3260, none, some w398, none, none, none, none, none, some w23714, none, some w24007, none,
  some w611, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w2204, none, some w14683, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w10050
]
private def group26_pathWords4 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 362514326305, 0, 0, 0, 654820287265,
  0, 0, 0, 251665994770, 298089816850, 362514326290, 0, 508226535730, 0,
  654820287250, 728121033010, 0, 0, 0, 0, 371390562595, 0, 508226535715,
  0, 662589374755, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 662265427540, 0, 0, 0, 0, 0, 0,
  444690800965, 517983048805, 0, 662265427525, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 653140837735, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 15729124370, 0, 23211909906, 0, 31764158482,
  0, 40926225170, 0, 0, 0, 0, 0, 23211910163, 0,
  31764158483, 0, 41411835923, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 32373940549, 0, 41390995013, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 40821302375, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 977696786, 0, 1447729170, 0,
  1985258258, 0, 2557891602, 0, 0, 0, 0, 0, 1447729171,
  0, 1984600083, 0, 2557891603, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2023371077, 0, 2551331397, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586973287
]⟩

private def group26_seed4 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451316892175, group26_pathWords4, 2, [1, 2, 4, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group26_pathWords4.checked 18451316892175 = true from checked_of_cells (cells := group26_pathCells4) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group26_pathCells5 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, some w152, none, none, none,
  some w26, some w2, some w769, some w6192, some w6552, some w5621, some w151, some w50, none, none, none, none,
  some w1010, some w5608, some w6199, some w5901, some w6217, some w56, none, none, none, none, some w27, none,
  none, some w311, some w598, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, some w7003, none,
  none, none, none, none, none, none, none, some w39, some w6211, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w7304, none, none, none, some w7344, some w292, some w6950, none,
  none, none, none, none, none, none, some w6465, some w7380, some w6160, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w268,
  some w113, none, none, none, none, none, none, none, none, none, some w337, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w11047, none, none, none,
  some w3260, some w894, some w398, none, none, none, none, none, none, none, some w24148, some w1295,
  some w611, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w17488, some w2871, none, none, none, none, none, none, none,
  none, none, some w24872
]
private def group26_pathWords5 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 654820287265,
  0, 0, 0, 251665994770, 298089816850, 371390562610, 435043201330, 508226535730, 591167648050,
  654820287250, 728121033010, 0, 0, 0, 0, 371390562595, 435043201315, 508226535715,
  591167648035, 662589374755, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 591147398740, 662265427540, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 654733190230, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 653140837735, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 15642032146, 0, 0, 0, 31764158482,
  36344996626, 41411835922, 0, 0, 0, 0, 0, 0, 0,
  31764158483, 36947978003, 41411835923, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 977626898, 0, 0, 0,
  1985258258, 2271559986, 2557891602, 0, 0, 0, 0, 0, 0,
  0, 2023375139, 2271559971, 2557891603, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2168079719, 2586920295, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2588239640
]⟩

private def group26_seed5 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451316916751, group26_pathWords5, 2, [1, 2, 6, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group26_pathWords5.checked 18451316916751 = true from checked_of_cells (cells := group26_pathCells5) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group26_pathCells6 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, some w152, none, none, none,
  some w26, some w2, some w769, some w8672, some w6552, none, some w151, some w50, none, none, none, none,
  some w1010, some w9428, some w6199, none, some w6217, some w56, none, none, none, none, some w27, some w782,
  none, none, some w598, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w906, some w31827, none,
  none, none, none, none, none, none, none, some w39, some w6211, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1477, none, none, some w303, some w7344, none, some w5030, none,
  none, none, none, none, none, some w11321, some w6465, none, some w6160, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w232, none, some w7392, none, none, none, none, none, none, none, none, none,
  some w28443, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w23428, none, none, some w7259,
  some w3260, none, some w398, none, none, none, none, none, none, some w7784, some w23987, none,
  some w611, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w17442, none, some w1165, none, none, none, none, none,
  none, none, none, none, some w9151
]
private def group26_pathWords6 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 654820287265,
  0, 0, 0, 251665994770, 298089816850, 371390562610, 435815072050, 508226535730, 0,
  654820287250, 728121033010, 0, 0, 0, 0, 371390562595, 435815072035, 508226535715,
  0, 662589374755, 728121032995, 0, 0, 0, 0, 371390558740, 435815068180,
  0, 0, 662265427540, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591147386230, 653140837750, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 653140837735, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 15729120274, 0, 0, 27238441746, 31764158482,
  0, 40925176594, 0, 0, 0, 0, 0, 0, 27238442003,
  31764158483, 0, 41411835923, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373937238, 0, 40821302358, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 40821302359, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 977631250, 0, 0, 1733600018,
  1985258258, 0, 2557891602, 0, 0, 0, 0, 0, 0,
  1737073683, 1967822867, 0, 2557891603, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2014553174, 0, 2586973270, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586973271
]⟩

private def group26_seed6 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451317408271, group26_pathWords6, 2, [1, 2, 5, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group26_pathWords6.checked 18451317408271 = true from checked_of_cells (cells := group26_pathCells6) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group26_pathCells7 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w592, some w84, some w132, none, some w152, some w13, none, none,
  none, some w2, some w591, some w83, some w131, none, some w151, some w12, none, none, none, some w25,
  some w6538, some w322, some w921, none, some w541, none, none, none, none, none, some w77, none,
  none, none, none, none, none, none, none, none, none, some w66, none, some w967,
  some w1910, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w209, some w2805, some w1142, some w3061, some w290,
  some w80, some w449, none, none, some w183, some w51, some w2884, some w1128, some w708, some w292, some w85, some w204,
  none, none, none, some w158, some w11300, some w1373, some w2020, some w957, some w2079, none, none, none,
  none, none, some w264, some w168, none, none, none, none, none, none, none, none,
  none, some w308, some w169, some w3282, some w2299, some w2451, none, none, none, none, none, none,
  some w336, some w174, some w3678, none, none, none, none, none, none, none, none, some w385,
  some w167, none, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w4307, none,
  none, none, some w10036, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w17690
]
private def group26_pathWords7 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 371390563105, 434991899425, 508224447265, 0, 654820287265,
  728121033505, 0, 0, 0, 298089816850, 371390563090, 434991899410, 508224447250, 0,
  654820287250, 728121033490, 0, 0, 0, 298089816595, 371322364435, 434991899155, 508224446995,
  0, 654820286995, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 591129692005, 661982054245, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613537, 23211582241, 27793179425, 31764027937, 36344996641,
  40926266145, 45507564593, 0, 0, 14049315234, 18630613554, 23211582226, 27793179410, 31764027954,
  36344996626, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211581971, 27188109843,
  31764027939, 36344996371, 40926267939, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36945741669, 41373878117, 43506763621, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 41373878390, 0, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1450722066, 0,
  0, 0, 2557780754, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2586003301
]⟩

private def group26_seed7 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18588770779687, group26_pathWords7, 3, [1, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group26_pathWords7.checked 18588770779687 = true from checked_of_cells (cells := group26_pathCells7) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group26_pathCells8 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, some w132, none, some w152, none, none, none,
  some w26, some w2, some w769, none, some w131, none, some w151, some w50, none, none, none, none,
  some w1010, none, some w6199, none, some w6217, some w56, none, none, none, none, some w27, none,
  none, none, some w598, none, none, none, none, none, none, some w31, none, none,
  some w650, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w5359, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w9193, some w130, some w139, some w2805, some w245, some w1344, some w290,
  some w2985, none, none, none, some w7304, some w51, some w2884, some w258, some w7344, some w292, some w6950, some w88,
  none, none, none, none, some w1598, some w2288, some w6465, none, some w6160, some w93, none, none,
  none, none, some w201, some w82, none, none, some w2986, some w1009, none, none, none, none,
  none, some w239, some w86, none, some w1057, some w1542, none, none, none, none, none, none,
  some w232, some w90, some w5283, none, none, none, none, none, none, none, none, some w268,
  some w113, some w8604, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w3260, none, some w398, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2871
]
private def group26_pathWords8 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 508224447265, 0, 654820287265,
  0, 0, 0, 251665994770, 298089816850, 371390562610, 0, 508224447250, 0,
  654820287250, 728121033010, 0, 0, 0, 0, 371390562595, 0, 508226535715,
  0, 662589374755, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 662265427540, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 662265169765, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662265415015, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9567561601, 15729124673, 18630613553, 23211582241, 27188110113, 31764027953, 36344996641,
  40926267953, 0, 0, 0, 15642032146, 18630613554, 23211582226, 27188110098, 31764158482,
  36344996626, 41411835922, 45507564562, 0, 0, 0, 0, 23211910163, 27793178915,
  31764158483, 0, 41411835923, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 0, 0, 41390995028, 43790136916, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 0, 41391589221, 43789879141, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 41391588438, 0, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 43790124391, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1985258258, 0, 2557891602, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586920295
]⟩

private def group26_seed8 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451333661199, group26_pathWords8, 3, [1, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group26_pathWords8.checked 18451333661199 = true from checked_of_cells (cells := group26_pathCells8) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group26_pathCells9 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w1235, some w592, some w1262, some w4848, none, some w9474, some w13, none, none,
  none, some w1234, some w591, some w1261, some w4847, none, none, some w12, none, none, none, some w25,
  none, none, none, none, some w541, none, none, none, none, none, some w77, some w490,
  some w633, none, some w6570, none, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, none, some w812, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w942, none, some w209, none, some w5807, some w1976, none,
  none, none, none, none, none, some w2249, none, some w5806, some w1975, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1571, some w2256, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w862, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w6833, none, some w23618,
  none, some w1895, some w7789, none, none, none, none, none, none, some w23617, none, some w5209,
  some w8408, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w7780, some w1788, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w7787
]
private def group26_pathWords9 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 320385471265, 371390563105, 444690879265, 508292645665, 0, 654820198945,
  728121033505, 0, 0, 0, 320385471250, 371390563090, 444690879250, 508292645650, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 654820286995, 0, 0, 0, 0, 0, 371390554420, 444690731860,
  508292636980, 0, 654820184740, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 661982042230, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157361, 0, 18630613537, 0, 27256308513, 32374018849, 0,
  0, 0, 0, 0, 0, 20024091954, 0, 27256308498, 32374018834,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  27256299828, 31768289844, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373871446, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 714626097, 0, 1251496737, 0, 1736786721, 2023375649,
  0, 0, 0, 0, 0, 0, 1251496722, 0, 1736786706,
  2023375634, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1703518772, 2023366964, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023367510
]⟩

private def group26_seed9 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18313909388071, group26_pathWords9, 2, [0, 1, 3, 5, 6]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group26_pathWords9.checked 18313909388071 = true from checked_of_cells (cells := group26_pathCells9) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group26_pathCells10 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w697, some w592, none, some w4848, none, some w19824, some w13, none, none,
  none, none, some w591, none, some w4847, none, some w19823, some w12, none, none, none, some w25,
  none, none, none, none, some w541, none, none, none, none, none, some w77, none,
  some w633, none, some w2365, none, none, none, none, none, none, some w66, none, none,
  some w4860, none, none, none, none, none, none, none, some w74, none, some w812, none,
  none, none, none, none, none, none, none, some w81, some w31866, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w25886, some w18042, some w18163, some w26542, some w5807, some w27319, some w2983,
  some w80, some w19141, none, none, some w183, some w18162, some w5525, some w5806, some w18438, some w2982, some w85, some w29468,
  none, none, none, some w158, some w111, some w5810, some w1158, some w957, some w2079, none, none, none,
  none, none, some w264, some w1571, some w2256, some w1143, some w13122, some w9365, none, none, none, none,
  none, some w308, some w169, some w7904, some w9345, none, none, none, none, none, none, none,
  some w18477, some w174, some w18865, some w1793, none, none, none, none, none, none, none, some w27588,
  some w28511, none, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w4973, some w2434, none, none, none, none, none, none, none,
  none, none, some w7806
]
private def group26_pathWords10 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816625, 371390563105, 0, 508292645665, 0, 662591464225,
  728121033505, 0, 0, 0, 0, 371390563090, 0, 508292645650, 0,
  662591464210, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 654820286995, 0, 0, 0, 0, 0, 371390554420, 0,
  508292636980, 0, 661982181460, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 654817962565, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 661982042230, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 654254936935, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11347195441, 14621690401, 20023960353, 23746267681, 27256308513, 32302647841, 36947976993,
  40926266145, 44116173601, 0, 0, 14049315234, 20023960338, 23211910194, 27256308498, 31768290354,
  36947976978, 40926266130, 44116173586, 0, 0, 0, 18630613539, 23211909651, 27788616211,
  31768289811, 36344996371, 40926267939, 0, 0, 0, 0, 0, 23211909684,
  27256299828, 31768289844, 36945606228, 41376184404, 43506890836, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36342671941, 40926128709, 0, 0, 0, 0,
  0, 0, 0, 32300998966, 36945605718, 40890933558, 43506751606, 0, 0,
  0, 0, 0, 0, 0, 35779646311, 40890934119, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309100391, 2586002791, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2585867352
]⟩

private def group26_seed10 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18313909391911, group26_pathWords10, 3, [6, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group26_pathWords10.checked 18313909391911 = true from checked_of_cells (cells := group26_pathCells10) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group26_pathCells11 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w19375, some w592, some w1927, some w4848, some w1752, some w31873, some w13, none, none,
  none, some w19374, some w591, some w1926, some w4847, some w1751, none, some w12, none, none, none, some w25,
  none, none, none, none, some w541, none, none, none, none, none, some w77, some w6545,
  some w633, some w426, some w31872, none, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, none, some w5626, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w6883, none, some w209, none, none, some w9246, some w27597,
  none, none, none, none, none, some w18165, none, none, some w18438, some w15235, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2256, some w1522, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w385,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w6833, none, some w12477,
  none, none, some w7789, some w250, none, none, none, none, none, some w17283, none, none,
  some w8408, some w1021, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w1788, some w24232, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w24227
]
private def group26_pathWords11 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 320383382305, 371390563105, 435043201825, 508292645665, 591167648545, 654285425185,
  728121033505, 0, 0, 0, 320383382290, 371390563090, 435043201810, 508292645650, 591167648530,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 654820286995, 0, 0, 0, 0, 0, 371390554420, 443206506580,
  508292636980, 591129704020, 654285410980, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 654765630550, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434026801, 0, 18630613537, 0, 0, 30942992929, 35810134561,
  0, 0, 0, 0, 0, 20023961394, 0, 0, 31768290354,
  36947978034, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 31768289844, 36945753684, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 714626097, 0, 1251504929, 0, 0, 2023375649,
  2271560481, 0, 0, 0, 0, 0, 1251504914, 0, 0,
  2023375634, 2271560466, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2023366964, 2238132900, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2236227895
]⟩

private def group26_seed11 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18313909518887, group26_pathWords11, 2, [0, 1, 3, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group26_pathWords11.checked 18313909518887 = true from checked_of_cells (cells := group26_pathCells11) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group26_pathCells12 : List (Option (WordWitness 10)) := [
  none, some w24, some w5053, some w383, some w592, some w387, some w4848, none, some w152, some w13, none, none,
  none, some w382, some w591, some w386, some w4847, none, some w151, some w12, none, none, none, some w1219,
  none, some w1350, none, none, some w541, none, none, none, none, none, some w77, none,
  some w633, none, none, none, none, none, none, none, none, some w66, none, some w967,
  none, none, none, none, none, none, none, none, some w74, none, some w3883, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w3003, none, none, none, none, none,
  none, none, none, none, none, some w4431, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w9211, some w202, some w5807, some w2254, some w290,
  some w80, some w449, none, none, some w9200, some w3969, some w203, some w5806, some w2253, some w292, some w85, some w204,
  none, none, none, some w9212, some w1120, some w5810, some w6912, some w957, some w2079, none, none, none,
  none, none, some w264, some w1571, some w2256, none, none, none, none, none, none, none,
  none, some w308, some w169, some w3282, some w2299, none, none, none, none, none, none, none,
  some w336, some w174, some w15317, some w10307, none, none, none, none, none, none, none, some w385,
  some w167, none, none, none, none, none, none, none, none, none, some w10286, some w9364,
  none, none, none, none, none, none, none, none, none, some w10311, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w5209,
  none, none, some w11150, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1670
]
private def group26_pathWords12 : PathTable 10 := ⟨#[
  0, 182946518065, 225323817505, 306646197025, 371390563105, 443548279585, 508292645665, 0, 654820287265,
  728121033505, 0, 0, 0, 306646197010, 371390563090, 443548279570, 508292645650, 0,
  654820287250, 728121033490, 0, 0, 0, 306646196755, 0, 443548279315, 0,
  0, 654820286995, 0, 0, 0, 0, 0, 371390554420, 0,
  508292636980, 0, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 591129692005, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 661982050390, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982049880, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108148105,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 19165387297, 22675039009, 27256308513, 31231419169, 36344996641,
  40926266145, 45507564593, 0, 0, 14082738594, 19165387314, 22675038994, 27256308498, 31231419154,
  36344996626, 40926266130, 45507564594, 0, 0, 0, 19165387299, 22675038739, 27788616211,
  31231418899, 36344996371, 40926267939, 0, 0, 0, 0, 0, 23211909684,
  27256299828, 31768289844, 0, 0, 0, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36945741669, 41373878117, 0, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 41376053334, 43506759766, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376052824, 43506759256,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541554569, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1736786706,
  0, 0, 2555683602, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2585867350
]⟩

private def group26_seed12 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18588787556903, group26_pathWords12, 3, [1, 5, 8]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group26_pathWords12.checked 18588787556903 = true from checked_of_cells (cells := group26_pathCells12) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group26_pathCells13 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w697, some w592, some w30679, some w4848, none, some w2615, some w13, none, none,
  none, none, some w591, some w30678, some w4847, none, none, some w12, none, none, none, some w25,
  none, none, none, none, some w541, none, none, none, none, none, some w77, some w6546,
  some w633, none, none, none, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, some w1245, some w812, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1500, some w1899, some w209, some w6454, some w5807, some w27138, some w7364,
  some w80, some w973, none, none, some w183, none, some w6453, some w5806, some w27137, none, some w85, some w993,
  none, none, none, some w1052, some w111, some w5810, some w1158, some w957, some w9343, none, none, none,
  none, none, some w1599, some w1571, some w8503, none, none, none, none, none, none, none,
  none, some w308, some w169, none, none, none, none, none, none, none, none, none,
  some w336, some w174, some w2762, some w1793, none, none, none, none, none, none, none, some w1521,
  some w167, none, none, none, none, none, none, none, none, none, some w1622, some w161,
  none, none, none, none, none, none, none, none, none, some w1822, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1895, none, none, some w2738, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1670
]
private def group26_pathWords13 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816625, 371390563105, 443868136225, 508292645665, 0, 654820287025,
  728121033505, 0, 0, 0, 0, 371390563090, 443868136210, 508292645650, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 654820286995, 0, 0, 0, 0, 0, 371390554420, 443868127540,
  508292636980, 0, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 591129691510, 661982042230, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434153009, 14050433569, 18630613537, 23498212129, 27256308513, 31551275809, 36344996401,
  40926266145, 45507494689, 0, 0, 14049315234, 0, 23498212114, 27256308498, 31551275794,
  0, 40926266130, 45507494674, 0, 0, 0, 18648506899, 23211909651, 27788616211,
  31768289811, 36344996371, 40925176339, 0, 0, 0, 0, 0, 23498203444,
  27256299828, 31551267124, 0, 0, 0, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 41373877622, 43506751606, 0, 0,
  0, 0, 0, 0, 0, 36945605719, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373877624, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751369, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1736786721, 0,
  0, 2557821729, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2585867350
]⟩

private def group26_seed13 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18313909912103, group26_pathWords13, 3, [0, 5, 8]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group26_pathWords13.checked 18313909912103 = true from checked_of_cells (cells := group26_pathCells13) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group26_pathCells14 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, some w152, none, none, none,
  some w26, some w2, some w769, none, some w8684, none, some w151, some w50, none, none, none, none,
  some w1010, none, some w11688, none, some w6217, some w56, none, none, none, none, some w27, none,
  some w699, none, some w598, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, some w813, none,
  none, none, none, none, none, none, none, some w39, some w6211, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w9193, some w130, some w139, some w14, some w3059, some w275, some w290,
  some w2985, none, none, none, some w7304, some w51, some w15, some w3151, some w289, some w292, some w6950, some w88,
  none, none, none, none, some w1598, some w18298, some w12912, none, some w6160, some w93, none, none,
  none, none, some w201, some w986, some w2148, none, some w2986, some w1009, none, none, none, none,
  none, some w239, some w86, none, some w1057, none, none, none, none, none, none, none,
  some w232, some w90, some w7392, some w2081, none, none, none, none, none, none, none, some w268,
  some w113, none, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w17442, none, some w1165, none, none, none, none, none,
  none, none, none, none, some w2871
]
private def group26_pathWords14 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 654820287265,
  0, 0, 0, 251665994770, 298089816850, 371390562610, 0, 508292645170, 0,
  654820287250, 728121033010, 0, 0, 0, 0, 371390562595, 0, 508292645155,
  0, 662589374755, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  508292641300, 0, 662265427540, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662265157750, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 653140837735, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9567561601, 15729124673, 18630613553, 23211909921, 27788616481, 31768290081, 36344996641,
  40926267953, 0, 0, 0, 15642032146, 18630613554, 23211909906, 27788616466, 31768290066,
  36344996626, 41411835922, 45507564562, 0, 0, 0, 0, 23211910163, 27256308003,
  31768290323, 0, 41411835923, 45507564563, 0, 0, 0, 0, 23211909908,
  27256304148, 31768290068, 0, 41390995028, 43790136916, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 0, 41391589221, 0, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 40821302358, 43789867126, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2014553174, 0, 2586973270, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586920295
]⟩

private def group26_seed14 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451350438415, group26_pathWords14, 3, [5, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group26_pathWords14.checked 18451350438415 = true from checked_of_cells (cells := group26_pathCells14) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group26_pathCells15 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, some w152, none, none, none,
  some w26, some w2, some w769, some w5610, some w30975, none, some w151, some w50, none, none, none, some w6973,
  some w1010, some w5889, some w30974, none, none, some w56, none, none, none, none, some w27, some w344,
  some w8030, none, some w8061, none, none, none, none, none, none, some w31, some w944, none,
  none, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w1102, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w5801, some w1598, some w6461, some w27250, none, none, none, none, none,
  none, none, some w1687, some w82, some w1672, none, none, none, none, none, none, none,
  none, some w400, some w15081, none, none, none, none, none, none, none, none, none,
  some w479, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w23619, some w23745, some w7784, some w24053, none,
  none, none, none, none, none, none, some w9107, some w17393, some w1685, none, none, none,
  none, none, none, none, none, some w23929, some w6851, none, none, none, none, none,
  none, none, none, none, some w6850
]
private def group26_pathWords15 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 654820287265,
  0, 0, 0, 251665994770, 298089816850, 371390562610, 444690878770, 509115388210, 0,
  654820287250, 728121033010, 0, 0, 0, 320385470755, 371390562595, 444690878755, 509115388195,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690800980,
  509115310420, 0, 654820058020, 0, 0, 0, 0, 0, 0,
  444690800965, 509115310405, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662265157255, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 20024091923, 23211910163, 27793179923,
  31819711763, 0, 0, 0, 0, 0, 0, 0, 23229772308,
  27793175060, 31819706900, 0, 0, 0, 0, 0, 0, 0,
  0, 27793175061, 31819706901, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373940566, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1251501331, 1451861011,
  1737073683, 1988731923, 0, 0, 0, 0, 0, 0, 0,
  1451860756, 1754935828, 2023371284, 0, 0, 0, 0, 0, 0,
  0, 0, 1754935829, 2023371285, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023371094
]⟩

private def group26_seed15 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451381895759, group26_pathWords15, 2, [2, 3, 4, 5, 6]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group26_pathWords15.checked 18451381895759 = true from checked_of_cells (cells := group26_pathCells15) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group26_pathCells16 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w1235, some w592, some w1262, some w19562, none, some w9474, some w13, none, none,
  none, some w1234, some w591, some w1261, some w19561, none, none, some w12, none, none, none, some w25,
  none, none, none, none, some w541, none, none, none, none, none, some w77, some w490,
  some w6553, none, some w6570, none, none, none, none, none, none, some w66, some w1557, none,
  none, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, some w1716, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w18166, some w7316, some w1128, some w7348, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1968, some w168, some w2389, none, none, none, none, none, none, none,
  none, some w752, some w9257, none, none, none, none, none, none, none, none, none,
  some w862, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w23621, some w23747, some w23931,
  some w6054, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w8388, some w11096, some w1788, none, none, none,
  none, none, none, none, none, some w17391, some w9128, none, none, none, none, none,
  none, none, none, none, some w7787
]
private def group26_pathWords16 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 320385471265, 371390563105, 444690879265, 509115388705, 0, 654820198945,
  728121033505, 0, 0, 0, 320385471250, 371390563090, 444690879250, 509115388690, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 654820286995, 0, 0, 0, 0, 0, 371390554420, 444690731860,
  509115241300, 0, 654820184740, 0, 0, 0, 0, 0, 0,
  444690731845, 509115241285, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 661982041735, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 20024021778, 23229776658, 27793179410, 31819711250,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23229767988,
  27793170740, 31819702580, 0, 0, 0, 0, 0, 0, 0,
  0, 27793170741, 31819702581, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373871446, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1251501362, 1451861042, 1754940178,
  2019902226, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1451860532, 1754931508, 2023366964, 0, 0, 0, 0, 0, 0,
  0, 0, 1754931509, 2023366965, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023367510
]⟩

private def group26_seed16 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18313942942503, group26_pathWords16, 2, [1, 3, 4, 5, 6]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group26_pathWords16.checked 18313942942503 = true from checked_of_cells (cells := group26_pathCells16) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group26_pathCells17 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, some w152, none, none, none,
  some w26, some w2, some w769, none, some w6200, none, some w151, some w50, none, none, none, none,
  some w1010, none, some w5893, none, none, some w56, none, none, none, none, some w27, none,
  some w401, none, none, none, none, none, none, none, none, some w31, some w944, none,
  some w7485, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w1102, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w2965, some w130, some w342, some w14, none, some w3399, some w290,
  some w3849, none, none, none, some w1570, some w349, some w15, some w2076, some w3664, some w292, some w3848, some w88,
  none, none, none, some w6891, some w1598, some w2288, some w6127, some w11451, some w123, some w93, none, none,
  none, none, some w1687, some w82, some w1672, some w1109, some w13107, none, none, none, none, none,
  none, some w1816, some w86, some w9285, some w10275, none, none, none, none, none, none, none,
  some w232, some w90, none, none, none, none, none, none, none, none, none, some w268,
  some w113, some w2452, none, none, none, none, none, none, none, none, some w1576, some w114,
  none, none, none, none, none, none, none, none, none, some w1525, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2527, some w2871, none, none, none, none, none, none, none,
  none, none, some w12626
]
private def group26_pathWords17 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 654820287265,
  0, 0, 0, 251665994770, 298089816850, 371390562610, 0, 517984313650, 0,
  654820287250, 728121033010, 0, 0, 0, 0, 371390562595, 0, 517984313635,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517983049300, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 509115310405, 0, 654815935045, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662265157255, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573000513, 15729124673, 18631729953, 23211909921, 0, 32318464801, 36344996641,
  40908399393, 0, 0, 0, 15729054738, 18631729938, 23211909906, 27793178930, 32318464786,
  36344996626, 40908399378, 45507564562, 0, 0, 0, 20024090915, 23211910163, 27793178915,
  32374019603, 36947976483, 40926265635, 45507564563, 0, 0, 0, 0, 23229772308,
  27793175060, 31819706900, 36946712148, 40925995940, 0, 0, 0, 0, 0,
  0, 28078973253, 32373940549, 36340644421, 40926001733, 0, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 43789866631, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572328, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866633, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309169511, 2586920295, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586920296
]⟩

private def group26_seed17 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451381896719, group26_pathWords17, 3, [6, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group26_pathWords17.checked 18451381896719 = true from checked_of_cells (cells := group26_pathCells17) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group26_pathCells18 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w697, some w592, none, some w2361, none, some w2615, some w13, none, none,
  none, none, some w591, none, some w2360, none, none, some w12, none, none, none, some w25,
  none, none, none, none, some w541, none, none, none, none, none, some w77, none,
  some w265, none, none, none, none, none, none, none, none, some w66, some w1557, none,
  some w4860, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, some w1716, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1844, some w2116, some w2881, some w7860, some w1142, some w7885, some w2983,
  some w80, some w1334, none, none, some w183, some w2880, some w7316, some w1128, some w7348, some w2982, some w85, some w1358,
  none, none, none, some w1431, some w111, none, some w7350, some w957, some w7396, none, none, none,
  none, none, some w1968, some w168, some w2389, some w1143, some w8576, none, none, none, none, none,
  none, some w2332, some w169, some w7904, some w28526, none, none, none, none, none, none, none,
  some w336, some w174, none, none, none, none, none, none, none, none, none, some w385,
  some w167, some w2548, none, none, none, none, none, none, none, none, some w1904, some w161,
  none, none, none, none, none, none, none, none, none, some w1998, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w4973, some w2434, none, none, none, none, none, none, none,
  none, none, some w10049
]
private def group26_pathWords18 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816625, 371390563105, 0, 517984314145, 0, 654820287025,
  728121033505, 0, 0, 0, 0, 371390563090, 0, 517984314130, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 654820286995, 0, 0, 0, 0, 0, 371390554420, 0,
  517981943380, 0, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 509115241285, 0, 654817962565, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 661982041735, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434087473, 14049384993, 20024091425, 23229776673, 27793179425, 31819711265, 36947976993,
  40926266145, 45506446113, 0, 0, 14049315234, 20024091410, 23229776658, 27793179410, 31819711250,
  36947976978, 40926266130, 45506446098, 0, 0, 0, 18631729683, 23211909651, 0,
  32318464531, 36344996371, 40908399123, 0, 0, 0, 0, 0, 23229767988,
  27793170740, 31819702580, 36945606228, 40926122660, 0, 0, 0, 0, 0,
  0, 28078904133, 32373871429, 36342671941, 40906074693, 0, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 43506751111, 0,
  0, 0, 0, 0, 0, 0, 0, 41373877608, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751113, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309100391, 2586002791, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586002792
]⟩

private def group26_seed18 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18313942946343, group26_pathWords18, 3, [6, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group26_pathWords18.checked 18313942946343 = true from checked_of_cells (cells := group26_pathCells18) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group26_pathCells19 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w592, none, none, none, some w152, some w13, none, none,
  none, some w2, some w591, none, none, none, some w151, some w12, none, none, none, some w25,
  some w744, none, none, none, some w541, none, none, none, none, none, some w77, none,
  none, none, none, none, none, none, none, none, none, some w66, some w1557, none,
  none, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, some w1716, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1844, some w2116, some w342, some w7860, some w1142, some w7885, some w290,
  some w80, some w1334, none, none, some w183, some w349, some w7316, some w1128, some w7348, some w292, some w85, some w1358,
  none, none, none, some w1431, some w9216, none, some w7350, some w957, some w7396, none, none, none,
  none, none, some w1968, some w168, some w2389, none, none, none, none, none, none, none,
  none, some w2332, some w169, some w4161, none, none, none, none, none, none, none, none,
  some w1847, some w174, none, none, none, none, none, none, none, none, none, some w1979,
  some w167, some w2548, none, none, none, none, none, none, none, none, some w1904, some w161,
  none, none, none, none, none, none, none, none, none, some w1998, none, none,
  none, none, none, none, none, none, none, none, none, some w11038, none, none,
  some w1640, none, none, none, none, none, none, none, none, none, some w4310
]
private def group26_pathWords19 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 371390563105, 0, 0, 0, 654820287265,
  728121033505, 0, 0, 0, 298089816850, 371390563090, 0, 0, 0,
  654820287250, 728121033490, 0, 0, 0, 298089816595, 362514326035, 0, 0,
  0, 654820286995, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 509115241285, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 661982041735, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434087473, 14049384993, 18631729953, 23229776673, 27793179425, 31819711265, 36344996641,
  40926266145, 45506446113, 0, 0, 14049315234, 18631729938, 23229776658, 27793179410, 31819711250,
  36344996626, 40926266130, 45506446098, 0, 0, 0, 18631729683, 22658261523, 0,
  32318464531, 36344996371, 40908399123, 0, 0, 0, 0, 0, 23229767988,
  27793170740, 31819702580, 0, 0, 0, 0, 0, 0, 0,
  0, 28078904133, 32373871429, 36945605733, 0, 0, 0, 0, 0,
  0, 0, 0, 32373871430, 36945605718, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945605735, 41373877607, 43506751111, 0,
  0, 0, 0, 0, 0, 0, 0, 41373877608, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751113, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 714630193, 0, 0, 1451860769, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1451860754
]⟩

private def group26_seed19 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18588820857383, group26_pathWords19, 3, [0, 1, 4]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group26_pathWords19.checked 18588820857383 = true from checked_of_cells (cells := group26_pathCells19) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group26_pathCells20 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w2131, none, none, none, none, some w152, none, none, none,
  some w26, some w2130, some w30469, some w8672, some w30861, none, some w151, some w50, none, none, none, none,
  some w30468, some w9428, some w30860, none, none, some w56, none, none, none, none, some w6979, some w782,
  some w6988, none, none, none, none, none, none, none, none, some w31, some w944, none,
  none, none, none, none, none, none, none, none, some w34, some w906, some w8072, none,
  none, none, none, none, none, none, none, some w39, some w1102, none, none, none,
  none, none, none, none, none, none, some w7008, none, none, none, none, none,
  none, none, none, none, none, some w7013, none, none, none, none, none, none,
  none, none, none, none, none, some w2965, some w130, some w342, some w3973, some w18373, some w3399, some w290,
  some w3849, none, none, none, some w1570, some w349, some w4143, some w18372, some w3664, some w292, some w3848, some w88,
  none, none, none, none, some w26533, some w11321, some w27127, none, some w123, some w93, none, none,
  none, none, some w1687, some w82, some w1672, none, none, none, none, none, none, none,
  none, some w1816, some w86, none, none, none, none, none, none, none, none, none,
  some w232, some w90, some w3166, some w11568, none, none, none, none, none, none, none, some w1552,
  some w113, some w2452, none, none, none, none, none, none, none, none, some w1576, some w10322,
  none, none, none, none, none, none, none, none, none, some w1525, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w3260, none, some w398, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w9151
]
private def group26_pathWords20 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298341475105, 0, 0, 0, 0, 654820287265,
  0, 0, 0, 251665994770, 298341475090, 375417094450, 435815072050, 504266113330, 0,
  654820287250, 728121033010, 0, 0, 0, 0, 375417094435, 435815072035, 504266113315,
  0, 0, 728121032995, 0, 0, 0, 0, 375417090580, 435815068180,
  504266109460, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 509115310405, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591147386230, 662265157510, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662265157255, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157480, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637869705,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573000513, 15729124673, 18631729953, 23463568161, 28040274721, 32318464801, 36344996641,
  40908399393, 0, 0, 0, 15729054738, 18631729938, 23463568146, 28040274706, 32318464786,
  36344996626, 40908399378, 45507564562, 0, 0, 0, 0, 23463568403, 27238442003,
  31516632083, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23229772308,
  27793175060, 31819706900, 0, 0, 0, 0, 0, 0, 0,
  0, 28078973253, 32373940549, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 41391572342, 43789866886, 0, 0,
  0, 0, 0, 0, 0, 36946711639, 41391572327, 43789866631, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572328, 43789866856,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866633, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1985258258, 0, 2557891602, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586973271
]⟩

private def group26_seed20 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451382419983, group26_pathWords20, 3, [1, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group26_pathWords20.checked 18451382419983 = true from checked_of_cells (cells := group26_pathCells20) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group26_pathCells21 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, some w152, none, none, none,
  some w26, some w2, some w769, none, some w6552, none, some w151, some w50, none, none, none, none,
  some w1010, none, some w6199, none, some w6217, some w56, none, none, none, none, some w27, none,
  none, none, some w598, none, none, none, none, none, none, some w31, some w944, none,
  none, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w6211, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w2965, some w130, some w342, some w14, none, some w3399, some w290,
  some w3849, none, none, none, some w1570, some w349, some w15, some w2076, some w3664, some w292, some w3848, some w88,
  none, none, none, none, some w1598, some w2288, some w6465, none, some w6160, some w93, none, none,
  none, none, some w1687, some w82, some w1672, none, some w2986, some w1009, none, none, none, none,
  none, some w1816, some w86, none, some w1057, none, none, none, none, none, none, none,
  some w232, some w90, some w7392, none, none, none, none, none, none, none, none, some w268,
  some w113, some w2452, none, none, none, none, none, none, none, none, some w1576, some w114,
  none, none, none, none, none, none, none, none, none, some w1525, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w3260, none, some w398, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2871
]
private def group26_pathWords21 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 654820287265,
  0, 0, 0, 251665994770, 298089816850, 371390562610, 0, 508226535730, 0,
  654820287250, 728121033010, 0, 0, 0, 0, 371390562595, 0, 508226535715,
  0, 662589374755, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 662265427540, 0, 0, 0, 0, 0, 0,
  444690800965, 509115310405, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 653140837735, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573000513, 15729124673, 18631729953, 23211909921, 0, 32318464801, 36344996641,
  40908399393, 0, 0, 0, 15729054738, 18631729938, 23211909906, 27793178930, 32318464786,
  36344996626, 40908399378, 45507564562, 0, 0, 0, 0, 23211910163, 27793178915,
  31764158483, 0, 41411835923, 45507564563, 0, 0, 0, 0, 23229772308,
  27793175060, 31819706900, 0, 41390995028, 43790136916, 0, 0, 0, 0,
  0, 28078973253, 32373940549, 0, 41391589221, 0, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 40821302358, 0, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 43789866631, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572328, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866633, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1985258258, 0, 2557891602, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586920295
]⟩

private def group26_seed21 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451383992847, group26_pathWords21, 3, [1, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group26_pathWords21.checked 18451383992847 = true from checked_of_cells (cells := group26_pathCells21) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group26_pathCells22 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w697, some w592, none, some w4848, none, some w2615, some w13, none, none,
  none, none, some w591, none, some w4847, none, none, some w12, none, none, none, some w25,
  none, none, none, none, some w541, none, none, none, none, none, some w77, none,
  some w633, none, none, none, none, none, none, none, none, some w66, some w1557, none,
  none, none, none, none, none, none, none, none, some w74, none, some w812, none,
  none, none, none, none, none, none, none, some w81, some w7490, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1844, some w2116, some w209, some w7860, some w5807, some w7885, some w7364,
  some w80, some w1334, none, none, some w183, none, some w7316, some w5806, some w7348, none, some w85, some w1358,
  none, none, none, some w1431, some w111, some w5810, some w7350, some w957, some w7396, none, none, none,
  none, none, some w1968, some w1571, some w2389, none, none, none, none, none, none, none,
  none, some w2332, some w169, none, none, none, none, none, none, none, none, none,
  some w336, some w174, some w3287, some w1793, none, none, none, none, none, none, none, some w385,
  some w167, some w8591, none, none, none, none, none, none, none, none, some w1904, some w161,
  none, none, none, none, none, none, none, none, none, some w1998, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1499, none, some w2430, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2434
]
private def group26_pathWords22 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816625, 371390563105, 0, 508292645665, 0, 654820287025,
  728121033505, 0, 0, 0, 0, 371390563090, 0, 508292645650, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 654820286995, 0, 0, 0, 0, 0, 371390554420, 0,
  508292636980, 0, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 509115241285, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 661982042230, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 661982042215, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434087473, 14049384993, 18630613537, 23229776673, 27256308513, 31819711265, 36344996401,
  40926266145, 45506446113, 0, 0, 14049315234, 0, 23229776658, 27256308498, 31819711250,
  0, 40926266130, 45506446098, 0, 0, 0, 18631729683, 23211909651, 27788616211,
  32318464531, 36344996371, 40908399123, 0, 0, 0, 0, 0, 23229767988,
  27256299828, 31819702580, 0, 0, 0, 0, 0, 0, 0,
  0, 28078904133, 32373871429, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 41376045174, 43506751606, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 43506751591, 0,
  0, 0, 0, 0, 0, 0, 0, 41373877608, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751113, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2019902241,
  0, 2556773153, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586002791
]⟩

private def group26_seed22 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18313976496679, group26_pathWords22, 3, [0, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group26_pathWords22.checked 18313976496679 = true from checked_of_cells (cells := group26_pathCells22) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group26_pathCells23 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, some w152, none, none, none,
  some w26, some w2, some w769, some w5610, none, some w5078, some w151, some w50, none, none, none, some w6973,
  some w1010, some w5889, none, some w5077, none, some w56, none, none, none, none, some w27, some w344,
  none, none, some w8061, some w461, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w971, some w130, some w139, some w14, none, none, some w290,
  some w2985, none, none, none, some w436, some w6892, some w15, some w6460, some w15123, some w292, some w124, some w88,
  none, none, none, some w5801, some w1598, some w6461, some w15122, some w8536, some w123, some w93, none, none,
  none, none, some w201, some w82, some w895, some w12989, some w28605, some w1746, none, none, none, none,
  none, some w400, some w86, none, none, some w1203, none, none, none, none, none, none,
  some w479, some w90, none, none, none, none, none, none, none, none, none, some w662,
  some w113, none, none, none, none, none, none, none, none, none, some w711, some w114,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w2799, none, none,
  none, none, none, some w1641, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w3521
]
private def group26_pathWords23 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 654820287265,
  0, 0, 0, 251665994770, 298089816850, 371390562610, 444690878770, 0, 581519970610,
  654820287250, 728121033010, 0, 0, 0, 320385470755, 371390562595, 444690878755, 0,
  581519970595, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690800980,
  0, 0, 654820058020, 700643309140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004881, 15729124673, 18630613553, 23211909921, 0, 0, 36344996641,
  40926267953, 0, 0, 0, 15729124626, 20024091922, 23211909906, 27793179922, 32374018354,
  36344996626, 40926265650, 45507564562, 0, 0, 0, 20024091923, 23211910163, 27793179923,
  32374018339, 36344998163, 40926265635, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 32373940564, 36344767396, 40926253988, 43781748308, 0, 0, 0, 0,
  0, 27793175061, 32373940549, 0, 0, 43790206821, 0, 0, 0,
  0, 0, 0, 32373940566, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1164413202, 0, 0,
  0, 0, 0, 2844222738, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2844222740
]⟩

private def group26_seed23 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451583222351, group26_pathWords23, 3, [1, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group26_pathWords23.checked 18451583222351 = true from checked_of_cells (cells := group26_pathCells23) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group26_pathCells24 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, none, some w152, none, none, none,
  some w26, some w2, some w769, none, some w6200, some w5078, some w151, some w50, none, none, none, some w25,
  some w1010, none, some w5893, some w5077, some w541, some w56, none, none, none, none, some w27, none,
  some w401, none, none, some w461, none, none, none, none, none, some w31, none, none,
  some w13407, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w209, some w14, none, none, some w290,
  some w3850, none, none, none, none, some w7853, some w15, some w2076, some w6472, some w292, some w124, some w88,
  none, none, none, some w6891, some w111, some w2288, some w6127, some w957, some w123, some w93, none, none,
  none, none, some w563, some w82, some w2890, some w1109, some w15299, some w1588, none, none, none, none,
  none, some w675, some w86, some w18604, some w28596, some w1203, none, none, none, none, none, none,
  some w725, some w90, none, none, none, none, none, none, none, none, none, some w781,
  some w113, none, none, none, none, none, none, none, none, none, some w768, some w114,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w24474,
  some w611, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w4755
]
private def group26_pathWords24 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 0, 654820287265,
  0, 0, 0, 251665994770, 298089816850, 371390562610, 0, 517984313650, 581519970610,
  654820287250, 728121033010, 0, 0, 0, 298089816595, 371390562595, 0, 517984313635,
  581519970595, 654820286995, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517983049300, 0, 0, 700643309140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 654815996485, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630613537, 23211909921, 0, 0, 36344996641,
  40926267937, 0, 0, 0, 0, 20024090930, 23211909906, 27793178930, 32374019602,
  36344996626, 40926265650, 45507564562, 0, 0, 0, 20024090915, 23211909651, 27793178915,
  32374019603, 36344996371, 40926265635, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 32373872212, 36946712148, 40925999780, 43513312852, 0, 0, 0, 0,
  0, 27793170757, 32373940549, 36340705861, 40925997637, 43790206821, 0, 0, 0,
  0, 0, 0, 32373871702, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945610087, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373947512, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507869577, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2309248531, 2557891603, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586973816
]⟩

private def group26_seed24 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18589022176783, group26_pathWords24, 3, [2, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group26_pathWords24.checked 18589022176783 = true from checked_of_cells (cells := group26_pathCells24) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group26_pathCells25 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, none, some w152, none, none, none,
  some w26, some w2, some w769, some w6192, none, some w5621, some w151, some w50, none, none, none, some w25,
  some w1010, some w5608, none, some w5901, some w541, some w56, none, none, none, none, some w27, none,
  none, some w311, none, some w461, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, some w11736, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w209, some w14, none, none, some w290,
  some w3850, none, none, none, none, some w683, some w15, some w7322, some w10176, some w292, some w124, some w88,
  none, none, none, some w678, some w111, some w7865, some w10175, some w957, some w123, some w93, none, none,
  none, none, some w563, some w82, none, some w2296, some w928, some w1588, none, none, none, none,
  none, some w675, some w86, some w958, some w18872, some w1203, none, none, none, none, none, none,
  some w725, some w90, some w18871, none, none, none, none, none, none, none, none, some w781,
  some w113, none, none, none, none, none, none, none, none, none, some w768, some w114,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2800, some w17308, none, none, none,
  none, none, none, none, none, none, some w23717
]
private def group26_pathWords25 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 0, 654820287265,
  0, 0, 0, 251665994770, 298089816850, 371390562610, 435043201330, 0, 591167648050,
  654820287250, 728121033010, 0, 0, 0, 298089816595, 371390562595, 435043201315, 0,
  591167648035, 654820286995, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 591147398740, 0, 700643309140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 654734173270, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630613537, 23211909921, 0, 0, 36344996641,
  40926267937, 0, 0, 0, 0, 18630611250, 23211909906, 27190200082, 31764156722,
  36344996626, 40926265650, 45507564562, 0, 0, 0, 18630611235, 23211909651, 27190200083,
  31764156707, 36344996371, 40926265635, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 0, 36945622612, 41391584852, 43513312852, 0, 0, 0, 0,
  0, 27793170757, 32373940549, 36946712421, 40920885829, 43790206821, 0, 0, 0,
  0, 0, 0, 32373871702, 36946711638, 40920851542, 0, 0, 0,
  0, 0, 0, 0, 0, 36945610087, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373947512, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507869577, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1164413203, 1420396307,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450259108
]⟩

private def group26_seed25 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18589022208527, group26_pathWords25, 3, [2, 3, 4]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group26_pathWords25.checked 18589022208527 = true from checked_of_cells (cells := group26_pathCells25) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group26_pathCells26 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, some w84, none, none, some w152, none, none, none,
  some w26, some w2, some w769, some w83, none, some w5078, some w151, some w50, none, none, none, some w25,
  some w1010, some w322, none, some w5077, some w541, some w56, none, none, none, none, some w27, none,
  none, none, none, some w461, none, none, none, none, none, some w31, none, some w694,
  none, none, none, none, none, none, none, none, some w34, none, none, some w3885,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w209, some w202, some w2251, none, some w290,
  some w3850, none, none, none, none, some w683, some w203, some w2076, some w10176, some w292, some w124, some w88,
  none, none, none, some w678, some w1120, some w2288, some w10175, some w957, some w123, some w93, none, none,
  none, none, some w563, some w82, none, none, none, some w1588, none, none, none, none,
  none, some w675, some w86, some w7373, some w1948, some w5289, none, none, none, none, none, none,
  some w725, some w90, none, some w6954, none, none, none, none, none, none, none, some w781,
  some w113, none, none, none, none, none, none, none, none, none, some w768, some w114,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w12494, none, none, some w1295,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1686
]
private def group26_pathWords26 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 434991899425, 0, 0, 654820287265,
  0, 0, 0, 251665994770, 298089816850, 371390562610, 434991899410, 0, 581519970610,
  654820287250, 728121033010, 0, 0, 0, 298089816595, 371390562595, 434991899155, 0,
  581519970595, 654820286995, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 700643309140, 0, 0, 0, 0, 0,
  444690800965, 0, 591147386725, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 700643308630, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630613537, 22675039009, 27186993697, 0, 36344996641,
  40926267937, 0, 0, 0, 0, 18630611250, 22675038994, 27793178930, 31764156722,
  36344996626, 40926265650, 45507564562, 0, 0, 0, 18630611235, 22675038739, 27793178915,
  31764156707, 36344996371, 40926265635, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 0, 0, 0, 43513312852, 0, 0, 0, 0,
  0, 27793170757, 32373940549, 36945610597, 41391572837, 43790206789, 0, 0, 0,
  0, 0, 0, 32373871702, 36946711638, 0, 43513312342, 0, 0,
  0, 0, 0, 0, 0, 36945610087, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373947512, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507869577, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1450484243,
  0, 0, 2271559971, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309169477
]⟩

private def group26_seed26 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18589022437903, group26_pathWords26, 3, [2, 4, 7]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group26_pathWords26.checked 18589022437903 = true from checked_of_cells (cells := group26_pathCells26) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group26_pathCells27 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, some w152, none, none, none,
  some w26, some w2, some w769, some w8672, none, some w5078, some w151, some w50, none, none, none, none,
  some w1010, some w9428, none, some w5077, none, some w56, none, none, none, none, some w27, some w782,
  none, none, none, some w461, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w906, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w4763, some w130, some w274, some w14, some w302, none, some w290,
  some w4602, none, none, none, some w1477, some w273, some w15, some w303, some w10176, some w292, some w5030, some w88,
  none, none, none, some w678, some w1598, some w11321, some w10175, some w8536, some w123, some w93, none, none,
  none, none, some w1582, some w82, none, none, none, some w1746, none, none, none, none,
  none, some w239, some w86, none, none, some w1203, none, none, none, none, none, none,
  some w232, some w90, some w3166, some w6958, none, none, none, none, none, none, none, some w1552,
  some w113, none, none, none, none, none, none, none, none, none, some w1745, some w114,
  none, none, none, none, none, none, none, none, none, some w1602, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w7784, none, some w24278,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w6857
]
private def group26_pathWords27 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 654820287265,
  0, 0, 0, 251665994770, 298089816850, 371390562610, 435815072050, 0, 581519970610,
  654820287250, 728121033010, 0, 0, 0, 0, 371390562595, 435815072035, 0,
  581519970595, 0, 728121032995, 0, 0, 0, 0, 371390558740, 435815068180,
  0, 0, 0, 700643309140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591147386230, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004609, 15729124673, 18648507169, 23211909921, 27238441761, 0, 36344996641,
  40925176609, 0, 0, 0, 15729120274, 18648507154, 23211909906, 27238441746, 31764156722,
  36344996626, 40925176594, 45507564562, 0, 0, 0, 18630611235, 23211910163, 27238442003,
  31764156707, 36344998163, 40926265635, 45507564563, 0, 0, 0, 0, 23498207764,
  27793175060, 0, 0, 0, 43781748308, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 0, 0, 43790206821, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 41391572342, 43790206806, 0, 0,
  0, 0, 0, 0, 0, 36946711639, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572344, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866889, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1737073683, 0, 2270472467, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309166166
]⟩

private def group26_seed27 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451583746575, group26_pathWords27, 3, [2, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group26_pathWords27.checked 18451583746575 = true from checked_of_cells (cells := group26_pathCells27) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group26_pathCells28 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, some w152, none, none, none,
  some w26, some w2, some w769, none, some w6552, some w5078, some w151, some w50, none, none, none, none,
  some w1010, none, some w6199, some w5077, some w6217, some w56, none, none, none, none, some w27, none,
  none, none, some w598, some w461, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w6211, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w9193, some w130, some w139, some w14, none, none, some w290,
  some w2985, none, none, none, some w7304, some w683, some w15, some w2076, some w7344, some w292, some w6950, some w88,
  none, none, none, some w678, some w1598, some w2288, some w6465, some w8536, some w6160, some w93, none, none,
  none, none, some w201, some w82, none, none, some w2986, some w1009, none, none, none, none,
  none, some w239, some w86, none, some w1057, some w1203, none, none, none, none, none, none,
  some w232, some w90, some w7392, none, none, none, none, none, none, none, none, some w268,
  some w113, none, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w398, some w25257, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w25258
]
private def group26_pathWords28 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 654820287265,
  0, 0, 0, 251665994770, 298089816850, 371390562610, 0, 508226535730, 581519970610,
  654820287250, 728121033010, 0, 0, 0, 0, 371390562595, 0, 508226535715,
  581519970595, 662589374755, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 662265427540, 700643309140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 653140837735, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9567561601, 15729124673, 18630613553, 23211909921, 0, 0, 36344996641,
  40926267953, 0, 0, 0, 15642032146, 18630611250, 23211909906, 27793178930, 31764158482,
  36344996626, 41411835922, 45507564562, 0, 0, 0, 18630611235, 23211910163, 27793178915,
  31764158483, 36344998163, 41411835923, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 0, 0, 41390995028, 43790136916, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 0, 41391589221, 43790206821, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 40821302358, 0, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2557891602, 2757130258, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2757130265
]⟩

private def group26_seed28 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451585319439, group26_pathWords28, 3, [1, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group26_pathWords28.checked 18451585319439 = true from checked_of_cells (cells := group26_pathCells28) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group26_pathCells29 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, none, some w152, none, none, none,
  some w26, some w2, some w769, some w30719, some w8684, some w5078, some w151, some w50, none, none, none, some w25,
  some w1010, some w30718, some w11688, some w5077, some w541, some w56, none, none, none, none, some w27, none,
  some w699, none, none, some w461, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, some w813, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w209, some w14, some w3059, some w275, some w290,
  some w3850, none, none, none, none, some w683, some w15, some w3151, some w289, some w292, some w124, some w88,
  none, none, none, some w678, some w111, some w5810, some w1158, some w957, some w123, some w93, none, none,
  none, none, some w563, some w986, some w3662, none, none, some w1588, none, none, none, none,
  none, some w675, some w86, none, none, some w1203, none, none, none, none, none, none,
  some w725, some w90, some w4811, some w2081, none, none, none, none, none, none, none, some w781,
  some w113, some w10325, none, none, none, none, none, none, none, none, some w768, some w114,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w8395, none, none,
  some w14689, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1165
]
private def group26_pathWords29 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 0, 654820287265,
  0, 0, 0, 251665994770, 298089816850, 371390562610, 444617888050, 508292645170, 581519970610,
  654820287250, 728121033010, 0, 0, 0, 298089816595, 371390562595, 444617888035, 508292645155,
  581519970595, 654820286995, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  508292641300, 0, 0, 700643309140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662265157750, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630613537, 23211909921, 27788616481, 31768290081, 36344996641,
  40926267937, 0, 0, 0, 0, 18630611250, 23211909906, 27788616466, 31768290066,
  36344996626, 40926265650, 45507564562, 0, 0, 0, 18630611235, 23211909651, 27788616211,
  31768289811, 36344996371, 40926265635, 45507564563, 0, 0, 0, 0, 23211909652,
  27256304148, 31768289812, 0, 0, 43513312852, 0, 0, 0, 0,
  0, 27793170757, 32373940549, 0, 0, 43790206821, 0, 0, 0,
  0, 0, 0, 32373871702, 36946711638, 41373948022, 43789867126, 0, 0,
  0, 0, 0, 0, 0, 36945610087, 41391572327, 43790206311, 0,
  0, 0, 0, 0, 0, 0, 0, 41373947512, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507869577, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1703518739, 0, 0, 2555683347, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2586973270
]⟩

private def group26_seed29 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18589055730191, group26_pathWords29, 3, [2, 5, 8]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group26_pathWords29.checked 18589055730191 = true from checked_of_cells (cells := group26_pathCells29) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group26_pathCells30 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, some w152, none, none, none,
  some w26, some w2, some w769, none, some w31052, some w5078, some w151, some w50, none, none, none, none,
  some w1010, none, some w31051, some w5077, none, some w56, none, none, none, none, some w27, none,
  none, none, none, some w461, none, none, none, none, none, some w31, some w944, none,
  none, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w1102, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w2965, some w130, some w342, some w14, none, some w3399, some w290,
  some w3849, none, none, none, some w1570, some w349, some w15, some w2076, some w3664, some w292, some w3848, some w88,
  none, none, none, some w678, some w1598, some w2288, some w27328, some w8536, some w123, some w93, none, none,
  none, none, some w1687, some w82, some w1672, none, none, some w1746, none, none, none, none,
  none, some w1816, some w86, none, none, some w1203, none, none, none, none, none, none,
  some w232, some w90, none, none, none, none, none, none, none, none, none, some w268,
  some w113, some w2452, none, none, none, none, none, none, none, none, some w1576, some w114,
  none, none, none, none, none, none, none, none, none, some w1525, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w3260, none, some w398, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2871
]
private def group26_pathWords30 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 654820287265,
  0, 0, 0, 251665994770, 298089816850, 371390562610, 0, 517095461170, 581519970610,
  654820287250, 728121033010, 0, 0, 0, 0, 371390562595, 0, 517095461155,
  581519970595, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 700643309140, 0, 0, 0, 0, 0,
  444690800965, 509115310405, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662265157255, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573000513, 15729124673, 18631729953, 23211909921, 0, 32318464801, 36344996641,
  40908399393, 0, 0, 0, 15729054738, 18631729938, 23211909906, 27793178930, 32318464786,
  36344996626, 40908399378, 45507564562, 0, 0, 0, 18630611235, 23211910163, 27793178915,
  32318466323, 36344998163, 40926265635, 45507564563, 0, 0, 0, 0, 23229772308,
  27793175060, 31819706900, 0, 0, 43781748308, 0, 0, 0, 0,
  0, 28078973253, 32373940549, 0, 0, 43790206821, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 43789866631, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572328, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866633, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1985258258, 0, 2557891602, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586920295
]⟩

private def group26_seed30 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451650331151, group26_pathWords30, 3, [1, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group26_pathWords30.checked 18451650331151 = true from checked_of_cells (cells := group26_pathCells30) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group26_pathCells31 : List (Option (WordWitness 10)) := [
  none, some w10370, some w4834, some w1235, none, some w1262, none, some w2091, some w152, some w2620, none, none,
  none, some w1234, none, some w1261, none, some w2090, some w151, some w2619, none, none, none, some w25,
  none, none, none, none, some w541, none, none, none, none, none, some w13303, some w490,
  none, none, some w6570, some w419, none, none, none, none, none, some w13331, none, none,
  none, none, none, none, none, none, none, none, some w13348, none, none, none,
  none, none, none, none, none, none, none, some w13380, none, none, none, none,
  none, none, none, none, none, none, some w13400, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w942, some w1090, some w116, some w14, some w11335, some w1976, some w290,
  some w2504, some w141, none, none, some w6090, some w121, some w15, some w4998, some w1975, some w292, some w1201, some w142,
  none, none, none, some w158, some w111, none, none, some w957, some w2079, none, none, none,
  none, none, some w18206, some w12878, some w1322, some w15180, some w13113, some w1036, none, none, none, none,
  none, some w752, some w18481, none, none, some w1110, none, none, none, none, none, none,
  some w862, some w13011, none, none, none, none, none, none, none, none, none, some w1053,
  some w15260, none, none, none, none, none, none, none, none, none, some w1129, none,
  none, none, none, none, none, none, none, none, none, some w1202, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w2959, none, none,
  none, none, some w1615, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w17675
]
private def group26_pathWords31 : PathTable 10 := ⟨#[
  0, 181553039665, 247084698145, 320385471265, 0, 444690879265, 0, 581519971105, 654820287265,
  705825379105, 0, 0, 0, 320385471250, 0, 444690879250, 0, 581519971090,
  654820287250, 705825379090, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 654820286995, 0, 0, 0, 0, 0, 371390091940, 444690731860,
  0, 0, 654820184740, 696113460820, 0, 0, 0, 0, 0,
  444683332165, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517863547990, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 589235373415, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 631672952440, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157361, 14335646241, 18630611745, 23211909921, 27793179953, 32374018849, 36344996641,
  40926263841, 45507564321, 0, 0, 15442793634, 18630611730, 23211909906, 27793179954, 32374018834,
  36344996626, 40926267954, 45507564306, 0, 0, 0, 18630613539, 23211909651, 0,
  0, 36344996371, 40926267939, 0, 0, 0, 0, 0, 23211881124,
  27793171284, 32373871444, 36344894116, 40926261924, 43546867284, 0, 0, 0, 0,
  0, 27793170741, 32366471749, 0, 0, 43507091301, 0, 0, 0,
  0, 0, 0, 32373871446, 36827210838, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945605991, 39479559527, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373881976, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506821001, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1164413234, 0, 0,
  0, 0, 2557891346, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2557891492
]⟩

private def group26_seed31 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18589827482375, group26_pathWords31, 3, [1, 3, 8]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group26_pathWords31.checked 18589827482375 = true from checked_of_cells (cells := group26_pathCells31) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group26_pathCells32 : List (Option (WordWitness 10)) := [
  none, some w24, some w4834, some w3, some w592, none, some w2361, some w2091, some w152, some w13, none, none,
  none, some w2, some w591, none, some w2360, some w2090, some w151, some w12, none, none, none, some w25,
  none, none, none, none, some w541, none, none, none, none, none, some w77, none,
  some w265, none, none, some w419, none, none, none, none, none, some w66, none, none,
  some w4860, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2881, some w14, some w1142, some w3833, some w2983,
  some w80, some w449, none, none, some w6090, some w2880, some w15, some w1128, some w3661, some w2982, some w85, some w204,
  none, none, none, some w158, some w111, none, none, some w957, some w2079, none, none, none,
  none, none, some w264, some w168, some w1374, some w1143, some w8576, some w1036, none, none, none, none,
  none, some w308, some w169, some w7904, some w9345, some w1110, none, none, none, none, none, none,
  some w336, some w174, none, none, none, none, none, none, none, none, none, some w385,
  some w167, none, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w12478, some w1840, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1724
]
private def group26_pathWords32 : PathTable 10 := ⟨#[
  0, 182946518065, 247084698145, 298089816865, 371390563105, 0, 517984314145, 581519971105, 654820287265,
  728121033505, 0, 0, 0, 298089816850, 371390563090, 0, 517984314130, 581519971090,
  654820287250, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 654820286995, 0, 0, 0, 0, 0, 371390554420, 0,
  517981943380, 0, 0, 696113460820, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 654817962565, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 20024091425, 23211909921, 27793179425, 31764157217, 36947976993,
  40926266145, 45507564593, 0, 0, 15442793634, 20024091410, 23211909906, 27793179410, 31764157202,
  36947976978, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 0,
  0, 36344996371, 40926267939, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 32373880404, 36945606228, 40926122660, 43546867284, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36342671941, 40926128709, 43507091301, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1251505714, 1450742546, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450744372
]⟩

private def group26_seed32 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18589827486247, group26_pathWords32, 3, [1, 3, 4]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group26_pathWords32.checked 18589827486247 = true from checked_of_cells (cells := group26_pathCells32) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group26_pathCells33 : List (Option (WordWitness 10)) := [
  none, some w24, some w4834, some w3, some w592, none, none, some w2091, some w152, some w13, none, none,
  none, some w2, some w591, none, none, some w2090, some w151, some w12, none, none, none, some w25,
  some w744, none, none, none, some w541, none, none, none, none, none, some w77, none,
  none, none, none, some w419, none, none, none, none, none, some w66, some w1405, none,
  none, some w5089, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w2071, some w26035, some w116, some w1319, some w1142, some w3833, some w18615,
  some w80, some w1275, none, none, some w6090, some w121, some w1412, some w1128, some w3661, some w18614, some w85, some w1349,
  none, none, none, some w1463, some w111, none, none, some w957, some w7398, none, none, none,
  none, none, some w264, some w168, none, none, none, some w1036, none, none, none, none,
  none, some w308, some w169, some w4161, none, some w5856, none, none, none, none, none, none,
  some w1847, some w174, none, none, none, none, none, none, none, none, none, some w1979,
  some w167, none, none, none, none, none, none, none, none, none, some w2171, some w161,
  none, none, none, none, none, none, none, none, none, some w2396, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w3508,
  some w1106, none, none, none, none, some w9192, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1724, none, none, none, none, some w1943,
  none, none, none, none, none, none, none, none, none, some w3264
]
private def group26_pathWords33 : PathTable 10 := ⟨#[
  0, 182946518065, 247084698145, 298089816865, 371390563105, 0, 0, 581519971105, 654820287265,
  728121033505, 0, 0, 0, 298089816850, 371390563090, 0, 0, 581519971090,
  654820287250, 728121033490, 0, 0, 0, 298089816595, 362514326035, 0, 0,
  0, 654820286995, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 0, 0, 696113460820, 0, 0, 0, 0, 0,
  444690731845, 517981942885, 0, 0, 696113460805, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157105, 15442790945, 18630611745, 22657143585, 27793179425, 31764157217, 36344337185,
  40926266145, 45507560225, 0, 0, 15442793634, 18630611730, 22657143570, 27793179410, 31764157202,
  36344337170, 40926266130, 45507560210, 0, 0, 0, 18916942355, 23211909651, 0,
  0, 36344996371, 40926224915, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 0, 0, 0, 43546867284, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36945605733, 0, 43546867269, 0, 0, 0,
  0, 0, 0, 32373871430, 36945605718, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945605735, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373877880, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506755465, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1182307105, 1450742561, 0, 0,
  0, 0, 2844222513, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450744372, 0, 0, 0, 0, 2744677972, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2744677957
]⟩

private def group26_seed33 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18589827490343, group26_pathWords33, 3, [0, 3, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group26_pathWords33.checked 18589827490343 = true from checked_of_cells (cells := group26_pathCells33) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group26_pathCells34 : List (Option (WordWitness 10)) := [
  none, some w24, some w4834, some w3, some w592, some w1927, none, some w1752, some w152, some w13, none, none,
  none, some w2, some w591, some w1926, none, some w1751, some w151, some w12, none, none, none, some w25,
  none, none, none, none, some w541, none, none, none, none, none, some w77, none,
  none, some w426, none, some w419, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, none, some w5626, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w116, some w2250, some w1142, some w3833, some w290,
  some w80, some w449, none, none, some w6090, some w121, some w2331, some w1128, some w3661, some w292, some w85, some w204,
  none, none, none, some w158, some w111, none, none, some w957, some w2079, none, none, none,
  none, none, some w264, some w168, none, some w1522, some w1226, some w1036, none, none, none, none,
  none, some w308, some w169, some w1218, some w7940, some w1110, none, none, none, none, none, none,
  some w336, some w174, some w8574, none, none, none, none, none, none, none, none, some w385,
  some w167, none, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1021, some w3810, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1868
]
private def group26_pathWords34 : PathTable 10 := ⟨#[
  0, 182946518065, 247084698145, 298089816865, 371390563105, 435043201825, 0, 591167648545, 654820287265,
  728121033505, 0, 0, 0, 298089816850, 371390563090, 435043201810, 0, 591167648530,
  654820287250, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 654820286995, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 591129704020, 0, 696113460820, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 654765630550, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611745, 22726341409, 27793179425, 31764157217, 36344996641,
  40926266145, 45507564593, 0, 0, 15442793634, 18630611730, 22726341394, 27793179410, 31764157202,
  36344996626, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 0,
  0, 36344996371, 40926267939, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 0, 36945753684, 41373890132, 43546867284, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36945606501, 40922851909, 43507091301, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 40922948694, 0, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2271560466, 2557891634, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2587121272
]⟩

private def group26_seed34 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18589827613223, group26_pathWords34, 3, [1, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group26_pathWords34.checked 18589827613223 = true from checked_of_cells (cells := group26_pathCells34) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group26_pathCells35 : List (Option (WordWitness 10)) := [
  none, some w24, some w4834, some w3, some w592, some w84, none, some w2091, some w152, some w13, none, none,
  none, some w2, some w591, some w83, none, some w2090, some w151, some w12, none, none, none, some w25,
  none, some w322, none, none, some w541, none, none, none, none, none, some w77, none,
  none, none, none, some w419, none, none, none, none, none, some w66, none, some w967,
  none, none, none, none, none, none, none, none, some w74, none, none, some w4039,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w116, some w26475, some w1142, some w3833, some w290,
  some w80, some w449, none, none, some w6090, some w121, some w26474, some w1128, some w3661, some w292, some w85, some w204,
  none, none, none, some w158, some w1120, some w1789, none, some w957, some w2079, none, none, none,
  none, none, some w264, some w168, none, none, none, some w1036, none, none, none, none,
  none, some w308, some w169, some w3282, some w2299, some w6163, none, none, none, none, none, none,
  some w336, some w174, none, some w6165, none, none, none, none, none, none, none, some w385,
  some w167, none, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w6840, none,
  none, some w1021, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2111
]
private def group26_pathWords35 : PathTable 10 := ⟨#[
  0, 182946518065, 247084698145, 298089816865, 371390563105, 434991899425, 0, 581519971105, 654820287265,
  728121033505, 0, 0, 0, 298089816850, 371390563090, 434991899410, 0, 581519971090,
  654820287250, 728121033490, 0, 0, 0, 298089816595, 0, 434991899155, 0,
  0, 654820286995, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 0, 0, 696113460820, 0, 0, 0, 0, 0,
  444690731845, 0, 591129692005, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 696113460310, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611745, 23207777057, 27793179425, 31764157217, 36344996641,
  40926266145, 45507564593, 0, 0, 15442793634, 18630611730, 23207777042, 27793179410, 31764157202,
  36344996626, 40926266130, 45507564594, 0, 0, 0, 18630613539, 22675038739, 27186993699,
  0, 36344996371, 40926267939, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 0, 0, 0, 43546867284, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36945741669, 41373878117, 43507091269, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 0, 43546866774, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1417188114, 0,
  0, 2271560466, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309100357
]⟩

private def group26_seed35 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18589827744295, group26_pathWords35, 3, [1, 4, 7]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group26_pathWords35.checked 18589827744295 = true from checked_of_cells (cells := group26_pathCells35) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group26_pathCells36 : List (Option (WordWitness 10)) := [
  none, some w24, some w4834, some w697, some w592, some w5063, none, some w2091, some w2615, some w13, none, none,
  none, none, some w591, some w5062, none, some w2090, none, some w12, none, none, none, some w25,
  none, none, none, none, some w541, none, none, none, none, none, some w77, some w1162,
  none, none, none, some w419, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, some w1245, none, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1500, some w26034, some w116, some w6454, some w1142, some w3833, some w18599,
  some w80, some w973, none, none, some w6090, some w121, some w6453, some w1128, some w3661, some w18598, some w85, some w993,
  none, none, none, some w1052, some w111, some w1121, none, some w957, some w9343, none, none, none,
  none, none, some w1599, some w168, none, none, none, some w1036, none, none, none, none,
  none, some w308, some w169, none, none, some w1110, none, none, none, none, none, none,
  some w336, some w174, some w2762, some w5854, none, none, none, none, none, none, none, some w1521,
  some w167, none, none, none, none, none, none, none, none, none, some w1622, some w161,
  none, none, none, none, none, none, none, none, none, some w1822, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w8392,
  none, some w1021, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w3957
]
private def group26_pathWords36 : PathTable 10 := ⟨#[
  0, 182946518065, 247084698145, 298089816625, 371390563105, 435815072545, 0, 581519971105, 654820287025,
  728121033505, 0, 0, 0, 0, 371390563090, 435815072530, 0, 581519971090,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 654820286995, 0, 0, 0, 0, 0, 371390554420, 435815063860,
  0, 0, 0, 696113460820, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 591129691510, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434153009, 15442725409, 18630611745, 23498212129, 27793179425, 31764157217, 36327559969,
  40926266145, 45507494689, 0, 0, 15442793634, 18630611730, 23498212114, 27793179410, 31764157202,
  36327559954, 40926266130, 45507494674, 0, 0, 0, 18648506899, 23211909651, 27238441491,
  0, 36344996371, 40925176339, 0, 0, 0, 0, 0, 23498203444,
  27793170740, 0, 0, 0, 43546867284, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 0, 0, 43507091301, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 41373877622, 43507091286, 0, 0,
  0, 0, 0, 0, 0, 36945605719, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373877624, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751369, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1702400786,
  0, 2271560466, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309108822
]⟩

private def group26_seed36 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18314950099495, group26_pathWords36, 3, [1, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group26_pathWords36.checked 18314950099495 = true from checked_of_cells (cells := group26_pathCells36) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group26_pathCells37 : List (Option (WordWitness 10)) := [
  none, some w10370, some w30164, some w3, none, none, some w19545, some w2091, some w152, some w2620, none, none,
  none, some w2, none, none, none, some w2090, some w151, some w2619, none, none, none, some w25,
  none, none, some w4024, none, some w3725, none, none, none, none, none, some w13303, none,
  none, none, some w62, some w659, none, none, none, none, none, some w13331, none, none,
  none, none, none, none, none, none, none, none, some w13348, none, none, none,
  none, none, none, none, none, none, none, some w13380, some w3879, none, none, none,
  none, none, none, none, none, none, some w13400, none, none, none, none, none,
  none, none, none, none, none, some w19896, none, none, none, none, none, none,
  none, none, none, none, none, some w5516, some w4766, some w116, some w14, some w26748, some w3833, some w290,
  some w5036, some w15412, none, none, some w26040, some w121, some w15, none, some w3661, some w292, some w1201, some w5292,
  none, none, none, some w158, some w111, some w15014, some w6120, some w957, some w18991, some w5044, none, none,
  none, none, some w18206, some w18350, none, none, some w1345, some w326, none, none, none, none,
  none, some w26883, some w18481, none, some w282, some w1603, none, none, none, none, none, none,
  some w18483, some w13011, some w5564, none, none, none, none, none, none, none, none, some w18670,
  some w15260, none, none, none, none, none, none, none, none, none, some w18814, none,
  none, none, none, none, none, none, none, none, none, some w19138, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w14583, none,
  some w24733, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w17610
]
private def group26_pathWords37 : PathTable 10 := ⟨#[
  0, 181553039665, 247570266145, 298089816865, 0, 0, 508226148385, 581519971105, 654820287265,
  705825379105, 0, 0, 0, 298089816850, 0, 0, 0, 581519971090,
  654820287250, 705825379090, 0, 0, 0, 298089816595, 0, 0, 508226535955,
  0, 662589374995, 0, 0, 0, 0, 0, 371390091940, 0,
  0, 0, 662249698900, 726674208340, 0, 0, 0, 0, 0,
  444683332165, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517863547990, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 589235373415, 653392495975, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 631672952440, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 705825349945,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10861496881, 15642032161, 18630611745, 23211909921, 27189811233, 31764157217, 36344996641,
  41411835937, 44114084401, 0, 0, 15473141634, 18630611730, 23211909906, 0, 31764157202,
  36344996626, 40926267954, 44114086194, 0, 0, 0, 18630613539, 23211909651, 27190198803,
  31764158499, 36344996371, 41411835939, 44114084371, 0, 0, 0, 0, 23211881124,
  27792708260, 0, 0, 39479440980, 43774408276, 0, 0, 0, 0,
  0, 27792714309, 32366471749, 0, 41390606181, 45417138021, 0, 0, 0,
  0, 0, 0, 32366568534, 36827210838, 40837030998, 0, 0, 0,
  0, 0, 0, 0, 0, 36828759399, 39479559527, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 39504336504, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44114084409, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1985258003, 0, 2557891747, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2469021031
]⟩

private def group26_seed37 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18589831676423, group26_pathWords37, 3, [2, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group26_pathWords37.checked 18589831676423 = true from checked_of_cells (cells := group26_pathCells37) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group26_pathCells38 : List (Option (WordWitness 10)) := [
  none, some w24, some w4834, some w3, some w592, some w19498, some w4848, some w2091, some w152, some w13, none, none,
  none, some w2, some w591, some w19497, some w4847, some w2090, some w151, some w12, none, none, none, some w25,
  none, none, none, none, some w541, none, none, none, none, none, some w77, none,
  some w633, none, none, some w419, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, none, some w812, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w116, some w14, some w5807, some w3833, some w290,
  some w80, some w449, none, none, some w6090, some w121, some w15, some w5806, some w3661, some w292, some w85, some w204,
  none, none, none, some w158, some w111, some w5810, some w1158, some w957, some w2079, none, none, none,
  none, none, some w264, some w1571, some w2256, none, none, some w1036, none, none, none, none,
  none, some w308, some w169, none, none, some w1110, none, none, none, none, none, none,
  some w336, some w174, some w3287, some w1793, none, none, none, none, none, none, none, some w385,
  some w167, some w6162, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w5209,
  some w8408, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w4750
]
private def group26_pathWords38 : PathTable 10 := ⟨#[
  0, 182946518065, 247084698145, 298089816865, 371390563105, 444617888545, 508292645665, 581519971105, 654820287265,
  728121033505, 0, 0, 0, 298089816850, 371390563090, 444617888530, 508292645650, 581519971090,
  654820287250, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 654820286995, 0, 0, 0, 0, 0, 371390554420, 0,
  508292636980, 0, 0, 696113460820, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 661982042230, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611745, 23211909921, 27256308513, 31764157217, 36344996641,
  40926266145, 45507564593, 0, 0, 15442793634, 18630611730, 23211909906, 27256308498, 31764157202,
  36344996626, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 27788616211,
  31768289811, 36344996371, 40926267939, 0, 0, 0, 0, 0, 23211909684,
  27256299828, 31768289844, 0, 0, 43546867284, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 0, 0, 43507091301, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 41376045174, 43506751606, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 43507090791, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1736786706,
  2023375634, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023371862
]⟩

private def group26_seed38 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18589861036583, group26_pathWords38, 3, [1, 5, 6]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group26_pathWords38.checked 18589861036583 = true from checked_of_cells (cells := group26_pathCells38) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group26_pathCells39 : List (Option (WordWitness 10)) := [
  none, some w24, some w4834, some w697, some w592, none, some w19576, some w2091, some w2615, some w13, none, none,
  none, none, some w591, none, some w19575, some w2090, none, some w12, none, none, none, some w25,
  none, none, none, none, some w541, none, none, none, none, none, some w77, none,
  none, none, none, some w419, none, none, none, none, none, some w66, some w1557, none,
  none, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, some w1716, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1844, some w26032, some w116, some w7860, some w1142, some w7885, some w27625,
  some w80, some w1334, none, none, some w6090, some w121, some w7316, some w1128, some w7348, some w18572, some w85, some w1358,
  none, none, none, some w1431, some w111, none, some w7350, some w957, some w7396, none, none, none,
  none, none, some w1968, some w168, some w2389, none, none, some w1036, none, none, none, none,
  none, some w2332, some w169, none, none, some w1110, none, none, none, none, none, none,
  some w336, some w174, none, none, none, none, none, none, none, none, none, some w385,
  some w167, some w2548, none, none, none, none, none, none, none, none, some w1904, some w161,
  none, none, none, none, none, none, none, none, none, some w1998, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1499, none, some w2430, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2434
]
private def group26_pathWords39 : PathTable 10 := ⟨#[
  0, 182946518065, 247084698145, 298089816625, 371390563105, 0, 517095461665, 581519971105, 654820287025,
  728121033505, 0, 0, 0, 0, 371390563090, 0, 517095461650, 581519971090,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 654820286995, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 0, 0, 696113460820, 0, 0, 0, 0, 0,
  444690731845, 509115241285, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 661982041735, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434087473, 15441676833, 18630611745, 23229776673, 27793179425, 31819711265, 36059124513,
  40926266145, 45506446113, 0, 0, 15442793634, 18630611730, 23229776658, 27793179410, 31819711250,
  36059124498, 40926266130, 45506446098, 0, 0, 0, 18631729683, 23211909651, 0,
  32318464531, 36344996371, 40908399123, 0, 0, 0, 0, 0, 23229767988,
  27793170740, 31819702580, 0, 0, 43546867284, 0, 0, 0, 0,
  0, 28078904133, 32373871429, 0, 0, 43507091301, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 43506751111, 0,
  0, 0, 0, 0, 0, 0, 0, 41373877608, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751113, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2019902241,
  0, 2556773153, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586002791
]⟩

private def group26_seed39 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18315016684071, group26_pathWords39, 3, [0, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group26_pathWords39.checked 18315016684071 = true from checked_of_cells (cells := group26_pathCells39) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group26_pathCells40 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w697, some w592, none, some w2361, some w8048, some w2615, some w13, none, none,
  none, none, some w591, none, some w2360, none, none, some w12, none, none, none, some w25,
  some w4019, none, none, some w255, some w541, none, none, none, none, none, some w77, none,
  some w265, none, none, none, none, none, none, none, none, some w66, some w31094, some w1326,
  some w4860, some w1934, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, some w2229, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w25889, none, none, some w1156, none, some w1444, none,
  none, some w19147, none, none, none, none, some w1174, none, some w1465, none, none, some w19146,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w169, none, none, some w11555, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w15373, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w23382, none, none,
  some w17311, none, some w7789, none, none, some w1993, none, none, none, none, some w23731, none,
  some w8408, none, none, some w3814, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w4542, none, none, some w4131, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2588
]
private def group26_pathWords40 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816625, 371390563105, 0, 517984314145, 581519909425, 654820287025,
  728121033505, 0, 0, 0, 0, 371390563090, 0, 517984314130, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 371390194195, 0, 0,
  581519909395, 654820286995, 0, 0, 0, 0, 0, 371390554420, 0,
  517981943380, 0, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 517889725285, 581482752325, 654817962565, 696110254405, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 696110107015, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11351389745, 0, 0, 23211885345, 0, 32367797025, 0,
  0, 44183282465, 0, 0, 0, 0, 23211885330, 0, 32367797010,
  0, 0, 44183282450, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 32373871429, 0, 0, 43543660869, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 43543513479, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 714364465, 0, 0, 1446287905, 0, 2023375649,
  0, 0, 2839896865, 0, 0, 0, 0, 1450742834, 0,
  2023375634, 0, 0, 2839896850, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2023367493, 0, 0, 2844222277, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2719171943
]⟩

private def group26_seed40 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18316023321127, group26_pathWords40, 2, [0, 1, 4, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group26_pathWords40.checked 18316023321127 = true from checked_of_cells (cells := group26_pathCells40) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group26_pathCells41 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, some w1713, none, none, some w70, some w152, none, none, none,
  some w26, some w2, some w1712, none, none, some w69, some w151, some w50, none, none, none, some w25,
  some w4019, none, none, some w255, some w541, some w56, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, some w833, none,
  none, some w825, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w340, some w14, some w3396, some w320, some w290,
  some w4605, none, none, none, some w1478, some w359, some w15, some w3395, some w328, some w292, some w4604, some w88,
  none, none, none, some w1463, some w111, some w7330, some w1432, some w957, some w7398, some w93, none, none,
  none, none, some w563, some w82, none, none, none, none, none, none, none, none,
  none, some w675, some w86, some w2339, none, some w5855, none, none, none, none, none, none,
  some w1420, some w90, none, some w1770, none, none, none, none, none, none, none, some w1645,
  some w113, none, none, none, none, none, none, none, none, none, some w1768, some w114,
  none, none, none, none, none, none, none, none, none, some w1624, none, none,
  none, none, none, none, none, none, none, none, none, none, some w11049, none,
  none, none, none, some w7792, some w17673, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w24297,
  some w611, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w24760
]
private def group26_pathWords41 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 371390194465, 0, 0, 581519909665, 654820287265,
  0, 0, 0, 251665994770, 298089816850, 371390194450, 0, 0, 581519909650,
  654820287250, 728121033010, 0, 0, 0, 298089816595, 371390194195, 0, 0,
  581519909395, 654820286995, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 517983048805, 0, 0, 700638136165, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18916942625, 23211909921, 27792810785, 31764095777, 36344996641,
  40926225185, 0, 0, 0, 15729124370, 18916942610, 23211909906, 27792810770, 31764095762,
  36344996626, 40926225170, 45507564562, 0, 0, 0, 18916942355, 23211909651, 27792810515,
  31764095507, 36344996371, 40926224915, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793170757, 32373940549, 36946711653, 0, 43508139877, 0, 0, 0,
  0, 0, 0, 32373940550, 36946711638, 0, 43789883510, 0, 0,
  0, 0, 0, 0, 0, 36946711655, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572600, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789870985, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 983070273, 0, 0, 0, 0,
  2271519521, 2557889057, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2271519251, 2557891603, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2585871992
]⟩

private def group26_seed41 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18590901232143, group26_pathWords41, 3, [0, 2, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group26_pathWords41.checked 18590901232143 = true from checked_of_cells (cells := group26_pathCells41) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group26_pathCells42 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w592, some w84, none, some w70, some w152, some w13, none, none,
  none, some w2, some w591, some w83, none, some w69, some w151, some w12, none, none, none, some w25,
  some w4019, some w322, none, some w255, some w541, none, none, none, none, none, some w77, none,
  none, none, none, none, none, none, none, none, none, some w66, none, some w967,
  none, some w1151, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w209, some w1156, some w1142, some w320, some w290,
  some w80, some w449, none, none, some w183, some w51, some w1174, some w1128, some w328, some w292, some w85, some w204,
  none, none, none, some w158, some w8478, some w7330, some w1432, some w957, some w2079, none, none, none,
  none, none, some w264, some w168, none, none, none, none, none, none, none, none,
  none, some w308, some w169, some w3282, some w2299, some w3683, none, none, none, none, none, none,
  some w336, some w174, none, some w2818, none, none, none, none, none, none, none, some w385,
  some w167, none, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w5484, none,
  none, some w1021, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2111
]
private def group26_pathWords42 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 371390563105, 434991899425, 0, 581519909665, 654820287265,
  728121033505, 0, 0, 0, 298089816850, 371390563090, 434991899410, 0, 581519909650,
  654820287250, 728121033490, 0, 0, 0, 298089816595, 371390194195, 434991899155, 0,
  581519909395, 654820286995, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 591129692005, 0, 696108287845, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613537, 23211885345, 27793179425, 31764095777, 36344996641,
  40926266145, 45507564593, 0, 0, 14049315234, 18630613554, 23211885330, 27793179410, 31764095762,
  36344996626, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23207715347, 27792810515,
  31764095507, 36344996371, 40926267939, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36945741669, 41373878117, 43541694309, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 0, 43506767990, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1450484498, 0,
  0, 2271560466, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309100357
]⟩

private def group26_seed42 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18590901486119, group26_pathWords42, 3, [1, 4, 7]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group26_pathWords42.checked 18590901486119 = true from checked_of_cells (cells := group26_pathCells42) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group26_pathCells43 : List (Option (WordWitness 10)) := [
  none, some w13265, some w15509, some w3, some w1713, none, none, some w70, some w152, none, none, none,
  some w10374, some w2, some w1712, none, some w6552, some w69, some w151, some w11773, none, none, none, some w25,
  some w4019, none, some w6199, some w255, some w541, some w13483, none, none, none, none, some w15533, none,
  none, none, some w598, none, none, none, none, none, none, some w15560, none, none,
  some w31800, none, none, none, none, none, none, none, some w15593, none, none, none,
  none, none, none, none, none, none, none, some w15612, some w31830, some w8746, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w6585, none, none, none, none, none, none,
  none, none, none, none, none, some w18019, some w12775, some w209, some w14, some w3396, some w320, some w290,
  some w3850, none, none, none, some w7304, some w51, some w15, some w3395, some w328, some w292, some w6950, some w11605,
  none, none, none, some w158, some w111, some w7330, some w1432, some w957, some w6160, some w10350, none, none,
  none, none, some w14974, some w18333, none, none, some w2449, some w1009, none, none, none, none,
  none, some w15028, some w15090, none, some w1057, none, none, none, none, none, none, none,
  some w18460, some w15145, some w28446, some w11573, none, none, none, none, none, none, none, some w18541,
  some w28445, some w19049, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w11549, none, none,
  none, none, none, none, none, none, none, none, none, none, some w23427, none,
  some w1786, none, none, none, some w24876, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w23696, none, none, none,
  some w17618, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w24638
]
private def group26_pathWords43 : PathTable 10 := ⟨#[
  0, 153163753345, 217588262785, 298089816865, 371390194465, 0, 0, 581519909665, 654820287265,
  0, 0, 0, 251596797970, 298089816850, 371390194450, 0, 508226535730, 581519909650,
  654820287250, 727013884210, 0, 0, 0, 298089816595, 371390194195, 0, 508226535715,
  581519909395, 654820286995, 727013884195, 0, 0, 0, 0, 371381709460, 0,
  0, 0, 662265427540, 0, 0, 0, 0, 0, 0,
  444549212485, 0, 0, 638392043365, 0, 0, 0, 0, 0,
  0, 0, 515717633110, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 554900735335, 653156566375, 700642313575, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700642190665,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11429832577, 15724799873, 18630613537, 23211909921, 27792810785, 31764095777, 36344996641,
  40926267937, 0, 0, 0, 15642032146, 18630613554, 23211909906, 27792810770, 31764095762,
  36344996626, 41411835922, 45438367762, 0, 0, 0, 18630613539, 23211909651, 27792810515,
  31764095507, 36344996371, 41411835923, 45438367763, 0, 0, 0, 0, 23211354772,
  27784325780, 0, 0, 41374217812, 43790136916, 0, 0, 0, 0,
  0, 27784292677, 32232352069, 0, 41391589221, 0, 0, 0, 0,
  0, 0, 0, 32231822422, 34681295958, 40822285398, 43790144598, 0, 0,
  0, 0, 0, 0, 0, 34672821607, 40821736807, 43512317287, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43512194377, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 977627009, 0, 1450744353, 0, 0,
  0, 2588239745, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1420394787,
  0, 0, 0, 2488694803, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2551392837
]⟩

private def group26_seed43 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18590903321095, group26_pathWords43, 3, [0, 2, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group26_pathWords43.checked 18590903321095 = true from checked_of_cells (cells := group26_pathCells43) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group26_pathCells44 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w592, some w299, some w4848, some w70, some w152, some w13, none, none,
  none, some w2, some w591, some w298, some w4847, some w69, some w151, some w12, none, none, none, some w25,
  some w4019, some w1075, some w30937, some w255, some w541, none, none, none, none, none, some w77, none,
  some w633, none, none, none, none, none, none, none, none, some w66, none, none,
  none, some w1151, none, none, none, none, none, none, some w74, none, some w812, none,
  none, none, none, none, none, none, none, some w81, none, some w3093, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w209, some w1156, some w5807, some w7346, some w290,
  some w80, some w449, none, none, some w183, some w51, some w1174, some w5806, some w7345, some w292, some w85, some w204,
  none, none, none, some w158, some w111, some w5810, some w1432, some w957, some w2079, none, none, none,
  none, none, some w264, some w1571, some w2256, none, none, none, none, none, none, none,
  none, some w308, some w169, none, none, some w3683, none, none, none, none, none, none,
  some w336, some w174, some w3287, some w11545, none, none, none, none, none, none, none, some w385,
  some w167, some w19054, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w8408, none, none, some w3519, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2588
]
private def group26_pathWords44 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 371390563105, 444617827105, 508292645665, 581519909665, 654820287265,
  728121033505, 0, 0, 0, 298089816850, 371390563090, 444617827090, 508292645650, 581519909650,
  654820287250, 728121033490, 0, 0, 0, 298089816595, 371390194195, 444617826835, 508292276755,
  581519909395, 654820286995, 0, 0, 0, 0, 0, 371390554420, 0,
  508292636980, 0, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 696108287845, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 661982042230, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 696108287335, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613537, 23211885345, 27256308513, 31768265505, 36344996641,
  40926266145, 45507564593, 0, 0, 14049315234, 18630613554, 23211885330, 27256308498, 31768265490,
  36344996626, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 27788616211,
  31764095507, 36344996371, 40926267939, 0, 0, 0, 0, 0, 23211909684,
  27256299828, 31768289844, 0, 0, 0, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 0, 0, 43541694309, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 41376045174, 43506767958, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 43541693799, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2023375634, 0, 0, 2844082962, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2719171943
]⟩

private def group26_seed44 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18590934778407, group26_pathWords44, 3, [1, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group26_pathWords44.checked 18590934778407 = true from checked_of_cells (cells := group26_pathCells44) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group26_pathCells45 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, some w1713, none, none, some w70, some w152, none, none, none,
  some w26, some w2, some w1712, none, none, some w69, some w151, some w50, none, none, none, some w25,
  some w4019, none, none, some w255, some w541, some w56, none, none, none, none, some w27, none,
  none, none, none, some w461, none, none, none, none, none, some w31, none, none,
  none, some w825, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w6586, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w209, some w14, some w3396, some w320, some w290,
  some w3850, none, none, none, none, some w683, some w15, some w3395, some w328, some w292, some w124, some w88,
  none, none, none, some w678, some w111, some w7330, some w1432, some w957, some w123, some w93, none, none,
  none, none, some w563, some w82, none, none, none, some w1588, none, none, none, none,
  none, some w675, some w86, none, none, some w1203, none, none, none, none, none, none,
  some w725, some w90, none, some w1770, none, none, none, none, none, none, none, some w781,
  some w113, some w10324, none, none, none, none, none, none, none, none, some w768, some w114,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w12569
]
private def group26_pathWords45 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 371390194465, 0, 0, 581519909665, 654820287265,
  0, 0, 0, 251665994770, 298089816850, 371390194450, 0, 0, 581519909650,
  654820287250, 728121033010, 0, 0, 0, 298089816595, 371390194195, 0, 0,
  581519909395, 654820286995, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 700643309140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 700638136165, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 700643038840, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630613537, 23211909921, 27792810785, 31764095777, 36344996641,
  40926267937, 0, 0, 0, 0, 18630611250, 23211909906, 27792810770, 31764095762,
  36344996626, 40926265650, 45507564562, 0, 0, 0, 18630611235, 23211909651, 27792810515,
  31764095507, 36344996371, 40926265635, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 0, 0, 0, 43513312852, 0, 0, 0, 0,
  0, 27793170757, 32373940549, 0, 0, 43790206821, 0, 0, 0,
  0, 0, 0, 32373871702, 36946711638, 0, 43789883510, 0, 0,
  0, 0, 0, 0, 0, 36945610087, 41391572327, 43790189927, 0,
  0, 0, 0, 0, 0, 0, 0, 41373947512, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507869577, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2271562003
]⟩

private def group26_seed45 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18591169659407, group26_pathWords45, 3, [2, 7]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group26_pathWords45.checked 18591169659407 = true from checked_of_cells (cells := group26_pathCells45) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group26_pathCells46 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, some w2004, none, none, some w152, none, none, none,
  some w26, some w2, some w769, some w2003, none, some w6202, some w151, some w50, none, none, none, some w25,
  some w1010, some w5326, none, some w8696, some w541, some w56, none, none, none, none, some w27, some w344,
  none, some w689, some w13410, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, none, some w1170,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w209, some w14, some w26895, some w4349, some w290,
  some w3850, none, none, none, some w436, some w6892, some w15, some w6460, some w4348, some w292, some w124, some w88,
  none, none, none, some w5801, some w111, some w6461, some w7890, some w957, some w123, some w93, none, none,
  none, none, some w563, some w82, some w1332, some w5554, some w18899, none, none, none, none, none,
  none, some w400, some w86, none, none, none, none, none, none, none, none, none,
  some w479, some w90, none, some w5860, none, none, none, none, none, none, none, some w662,
  some w113, some w2172, none, none, none, none, none, none, none, none, some w711, some w114,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, some w5480, some w17287,
  none, some w149, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2063, none, some w1385, none, none,
  none, none, none, none, none, none, none, some w3646
]
private def group26_pathWords46 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 444685656865, 0, 0, 654820287265,
  0, 0, 0, 251665994770, 298089816850, 371390562610, 444685656850, 0, 581525193010,
  654820287250, 728121033010, 0, 0, 0, 298089816595, 371390562595, 444685656595, 0,
  581525192995, 654820286995, 728121032995, 0, 0, 0, 0, 371390558740, 444690800980,
  0, 581525189140, 654820061860, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 700637878390, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630613537, 23211909921, 27792853537, 32368796449, 36344996641,
  40926267937, 0, 0, 0, 15729124626, 20024091922, 23211909906, 27793179922, 32368796434,
  36344996626, 40926265650, 45507564562, 0, 0, 0, 20024091923, 23211909651, 27793179923,
  32368796179, 36344996371, 40926265635, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 31769375252, 36345324052, 40926253732, 0, 0, 0, 0, 0,
  0, 27793175061, 32373940549, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373940566, 36946711638, 0, 43789949046, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 41391572327, 43789867399, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 983070289, 1251505745, 0, 1737073441, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1164413347, 0,
  1737073171, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1704604180
]⟩

private def group26_seed46 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18593048707663, group26_pathWords46, 3, [0, 2, 3, 5]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group26_pathWords46.checked 18593048707663 = true from checked_of_cells (cells := group26_pathCells46) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group26_pathCells47 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w1235, some w592, some w1262, none, some w6204, some w152, some w13, none, none,
  none, some w1234, some w591, some w1261, none, some w6203, some w151, some w12, none, none, none, some w25,
  none, some w5326, none, none, some w541, none, none, none, none, none, some w77, some w490,
  none, some w1092, some w6570, none, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, none, none, some w1304,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w942, some w1090, some w209, some w14, some w1025, some w9255, some w290,
  some w80, some w141, none, none, some w183, some w2249, some w15, some w1043, some w9254, some w292, some w85, some w142,
  none, none, none, some w158, some w111, some w15040, some w7890, some w957, some w2079, none, none, none,
  none, none, some w264, some w168, some w1791, some w2600, some w13113, none, none, none, none, none,
  none, some w752, some w169, none, none, none, none, none, none, none, none, none,
  some w862, some w174, none, some w10309, none, none, none, none, none, none, none, some w1053,
  some w167, some w2450, none, none, none, none, none, none, none, none, some w1129, some w161,
  none, none, none, none, none, none, none, none, none, some w1202, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w5205, none, none,
  none, some w1021, some w1615, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w14636, some w17675, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w6861
]
private def group26_pathWords47 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 320385471265, 371390563105, 444690879265, 0, 581525193505, 654820287265,
  728121033505, 0, 0, 0, 320385471250, 371390563090, 444690879250, 0, 581525193490,
  654820287250, 728121033490, 0, 0, 0, 298089816595, 0, 444685656595, 0,
  0, 654820286995, 0, 0, 0, 0, 0, 371390554420, 444690731860,
  0, 581525184820, 654820184740, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 696108030070, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157361, 14335646241, 18630613537, 23211909921, 27792851745, 31769379617, 36344996641,
  40926266145, 45507564321, 0, 0, 14049315234, 20024091954, 23211909906, 27792851730, 31769379602,
  36344996626, 40926266130, 45507564306, 0, 0, 0, 18630613539, 23211909651, 27792853539,
  32368796179, 36344996371, 40926267939, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 31769370932, 36345324084, 40926261924, 0, 0, 0, 0, 0,
  0, 27793170741, 32373871429, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373871446, 36945605718, 0, 43506833526, 0, 0,
  0, 0, 0, 0, 0, 36945605991, 41373877607, 43506751879, 0,
  0, 0, 0, 0, 0, 0, 0, 41373881976, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506821001, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1164413346, 0, 0,
  0, 2271560466, 2557891346, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271582772, 2557891492, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586007160
]⟩

private def group26_seed47 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18593048707879, group26_pathWords47, 3, [1, 3, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group26_pathWords47.checked 18593048707879 = true from checked_of_cells (cells := group26_pathCells47) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group26_pathCells48 : List (Option (WordWitness 10)) := [
  none, some w24, some w30149, some w697, some w592, some w30734, some w2361, some w6204, some w2615, some w13, none, none,
  none, none, some w591, none, some w2360, some w6203, none, some w12, none, none, none, some w25,
  none, some w5326, none, none, some w541, none, none, none, none, none, some w77, none,
  some w265, some w1092, none, some w6220, none, none, none, none, none, some w66, none, none,
  some w4860, none, none, none, none, none, none, none, some w31097, none, none, some w1304,
  none, none, none, none, none, none, none, some w31542, none, none, none, none,
  none, none, none, none, none, none, some w31806, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2665, some w1282, some w1025, some w9255, some w2983,
  some w80, some w449, none, none, some w25984, some w2878, some w5525, some w1043, some w9254, some w2982, some w85, some w204,
  none, none, none, some w158, some w111, some w15040, some w7890, some w957, some w2079, none, none, none,
  none, none, some w264, some w168, some w1791, some w2600, some w8576, some w11556, none, none, none, none,
  none, some w308, some w169, some w7904, some w9345, some w9366, none, none, none, none, none, none,
  some w27360, some w27970, none, some w3169, none, none, none, none, none, none, none, some w27972,
  some w28380, some w2450, none, none, none, none, none, none, none, none, some w28382, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w23610,
  none, none, some w9125, some w250, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w1788, some w8421, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w4973
]
private def group26_pathWords48 : PathTable 10 := ⟨#[
  0, 182946518065, 233951283745, 298089816625, 371390563105, 444685656625, 517984314145, 581525193505, 654820287025,
  728121033505, 0, 0, 0, 0, 371390563090, 0, 517984314130, 581525193490,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 444685656595, 0,
  0, 654820286995, 0, 0, 0, 0, 0, 371390554420, 0,
  517981943380, 581525184820, 0, 696110254420, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 654817962565, 0, 0, 0, 0, 0,
  0, 0, 517900738870, 0, 0, 696108030070, 0, 0, 0,
  0, 0, 0, 0, 589830427495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 641193817720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18681914145, 23211909681, 27792851745, 31769379617, 36947976993,
  40926266145, 45507564593, 0, 0, 14621955234, 18681914130, 23211910194, 27792851730, 31769379602,
  36947976978, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 27792853539,
  32368796179, 36344996371, 40926267939, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 31769370932, 36345324084, 40926122660, 43543660884, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36342671941, 40926128709, 43506890901, 0, 0, 0,
  0, 0, 0, 32368796214, 36864401718, 0, 43541436534, 0, 0,
  0, 0, 0, 0, 0, 36864402279, 40074613607, 43506751879, 0,
  0, 0, 0, 0, 0, 0, 0, 40074622584, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1251304225, 0, 0, 2023047969,
  2271560481, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2023366964, 2309109332, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309100391
]⟩

private def group26_seed48 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18318170804775, group26_pathWords48, 3, [0, 3, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 37
  validPaths := (show group26_pathWords48.checked 18318170804775 = true from checked_of_cells (cells := group26_pathCells48) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group26_pathCells49 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w2004, none, none, some w152, none, none, none,
  some w26, some w2, some w769, some w2003, none, some w6202, some w151, some w50, none, none, none, none,
  some w1010, some w5608, none, some w8696, none, some w56, none, none, none, none, some w27, some w30621,
  none, some w689, none, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w31545, some w7003, some w1170,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w25758, some w130, some w139, some w14, some w26896, some w4349, some w290,
  some w2985, none, none, none, some w26047, some w26320, some w15, some w7322, some w4348, some w292, some w124, some w88,
  none, none, none, some w26319, some w1598, some w7865, some w27228, some w15183, some w123, some w93, none, none,
  none, none, some w201, some w82, some w1332, some w3988, some w928, some w13178, none, none, none, none,
  none, some w239, some w86, some w958, some w10268, none, none, none, none, none, none, none,
  some w232, some w90, some w11479, some w9383, none, none, none, none, none, none, none, some w27974,
  some w113, some w2172, none, none, none, none, none, none, none, none, some w28384, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w312,
  none, none, none, some w25276, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w11235
]
private def group26_pathWords49 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 444685656865, 0, 0, 654820287265,
  0, 0, 0, 251665994770, 298089816850, 371390562610, 444685656850, 0, 581525193010,
  654820287250, 728121033010, 0, 0, 0, 0, 371390562595, 435043201315, 0,
  581525192995, 0, 728121032995, 0, 0, 0, 0, 371390558740, 436349248420,
  0, 581525189140, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 589830496630, 654733190230, 700637878390, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9567574129, 15729124673, 18630613553, 23211909921, 27792853553, 32368796449, 36344996641,
  40926267953, 0, 0, 0, 15642232594, 20020883762, 23211909906, 27190200082, 32368796434,
  36344996626, 40926265650, 45507564562, 0, 0, 0, 20020883747, 23211910163, 27190200083,
  31769379107, 36345324563, 40926265635, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 31769375252, 36345324308, 41391584852, 43790076244, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36946712421, 40920824389, 0, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 40920917078, 43790076246, 0, 0,
  0, 0, 0, 0, 0, 36864406039, 41391572327, 43789867399, 0,
  0, 0, 0, 0, 0, 0, 0, 40074682744, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1737073426,
  0, 0, 0, 2757330706, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844202070
]⟩

private def group26_seed49 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18455609786895, group26_pathWords49, 3, [1, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group26_pathWords49.checked 18455609786895 = true from checked_of_cells (cells := group26_pathCells49) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group26_pathCells50 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w697, some w592, some w1927, none, some w6204, some w2615, some w13, none, none,
  none, none, some w591, some w1926, none, some w6203, none, some w12, none, none, none, some w25,
  none, some w5326, none, none, some w541, none, none, none, none, none, some w77, some w30624,
  none, some w1092, none, none, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, some w31543, some w5626, some w1304,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w25887, some w26003, some w18158, some w2250, some w1025, some w9255, some w18584,
  some w80, some w19143, none, none, some w183, some w18157, some w2331, some w1043, some w9254, some w27786, some w85, some w19142,
  none, none, none, some w158, some w111, some w15040, some w7890, some w957, some w2079, none, none, none,
  none, none, some w264, some w168, some w1791, some w2600, some w1226, some w11547, none, none, none, none,
  none, some w308, some w169, some w1218, some w7940, none, none, none, none, none, none, none,
  some w336, some w174, some w8574, some w9367, none, none, none, none, none, none, none, some w27971,
  some w167, some w2450, none, none, none, none, none, none, none, none, some w28381, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w17367, none, none, none, some w5507, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w8462
]
private def group26_pathWords50 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816625, 371390563105, 435043201825, 0, 581525193505, 654820287025,
  728121033505, 0, 0, 0, 0, 371390563090, 435043201810, 0, 581525193490,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 444685656595, 0,
  0, 654820286995, 0, 0, 0, 0, 0, 371390554420, 436349375140,
  0, 581525184820, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 589830427510, 654765630550, 696108030070, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11347265329, 14907951649, 20020884257, 22726341409, 27792851745, 31769379617, 36293679649,
  40926266145, 44117291809, 0, 0, 14049315234, 20020884242, 22726341394, 27792851730, 31769379602,
  36345324594, 40926266130, 44117291794, 0, 0, 0, 18630613539, 23211909651, 27792853539,
  32368796179, 36344996371, 40926267939, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 31769370932, 36345324084, 41373890132, 43506960724, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36945606501, 40922851909, 0, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 40922948694, 43506960726, 0, 0,
  0, 0, 0, 0, 0, 36864401719, 41373877607, 43506751879, 0,
  0, 0, 0, 0, 0, 0, 0, 40074613624, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1704608545, 0,
  0, 0, 2757128993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844210262
]⟩

private def group26_seed50 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18318170931751, group26_pathWords50, 3, [0, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group26_pathWords50.checked 18318170931751 = true from checked_of_cells (cells := group26_pathCells50) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group26_pathCells51 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w697, some w592, some w5063, none, some w6204, some w2615, some w13, none, none,
  none, none, some w591, some w5062, none, some w6203, none, some w12, none, none, none, some w25,
  none, some w5326, none, none, some w541, none, none, none, none, none, some w77, some w1162,
  none, some w1092, none, none, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, some w1245, none, some w1304,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1500, some w1899, some w209, some w6454, some w1025, some w9255, some w27712,
  some w80, some w973, none, none, some w183, none, some w6453, some w1043, some w9254, some w27711, some w85, some w993,
  none, none, none, some w1052, some w111, some w1121, some w7890, some w957, some w9343, none, none, none,
  none, none, some w1599, some w8492, some w1791, some w9284, none, none, none, none, none, none,
  none, some w308, some w169, none, none, none, none, none, none, none, none, none,
  some w336, some w174, some w2762, some w3169, none, none, none, none, none, none, none, some w1521,
  some w167, some w2450, none, none, none, none, none, none, none, none, some w1622, some w161,
  none, none, none, none, none, none, none, none, none, some w1822, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w17367, none, none, none, some w11238, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w11174
]
private def group26_pathWords51 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816625, 371390563105, 435815072545, 0, 581525193505, 654820287025,
  728121033505, 0, 0, 0, 0, 371390563090, 435815072530, 0, 581525193490,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 444685656595, 0,
  0, 654820286995, 0, 0, 0, 0, 0, 371390554420, 435815063860,
  0, 581525184820, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 591129691510, 0, 696108030070, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434153009, 14050433569, 18630613537, 23498212129, 27792851745, 31769379617, 36332782369,
  40926266145, 45507494689, 0, 0, 14049315234, 0, 23498212114, 27792851730, 31769379602,
  36332782354, 40926266130, 45507494674, 0, 0, 0, 18648506899, 23211909651, 27238441491,
  32368796179, 36344996371, 40925176339, 0, 0, 0, 0, 0, 23498203444,
  27742839092, 31769370932, 36332773684, 0, 0, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 41373877622, 43541436534, 0, 0,
  0, 0, 0, 0, 0, 36945605719, 41373877607, 43506751879, 0,
  0, 0, 0, 0, 0, 0, 0, 41373877624, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751369, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1704608545, 0,
  0, 0, 2844218417, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2719171958
]⟩

private def group26_seed51 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18318171324967, group26_pathWords51, 3, [0, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group26_pathWords51.checked 18318171324967 = true from checked_of_cells (cells := group26_pathCells51) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group26_pathCells52 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w2004, none, none, some w152, none, none, none,
  some w26, some w2, some w769, some w2003, some w6552, some w6202, some w151, some w50, none, none, none, some w30263,
  some w1010, none, some w6199, some w8696, some w6217, some w56, none, none, none, none, some w27, some w8673,
  some w30941, some w689, some w598, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, some w31808, some w1170,
  none, none, none, none, none, none, none, some w39, some w6211, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w7304, none, none, none, some w4348, some w292, some w6950, none,
  none, none, none, none, none, none, some w6465, some w15183, some w6160, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w268,
  some w113, none, none, none, none, none, none, none, none, none, some w337, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w23431, none, none, none,
  some w3260, some w14651, some w398, none, none, none, none, none, none, none, some w24043, some w1295,
  some w611, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w17488, some w2871, none, none, none, none, none, none, none,
  none, none, some w24590
]
private def group26_pathWords52 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 444685656865, 0, 0, 654820287265,
  0, 0, 0, 251665994770, 298089816850, 371390562610, 444685656850, 508226535730, 581525193010,
  654820287250, 728121033010, 0, 0, 0, 320334168355, 371390562595, 0, 508226535715,
  581525192995, 662589374755, 728121032995, 0, 0, 0, 0, 371390558740, 444548229460,
  508307776420, 581525189140, 662265427540, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 641194924150, 700637878390, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 653140837735, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 15642032146, 0, 0, 0, 32368796434,
  36344996626, 41411835922, 0, 0, 0, 0, 0, 0, 0,
  31764158483, 36345324563, 41411835923, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 977639442, 0, 0, 0,
  1985258258, 2304025362, 2557891602, 0, 0, 0, 0, 0, 0,
  0, 1985586195, 2271559971, 2557891603, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2168079719, 2586920295, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2504667672
]⟩

private def group26_seed52 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18455611851279, group26_pathWords52, 2, [1, 2, 6, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group26_pathWords52.checked 18455611851279 = true from checked_of_cells (cells := group26_pathCells52) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group26_pathCells53 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, some w1713, some w2004, none, some w9450, some w152, none, none, none,
  some w26, some w2, some w1712, some w2003, none, some w9449, some w151, some w50, none, none, none, some w25,
  some w4019, some w5326, none, some w15634, some w541, some w56, none, none, none, none, some w27, none,
  none, some w689, none, none, none, none, none, none, none, some w31, none, none,
  none, some w825, none, none, none, none, none, none, some w34, none, none, some w1170,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w7015, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w209, some w14, some w3396, some w4349, some w290,
  some w3850, none, none, none, none, some w51, some w15, some w3395, some w4348, some w292, some w124, some w88,
  none, none, none, some w158, some w111, some w7330, some w7890, some w957, some w123, some w93, none, none,
  none, none, some w563, some w82, some w1332, some w5554, none, none, none, none, none, none,
  none, some w675, some w86, none, none, some w5855, none, none, none, none, none, none,
  some w725, some w90, none, some w1770, none, none, none, none, none, none, none, some w781,
  some w113, some w8602, none, none, none, none, none, none, none, none, some w768, some w114,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w17553
]
private def group26_pathWords53 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 371390194465, 444685656865, 0, 581524824865, 654820287265,
  0, 0, 0, 251665994770, 298089816850, 371390194450, 444685656850, 0, 581524824850,
  654820287250, 728121033010, 0, 0, 0, 298089816595, 371390194195, 444685656595, 0,
  581524824595, 654820286995, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 581525189140, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 700638136165, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 700637878390, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 700638123640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630613537, 23211909921, 27792810785, 32368796449, 36344996641,
  40926267937, 0, 0, 0, 0, 18630613554, 23211909906, 27792810770, 32368796434,
  36344996626, 40926265650, 45507564562, 0, 0, 0, 18630613539, 23211909651, 27792810515,
  32368796179, 36344996371, 40926265635, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 31769375252, 36345324052, 0, 0, 0, 0, 0, 0,
  0, 27793170757, 32373940549, 0, 0, 43508139877, 0, 0, 0,
  0, 0, 0, 32373871702, 36946711638, 0, 43789883510, 0, 0,
  0, 0, 0, 0, 0, 36945610087, 41391572327, 43789882727, 0,
  0, 0, 0, 0, 0, 0, 0, 41373947512, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507869577, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2304025107
]⟩

private def group26_seed53 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18595196191247, group26_pathWords53, 3, [2, 7]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group26_pathWords53.checked 18595196191247 = true from checked_of_cells (cells := group26_pathCells53) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group26_pathCells54 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w592, some w2004, none, some w6204, some w152, some w13, none, none,
  none, some w2, some w591, some w2003, none, some w6203, some w151, some w12, none, none, none, some w25,
  some w4019, some w5326, none, some w15634, some w541, none, none, none, none, none, some w77, none,
  none, some w1092, none, none, none, none, none, none, none, some w66, none, none,
  none, some w1151, none, none, none, none, none, none, some w74, none, none, some w1304,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, some w8739, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w209, some w1156, some w1025, some w9255, some w7911,
  some w80, some w449, none, none, some w183, some w51, some w1174, some w1043, some w9254, some w8537, some w85, some w204,
  none, none, none, some w158, some w111, some w7330, some w7890, some w957, some w2079, none, none, none,
  none, none, some w264, some w168, some w1791, some w2600, none, none, none, none, none, none,
  none, some w308, some w169, none, none, some w3683, none, none, none, none, none, none,
  some w336, some w174, none, some w2818, none, none, none, none, none, none, none, some w385,
  some w167, some w15364, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w5205, none, none,
  none, some w1021, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w14636
]
private def group26_pathWords54 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 371390563105, 444685656865, 0, 581525193505, 654820287265,
  728121033505, 0, 0, 0, 298089816850, 371390563090, 444685656850, 0, 581525193490,
  654820287250, 728121033490, 0, 0, 0, 298089816595, 371390194195, 444685656595, 0,
  581524824595, 654820286995, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 581525184820, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 696108287845, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 696108030070, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 696108275320, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613537, 23211885345, 27792851745, 31769379617, 36345299745,
  40926266145, 45507564593, 0, 0, 14049315234, 18630613554, 23211885330, 27792851730, 31769379602,
  36345299730, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 27792810515,
  32368796179, 36344996371, 40926267939, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 31769370932, 36345324084, 0, 0, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 0, 0, 43541694309, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 0, 43506767990, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 43506767207, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1164413346, 0, 0,
  0, 2271560466, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271582772
]⟩

private def group26_seed54 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18595196191271, group26_pathWords54, 3, [1, 3, 7]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group26_pathWords54.checked 18595196191271 = true from checked_of_cells (cells := group26_pathCells54) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group26_pathCells55 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, some w2089, none, some w152, none, none, none,
  some w26, some w2, some w769, some w5610, some w2088, some w31441, some w151, some w50, none, none, none, some w6973,
  some w1010, some w5889, none, some w31440, none, some w56, none, none, none, none, some w27, some w344,
  some w31108, some w5898, some w8061, none, none, none, none, none, none, some w31, none, some w846,
  none, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w1017, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w436, some w6892, some w15, none, none, some w292, none, none,
  none, none, none, some w5801, some w1598, none, none, some w27804, none, none, none, none,
  none, none, some w201, none, none, some w1272, none, none, none, none, none, none,
  none, none, none, some w5015, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w3805, some w2109, some w14525, none,
  none, some w2243, none, none, none, none, none, some w23611, some w17329, none, none, some w24314,
  none, none, none, none, none, none, some w7256, none, none, some w24312, none, none,
  none, none, none, none, none, none, none, some w24313
]
private def group26_pathWords55 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 517918204705, 0, 654820287265,
  0, 0, 0, 251665994770, 298089816850, 371390562610, 444690878770, 517918204690, 581592961330,
  654820287250, 728121033010, 0, 0, 0, 320385470755, 371390562595, 444690878755, 0,
  581592961315, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690800980,
  517917975460, 581592883540, 654820058020, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 581592883525, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700637866375, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 15729124626, 20024091922, 23211909906, 0, 0,
  36344996626, 0, 0, 0, 0, 0, 20024091923, 23211910163, 0,
  0, 36349560083, 0, 0, 0, 0, 0, 0, 23211909908,
  0, 0, 36349555220, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 36349555221, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 982930450, 1164550930, 1452949810, 0,
  0, 2271847186, 0, 0, 0, 0, 0, 1251365155, 1452949795,
  0, 0, 2271847443, 0, 0, 0, 0, 0, 0,
  1452945940, 0, 0, 2271847188, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2271847189
]⟩

private def group26_seed55 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18459904721487, group26_pathWords55, 2, [1, 2, 3, 4, 7]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group26_pathWords55.checked 18459904721487 = true from checked_of_cells (cells := group26_pathCells55) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group26_pathCells56 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w1235, some w592, some w1262, some w31112, some w10428, some w9474, some w13, none, none,
  none, some w1234, some w591, some w1261, none, some w10427, none, some w12, none, none, none, some w25,
  none, none, some w4641, none, some w541, none, none, none, none, none, some w77, some w490,
  some w31111, some w3193, some w6570, none, none, none, none, none, none, some w66, none, some w416,
  none, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, some w799, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w942, none, some w209, some w1282, none, none, some w7367,
  none, none, none, none, none, some w2249, some w5525, none, none, some w7366, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w264, none, none, some w1520, none, none, none, none, none, none,
  none, none, none, some w4792, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w6832, none, some w23613,
  some w11077, none, none, some w250, none, none, none, none, none, some w17282, some w17330, none,
  none, some w1021, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w4965, none, none, some w7266, none, none,
  none, none, none, none, none, none, none, some w14640
]
private def group26_pathWords56 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 320385471265, 371390563105, 444690879265, 517918116385, 581592961825, 654820198945,
  728121033505, 0, 0, 0, 320385471250, 371390563090, 444690879250, 0, 581592961810,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 517918204435,
  0, 654820286995, 0, 0, 0, 0, 0, 371390554420, 444690731860,
  517918102180, 581592814420, 654820184740, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 581592814405, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 696108018055, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157361, 0, 18630613537, 23211909681, 0, 0, 36349559585,
  0, 0, 0, 0, 0, 20024091954, 23211910194, 0, 0,
  36349559570, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211909684,
  0, 0, 36349550900, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 36349550901, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 714495025, 0, 1251365665, 1452950305, 0, 0,
  2271560481, 0, 0, 0, 0, 0, 1251365650, 1452950290, 0,
  0, 2271560466, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1452941620, 0, 0, 2271846964, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2271846965
]⟩

private def group26_seed56 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18322465768231, group26_pathWords56, 2, [0, 1, 3, 4, 7]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group26_pathWords56.checked 18322465768231 = true from checked_of_cells (cells := group26_pathCells56) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group26_pathCells57 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, some w2089, none, some w152, none, none, none,
  some w26, some w2, some w769, none, some w2088, none, some w151, some w50, none, none, none, none,
  some w1010, none, some w5893, none, none, some w56, none, none, none, none, some w27, none,
  some w401, none, none, none, none, none, none, none, none, some w31, some w31101, some w846,
  some w7485, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w1017, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w14, none, some w18490, some w290,
  some w2985, none, none, none, none, some w7853, some w15, some w2076, some w6472, some w292, some w124, some w88,
  none, none, none, some w6891, some w1598, some w2288, some w6127, some w27802, some w123, some w93, none, none,
  none, none, some w201, some w82, some w2291, some w1272, some w13107, none, none, none, none, none,
  none, some w239, some w1402, some w2978, some w10275, none, none, none, none, none, none, none,
  some w232, some w90, none, none, none, none, none, none, none, none, none, some w268,
  some w113, some w3548, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w24063, some w1686, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2527
]
private def group26_pathWords57 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 517918204705, 0, 654820287265,
  0, 0, 0, 251665994770, 298089816850, 371390562610, 0, 517918204690, 0,
  654820287250, 728121033010, 0, 0, 0, 0, 371390562595, 0, 517984313635,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517983049300, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 517913852485, 581592883525, 654815935045, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700637866375, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211909921, 0, 32369887793, 36344996641,
  40926267953, 0, 0, 0, 0, 20024090930, 23211909906, 27793178930, 32374019602,
  36344996626, 40926265650, 45507564562, 0, 0, 0, 20024090915, 23211910163, 27793178915,
  32374019603, 36349559075, 40926265635, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 32373937748, 36349555220, 40925995940, 0, 0, 0, 0, 0,
  0, 27793174853, 31837069637, 36349555013, 40926001733, 0, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 43776305543, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 1989816645, 2309169477, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309169511
]⟩

private def group26_seed57 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18459904722447, group26_pathWords57, 3, [4, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group26_pathWords57.checked 18459904722447 = true from checked_of_cells (cells := group26_pathCells57) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group26_pathCells58 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w697, some w592, none, some w2361, none, some w2615, some w13, none, none,
  none, none, some w591, none, some w2360, none, none, some w12, none, none, none, some w25,
  none, none, some w4641, none, some w541, none, none, none, none, none, some w77, none,
  some w265, none, none, none, none, none, none, none, none, some w66, some w31104, some w416,
  some w4860, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, some w799, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2881, some w1282, some w1142, some w902, some w7367,
  some w80, some w449, none, none, some w183, some w2880, some w5525, some w1128, some w917, some w7366, some w85, some w204,
  none, none, none, some w158, some w111, none, some w11378, some w957, some w2079, none, none, none,
  none, none, some w264, some w168, some w1374, some w1520, some w8576, none, none, none, none, none,
  none, some w308, some w1480, some w2755, some w9345, none, none, none, none, none, none, none,
  some w336, some w174, none, none, none, none, none, none, none, none, none, some w385,
  some w167, some w2763, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w11105, some w2111, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w4973
]
private def group26_pathWords58 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816625, 371390563105, 0, 517984314145, 0, 654820287025,
  728121033505, 0, 0, 0, 0, 371390563090, 0, 517984314130, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 517918204435,
  0, 654820286995, 0, 0, 0, 0, 0, 371390554420, 0,
  517981943380, 0, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 517915880005, 581592814405, 654817962565, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 696108018055, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 20024091425, 23211909681, 27793179425, 32369885985, 36349559585,
  40926266145, 45507564593, 0, 0, 14049315234, 20024091410, 23211910194, 27793179410, 32369885970,
  36349559570, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 0,
  32369887779, 36344996371, 40926267939, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 32373880404, 36349550900, 40926122660, 0, 0, 0, 0, 0,
  0, 27793171269, 31837000517, 36349551429, 40926128709, 0, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 43541424519, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 1989813061, 2309100357, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309100391
]⟩

private def group26_seed58 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18322465772071, group26_pathWords58, 3, [4, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group26_pathWords58.checked 18322465772071 = true from checked_of_cells (cells := group26_pathCells58) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group26_pathCells59 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w697, some w592, none, some w11697, none, some w2615, some w13, none, none,
  none, none, some w591, none, none, none, none, some w12, none, none, none, some w25,
  some w744, none, some w4641, none, some w541, none, none, none, none, none, some w77, none,
  none, none, none, none, none, none, none, none, none, some w66, some w1405, some w416,
  none, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, some w799, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w2071, some w2439, some w209, some w7312, some w1142, some w902, some w7367,
  some w80, some w1275, none, none, some w183, none, some w5525, some w1128, some w917, some w7366, some w85, some w1349,
  none, none, none, some w1463, some w111, none, some w27370, some w957, some w7398, none, none, none,
  none, none, some w264, some w168, none, some w1520, none, none, none, none, none, none,
  none, some w308, some w1480, some w2755, none, none, none, none, none, none, none, none,
  some w1847, some w174, none, none, none, none, none, none, none, none, none, some w1979,
  some w167, some w8592, none, none, none, none, none, none, none, none, some w2171, some w161,
  none, none, none, none, none, none, none, none, none, some w2396, none, none,
  none, none, none, none, none, none, none, none, none, none, some w11041, none,
  some w11077, none, some w9126, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w14514, none, some w14583, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w11105
]
private def group26_pathWords59 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816625, 371390563105, 0, 517918204465, 0, 654820287025,
  728121033505, 0, 0, 0, 0, 371390563090, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 362514326035, 0, 517918204435,
  0, 654820286995, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 517981942885, 581592814405, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 696108018055, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157105, 14067210785, 18630613537, 22657145377, 27793179425, 32369885985, 36349559585,
  40926266145, 45507560225, 0, 0, 14049315234, 0, 23211910194, 27793179410, 32369885970,
  36349559570, 40926266130, 45507560210, 0, 0, 0, 18916942355, 23211909651, 0,
  32369844755, 36344996371, 40926224915, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 0, 36349550900, 0, 0, 0, 0, 0, 0,
  0, 27793171269, 31837000517, 36349551429, 0, 0, 0, 0, 0,
  0, 0, 0, 32373871430, 36945605718, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945605735, 41373877607, 43506755975, 0,
  0, 0, 0, 0, 0, 0, 0, 41373877880, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506755465, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 878090785, 0, 1452950305, 0, 2023113505,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1416208915,
  0, 1985258003, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 1989813061
]⟩

private def group26_seed59 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18322465776167, group26_pathWords59, 3, [0, 2, 4, 6]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group26_pathWords59.checked 18322465776167 = true from checked_of_cells (cells := group26_pathCells59) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group26_pathCells60 : List (Option (WordWitness 10)) := [
  none, some w30109, some w30152, some w3, none, some w1927, some w2089, some w1752, some w152, some w19900, none, none,
  none, some w2, none, some w1926, some w2088, some w1751, some w151, some w19899, none, none, none, some w25,
  none, none, some w4641, none, some w541, none, none, none, none, none, some w30448, none,
  none, some w426, none, some w4863, none, none, none, none, none, some w30779, none, some w31555,
  none, none, none, none, none, none, none, none, none, none, some w5626, none,
  none, none, none, none, none, none, none, some w31554, none, none, none, none,
  none, none, none, none, none, none, some w31816, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2208, some w26431, some w18288, some w15118, some w290,
  some w3167, some w29463, none, none, some w26004, some w2246, some w26430, some w7323, some w10188, some w292, some w3290, some w19140,
  none, none, none, some w158, some w111, none, some w11378, some w957, some w2079, none, none, none,
  none, none, some w26504, some w26983, some w7880, some w1522, some w1226, some w7411, none, none, none, none,
  none, some w26988, none, some w27996, some w28412, some w6953, none, none, none, none, none, none,
  none, some w27666, some w8574, none, none, none, none, none, none, none, none, some w27989,
  some w28404, none, none, none, none, none, none, none, none, none, some w28405, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w23614, none, none,
  none, some w2243, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w6063
]
private def group26_pathWords60 : PathTable 10 := ⟨#[
  0, 181553170225, 238528317985, 298089816865, 0, 435043201825, 517918204705, 591167648545, 654820287265,
  705827468065, 0, 0, 0, 298089816850, 0, 435043201810, 517918204690, 591167648530,
  654820287250, 705827468050, 0, 0, 0, 298089816595, 0, 0, 517918204435,
  0, 654820286995, 0, 0, 0, 0, 0, 371924865700, 0,
  0, 591129704020, 0, 696111371860, 0, 0, 0, 0, 0,
  453239712325, 0, 590141794885, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 654765630550, 0, 0, 0, 0,
  0, 0, 0, 0, 590109876535, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 645665002360, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18632700705, 22726210337, 27190200113, 32369887777, 36344996641,
  41411834657, 44114216753, 0, 0, 14908019874, 18632700690, 22726210322, 27190200114, 32369887794,
  36344996626, 41411834642, 44114216754, 0, 0, 0, 18630613539, 23211909651, 0,
  32369887779, 36344996371, 40926267939, 0, 0, 0, 0, 0, 23245304484,
  28327482020, 30889645652, 36945753684, 41373890132, 43544778324, 0, 0, 0, 0,
  0, 28327488069, 0, 36883868229, 40385980997, 43506960741, 0, 0, 0,
  0, 0, 0, 0, 36290339926, 40922948694, 0, 0, 0,
  0, 0, 0, 0, 0, 36881867319, 40354062647, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 40354063224, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1251373842, 0, 0,
  0, 2271847186, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2309191252
]⟩

private def group26_seed60 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18597343805959, group26_pathWords60, 3, [1, 3, 7]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group26_pathWords60.checked 18597343805959 = true from checked_of_cells (cells := group26_pathCells60) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group26_pathCells61 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w697, some w592, some w7446, some w11697, some w15630, some w2615, some w13, none, none,
  none, none, some w591, none, none, none, none, some w12, none, none, none, some w25,
  some w19430, some w322, some w4641, some w1732, some w541, none, none, none, none, none, some w77, none,
  none, none, none, none, none, none, none, none, none, some w66, none, some w416,
  none, some w5911, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, some w799, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w209, some w8481, some w1142, some w902, some w7367,
  some w80, some w449, none, none, some w183, none, some w8480, some w1128, some w917, some w7366, some w85, some w204,
  none, none, none, some w158, some w9217, some w18381, some w9248, some w957, some w2079, none, none, none,
  none, none, some w264, some w168, none, some w1520, none, none, none, none, none, none,
  none, some w308, some w1480, some w2755, some w2299, some w15371, none, none, none, none, none, none,
  some w336, some w174, none, some w11544, none, none, none, none, none, none, none, some w385,
  some w167, some w2763, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w12494, none, none, some w6853,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2111
]
private def group26_pathWords61 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816625, 371390563105, 434991899185, 517918204465, 580985135665, 654820287025,
  728121033505, 0, 0, 0, 0, 371390563090, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 371924967955, 434991899155, 517918204435,
  580985135635, 654820286995, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 581592814405, 0, 696108157285, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 696108018055, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613537, 23245308705, 27793179425, 32369885985, 36349559585,
  40926266145, 45507564593, 0, 0, 14049315234, 0, 23245308690, 27793179410, 32369885970,
  36349559570, 40926266130, 45507564594, 0, 0, 0, 18630613539, 22672941587, 28327584275,
  31229321747, 36344996371, 40926267939, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 0, 36349550900, 0, 0, 0, 0, 0, 0,
  0, 27793171269, 31837000517, 36349551429, 41373878117, 43541563749, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 0, 43506759830, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 43541424519, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1450484243,
  0, 0, 2271846931, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309100357
]⟩

private def group26_seed61 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18322466030119, group26_pathWords61, 3, [2, 4, 7]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group26_pathWords61.checked 18322466030119 = true from checked_of_cells (cells := group26_pathCells61) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group26_pathCells62 : List (Option (WordWitness 10)) := [
  none, some w24, some w3698, some w469, some w19439, none, some w19573, none, some w152, some w13, none, none,
  none, some w468, some w19438, none, some w19572, none, some w151, some w12, none, none, none, some w1436,
  none, none, some w4641, none, some w541, none, none, none, none, none, some w1630, none,
  some w1634, none, none, none, none, none, none, none, none, some w66, none, some w416,
  none, none, none, none, none, none, none, none, some w74, none, some w812, none,
  none, none, none, none, none, none, none, some w81, none, some w3092, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w2468, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w11279, some w2385, some w5807, some w902, some w18569,
  some w80, some w449, none, none, some w11250, some w3523, some w2384, some w5806, some w917, some w18568, some w85, some w204,
  none, none, none, some w10120, some w7861, some w5810, some w7888, some w957, some w2079, none, none, none,
  none, none, some w12840, some w1571, some w12930, some w11400, none, none, none, none, none, none,
  none, some w308, some w1480, some w2755, none, none, none, none, none, none, none, none,
  some w336, some w174, some w3287, some w1793, none, none, none, none, none, none, none, some w385,
  some w167, some w19053, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w13163, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w2109, none, none,
  some w11107, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w3512
]
private def group26_pathWords62 : PathTable 10 := ⟨#[
  0, 182946518065, 224822467105, 298624590625, 379946943265, 0, 516849025825, 0, 654820287265,
  728121033505, 0, 0, 0, 298624590610, 379946943250, 0, 516849025810, 0,
  654820287250, 728121033490, 0, 0, 0, 298624590355, 0, 0, 517918204435,
  0, 654820286995, 0, 0, 0, 0, 0, 379946934580, 0,
  516849017140, 0, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 581592814405, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 661982042230, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 696108026215, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108025705,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18664036897, 23746683681, 27256308513, 32369885985, 35812688673,
  40926266145, 45507564593, 0, 0, 14051404194, 18664036914, 23746683666, 27256308498, 32369885970,
  35812688658, 40926266130, 45507564594, 0, 0, 0, 18664036899, 23746683411, 27788616211,
  32303063571, 36344996371, 40926267939, 0, 0, 0, 0, 0, 23746683444,
  27256299828, 32303063604, 35812679988, 0, 0, 0, 0, 0, 0,
  0, 27793171269, 31837000517, 36349551429, 0, 0, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 41376045174, 43506751606, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 43541432679, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541432169, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1164550930, 0, 0,
  1989821202, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1989812532
]⟩

private def group26_seed62 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18597377229351, group26_pathWords62, 3, [1, 3, 6]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group26_pathWords62.checked 18597377229351 = true from checked_of_cells (cells := group26_pathCells62) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group26_pathCells63 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w697, some w592, none, some w11697, none, some w2615, some w13, none, none,
  none, none, some w591, none, none, none, none, some w12, none, none, none, some w25,
  none, none, some w4641, none, some w541, none, none, none, none, none, some w77, none,
  none, none, none, none, none, none, none, none, none, some w66, some w6990, some w416,
  none, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, some w1716, some w799, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1844, some w2116, some w209, some w7860, some w1142, some w902, some w7367,
  some w80, some w1334, none, none, some w183, none, some w7316, some w1128, some w917, some w7366, some w85, some w1358,
  none, none, none, some w1431, some w111, none, some w7350, some w957, some w7396, none, none, none,
  none, none, some w1968, some w168, some w8512, some w1520, none, none, none, none, none, none,
  none, some w2332, some w1480, some w10203, none, none, none, none, none, none, none, none,
  some w336, some w174, none, none, none, none, none, none, none, none, none, some w385,
  some w167, some w2548, none, none, none, none, none, none, none, none, some w1904, some w161,
  none, none, none, none, none, none, none, none, none, some w1998, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1499, none, some w2430, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2434
]
private def group26_pathWords63 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816625, 371390563105, 0, 517918204465, 0, 654820287025,
  728121033505, 0, 0, 0, 0, 371390563090, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 517918204435,
  0, 654820286995, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 517168304965, 581592814405, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 661982041735, 696108018055, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434087473, 14049384993, 18630613537, 23229776673, 27793179425, 32369885985, 36349559585,
  40926266145, 45506446113, 0, 0, 14049315234, 0, 23229776658, 27793179410, 32369885970,
  36349559570, 40926266130, 45506446098, 0, 0, 0, 18631729683, 23211909651, 0,
  32318464531, 36344996371, 40908399123, 0, 0, 0, 0, 0, 23229767988,
  27793170740, 32323019060, 36349550900, 0, 0, 0, 0, 0, 0,
  0, 28078904133, 31837000517, 36131967813, 0, 0, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 43506751111, 0,
  0, 0, 0, 0, 0, 0, 0, 41373877608, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751113, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2019902241,
  0, 2556773153, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586002791
]⟩

private def group26_seed63 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18322532876839, group26_pathWords63, 3, [0, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group26_pathWords63.checked 18322532876839 = true from checked_of_cells (cells := group26_pathCells63) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

def batch74 : Array (CliqueBoxSeed 10 3 7 8 (by decide)) :=
  #[group26_seed0, group26_seed1, group26_seed2, group26_seed3, group26_seed4, group26_seed5, group26_seed6, group26_seed7, group26_seed8, group26_seed9, group26_seed10, group26_seed11, group26_seed12, group26_seed13, group26_seed14, group26_seed15, group26_seed16, group26_seed17, group26_seed18, group26_seed19, group26_seed20, group26_seed21, group26_seed22, group26_seed23, group26_seed24, group26_seed25, group26_seed26, group26_seed27, group26_seed28, group26_seed29, group26_seed30, group26_seed31, group26_seed32, group26_seed33, group26_seed34, group26_seed35, group26_seed36, group26_seed37, group26_seed38, group26_seed39, group26_seed40, group26_seed41, group26_seed42, group26_seed43, group26_seed44, group26_seed45, group26_seed46, group26_seed47, group26_seed48, group26_seed49, group26_seed50, group26_seed51, group26_seed52, group26_seed53, group26_seed54, group26_seed55, group26_seed56, group26_seed57, group26_seed58, group26_seed59, group26_seed60, group26_seed61, group26_seed62, group26_seed63]

end RamseyC11.CliqueProfiles.Ear3Length8
end
