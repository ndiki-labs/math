module
import all RamseyC11.EightEdgeEars.Part01
import all RamseyC11.CliqueEarChecking

import all RamseyC11.EightEdgeEars.Part02Segment005


section
namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 8192
set_option maxHeartbeats 0

open ExactPathReplay TrianglePathBank

private def group11_pathCells0 : List (Option (WordWitness 10)) := [
  none, some w3075, some w166, some w3, none, none, some w132, none, none, some w2469, none, none,
  some w26, some w2, some w13300, none, some w131, some w2999, some w228, some w579, none, none, none, some w25,
  some w19411, none, some w921, some w2837, some w227, some w56, none, none, none, none, some w27, none,
  none, none, none, some w419, none, none, none, none, none, some w31, none, none,
  some w650, some w3576, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w5366, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w1309, some w130, some w116, some w14, some w245, some w1108, none,
  none, some w2765, none, none, some w613, some w121, some w15, some w258, some w1157, some w913, some w124, some w88,
  none, none, none, some w158, some w111, some w1373, some w2020, some w881, some w123, some w93, none, none,
  none, none, some w656, some w82, none, none, none, some w1036, none, none, none, none,
  none, some w773, some w86, none, some w6936, some w1542, none, none, none, none, none, none,
  some w832, some w90, some w1873, some w7410, none, none, none, none, none, none, none, some w870,
  some w113, some w795, none, none, none, none, none, none, none, none, some w972, some w114,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w14582, none, none, some w2664, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w936
]
private def group11_pathWords0 : PathTable 10 := ⟨#[
  0, 181353801025, 217592587585, 298089816865, 0, 0, 508224447265, 0, 0,
  696749876545, 0, 0, 251665994770, 298089816850, 371384727970, 0, 508224447250, 581519358370,
  654820250530, 702637560850, 0, 0, 0, 298089816595, 371384724115, 0, 508224446995,
  581519354515, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 696113460820, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 662265169765, 726689679205, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 696113448295, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9555109185, 15729124673, 18630611745, 23211909921, 27188110113, 31764026145, 0,
  0, 43914847553, 0, 0, 15442793490, 18630611730, 23211909906, 27188110098, 31764026130,
  36344959906, 40926265650, 45507564562, 0, 0, 0, 18630613539, 23211909651, 27188109843,
  31764027939, 36344959651, 40926265635, 45507564563, 0, 0, 0, 0, 23211880980,
  27793175060, 0, 0, 0, 43546867284, 0, 0, 0, 0,
  0, 27792712005, 32373940549, 0, 39494911845, 43789879141, 0, 0, 0,
  0, 0, 0, 32366531670, 36946711638, 41391573110, 43507090518, 0, 0,
  0, 0, 0, 0, 0, 36828169575, 41391572327, 45418104167, 0,
  0, 0, 0, 0, 0, 0, 0, 39494899320, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507869577, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1985251633,
  0, 0, 2844222785, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2736866663
]⟩

private def group11_seed0 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18040088445455, group11_pathWords0, 3, [0, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group11_pathWords0.checked 18040088445455 = true from checked_of_cells (cells := group11_pathCells0) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells1 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w13302, none, some w132, some w1592, some w614, some w117, none, none,
  none, some w2, none, none, some w131, none, none, none, none, none, none, some w25,
  none, none, some w921, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w419, none, none, none, none, none, some w4, none, none,
  some w196, some w1425, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w5366, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w245, some w1108, some w1375,
  some w79, some w41, none, none, some w17, some w121, some w15, some w258, some w1157, none, none, some w456,
  none, none, none, some w158, some w111, some w1373, some w2020, some w2170, some w16, some w92, none, none,
  none, none, some w156, some w22, none, none, none, some w1036, none, none, none, none,
  none, some w191, some w21, none, some w3065, some w734, none, none, none, none, none, none,
  some w222, some w23, some w882, some w7410, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w1106, none, none, none, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w9142
]
private def group11_pathWords1 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371384822065, 0, 508224447265, 581519452465, 654820256305,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 0, 508224446995,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 696113460820, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 726673950565, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 696113448295, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27188110113, 31764026145, 36344965681,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 27188110098, 31764026130,
  0, 0, 43914847554, 0, 0, 0, 18630613539, 23211909651, 27188109843,
  31764027939, 36344965779, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 0, 0, 43546867284, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 0, 39479183205, 43774150501, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 41390590070, 43507090518, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450742561, 0, 0,
  0, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2468644709
]⟩

private def group11_seed1 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18040088445463, group11_pathWords1, 3, [0, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group11_pathWords1.checked 18040088445463 = true from checked_of_cells (cells := group11_pathCells1) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells2 : List (Option (WordWitness 10)) := [
  none, some w3075, some w166, some w3, none, none, none, none, none, some w2469, none, none,
  some w26, some w2, none, some w30714, none, some w2999, some w228, some w579, none, none, none, some w25,
  none, some w30713, none, some w2837, some w227, some w56, none, none, none, none, some w27, none,
  some w699, none, none, some w419, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, some w813, some w5919,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w613, none, none, none, none, some w913, some w124, some w88,
  none, none, none, none, none, none, none, some w881, some w123, some w93, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w972, some w114,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w3644, none, none, none,
  none, some w894, some w398, some w6873, none, none, none, none, none, none, none, some w1295,
  some w611, some w5511, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w12628, some w14808, none, none, none, none, none, none, none, none,
  none, some w1992
]
private def group11_pathWords2 : PathTable 10 := ⟨#[
  0, 181353801025, 217592587585, 298089816865, 0, 0, 0, 0, 0,
  696749876545, 0, 0, 251665994770, 298089816850, 0, 444617275810, 0, 581519358370,
  654820250530, 702637560850, 0, 0, 0, 298089816595, 0, 444617271955, 0,
  581519354515, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  508292641300, 0, 0, 696113460820, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662265157750, 726689667190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 15442793490, 0, 0, 0, 0,
  36344959906, 40926265650, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 36344959651, 40926265635, 45507564563, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 39494899320, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507869577, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 983061522, 0, 0, 0,
  0, 2271559986, 2557891602, 2744669202, 0, 0, 0, 0, 0,
  0, 0, 2271559971, 2557891603, 2844082467, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586973272,
  2838631512, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736866697
]⟩

private def group11_seed2 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18040105222671, group11_pathWords2, 2, [1, 2, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group11_pathWords2.checked 18040105222671 = true from checked_of_cells (cells := group11_pathCells2) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells3 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w19495, none, some w1592, some w614, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w25,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w112, none, none, some w419, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w129, some w1094,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w9233, some w275, some w1375,
  some w79, some w41, none, none, some w17, some w121, some w15, none, some w289, none, none, some w456,
  none, none, none, some w158, some w111, some w18340, some w1158, some w2170, some w16, some w92, none, none,
  none, none, some w156, some w406, some w1705, none, none, some w1036, none, none, none, none,
  none, some w191, some w21, none, none, some w1110, none, none, none, none, none, none,
  some w222, some w23, some w2894, some w1069, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w751, some w193, some w4977, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w3811, some w5508, none, none, none, none, none, none, none, none,
  none, some w1107
]
private def group11_pathWords3 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444617369905, 0, 581519452465, 654820256305,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  508292641060, 0, 0, 696113460820, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 726673938550, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27788585521, 31768290081, 36344965681,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 0, 31768290066,
  0, 0, 43914847554, 0, 0, 0, 18630613539, 23211909651, 27788585619,
  31768289811, 36344965779, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27256303908, 31768260900, 0, 0, 43546867284, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 0, 0, 43507091301, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 39479171190, 43774138486, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2271560241, 2557891617, 2744669217, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586911832,
  2838570072, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735883657
]⟩

private def group11_seed3 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18040105222679, group11_pathWords3, 3, [0, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group11_pathWords3.checked 18040105222679 = true from checked_of_cells (cells := group11_pathCells3) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells4 : List (Option (WordWitness 10)) := [
  none, none, some w166, some w697, none, none, none, none, none, some w2469, none, none,
  some w5600, none, none, none, some w31043, some w2999, none, some w50, none, none, none, some w25,
  none, none, some w31042, some w2837, none, some w56, none, none, none, none, some w5058, none,
  none, none, none, some w419, none, none, none, none, none, some w4841, some w19560, none,
  none, none, none, none, none, none, none, none, some w4853, none, none, none,
  none, none, none, none, none, none, none, some w4856, some w19783, some w7508, none, none,
  none, none, none, none, none, none, some w5352, some w446, none, none, none, none,
  none, none, none, none, none, some w5629, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w613, none, none, none, some w7340, some w27614, none, some w88,
  none, none, none, none, none, none, some w6118, some w27613, none, some w93, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w870,
  none, some w795, none, none, none, none, none, none, none, none, none, some w11599,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w23424, none, none, none,
  some w24118, some w894, none, some w4324, none, none, none, none, none, none, some w6052, some w1295,
  none, some w7300, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w8418, none, some w14742, none, none, none, none, none, none,
  none, none, none, some w24973
]
private def group11_pathWords4 : PathTable 10 := ⟨#[
  0, 0, 217592587585, 298089816625, 0, 0, 0, 0, 0,
  696749876545, 0, 0, 211617810850, 0, 0, 0, 517094848930, 581519358370,
  0, 728121033010, 0, 0, 0, 298089816595, 0, 0, 517094845075,
  581519354515, 0, 728121032995, 0, 0, 0, 0, 371390554900, 0,
  0, 0, 0, 696113460820, 0, 0, 0, 0, 0,
  444690739525, 509115248965, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982065750, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591131657575, 662013499015, 726689666695, 0, 0,
  0, 0, 0, 0, 0, 0, 662013499000, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696611334025,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 15442793490, 0, 0, 0, 31763544482,
  36058511778, 0, 45507564562, 0, 0, 0, 0, 0, 0,
  31763540627, 36058507923, 0, 45507564563, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36828169575, 0, 45418104167, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 45418104168,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 965104658, 0, 0, 0,
  2019901746, 2271559986, 0, 2844152850, 0, 0, 0, 0, 0,
  0, 1988731411, 2271559971, 0, 2844152851, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2301707623, 0, 2721138023,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2721138024
]⟩

private def group11_seed4 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17765260870159, group11_pathWords4, 2, [1, 2, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group11_pathWords4.checked 17765260870159 = true from checked_of_cells (cells := group11_pathCells4) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells5 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w31047, some w1592, some w614, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w25,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w419, none, none, none, none, none, some w4, some w198, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, some w1594, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w3979, some w27619,
  some w79, some w41, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w348, some w1648,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w850, some w751, some w193, some w1918, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2244, some w2205, some w351, none, none, none, none, none, none,
  none, none, some w6065, some w2245, none, none, none, none, none, none, none, none,
  none, some w2164
]
private def group11_pathWords5 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 517094943025, 581519452465, 654820256305,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 696113460820, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 726673938055, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 31763638577, 36058605873,
  40926265905, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 45417121128,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1988731681,
  2271560241, 2557891617, 2844152865, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2301773159, 2467448167, 2735883623,
  0, 0, 0, 0, 0, 0, 0, 0, 2467448168,
  2735883624, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737067657
]⟩

private def group11_seed5 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18040138777111, group11_pathWords5, 2, [0, 6, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group11_pathWords5.checked 18040138777111 = true from checked_of_cells (cells := group11_pathCells5) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells6 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, some w70, none, none, none, none,
  some w26, some w2, some w3702, some w19501, none, some w69, some w228, some w50, none, none, none, some w25,
  some w3864, some w19500, none, some w255, some w227, some w56, none, none, none, none, some w27, some w344,
  none, some w10423, none, some w15716, none, none, none, none, none, some w31, none, none,
  none, some w825, none, none, none, none, none, none, some w34, none, none, some w8084,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w209, some w14, none, some w320, some w4592,
  none, none, none, none, some w436, some w12805, some w15, some w15039, some w328, some w903, some w124, some w88,
  none, none, none, some w26298, some w111, some w26887, some w1432, some w2542, some w123, some w93, none, none,
  none, none, some w563, some w82, some w895, some w27761, none, some w29025, none, none, none, none,
  none, some w400, some w86, none, none, some w5855, none, none, none, none, none, none,
  some w479, some w90, none, some w1770, none, none, none, none, none, none, none, some w662,
  some w113, some w29206, none, none, none, none, none, none, none, none, some w711, some w114,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w14502, none, some w8390, none, none,
  none, some w2166, none, none, none, none, none, some w5211, none, none, none, some w3521,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w24957
]
private def group11_pathWords6 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 581519909665, 0,
  0, 0, 0, 251665994770, 298089816850, 371390157730, 444684637090, 0, 581519909650,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 371390157475, 444684636835, 0,
  581519909395, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 444690800980,
  0, 581516339860, 0, 700638984340, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 700638136165, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 700638861430, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630613537, 23211909921, 0, 31764095777, 36344994337,
  0, 0, 0, 0, 15729124626, 19737760050, 23211909906, 27792789810, 31764095762,
  36344994354, 40926265650, 45507564562, 0, 0, 0, 19737760035, 23211909651, 27792789795,
  31764095507, 36344994339, 40926265635, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 32373940564, 36344769172, 0, 43508988052, 0, 0, 0, 0,
  0, 27793175061, 32373940549, 0, 0, 43508139877, 0, 0, 0,
  0, 0, 0, 32373940566, 36946711638, 0, 43789883510, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 41391572327, 43789928839, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1233610003, 0,
  1699324435, 0, 0, 0, 2844222739, 0, 0, 0, 0,
  0, 1737073172, 0, 0, 0, 2844222740, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2719258742
]⟩

private def group11_seed6 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18041145410127, group11_pathWords6, 3, [2, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group11_pathWords6.checked 18041145410127 = true from checked_of_cells (cells := group11_pathCells6) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells7 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w7443, some w100, none, some w70, some w614, some w2776, none, none,
  none, some w2, none, none, none, some w69, none, none, none, none, none, some w25,
  none, none, none, some w255, none, some w0, none, none, none, none, some w7, some w490,
  none, some w19640, none, some w67, none, none, none, none, none, some w4, none, none,
  none, some w178, none, none, none, none, none, none, some w5, none, none, some w19844,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w1665, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2804, some w14, some w3154, none, none,
  none, some w141, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w73, some w22, none, none, none, some w365, none, none, none, none,
  none, some w3394, none, none, none, some w1168, none, none, none, none, none, none,
  none, none, none, some w918, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w9975,
  some w3645, some w1917, none, none, none, some w2437, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w4308, some w472, none, none, none, some w10070,
  none, none, none, none, none, some w17381, none, none, none, some w25016, none, none,
  none, none, none, none, none, none, none, some w8451
]
private def group11_pathWords7 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390163505, 444690813985, 0, 581519909665, 654820256305,
  701530412065, 0, 0, 0, 298089816850, 0, 0, 0, 581519909650,
  0, 0, 0, 0, 0, 298089816595, 0, 0, 0,
  581519909395, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690731860,
  0, 581518305940, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 696109013110, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726958036600, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 19737760545, 23211909921, 27792790305, 0, 0,
  0, 45507564321, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 0, 45507564324, 0, 0, 0, 0,
  0, 27792777525, 0, 0, 0, 43793352549, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 43774154870, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1233610033, 1450742817, 1699324705, 0,
  0, 0, 2844222769, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450744356, 1737073444, 0, 0, 0, 2740353172, 0, 0, 0,
  0, 0, 1737048629, 0, 0, 0, 2722727781, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2839679830
]⟩

private def group11_seed7 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18041145410327, group11_pathWords7, 2, [0, 3, 4, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group11_pathWords7.checked 18041145410327 = true from checked_of_cells (cells := group11_pathCells7) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells8 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w937, some w30732, none, some w70, some w110, some w13, none, none,
  none, some w2, none, none, none, some w69, none, some w12, none, none, none, some w25,
  none, none, none, some w255, none, none, none, none, none, none, some w77, some w490,
  none, some w19640, none, some w32348, none, none, none, none, none, some w66, none, none,
  none, some w1151, none, none, none, none, none, none, some w74, none, none, some w19844,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2804, some w1156, some w3154, none, none,
  none, some w141, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w264, some w168, none, none, none, some w29069, none, none, none, none,
  none, some w752, none, none, none, some w3683, none, none, none, none, none, none,
  none, none, none, some w2818, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w9975,
  some w1786, some w5210, none, none, none, some w2437, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1724, some w1841, none, none, none, some w3139,
  none, none, none, none, none, some w5486, none, none, none, some w5504, none, none,
  none, none, none, none, none, none, none, some w24986
]
private def group11_pathWords8 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 371390167585, 444684646945, 0, 581519909665, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 581519909650,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  581519909395, 0, 0, 0, 0, 0, 0, 371390554420, 444690731860,
  0, 581518305940, 0, 696109136020, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 696108287845, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 696109013110, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 19737760545, 23211885345, 27792790305, 0, 0,
  0, 45507564321, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 0, 0, 0, 43542542484, 0, 0, 0, 0,
  0, 27793170741, 0, 0, 0, 43541694309, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 43506767990, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1233610033, 1450744353, 1737048865, 0,
  0, 0, 2844222769, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450744372, 1737073204, 0, 0, 0, 2844222772, 0, 0, 0,
  0, 0, 1737073205, 0, 0, 0, 2739504997, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2721355894
]⟩

private def group11_seed8 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18041145410343, group11_pathWords8, 2, [0, 3, 4, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group11_pathWords8.checked 18041145410343 = true from checked_of_cells (cells := group11_pathCells8) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells9 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, some w70, none, none, none, none,
  some w26, some w2, some w730, none, some w31091, some w69, some w228, some w50, none, none, none, some w25,
  some w1589, none, some w31090, some w255, some w227, some w56, none, none, none, none, some w27, none,
  some w401, none, none, none, none, none, none, none, none, some w31, none, some w19634,
  none, some w15717, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w10464, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w209, some w14, none, some w320, some w4592,
  none, none, none, none, none, some w1540, some w15, some w10156, some w328, some w15170, some w124, some w88,
  none, none, none, some w5518, some w111, some w9237, some w1432, some w27725, some w123, some w93, none, none,
  none, none, some w563, some w82, some w2890, some w1109, none, some w29212, none, none, none, none,
  none, some w675, some w86, some w27720, none, some w29028, none, none, none, none, none, none,
  some w725, some w90, none, some w1770, none, none, none, none, none, none, none, some w781,
  some w113, some w19045, none, none, none, none, none, none, none, none, some w768, some w114,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w17464, some w1295,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2527
]
private def group11_pathWords9 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 581519909665, 0,
  0, 0, 0, 251665994770, 298089816850, 361154255410, 0, 517884744610, 581519909650,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 361154255395, 0, 517884744355,
  581519909395, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517983049300, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 581451295045, 0, 700640102725, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700639955335, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630613537, 23211909921, 0, 31764095777, 36344994337,
  0, 0, 0, 0, 0, 17556871730, 23211909906, 27792774050, 31764095762,
  36340800050, 40926265650, 45507564562, 0, 0, 0, 17556871715, 23211909651, 27792773795,
  31764095507, 36340800035, 40926265635, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 32373872212, 36946712148, 0, 43790006420, 0, 0, 0, 0,
  0, 27793170757, 32373940549, 36340672837, 0, 43510106437, 0, 0, 0,
  0, 0, 0, 32373871702, 36946711638, 0, 43789883510, 0, 0,
  0, 0, 0, 0, 0, 36945610087, 41391572327, 43509959047, 0,
  0, 0, 0, 0, 0, 0, 0, 41373947512, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507869577, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2022987283, 2271559971, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309169511
]⟩

private def group11_seed9 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18041145411087, group11_pathWords9, 3, [2, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group11_pathWords9.checked 18041145411087 = true from checked_of_cells (cells := group11_pathCells9) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells10 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w937, none, some w4199, some w70, some w110, some w13, none, none,
  none, some w2, some w4396, none, some w3562, some w69, none, some w12, none, none, none, some w25,
  some w30361, none, some w3872, some w255, none, none, none, none, none, none, some w77, none,
  some w401, none, none, none, none, none, none, none, none, some w66, some w31088, some w19634,
  some w4652, some w3332, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, some w10464, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w25883, none, none, some w1156, none, some w320, none,
  none, some w449, none, none, none, none, some w1174, none, some w328, none, none, some w29300,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w169, none, none, some w5052, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w19045, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w23322, none, none,
  some w1786, none, some w3130, none, none, some w25155, none, none, none, none, some w23689, none,
  some w17463, none, none, some w12711, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w4542, none, none, some w25552, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w25553
]
private def group11_pathWords10 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 371390167585, 0, 517982078305, 581519909665, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 361760323090, 0, 517983196690, 581519909650,
  0, 728121033490, 0, 0, 0, 298089816595, 363335127715, 0, 517981955395,
  581519909395, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  517983049300, 0, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 517882913125, 581451295045, 654815961925, 728120763205, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 700639955335, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11329439585, 0, 0, 23211885345, 0, 31764095777, 0,
  0, 45507564593, 0, 0, 0, 0, 23211885330, 0, 31764095762,
  0, 0, 43832079890, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 32373871429, 0, 0, 45507547973, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 43509959047, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 598295905, 0, 0, 1450744353, 0, 1985231393,
  0, 0, 2739504993, 0, 0, 0, 0, 1419277842, 0,
  2022987282, 0, 0, 2839896370, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2023367493, 0, 0, 2839748965, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2839748967
]⟩

private def group11_seed10 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18041145411111, group11_pathWords10, 2, [0, 1, 4, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group11_pathWords10.checked 18041145411111 = true from checked_of_cells (cells := group11_pathCells10) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells11 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, some w10382, none, some w4198, some w70, none, none, none, none,
  some w26, some w2, some w3702, none, some w422, some w69, some w228, some w50, none, none, none, some w25,
  some w3077, none, some w2614, some w255, some w227, some w56, none, none, none, none, some w27, none,
  some w265, none, none, none, none, none, none, none, none, some w31, some w31085, some w1326,
  some w2700, some w374, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w2229, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, none, some w1597, none, some w1444, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w111, none, some w1432, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w86, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w17221, none,
  some w1786, none, some w17425, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w8387, none, some w24035, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w8401
]
private def group11_pathWords11 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 363335137825, 0, 517884754465, 581519909665, 0,
  0, 0, 0, 251665994770, 298089816850, 371390157730, 0, 517983327250, 581519909650,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 361090352995, 0, 517981947235,
  581519909395, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517981943380, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 517880324965, 581482752325, 654818550085, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 696110107015, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 0, 22708445985, 0, 32367797025, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 23211909651, 0,
  31764095507, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 32373940549, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 911514145, 0, 1450744353, 0, 1985255969,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1450742803,
  0, 1985255971, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 1983521093
]⟩

private def group11_seed11 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18041145414159, group11_pathWords11, 2, [0, 2, 4, 6]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group11_pathWords11.checked 18041145414159 = true from checked_of_cells (cells := group11_pathCells11) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells12 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, some w70, none, none, none, none,
  some w26, some w2, some w3702, some w845, none, some w69, some w228, some w50, none, none, none, some w25,
  some w3864, some w1527, none, some w255, some w227, some w56, none, none, none, none, some w27, none,
  none, some w311, none, none, none, none, none, none, none, some w31, none, none,
  none, some w825, none, none, none, none, none, none, some w34, some w15621, none, some w19868,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w13452, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w209, some w14, none, some w320, some w4592,
  none, none, none, none, some w14889, some w51, some w15, some w15008, some w328, some w13016, some w124, some w88,
  none, none, none, some w158, some w111, some w26742, some w1432, some w27950, some w123, some w93, none, none,
  none, none, some w563, some w82, none, some w2296, some w928, none, none, none, none, none,
  none, some w675, some w86, some w27641, none, some w29215, none, none, none, none, none, none,
  some w725, some w90, none, some w29031, none, none, none, none, none, none, none, some w781,
  some w113, none, none, none, none, none, none, none, none, none, some w768, some w114,
  none, none, none, none, none, none, none, none, none, some w15394, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w8390, none, some w24384,
  none, some w25567, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w9136, none, some w11235, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2529
]
private def group11_pathWords12 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 581519909665, 0,
  0, 0, 0, 251665994770, 298089816850, 371390157730, 434890119730, 0, 581519909650,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 371390157475, 434890119715, 0,
  581519909395, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 591147398740, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 700638136165, 0, 0, 0, 0,
  0, 0, 517983048790, 580142142550, 0, 700641219670, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 700641072280, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630613537, 23211909921, 0, 31764095777, 36344994337,
  0, 0, 0, 0, 15724799762, 18630613554, 23211909906, 27189080370, 31764095762,
  36848431410, 40926265650, 45507564562, 0, 0, 0, 18630613539, 23211909651, 27189080355,
  31764095507, 36848431395, 40926265635, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 0, 36945622612, 41391584852, 0, 0, 0, 0, 0,
  0, 27793170757, 32373940549, 36258883909, 0, 43790076229, 0, 0, 0,
  0, 0, 0, 32373871702, 36946711638, 0, 43511223382, 0, 0,
  0, 0, 0, 0, 0, 36945610087, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373947512, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43790067017, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1699324435, 0, 2303026963, 0, 2839897875, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309100630, 0, 2844202070, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2719241848
]⟩

private def group11_seed12 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18041145442831, group11_pathWords12, 3, [2, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group11_pathWords12.checked 18041145442831 = true from checked_of_cells (cells := group11_pathCells12) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells13 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w937, some w3182, none, some w70, some w110, some w13, none, none,
  none, some w2, none, some w1982, none, some w69, none, some w12, none, none, none, some w25,
  none, some w30582, none, some w255, none, none, none, none, none, none, some w77, none,
  none, some w311, none, none, none, none, none, none, none, some w66, none, some w31528,
  none, some w1151, none, none, none, none, none, none, some w74, some w15621, some w3567, some w2406,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, some w13452, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w5812, none, some w526,
  none, some w449, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w174, none, some w3176, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w161,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w5210, none, some w250, none, some w10057, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w6402, none, some w25554, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w25555
]
private def group11_pathWords13 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 371390167585, 434918561905, 0, 581519909665, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 434926880530, 0, 581519909650,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 435025285795, 0,
  581519909395, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 591147398740, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 589545215845, 0, 696108287845, 0, 0, 0, 0,
  0, 0, 517981942870, 580142142550, 654733620310, 728115590230, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 700641072280, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 27792783905, 0, 36344969761,
  0, 45507564593, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 36945605718, 0, 45507228758, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737048865, 0,
  2271560481, 0, 2721338993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2266117206, 0, 2839748982, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2839748984
]⟩

private def group11_seed13 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18041145442855, group11_pathWords13, 2, [0, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group11_pathWords13.checked 18041145442855 = true from checked_of_cells (cells := group11_pathCells13) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells14 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, some w15551, none, some w70, none, none, none, none,
  some w26, some w2, some w3702, some w3867, none, some w69, some w228, some w50, none, none, none, some w25,
  some w3864, some w2996, none, some w255, some w227, some w56, none, none, none, none, some w27, none,
  none, some w426, none, none, none, none, none, none, none, some w31, none, some w31522,
  none, some w825, none, none, none, none, none, none, some w34, some w15625, some w2461, some w457,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w15707, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w9237, none, some w2542, none, some w93, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w90, none, some w1434, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w114,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w8390, none, some w1295,
  none, some w12640, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w3261, none, some w14775, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w14812
]
private def group11_pathWords14 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 435025295905, 0, 581519909665, 0,
  0, 0, 0, 251665994770, 298089816850, 371390157730, 434885855650, 0, 581519909650,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 371390157475, 434885007475, 0,
  581519909395, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 591129704020, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 589503805285, 0, 700638136165, 0, 0, 0, 0,
  0, 0, 517983048790, 580645459030, 654775030870, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 696111223960, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 27792773795,
  0, 36344994339, 0, 45507564563, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 36946711638, 0, 45507351638, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1699324435, 0, 2271559971, 0, 2719241843, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2268206166, 0, 2742588502, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2839618424
]⟩

private def group11_seed14 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18041145541135, group11_pathWords14, 2, [2, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group11_pathWords14.checked 18041145541135 = true from checked_of_cells (cells := group11_pathCells14) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells15 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w7443, some w15551, none, some w70, some w614, some w11, none, none,
  none, some w2, none, none, none, some w69, none, none, none, none, none, some w25,
  none, none, none, some w255, none, some w0, none, none, none, none, some w7, none,
  none, some w426, none, none, none, none, none, none, none, some w4, none, none,
  none, some w178, none, none, none, none, none, none, some w5, some w15625, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w15707, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w18018, some w18048, some w209, some w14, some w1790, some w320, some w1765,
  some w418, some w1772, none, none, some w17, some w51, some w15, some w1762, some w328, some w1743, none, some w1748,
  none, none, none, some w158, some w280, some w2537, some w1432, some w2542, some w16, some w92, none, none,
  none, none, some w73, some w22, none, some w1522, some w1226, none, none, none, none, none,
  none, some w87, some w21, some w18582, none, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w523, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w19033, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1917, none, some w14627, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1372
]
private def group11_pathWords15 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390163505, 435025295905, 0, 581519909665, 654820256305,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 581519909650,
  0, 0, 0, 0, 0, 298089816595, 0, 0, 0,
  581519909395, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591129704020, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 580645459030, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 696111223960, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11429832497, 14870157857, 18630613537, 23211909921, 27189080865, 31764095777, 36848431905,
  41397146657, 45438366497, 0, 0, 15729124674, 18630613554, 23211909906, 27189080850, 31764095762,
  36848431890, 0, 45438366482, 0, 0, 0, 18630613539, 23211885075, 27181881459,
  31764095507, 36344994339, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36945753684, 41373890132, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36290341189, 0, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506951497, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1699324705, 0,
  2268763169, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2268144726
]⟩

private def group11_seed15 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18041145541143, group11_pathWords15, 3, [0, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group11_pathWords15.checked 18041145541143 = true from checked_of_cells (cells := group11_pathCells15) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells16 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w937, some w15551, none, some w70, some w110, some w13, none, none,
  none, some w2, none, none, none, some w69, none, some w12, none, none, none, some w25,
  none, none, none, some w255, none, none, none, none, none, none, some w77, none,
  none, some w426, none, none, none, none, none, none, none, some w66, none, none,
  none, some w1151, none, none, none, none, none, none, some w74, some w15625, none, some w32357,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, some w15707, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w18018, some w18048, some w209, some w1156, some w1790, some w320, some w1765,
  some w80, some w1772, none, none, some w183, some w51, some w1174, some w1762, some w328, some w1743, some w85, some w1748,
  none, none, none, some w158, some w111, none, some w1432, some w2542, none, none, none, none,
  none, none, some w264, some w168, none, some w1522, some w1226, none, none, none, none, none,
  none, some w308, some w169, some w18582, none, some w29006, none, none, none, none, none, none,
  some w336, some w174, none, some w29075, none, none, none, none, none, none, none, some w385,
  some w167, none, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w19033, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w250, some w8423, some w17900, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1868, some w1595, none, none, none, none, none, none, none, none,
  none, some w24994
]
private def group11_pathWords16 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 371390167585, 435025295905, 0, 581519909665, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 581519909650,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  581519909395, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 591129704020, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 696108287845, 0, 0, 0, 0,
  0, 0, 517981942870, 580645459030, 0, 696111371350, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 696111223960, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11429832497, 14870157857, 18630613537, 23211885345, 27189080865, 31764095777, 36848431905,
  40926266145, 45438366497, 0, 0, 14049315234, 18630613554, 23211885330, 27189080850, 31764095762,
  36848431890, 40926266130, 45438366482, 0, 0, 0, 18630613539, 23211909651, 0,
  31764095507, 36344994339, 0, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 0, 36945753684, 41373890132, 0, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36290341189, 0, 43506960709, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 0, 43544777814, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506951497, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2271560481, 2488693537, 2839897905, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2587121272,
  2721339000, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2721539401
]⟩

private def group11_seed16 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18041145541159, group11_pathWords16, 3, [0, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group11_pathWords16.checked 18041145541159 = true from checked_of_cells (cells := group11_pathCells16) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells17 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, some w84, none, some w70, none, none, none, none,
  some w26, some w2, some w3702, some w83, none, some w69, some w228, some w50, none, none, none, some w25,
  some w3864, some w322, none, some w255, some w227, some w56, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, none, some w694,
  none, some w825, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w209, some w2745, some w2251, some w320, some w4592,
  none, none, none, none, none, some w51, some w2744, some w692, some w328, some w903, some w124, some w88,
  none, none, none, some w158, some w8478, some w1789, some w1432, some w2542, some w123, some w93, none, none,
  none, none, some w563, some w82, none, none, none, none, none, none, none, none,
  none, some w675, some w86, some w7373, some w1948, some w5855, none, none, none, none, none, none,
  some w725, some w90, none, some w1770, none, none, none, none, none, none, none, some w781,
  some w113, none, none, none, none, none, none, none, none, none, some w768, some w114,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w8387, none, none, some w14630,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1686
]
private def group11_pathWords17 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 434991899425, 0, 581519909665, 0,
  0, 0, 0, 251665994770, 298089816850, 371390157730, 434991899410, 0, 581519909650,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 371390157475, 434991899155, 0,
  581519909395, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 591147386725, 0, 700638136165, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630613537, 23207715617, 27186993697, 31764095777, 36344994337,
  0, 0, 0, 0, 0, 18630613554, 23207715602, 27186993714, 31764095762,
  36344994354, 40926265650, 45507564562, 0, 0, 0, 18630613539, 23207715347, 27186993699,
  31764095507, 36344994339, 40926265635, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793170757, 32373940549, 36945610597, 41391572837, 43508139877, 0, 0, 0,
  0, 0, 0, 32373871702, 36946711638, 0, 43789883510, 0, 0,
  0, 0, 0, 0, 0, 36945610087, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373947512, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507869577, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1450742803,
  0, 0, 2269749779, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309169477
]⟩

private def group11_seed17 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18041145672207, group11_pathWords17, 3, [2, 4, 7]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group11_pathWords17.checked 18041145672207 = true from checked_of_cells (cells := group11_pathCells17) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells18 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, some w70, none, none, none, none,
  some w26, some w2, some w3702, some w30601, none, some w69, some w228, some w50, none, none, none, some w25,
  some w3864, some w30600, none, some w255, some w227, some w56, none, none, none, none, some w27, some w782,
  none, none, none, none, none, none, none, none, none, some w31, none, none,
  none, some w825, none, none, none, none, none, none, some w34, some w906, none, some w10463,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w274, some w14, some w2972, some w320, some w2810,
  none, none, none, none, some w1477, some w273, some w15, some w2971, some w328, some w2752, some w124, some w88,
  none, none, none, some w1052, some w111, some w15027, some w1432, some w15167, some w123, some w93, none, none,
  none, none, some w1582, some w82, none, none, none, none, none, none, none, none,
  none, some w675, some w86, none, none, some w5855, none, none, none, none, none, none,
  some w725, some w90, some w3166, some w29022, none, none, none, none, none, none, none, some w1552,
  some w113, none, none, none, none, none, none, none, none, none, some w1745, some w114,
  none, none, none, none, none, none, none, none, none, some w1602, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w8390, none, some w1295,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w9136
]
private def group11_pathWords18 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 581519909665, 0,
  0, 0, 0, 251665994770, 298089816850, 371390157730, 435814667170, 0, 581519909650,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 371390157475, 435814666915, 0,
  581519909395, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 435815068180,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 700638136165, 0, 0, 0, 0,
  0, 0, 517983048790, 591147386230, 0, 700638136150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18648507169, 23211909921, 27737563937, 31764095777, 36327498529,
  0, 0, 0, 0, 15729120274, 18648507154, 23211909906, 27737563922, 31764095762,
  36327498514, 40926265650, 45507564562, 0, 0, 0, 18648506899, 23211909651, 27737563667,
  31764095507, 36327498259, 40926265635, 45507564563, 0, 0, 0, 0, 23498207764,
  27793175060, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793170757, 32373940549, 0, 0, 43508139877, 0, 0, 0,
  0, 0, 0, 32373871702, 36946711638, 41391572342, 43508139862, 0, 0,
  0, 0, 0, 0, 0, 36946711639, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572344, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866889, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1699324435, 0, 2271559971, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309100630
]⟩

private def group11_seed18 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18041145934351, group11_pathWords18, 3, [2, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group11_pathWords18.checked 18041145934351 = true from checked_of_cells (cells := group11_pathCells18) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells19 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w937, some w30602, none, some w70, some w110, some w13, none, none,
  none, some w2, none, none, none, some w69, none, some w12, none, none, none, some w25,
  none, none, none, some w255, none, none, none, none, none, none, some w77, some w1162,
  none, none, none, none, none, none, none, none, none, some w66, none, none,
  none, some w1151, none, none, none, none, none, none, some w74, some w1245, none, some w32342,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1500, some w1899, some w274, some w1156, some w7867, some w320, some w2810,
  some w80, some w973, none, none, some w183, some w273, some w1174, some w7866, some w328, some w2752, some w85, some w993,
  none, none, none, some w1052, some w111, some w15027, some w1432, some w15167, none, none, none, none,
  none, none, some w1599, some w168, none, none, none, none, none, none, none, none,
  none, some w308, some w169, none, none, some w3683, none, none, none, none, none, none,
  some w336, some w174, some w2762, some w29063, none, none, none, none, none, none, none, some w1521,
  some w167, none, none, none, none, none, none, none, none, none, some w1622, some w161,
  none, none, none, none, none, none, none, none, none, some w1822, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w12505, some w5210, none, none, none, some w11238, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1614, none, none, none, some w5504, none, none,
  none, none, none, none, none, none, none, some w12670
]
private def group11_pathWords19 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 371390167585, 435814677025, 0, 581519909665, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 581519909650,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  581519909395, 0, 0, 0, 0, 0, 0, 371390554420, 435815063860,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 696108287845, 0, 0, 0, 0,
  0, 0, 517981942870, 591129691510, 0, 696108287830, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434153009, 14050433569, 18648507169, 23211885345, 27238417185, 31764095777, 36327498529,
  40926266145, 45507494689, 0, 0, 14049315234, 18648507154, 23211885330, 27238417170, 31764095762,
  36327498514, 40926266130, 45507494674, 0, 0, 0, 18648506899, 23211909651, 27737563667,
  31764095507, 36327498259, 0, 0, 0, 0, 0, 0, 23498203444,
  27793170740, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 0, 0, 43541694309, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 41373877622, 43541694294, 0, 0,
  0, 0, 0, 0, 0, 36945605719, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373877624, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751369, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1468613409, 1737048865, 0,
  0, 0, 2844218417, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737073477, 0, 0, 0, 2739504997, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2739504982
]⟩

private def group11_seed19 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18041145934375, group11_pathWords19, 3, [0, 4, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group11_pathWords19.checked 18041145934375 = true from checked_of_cells (cells := group11_pathCells19) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells20 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, some w299, none, some w70, none, none, none, none,
  some w26, some w2, some w3702, some w298, some w19548, some w69, some w228, some w50, none, none, none, some w25,
  some w3864, some w1075, some w19547, some w255, some w227, some w56, none, none, none, none, some w27, none,
  some w699, none, none, none, none, none, none, none, none, some w31, none, none,
  none, some w825, none, none, none, none, none, none, some w34, none, some w813, none,
  none, none, none, none, none, none, none, some w39, none, some w8083, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w209, some w14, some w18343, some w320, some w4592,
  none, none, none, none, none, some w51, some w15, some w6112, some w328, some w903, some w124, some w88,
  none, none, none, some w158, some w111, some w12873, some w1432, some w2542, some w123, some w93, none, none,
  none, none, some w563, some w986, some w3662, none, none, none, none, none, none, none,
  none, some w675, some w86, none, none, some w5855, none, none, none, none, none, none,
  some w725, some w90, some w4811, some w11571, none, none, none, none, none, none, none, some w781,
  some w113, some w29021, none, none, none, none, none, none, none, none, some w768, some w114,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w24041, none,
  none, some w5511, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w936
]
private def group11_pathWords20 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 444617827105, 0, 581519909665, 0,
  0, 0, 0, 251665994770, 298089816850, 371390157730, 444617827090, 508292240290, 581519909650,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 371390157475, 444617826835, 508292240035,
  581519909395, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  508292641300, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 700638136165, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662265157750, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700638135655, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630613537, 23211909921, 27788614177, 31764095777, 36344994337,
  0, 0, 0, 0, 0, 18630613554, 23211909906, 27788614194, 31764095762,
  36344994354, 40926265650, 45507564562, 0, 0, 0, 18630613539, 23211909651, 27788614179,
  31764095507, 36344994339, 40926265635, 45507564563, 0, 0, 0, 0, 23211909652,
  27256304148, 31768289812, 0, 0, 0, 0, 0, 0, 0,
  0, 27793170757, 32373940549, 0, 0, 43508139877, 0, 0, 0,
  0, 0, 0, 32373871702, 36946711638, 41373948022, 43789883478, 0, 0,
  0, 0, 0, 0, 0, 36945610087, 41391572327, 43508139367, 0,
  0, 0, 0, 0, 0, 0, 0, 41373947512, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507869577, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1985516563, 0, 0, 2844082467, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2736866663
]⟩

private def group11_seed20 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18041178964495, group11_pathWords20, 3, [2, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group11_pathWords20.checked 18041178964495 = true from checked_of_cells (cells := group11_pathCells20) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells21 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, some w2038, some w70, none, none, none, none,
  some w26, some w2, some w3702, none, some w2037, some w69, some w228, some w50, none, none, none, some w25,
  some w3864, none, some w19574, some w255, some w227, some w56, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, some w944, none,
  none, some w825, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w1102, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w342, some w14, none, some w320, some w2892,
  none, none, none, none, some w1570, some w349, some w15, some w10156, some w328, some w2975, some w124, some w88,
  none, none, none, some w1431, some w111, some w9237, some w1432, some w18571, some w123, some w93, none, none,
  none, none, some w1687, some w82, some w1672, none, none, none, none, none, none, none,
  none, some w1816, some w86, none, none, some w5855, none, none, none, none, none, none,
  some w725, some w90, none, some w1770, none, none, none, none, none, none, none, some w781,
  some w113, some w10323, none, none, none, none, none, none, none, none, some w1576, some w114,
  none, none, none, none, none, none, none, none, none, some w1525, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w11076, none, some w6052, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w14605
]
private def group11_pathWords21 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 517095400225, 581519909665, 0,
  0, 0, 0, 251665994770, 298089816850, 371390157730, 0, 517095400210, 581519909650,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 371390157475, 0, 517095399955,
  581519909395, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 509115310405, 0, 0, 700638136165, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662265157255, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18631729953, 23211909921, 0, 31764095777, 36059063073,
  0, 0, 0, 0, 15729054738, 18631729938, 23211909906, 27792774050, 31764095762,
  36059063058, 40926265650, 45507564562, 0, 0, 0, 18631729683, 23211909651, 27792773795,
  31764095507, 36059062803, 40926265635, 45507564563, 0, 0, 0, 0, 23229772308,
  27793175060, 31819706900, 0, 0, 0, 0, 0, 0, 0,
  0, 28078973253, 32373940549, 0, 0, 43508139877, 0, 0, 0,
  0, 0, 0, 32373871702, 36946711638, 0, 43789883510, 0, 0,
  0, 0, 0, 0, 0, 36945610087, 41391572327, 43789883495, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572328, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866633, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1451860499,
  0, 1988731411, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2023366981
]⟩

private def group11_seed21 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18041212518927, group11_pathWords21, 3, [2, 4, 6]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group11_pathWords21.checked 18041212518927 = true from checked_of_cells (cells := group11_pathCells21) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells22 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w937, none, some w2038, some w70, some w110, some w13, none, none,
  none, some w2, none, none, some w2037, some w69, none, some w12, none, none, none, some w25,
  none, none, some w19574, some w255, none, none, none, none, none, none, some w77, none,
  none, none, none, none, none, none, none, none, none, some w66, some w1557, none,
  none, some w1151, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, some w1716, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1844, some w2116, some w342, some w1156, some w5812, some w320, some w2892,
  some w80, some w1334, none, none, some w183, some w349, some w1174, none, some w328, some w2975, some w85, some w1358,
  none, none, none, some w1431, some w111, none, some w1432, some w18571, none, none, none, none,
  none, none, some w1968, some w168, some w2389, none, none, none, none, none, none, none,
  none, some w2332, some w169, none, none, some w3683, none, none, none, none, none, none,
  some w336, some w174, none, some w2818, none, none, none, none, none, none, none, some w385,
  some w167, some w28991, none, none, none, none, none, none, none, none, some w1904, some w161,
  none, none, none, none, none, none, none, none, none, some w1998, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1499, some w250, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w3958
]
private def group11_pathWords22 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 371390167585, 0, 517095400225, 581519909665, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 517095400210, 581519909650,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 517095399955,
  581519909395, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 509115241285, 0, 0, 696108287845, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 661982041735, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434087473, 14049384993, 18631729953, 23211885345, 27792783905, 31764095777, 36059063073,
  40926266145, 45506446113, 0, 0, 14049315234, 18631729938, 23211885330, 0, 31764095762,
  36059063058, 40926266130, 45506446098, 0, 0, 0, 18631729683, 23211909651, 0,
  31764095507, 36059062803, 0, 0, 0, 0, 0, 0, 23229767988,
  27793170740, 31819702580, 0, 0, 0, 0, 0, 0, 0,
  0, 28078904133, 32373871429, 0, 0, 43541694309, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 0, 43506767990, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 43506767975, 0,
  0, 0, 0, 0, 0, 0, 0, 41373877608, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751113, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2019902241,
  2271560481, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309178727
]⟩

private def group11_seed22 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18041212518951, group11_pathWords22, 3, [0, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group11_pathWords22.checked 18041212518951 = true from checked_of_cells (cells := group11_pathCells22) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells23 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w3865, some w1631, none, some w31418, some w110, some w13, none, none,
  some w26, some w2, some w824, some w3868, none, some w6560, some w228, some w12, none, none, none, some w25,
  some w3557, some w4022, none, some w31417, some w227, some w56, none, none, none, none, some w27, none,
  none, some w689, none, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, none, some w1170,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w209, some w14, some w1025, some w4789, some w350,
  some w80, some w449, none, none, some w183, some w51, some w15, some w1043, some w18445, some w360, some w85, some w88,
  none, none, none, some w158, some w111, some w1583, some w27226, some w1217, some w123, some w93, none, none,
  none, none, some w563, some w82, some w1332, some w5554, none, none, none, none, none, none,
  none, some w675, some w86, none, none, none, none, none, none, none, none, none,
  some w725, some w90, none, some w5574, none, none, none, none, none, none, none, some w781,
  some w113, some w2172, none, none, none, none, none, none, none, none, some w768, some w114,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1385, none, none,
  none, some w5795, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w12669
]
private def group11_pathWords23 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 371390554945, 444685629985, 0, 581525185345, 654820260385,
  728121033505, 0, 0, 251665994770, 298089816850, 371390559250, 444685620130, 0, 581525189650,
  654820250530, 728121033490, 0, 0, 0, 298089816595, 371390554435, 444685619875, 0,
  581525184835, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 581525189140, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 700637878390, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630613537, 23211909921, 27792851745, 32368769569, 36345324321,
  40926266145, 45507564593, 0, 0, 14049315234, 18630613554, 23211909906, 27792851730, 31769375762,
  36345324306, 40926266130, 45507564562, 0, 0, 0, 18630613539, 23211909651, 27792851235,
  31769370947, 36345324051, 40926265635, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 31769375252, 36345324052, 0, 0, 0, 0, 0, 0,
  0, 27793170757, 32373940549, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373871702, 36946711638, 0, 43507882102, 0, 0,
  0, 0, 0, 0, 0, 36945610087, 41391572327, 43789867399, 0,
  0, 0, 0, 0, 0, 0, 0, 41373947512, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507869577, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1737073171, 0, 0, 0, 2844222787, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2739247222
]⟩

private def group11_seed23 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18043292893743, group11_pathWords23, 3, [2, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group11_pathWords23.checked 18043292893743 = true from checked_of_cells (cells := group11_pathCells23) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells24 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, some w730, some w3868, none, some w9447, some w228, some w50, none, none, none, some w25,
  some w1589, some w4022, none, some w15632, some w227, some w56, none, none, none, none, some w27, none,
  some w401, some w689, none, some w11761, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, none, some w1170,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w209, some w14, none, none, some w350,
  none, none, none, none, none, some w7850, some w15, some w1689, some w10165, some w360, some w124, some w88,
  none, none, none, some w8473, some w111, some w1583, some w18414, some w1217, some w123, some w93, none, none,
  none, none, some w563, some w82, some w1332, some w5554, none, some w19046, none, none, none, none,
  none, some w675, some w86, some w18605, none, some w15393, none, none, none, none, none, none,
  some w725, some w90, none, some w5574, none, none, none, none, none, none, none, some w781,
  some w113, some w2172, none, none, none, none, none, none, none, none, some w768, some w114,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w14493, none, none, none, some w1295,
  none, none, none, none, none, none, none, none, none, some w14659
]
private def group11_pathWords24 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 361154255410, 444685620130, 0, 581452536370,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 361154255395, 444685619875, 0,
  581452536355, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517983049300, 581525189140, 0, 700640102740, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 700637878390, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630613537, 23211909921, 0, 0, 36345324321,
  0, 0, 0, 0, 0, 18681913650, 23211909906, 27792851250, 31696722482,
  36345324306, 40926265650, 45507564562, 0, 0, 0, 18681913635, 23211909651, 27792851235,
  31696722467, 36345324051, 40926265635, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 31769375252, 36345324052, 0, 43510106452, 0, 0, 0, 0,
  0, 27793170757, 32373940549, 36340705941, 0, 43790006421, 0, 0, 0,
  0, 0, 0, 32373871702, 36946711638, 0, 43507882102, 0, 0,
  0, 0, 0, 0, 0, 36945610087, 41391572327, 43789867399, 0,
  0, 0, 0, 0, 0, 0, 0, 41373947512, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507869577, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1167619603, 0,
  0, 0, 2271559971, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2309101140
]⟩

private def group11_seed24 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18043292894735, group11_pathWords24, 3, [2, 3, 7]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group11_pathWords24.checked 18043292894735 = true from checked_of_cells (cells := group11_pathCells24) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells25 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w697, some w4394, none, some w4199, none, none, some w13, none, none,
  none, none, some w15524, none, none, some w31362, none, some w12, none, none, none, some w25,
  none, none, some w3872, some w31361, none, some w32380, none, none, none, none, some w77, none,
  some w15604, some w1092, none, some w32393, none, none, none, none, none, some w66, none, none,
  none, some w3332, none, none, none, none, none, none, some w74, none, none, some w1304,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, some w32850, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w25751, none, some w209, some w1282, some w1025, none, some w5014,
  some w80, some w449, none, none, some w25944, some w7850, none, some w1043, some w27147, none, some w85, some w204,
  none, none, none, some w8473, some w111, none, some w27145, some w1217, none, none, none, none,
  none, none, some w26565, some w168, some w1791, some w2600, none, some w5599, none, none, none, none,
  none, some w308, some w169, some w18605, some w4806, some w5052, none, none, none, none, none, none,
  some w27359, some w174, none, some w3169, none, none, none, none, none, none, none, some w27965,
  some w167, some w29830, none, none, none, none, none, none, none, none, some w28373, some w29829,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w24396, none, some w11239,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1595
]
private def group11_pathWords25 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816625, 361627223905, 0, 517982078305, 0, 0,
  728121033505, 0, 0, 0, 0, 361606121890, 0, 0, 581451405730,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 517981955395,
  581450765635, 0, 696161703235, 0, 0, 0, 0, 371390554420, 0,
  517982066260, 581525184820, 0, 696613570900, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 728120763205, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 696108030070, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 727262041720, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9468217185, 0, 18630613537, 23211909681, 27792851745, 0, 36345324081,
  40926266145, 45507564593, 0, 0, 14052521490, 18681913650, 0, 27792851730, 31695591842,
  0, 40926266130, 45507564594, 0, 0, 0, 18681913635, 23211909651, 0,
  31694951747, 36345324051, 0, 0, 0, 0, 0, 0, 24032711220,
  27793170740, 31769370932, 36345324084, 0, 45507547700, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36340705941, 40925995845, 45507547973, 0, 0, 0,
  0, 0, 0, 32368767510, 36945605718, 0, 43541436534, 0, 0,
  0, 0, 0, 0, 0, 36863943015, 41373877607, 45453877607, 0,
  0, 0, 0, 0, 0, 0, 0, 40067274360, 45453874808,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2304119348, 0, 2844221748, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2721339000
]⟩

private def group11_seed25 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17768414987815, group11_pathWords25, 3, [3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group11_pathWords25.checked 17768414987815 = true from checked_of_cells (cells := group11_pathCells25) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells26 : List (Option (WordWitness 10)) := [
  none, none, some w166, some w697, none, none, some w2691, some w31391, none, some w32401, none, none,
  some w5600, none, some w4016, none, none, some w31387, none, some w50, none, none, none, some w25,
  some w3077, none, some w2614, none, none, some w56, none, none, none, none, some w5058, none,
  some w265, some w19642, none, some w6220, none, none, none, none, none, some w4841, none, none,
  none, some w374, none, none, none, none, none, none, some w4853, none, none, some w32392,
  none, none, none, none, none, none, none, some w4856, none, none, none, none,
  none, none, none, none, none, none, some w5352, some w13484, none, none, none, none,
  none, none, none, none, none, some w5629, none, none, none, none, none, none,
  none, none, none, none, none, some w430, none, some w2665, some w1282, none, some w27166, some w5014,
  none, none, none, none, some w11254, some w2878, none, some w1689, some w27165, none, some w124, some w88,
  none, none, none, some w158, some w111, some w1583, none, some w1217, some w123, some w93, none, none,
  none, none, some w11307, some w5537, some w11376, some w5554, none, some w546, none, none, none, none,
  none, some w675, some w5548, some w7905, some w564, some w1274, none, none, none, none, none, none,
  some w15114, some w5834, none, some w5574, none, none, none, none, none, none, none, some w15211,
  some w6495, some w15460, none, none, none, none, none, none, none, none, some w15272, some w15462,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w17555, none, some w14822,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2529
]
private def group11_pathWords26 : PathTable 10 := ⟨#[
  0, 0, 217592587585, 298089816625, 0, 0, 517982086465, 581484320065, 0,
  696698574145, 0, 0, 211617810850, 0, 361102805410, 0, 0, 581482863010,
  0, 728121033010, 0, 0, 0, 298089816595, 361090352995, 0, 517981947235,
  0, 0, 728121032995, 0, 0, 0, 0, 371390554900, 0,
  517981943380, 581525185300, 0, 696110254420, 0, 0, 0, 0, 0,
  444690739525, 0, 0, 0, 728120893765, 0, 0, 0, 0,
  0, 0, 517982065750, 0, 0, 696611346550, 0, 0, 0,
  0, 0, 0, 0, 591131657575, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662013499000, 727259952760, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696611334025,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 0, 18681914145, 23211909681, 0, 31728506177, 36345324081,
  0, 0, 0, 0, 14621955090, 18681914130, 0, 27792851250, 31727049122,
  0, 40926265650, 45507564562, 0, 0, 0, 18630613539, 23211909651, 27792851235,
  0, 36345324051, 40926265635, 45507564563, 0, 0, 0, 0, 24032719380,
  27793171220, 32368898580, 36345324052, 0, 45507555860, 0, 0, 0, 0,
  0, 27793170757, 32373879109, 36342672021, 40926126405, 45507555653, 0, 0, 0,
  0, 0, 0, 32368759350, 36945728598, 0, 43507882102, 0, 0,
  0, 0, 0, 0, 0, 36863812455, 41375843687, 45453747047, 0,
  0, 0, 0, 0, 0, 0, 0, 40065185400, 45453751928,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507869577, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2304127508, 0, 2840998420, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2719241848
]⟩

private def group11_seed26 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17768414990863, group11_pathWords26, 3, [3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group11_pathWords26.checked 17768414990863 = true from checked_of_cells (cells := group11_pathCells26) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells27 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w974, some w6547, some w59, some w4029, some w614, some w4435, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w25,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w265, some w172, none, some w6220, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, some w301,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w2928, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w4559, some w5517, some w2665, some w14, some w1233, some w7336, some w350,
  some w79, some w41, none, none, some w17, some w2878, some w15, none, some w254, some w360, none, some w6521,
  none, none, none, some w158, some w111, some w368, some w2674, some w1217, some w16, some w92, none, none,
  none, none, some w5527, some w22, some w5259, some w1284, none, some w165, none, none, none, none,
  none, some w87, some w21, some w7905, some w160, some w475, none, none, none, none, none, none,
  some w4584, some w23, none, some w1377, none, none, none, none, none, none, none, some w5019,
  some w35, some w4386, none, none, none, none, none, none, none, none, some w5279, some w6182,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w17556, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group11_pathWords27 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361491887665, 444685625905, 517983327265, 581492626465, 654820256305,
  701816722465, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517981943380, 581525188900, 0, 696110254420, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 727260935800, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9757554225, 14621955105, 18681914145, 23211909921, 27792851505, 31736812577, 36345324321,
  40926265905, 45507564577, 0, 0, 15729124674, 18681914130, 23211909906, 0, 32373957954,
  36345324306, 0, 43863545154, 0, 0, 0, 18630613539, 23211909651, 27792851475,
  32373884259, 36345324051, 40926265875, 45507564579, 0, 0, 0, 0, 24032719140,
  27793174820, 32368898340, 36345324324, 0, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36342672021, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32368763190, 36946650198, 0, 43793094774, 0, 0,
  0, 0, 0, 0, 0, 36863873895, 41390589287, 45453808487, 0,
  0, 0, 0, 0, 0, 0, 0, 40066168440, 45453817464,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2304129569, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group11_seed27 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18043292897815, group11_pathWords27, 3, [0, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group11_pathWords27.checked 18043292897815 = true from checked_of_cells (cells := group11_pathCells27) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells28 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w697, some w8004, none, none, some w19638, none, some w13, none, none,
  none, none, none, none, none, none, none, some w12, none, none, none, some w25,
  some w744, none, none, some w10422, none, none, none, none, none, none, some w77, none,
  none, some w1092, none, none, none, none, none, none, none, some w66, some w1405, some w19637,
  none, some w19843, none, none, none, none, none, none, some w74, none, none, some w1304,
  none, none, none, none, none, none, none, some w81, none, some w19842, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w2071, some w2439, some w209, some w18233, some w1025, some w27363, some w27754,
  some w80, some w1275, none, none, some w183, none, some w26569, some w1043, some w27362, none, some w85, some w1349,
  none, none, none, some w1463, some w111, none, some w15074, some w1217, none, none, none, none,
  none, none, some w264, some w168, some w1791, some w2600, none, none, none, none, none, none,
  none, some w308, some w169, some w4161, none, some w29059, none, none, none, none, none, none,
  some w1847, some w174, none, some w3169, none, none, none, none, none, none, none, some w1979,
  some w167, some w2450, none, none, none, none, none, none, none, none, some w2171, some w161,
  none, none, none, none, none, none, none, none, none, some w2396, none, none,
  none, none, none, none, none, none, none, none, none, none, some w23409, none,
  some w1786, none, none, some w250, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w2736, none, none, some w24304,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2111
]
private def group11_pathWords28 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816625, 362514326065, 0, 0, 581504180785, 0,
  728121033505, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 362514326035, 0, 0,
  581504180755, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 581525184820, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 517981942885, 581501528725, 0, 696108087445, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 696108030070, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 696108079495, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157105, 14067210785, 18630613537, 24032723745, 27792851745, 32368902945, 36344011297,
  40926266145, 45507560225, 0, 0, 14049315234, 0, 24032723730, 27792851730, 32368902930,
  0, 40926266130, 45507560210, 0, 0, 0, 18916942355, 23211909651, 0,
  31748366867, 36345324051, 0, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 31769370932, 36345324084, 0, 0, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36945605733, 0, 43541493909, 0, 0, 0,
  0, 0, 0, 32373871430, 36945605718, 0, 43541436534, 0, 0,
  0, 0, 0, 0, 0, 36945605735, 41373877607, 43506751879, 0,
  0, 0, 0, 0, 0, 0, 0, 41373877880, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506755465, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 879073825, 0, 1450744353, 0, 0,
  2271560481, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1450744355,
  0, 0, 2271582755, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309100357
]⟩

private def group11_seed28 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17768414994983, group11_pathWords28, 3, [0, 2, 4, 7]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group11_pathWords28.checked 17768414994983 = true from checked_of_cells (cells := group11_pathCells28) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells29 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w1631, none, some w2697, some w110, some w13, none, none,
  none, some w2, none, some w1982, none, some w1880, none, some w12, none, none, none, some w25,
  none, none, none, some w2512, none, none, none, none, none, none, some w77, some w30622,
  none, some w1092, none, none, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, some w31539, some w3567, some w2406,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w25882, none, some w209, none, some w1025, none, some w350,
  none, none, none, none, none, some w26153, none, some w1043, none, some w360, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w168, none, some w27975, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w174, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w12446, none, some w23514,
  none, some w149, none, some w250, none, none, none, none, none, some w9092, none, some w312,
  none, some w1021, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w4311, none, some w24400, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w6402
]
private def group11_pathWords29 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 444685629985, 0, 591131858545, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 434926880530, 0, 591149754130,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  591129961795, 0, 0, 0, 0, 0, 0, 371390554420, 436349250100,
  0, 581525184820, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 589823615350, 654733620310, 728115590230, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11329181809, 0, 18630613537, 0, 27792851745, 0, 36345324321,
  0, 0, 0, 0, 0, 18162738962, 0, 27792851730, 0,
  36345324306, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  27793170740, 0, 36866298420, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 36945605718, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 708073073, 0, 1135171185, 0, 1737073441, 0,
  2271560481, 0, 0, 0, 0, 0, 1135183634, 0, 1737073426,
  0, 2271560466, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1704599860, 0, 2304143668, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2266117206
]⟩

private def group11_seed29 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18043292926503, group11_pathWords29, 2, [0, 1, 3, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group11_pathWords29.checked 18043292926503 = true from checked_of_cells (cells := group11_pathCells29) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells30 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, some w2402, none, none, none, none,
  some w26, some w2, none, some w3868, none, some w473, some w228, some w50, none, none, none, some w25,
  none, some w2996, none, some w2560, some w227, some w56, none, none, none, none, some w27, some w30625,
  none, some w689, none, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w31536, some w2461, some w457,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w11280, some w14, some w26783, none, some w350,
  some w4813, some w29076, none, none, none, some w51, some w15, some w12861, some w10187, some w360, some w1091, some w88,
  none, none, none, some w158, some w111, some w1583, some w11375, some w1217, some w123, some w93, none, none,
  none, none, some w26562, some w9230, some w1332, some w8544, some w28386, some w9397, none, none, none, none,
  none, some w675, some w86, some w1218, some w3676, some w739, none, none, none, none, none, none,
  some w725, some w90, some w761, some w1434, none, none, none, none, none, none, none, some w27960,
  some w113, some w2172, none, none, none, none, none, none, none, none, some w28368, some w15461,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1165, some w17748, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w14737
]
private def group11_pathWords30 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 591132058945, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 444685620130, 0, 591152960530,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 0, 434885007475, 0,
  591129761395, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 436349411860,
  0, 581525189140, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 589821027190, 654775030870, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18681903649, 23211909921, 27271838241, 0, 36345324321,
  41376245057, 43544778049, 0, 0, 0, 18630613554, 23211909906, 27710280722, 32368759714,
  36345324306, 41397146642, 45507564562, 0, 0, 0, 18630613539, 23211909651, 27792851235,
  32368759459, 36345324051, 40926265635, 45507564563, 0, 0, 0, 0, 24032551444,
  27271836180, 31769375252, 36866306580, 40105124372, 45456241172, 0, 0, 0, 0,
  0, 27793170757, 32373940549, 36945606501, 40923439429, 45507354949, 0, 0, 0,
  0, 0, 0, 32373871702, 36946711638, 40922911830, 45507351638, 0, 0,
  0, 0, 0, 0, 0, 36863814199, 41391572327, 43789867399, 0,
  0, 0, 0, 0, 0, 0, 0, 40065213304, 45453747064,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507869577, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2586973270, 2721548630, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2719184473
]⟩

private def group11_seed30 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18043293024783, group11_pathWords30, 3, [5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group11_pathWords30.checked 18043293024783 = true from checked_of_cells (cells := group11_pathCells30) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells31 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, some w84, none, none, none, none, none, none,
  some w26, some w2, none, some w83, none, some w31547, some w228, some w50, none, none, none, some w25,
  none, some w322, none, some w31546, some w227, some w56, none, none, none, none, some w27, none,
  none, some w689, none, none, none, none, none, none, none, some w31, none, some w694,
  none, none, none, none, none, none, none, none, some w34, some w31334, none, some w19866,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w13451, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w11256, none, none, none, none, some w4588, some w124, some w88,
  none, none, none, none, none, none, none, some w18594, some w123, some w93, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w768, some w114,
  none, none, none, none, none, none, none, none, none, some w11569, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w4532, none, none, none,
  none, some w12581, some w398, some w14824, none, none, none, none, none, none, none, some w24403,
  some w611, some w25591, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w6070, some w2529, none, none, none, none, none, none, none, none,
  none, some w24954
]
private def group11_pathWords31 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 434991899425, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 434991899410, 0, 589860967330,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 0, 434991899155, 0,
  589860967075, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 581525189140, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 591147386725, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 580914424150, 0, 700638005590, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 700637996440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 15725917202, 0, 0, 0, 0,
  36311769874, 40926265650, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 36311769619, 40926265635, 45507564563, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373947512, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789874777, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 983069714, 0, 0, 0,
  0, 2304144402, 2557891602, 2841015314, 0, 0, 0, 0, 0,
  0, 0, 2304144403, 2557891603, 2841015315, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586973304,
  2719241848, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2719250009
]⟩

private def group11_seed31 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18043293155855, group11_pathWords31, 2, [1, 2, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group11_pathWords31.checked 18043293155855 = true from checked_of_cells (cells := group11_pathCells31) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells32 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w84, none, some w31548, some w110, some w13, none, none,
  none, some w2, none, some w83, none, none, none, some w12, none, none, none, some w25,
  none, some w322, none, none, none, none, none, none, none, none, some w77, none,
  none, some w1092, none, none, none, none, none, none, none, some w66, none, some w967,
  none, none, none, none, none, none, none, none, some w74, some w31337, none, some w32337,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, some w32336, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w25899, some w25954, some w4771, some w202, some w1025, some w4789, some w18689,
  some w80, some w19258, none, none, some w183, some w4770, some w203, some w1043, none, some w18688, some w85, some w19257,
  none, none, none, some w26241, some w1120, some w26822, none, some w18594, none, none, none, none,
  none, none, some w264, some w168, some w1791, some w2600, none, none, none, none, none, none,
  none, some w308, some w169, some w3282, some w2299, some w28988, none, none, none, none, none, none,
  some w336, some w174, none, some w29060, none, none, none, none, none, none, none, some w385,
  some w167, some w2450, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w28987, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w250, some w24592, some w1944, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w4318, some w1595, none, none, none, none, none, none, none, none,
  none, some w24983
]
private def group11_pathWords32 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 434991899425, 0, 589860977185, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 434991899155, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 581525184820, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 591129692005, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 580945881430, 0, 696108157270, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 696108148120, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11430949937, 14082742817, 19165455137, 22675039009, 27792851745, 32368769569, 36866310945,
  40926266145, 45456245537, 0, 0, 14049315234, 19165455122, 22675038994, 27792851730, 0,
  36866310930, 40926266130, 45456245522, 0, 0, 0, 19165454867, 22675038739, 27721835027,
  0, 36311769619, 0, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 31769370932, 36345324084, 0, 0, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36945741669, 41373878117, 43506759829, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 0, 43541563734, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 43506751879, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506759257, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2271560481, 2506572577, 2844214049, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2585867384,
  2721339000, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2721347161
]⟩

private def group11_seed32 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18043293155879, group11_pathWords32, 3, [0, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group11_pathWords32.checked 18043293155879 = true from checked_of_cells (cells := group11_pathCells32) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells33 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, none, some w3868, none, none, some w228, some w50, none, none, none, some w25,
  none, some w4022, none, none, some w227, some w56, none, none, none, none, some w27, some w782,
  none, some w689, none, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w906, none, some w1170,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w274, some w14, some w302, none, some w350,
  none, none, none, none, some w1477, some w273, some w15, some w303, some w10187, some w360, some w124, some w88,
  none, none, none, some w1052, some w111, some w1121, some w11375, some w1217, some w123, some w93, none, none,
  none, none, some w1582, some w12869, some w1332, some w12983, none, none, none, none, none, none,
  none, some w675, some w86, none, none, none, none, none, none, none, none, none,
  some w725, some w90, some w3166, some w5574, none, none, none, none, none, none, none, some w1552,
  some w113, some w2172, none, none, none, none, none, none, none, none, some w1745, some w114,
  none, none, none, none, none, none, none, none, none, some w1602, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w7252, none, some w23883, none, none,
  none, none, none, none, none, none, none, some w3646
]
private def group11_pathWords33 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 444685620130, 0, 0,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 0, 444685619875, 0,
  0, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 435815068180,
  0, 581525189140, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591147386230, 0, 700637878390, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18648507169, 23211909921, 27238441761, 0, 36345324321,
  0, 0, 0, 0, 15729120274, 18648507154, 23211909906, 27238441746, 32368759714,
  36345324306, 40926265650, 45507564562, 0, 0, 0, 18648506899, 23211909651, 27238441491,
  32368759459, 36345324051, 40926265635, 45507564563, 0, 0, 0, 0, 23498207764,
  27742843412, 31769375252, 36332778004, 0, 0, 0, 0, 0, 0,
  0, 27793170757, 32373940549, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373871702, 36946711638, 41391572342, 43507882102, 0, 0,
  0, 0, 0, 0, 0, 36946711639, 41391572327, 43789867399, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572344, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866889, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1165531683, 0,
  1733927443, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1704604180
]⟩

private def group11_seed33 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18043293417999, group11_pathWords33, 3, [2, 3, 5]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group11_pathWords33.checked 18043293417999 = true from checked_of_cells (cells := group11_pathCells33) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells34 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, none, some w9431, some w1111, none, some w228, some w50, none, none, none, some w25,
  none, some w19487, some w1556, none, some w227, some w56, none, none, none, none, some w27, some w15561,
  none, some w689, some w598, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, none, some w1170,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w209, some w14, none, none, some w350,
  none, none, none, none, some w7306, some w51, some w15, some w1689, some w15091, some w360, some w124, some w88,
  none, none, none, some w158, some w111, some w1583, some w18463, some w1217, some w123, some w93, none, none,
  none, none, some w563, some w82, some w1332, some w5554, some w2449, some w1009, none, none, none, none,
  none, some w675, some w86, none, some w1057, none, none, none, none, none, none, none,
  some w725, some w90, none, some w5574, none, none, none, none, none, none, none, some w781,
  some w113, some w11574, none, none, none, none, none, none, none, none, some w768, some w114,
  none, none, none, none, none, none, none, none, none, some w7975, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3950, none, some w1385, none, none,
  none, none, none, none, none, none, none, some w3646
]
private def group11_pathWords34 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 444550453810, 508217039410, 0,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 0, 444550453795, 508217039395,
  0, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 444549212500,
  0, 581525189140, 662265427540, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 700637878390, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630613537, 23211909921, 0, 0, 36345324321,
  0, 0, 0, 0, 15725918226, 18630613554, 23211909906, 27792851250, 32233593394,
  36345324306, 40926265650, 45507564562, 0, 0, 0, 18630613539, 23211909651, 27792851235,
  32233593379, 36345324051, 40926265635, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 31769375252, 36345324052, 41374217812, 43790136916, 0, 0, 0, 0,
  0, 27793170757, 32373940549, 0, 41391589221, 0, 0, 0, 0,
  0, 0, 0, 32373871702, 36946711638, 0, 43507882102, 0, 0,
  0, 0, 0, 0, 0, 36945610087, 41391572327, 43790144871, 0,
  0, 0, 0, 0, 0, 0, 0, 41373947512, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43790136921, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1164411171, 0,
  1737073171, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1704604180
]⟩

private def group11_seed34 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18043294990863, group11_pathWords34, 3, [2, 3, 5]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group11_pathWords34.checked 18043294990863 = true from checked_of_cells (cells := group11_pathCells34) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells35 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w2223, some w1363, none, some w38, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w25,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w7449,
  none, some w172, some w215, some w2056, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w2231,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w7841, some w7303, some w1318, some w14, some w1233, some w5257, some w350,
  some w18826, some w2302, none, none, some w17, some w51, some w15, some w6457, none, some w360, some w267, some w2397,
  none, none, none, some w158, some w111, some w368, some w2671, some w1217, some w16, some w92, none, none,
  none, none, some w73, some w22, some w3532, some w1284, some w3285, some w4624, none, none, none, none,
  none, some w87, some w21, none, some w1160, none, none, none, none, none, none, none,
  some w96, some w23, some w4172, some w192, none, none, none, none, none, none, none, some w115,
  some w170, some w619, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w7965, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, some w149, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w14543
]
private def group11_pathWords35 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444590543905, 508218218545, 0, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444580669780,
  0, 581525188900, 661982312020, 727300190500, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 727260936310, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11430950961, 15156484641, 18630588961, 23211909921, 27792851505, 32273683489, 36345324321,
  40105425441, 45456261921, 0, 0, 15729124674, 18630613554, 23211909906, 27786908994, 0,
  36345324306, 41398265154, 45456261906, 0, 0, 0, 18630613539, 23211909651, 27792851475,
  31763638659, 36345324051, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 31769243940, 36345324324, 40105423140, 45456261924, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 41373894501, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40066168950, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507021401, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 1737073441, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1704472868
]⟩

private def group11_seed35 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18043301282327, group11_pathWords35, 3, [0, 3, 5]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group11_pathWords35.checked 18043301282327 = true from checked_of_cells (cells := group11_pathCells35) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells36 : List (Option (WordWitness 10)) := [
  none, some w24, some w30140, some w2356, none, some w2554, some w132, none, some w110, some w13, none, none,
  none, some w2355, none, some w2553, some w131, none, none, some w12, none, none, none, some w9415,
  none, some w11673, some w921, none, none, none, none, none, none, none, some w77, none,
  none, some w1092, none, none, none, none, none, none, none, some w66, none, none,
  some w1910, none, none, none, none, none, none, none, some w74, none, none, some w1304,
  none, none, none, none, none, none, none, some w81, none, some w32339, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w32338, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w18145, some w14, some w1025, some w18443, some w350,
  some w80, some w449, none, none, some w25955, some w5521, some w15, some w1043, some w18442, some w360, some w85, some w204,
  none, none, none, some w18146, some w111, some w1373, some w18474, some w1217, none, none, none, none,
  none, none, some w264, some w168, some w1791, some w2600, none, none, none, none, none, none,
  none, some w308, some w169, none, some w4004, some w2451, none, none, none, none, none, none,
  some w336, some w174, some w3678, some w28990, none, none, none, none, none, none, none, some w385,
  some w167, some w29062, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w29061, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w4750, none, none, some w24985, none, none, none, none,
  none, none, none, none, none, some w2588
]
private def group11_pathWords36 : PathTable 10 := ⟨#[
  0, 182946518065, 225609882145, 311223231265, 0, 444602098465, 508224447265, 0, 654820260385,
  728121033505, 0, 0, 0, 311223231250, 0, 444602098450, 508224447250, 0,
  0, 728121033490, 0, 0, 0, 311223230995, 0, 444602098195, 508224446995,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 581525184820, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 661982054245, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 696108030070, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 696108225895, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108217945,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 19451451937, 23211909921, 27792851745, 31769248545, 36345324321,
  40926266145, 45507564593, 0, 0, 14100617634, 19451451954, 23211909906, 27792851730, 31769248530,
  36345324306, 40926266130, 45507564594, 0, 0, 0, 19451451939, 23211909651, 27188109843,
  32285237779, 36345324051, 0, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 31769370932, 36345324084, 0, 0, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 0, 41376057189, 43506763621, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 41373878390, 43506764118, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 43541632359, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541624409, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023371862, 0, 0, 2721352022, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2719171943
]⟩

private def group11_seed36 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18043309670951, group11_pathWords36, 3, [5, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group11_pathWords36.checked 18043309670951 = true from checked_of_cells (cells := group11_pathCells36) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells37 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, none, some w3868, none, none, some w228, some w50, none, none, none, some w25,
  none, some w4022, none, none, some w227, some w56, none, none, none, none, some w27, some w10400,
  some w699, some w689, none, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, some w813, some w1170,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w209, some w14, some w4575, some w275, some w350,
  none, none, none, none, none, some w51, some w15, some w4574, some w289, some w360, some w124, some w88,
  none, none, none, some w158, some w111, some w7872, some w1158, some w1217, some w123, some w93, none, none,
  none, none, some w563, some w986, some w1332, some w5554, none, none, none, none, none, none,
  none, some w675, some w86, none, none, none, none, none, none, none, none, none,
  some w725, some w90, some w4811, some w2081, none, none, none, none, none, none, none, some w781,
  some w113, some w2172, none, none, none, none, none, none, none, none, some w768, some w114,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w4748, none, some w8395, none, none,
  none, none, none, none, none, none, none, some w3646
]
private def group11_pathWords37 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 444685620130, 0, 0,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 0, 444685619875, 0,
  0, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 444623106580,
  508292641300, 581525189140, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662265157750, 700637878390, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630613537, 23211909921, 27788944161, 31768290081, 36345324321,
  0, 0, 0, 0, 0, 18630613554, 23211909906, 27788944146, 31768290066,
  36345324306, 40926265650, 45507564562, 0, 0, 0, 18630613539, 23211909651, 27788943891,
  31768289811, 36345324051, 40926265635, 45507564563, 0, 0, 0, 0, 23211909652,
  27256304148, 31769375252, 36345324052, 0, 0, 0, 0, 0, 0,
  0, 27793170757, 32373940549, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373871702, 36946711638, 41373948022, 43789867126, 0, 0,
  0, 0, 0, 0, 0, 36945610087, 41391572327, 43789867399, 0,
  0, 0, 0, 0, 0, 0, 0, 41373947512, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507869577, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1166647827, 0,
  1703518739, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1704604180
]⟩

private def group11_seed37 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18043326448143, group11_pathWords37, 3, [2, 3, 5]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group11_pathWords37.checked 18043326448143 = true from checked_of_cells (cells := group11_pathCells37) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells38 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w1631, none, none, some w110, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w8675,
  some w633, some w1092, none, none, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, none, some w812, some w1304,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w209, some w14, some w1025, some w275, some w350,
  some w80, some w449, none, none, some w183, some w51, some w15, some w1043, some w289, some w360, some w85, some w204,
  none, none, none, some w158, some w111, some w7872, some w1158, some w1217, none, none, none, none,
  none, none, some w264, some w1571, some w1791, some w2600, none, none, none, none, none, none,
  none, some w308, some w169, none, none, none, none, none, none, none, none, none,
  some w336, some w174, some w3287, some w1793, none, none, none, none, none, none, none, some w385,
  some w167, some w2450, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1895, none, none, some w5219, some w1538, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1670, some w17744, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4124
]
private def group11_pathWords38 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 444685629985, 0, 0, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 444623102260,
  508292636980, 581525184820, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 661982042230, 696108030070, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613537, 23211909921, 27792851745, 31768290081, 36345324321,
  40926266145, 45507564593, 0, 0, 14049315234, 18630613554, 23211909906, 27792851730, 31768290066,
  36345324306, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 27788943891,
  31768289811, 36345324051, 0, 0, 0, 0, 0, 0, 23211909684,
  27256299828, 31769370932, 36345324084, 0, 0, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 41376045174, 43506751606, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 43506751879, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1736786721, 0,
  0, 2555656737, 2844082977, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2585867350, 2721339510, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2719171977
]⟩

private def group11_seed38 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18043326448167, group11_pathWords38, 3, [0, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group11_pathWords38.checked 18043326448167 = true from checked_of_cells (cells := group11_pathCells38) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells39 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, none, some w3868, some w19559, none, some w228, some w50, none, none, none, some w25,
  none, some w4022, some w19558, none, some w227, some w56, none, none, none, none, some w27, none,
  some w15598, some w689, none, none, none, none, none, none, none, some w31, some w944, none,
  none, none, none, none, none, none, none, none, some w34, none, none, some w1170,
  none, none, none, none, none, none, none, some w39, some w1102, some w15715, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w342, some w14, none, some w5006, some w350,
  none, none, none, none, some w1570, some w349, some w15, some w1689, some w5545, some w360, some w124, some w88,
  none, none, none, some w1431, some w111, some w1583, some w15103, some w1217, some w123, some w93, none, none,
  none, none, some w1687, some w82, some w1332, some w15158, none, none, none, none, none, none,
  none, some w1816, some w86, none, none, none, none, none, none, none, none, none,
  some w725, some w90, none, some w5574, none, none, none, none, none, none, none, some w781,
  some w113, some w19039, none, none, none, none, none, none, none, none, some w1576, some w114,
  none, none, none, none, none, none, none, none, none, some w1525, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w11103, none,
  none, some w7300, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w936
]
private def group11_pathWords39 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 444685620130, 509110129570, 0,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 0, 444685619875, 509110129315,
  0, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517100679700, 581525189140, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 509115310405, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 700637878390, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662265157255, 700637878375, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18631729953, 23211909921, 0, 32318792481, 36345324321,
  0, 0, 0, 0, 15729054738, 18631729938, 23211909906, 27792851250, 32318792466,
  36345324306, 40926265650, 45507564562, 0, 0, 0, 18631729683, 23211909651, 27792851235,
  32318792211, 36345324051, 40926265635, 45507564563, 0, 0, 0, 0, 23229772308,
  27793175060, 31769375252, 36064342548, 0, 0, 0, 0, 0, 0,
  0, 28078973253, 32373940549, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373871702, 36946711638, 0, 43507882102, 0, 0,
  0, 0, 0, 0, 0, 36945610087, 41391572327, 43507882087, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572328, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866633, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1985585683, 0, 0, 2844152851, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2736866663
]⟩

private def group11_seed39 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18043360002575, group11_pathWords39, 3, [2, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group11_pathWords39.checked 18043360002575 = true from checked_of_cells (cells := group11_pathCells39) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells40 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w1631, some w30962, none, some w110, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, none,
  some w31055, some w1092, none, none, none, none, none, none, none, some w66, some w1557, none,
  none, none, none, none, none, none, none, none, some w74, none, none, some w1304,
  none, none, none, none, none, none, none, some w81, some w1716, some w32334, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1844, some w2116, some w342, some w14, some w1025, some w18451, some w350,
  some w80, some w1334, none, none, some w183, some w349, some w15, some w1043, some w18450, some w360, some w85, some w1358,
  none, none, none, some w1431, some w111, none, some w15103, some w1217, none, none, none, none,
  none, none, some w1968, some w168, some w1791, some w27626, none, none, none, none, none, none,
  none, some w2332, some w169, none, none, none, none, none, none, none, none, none,
  some w336, some w174, none, some w3169, none, none, none, none, none, none, none, some w385,
  some w167, some w29058, none, none, none, none, none, none, none, none, some w1904, some w161,
  none, none, none, none, none, none, none, none, none, some w1998, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w9095,
  none, none, some w1499, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w1788
]
private def group11_pathWords40 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 444685629985, 509110139425, 0, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  517100675380, 581525184820, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 509115241285, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 696108030070, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 661982041735, 696108030055, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434087473, 14049384993, 18631729953, 23211909921, 27792851745, 31819383585, 36345324321,
  40926266145, 45506446113, 0, 0, 14049315234, 18631729938, 23211909906, 27792851730, 31819383570,
  36345324306, 40926266130, 45506446098, 0, 0, 0, 18631729683, 23211909651, 0,
  32318792211, 36345324051, 0, 0, 0, 0, 0, 0, 23229767988,
  27793170740, 31769370932, 36064338228, 0, 0, 0, 0, 0, 0,
  0, 28078904133, 32373871429, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 0, 43541436534, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 43541436519, 0,
  0, 0, 0, 0, 0, 0, 0, 41373877608, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751113, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164483105, 0, 0, 2019902241,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2023366964
]⟩

private def group11_seed40 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18043360002599, group11_pathWords40, 3, [0, 3, 6]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group11_pathWords40.checked 18043360002599 = true from checked_of_cells (cells := group11_pathCells40) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells41 : List (Option (WordWitness 10)) := [
  none, some w3075, some w166, some w3, none, none, none, none, none, some w2469, none, none,
  some w26, some w2, none, some w3868, none, some w2999, some w228, some w579, none, none, none, some w25,
  none, some w4022, none, some w2837, some w227, some w56, none, none, none, none, some w27, none,
  none, some w689, none, some w419, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, none, some w1170,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w1309, some w130, some w116, some w14, none, none, some w350,
  none, some w2765, none, none, some w613, some w121, some w15, some w1689, some w10187, some w360, some w124, some w88,
  none, none, none, some w158, some w111, some w1583, some w6118, some w1217, some w123, some w93, none, none,
  none, none, some w656, some w82, some w1332, some w6478, none, some w1036, none, none, none, none,
  none, some w773, some w86, none, none, some w1110, none, none, none, none, none, none,
  some w832, some w90, none, some w5574, none, none, none, none, none, none, none, some w870,
  some w113, some w795, none, none, none, none, none, none, none, none, some w972, some w114,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w12571, none, some w1943,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2529
]
private def group11_pathWords41 : PathTable 10 := ⟨#[
  0, 181353801025, 217592587585, 298089816865, 0, 0, 0, 0, 0,
  696749876545, 0, 0, 251665994770, 298089816850, 0, 444685620130, 0, 581519358370,
  654820250530, 702637560850, 0, 0, 0, 298089816595, 0, 444685619875, 0,
  581519354515, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 581525189140, 0, 696113460820, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 700637878390, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9555109185, 15729124673, 18630611745, 23211909921, 0, 0, 36345324321,
  0, 43914847553, 0, 0, 15442793490, 18630611730, 23211909906, 27792851250, 32368759714,
  36345324306, 40926265650, 45507564562, 0, 0, 0, 18630613539, 23211909651, 27792851235,
  31763540627, 36345324051, 40926265635, 45507564563, 0, 0, 0, 0, 23211880980,
  27793175060, 31769375252, 36345295380, 0, 43546867284, 0, 0, 0, 0,
  0, 27792712005, 32373940549, 0, 0, 43507091301, 0, 0, 0,
  0, 0, 0, 32366531670, 36946711638, 0, 43507882102, 0, 0,
  0, 0, 0, 0, 0, 36828169575, 41391572327, 45418104167, 0,
  0, 0, 0, 0, 0, 0, 0, 39494899320, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507869577, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271580948, 0, 2744677972, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2719241848
]⟩

private def group11_seed41 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18044366635535, group11_pathWords41, 3, [3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group11_pathWords41.checked 18044366635535 = true from checked_of_cells (cells := group11_pathCells41) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells42 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w3865, none, some w603, none, some w110, some w13, none, none,
  some w26, some w2, some w824, none, some w3191, none, some w228, some w12, none, none, none, some w25,
  some w3557, none, some w3190, none, some w227, some w56, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, none, some w846,
  none, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w1017, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, none, none, none, none, none,
  some w80, some w449, none, none, some w183, none, none, none, none, none, some w85, some w88,
  none, none, none, none, none, none, none, none, some w123, some w93, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, some w6832, some w11041, none,
  none, none, none, none, some w11145, some w1537, none, none, some w3805, none, none, none,
  none, none, some w398, some w4322, none, none, none, none, none, none, none, none,
  some w611, some w7828, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w5786
]
private def group11_pathWords42 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 371390554945, 0, 517918177825, 0, 654820260385,
  728121033505, 0, 0, 251665994770, 298089816850, 371390559250, 0, 517918167970, 0,
  654820250530, 728121033490, 0, 0, 0, 298089816595, 371390554435, 0, 517918167715,
  0, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 581592883525, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700637866375, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 0, 0, 0, 0, 0,
  40926266145, 45507564593, 0, 0, 14049315234, 0, 0, 0, 0,
  0, 40926266130, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265635, 45507564563, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507869577, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 714495025, 878090785, 0, 0, 0, 0,
  0, 2522102305, 2841985825, 0, 0, 982930450, 0, 0, 0,
  0, 0, 2557891602, 2841985810, 0, 0, 0, 0, 0,
  0, 0, 0, 2557891603, 2841985315, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736866665
]⟩

private def group11_seed42 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18047587861039, group11_pathWords42, 2, [0, 1, 2, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group11_pathWords42.checked 18047587861039 = true from checked_of_cells (cells := group11_pathCells42) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells43 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w2906, some w603, some w31435, some w110, some w13, none, none,
  none, some w2, none, some w1491, none, some w19646, none, some w12, none, none, none, some w25,
  none, some w2005, none, some w31434, none, none, none, none, none, none, some w77, some w344,
  some w31109, some w5898, some w2917, some w1781, none, none, none, none, none, some w66, none, some w416,
  none, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, some w799, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w971, some w4764, some w209, some w14, some w6459, some w902, some w526,
  some w80, some w449, none, none, some w436, some w51, some w15, none, some w917, none, some w85, some w1132,
  none, none, none, some w158, some w111, none, some w27262, none, some w7945, some w1251, none, none,
  none, none, some w264, some w168, some w27373, some w1520, some w3545, some w3550, none, none, none, none,
  none, some w400, some w1480, some w5015, none, none, none, none, none, none, none, none,
  some w479, some w174, none, none, none, none, none, none, none, none, none, some w662,
  some w167, some w7419, none, none, none, none, none, none, none, none, some w711, some w161,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w955,
  none, none, none, none, none, some w1537, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w25607
]
private def group11_pathWords43 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 444690740305, 517918177825, 581592822865, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 444690810130, 0, 581592892690,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 444690732355, 0,
  581592814915, 0, 0, 0, 0, 0, 0, 371390554420, 444690800980,
  517917977140, 581592883540, 654820059700, 728121020980, 0, 0, 0, 0, 0,
  444690731845, 0, 581592814405, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 696108018055, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004881, 13599536721, 18630613537, 23211909921, 27793175633, 32369885985, 36344969761,
  40926266145, 45507564593, 0, 0, 15729124626, 18630613554, 23211909906, 0, 32369885970,
  0, 40926266130, 45507563826, 0, 0, 0, 18630613539, 23211909651, 0,
  31837001027, 0, 40926253731, 45507563811, 0, 0, 0, 0, 23211909684,
  27793170740, 32369873460, 36349550900, 40926253620, 45507563828, 0, 0, 0, 0,
  0, 27793175061, 31837000517, 36349555221, 0, 0, 0, 0, 0,
  0, 0, 0, 32373940566, 36945605718, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 41373877607, 43789937031, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164550945, 0, 0, 0,
  0, 0, 2841985825, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2841973300
]⟩

private def group11_seed43 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18047587861095, group11_pathWords43, 3, [0, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group11_pathWords43.checked 18047587861095 = true from checked_of_cells (cells := group11_pathCells43) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells44 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, some w8035, some w990, some w614, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w25,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w490,
  none, some w3193, none, some w67, none, none, none, none, none, some w4, none, some w68,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w942, some w1090, some w209, some w14, none, some w4343, some w1375,
  some w2504, some w141, none, none, some w17, some w51, some w15, some w373, none, some w2756, none, some w142,
  none, none, none, some w158, some w111, some w2597, some w297, some w18631, some w16, some w92, none, none,
  none, none, some w73, some w22, some w1792, some w503, some w162, some w365, none, none, none, none,
  none, some w752, some w532, some w4792, none, none, none, none, none, none, none, none,
  some w862, some w23, none, none, none, none, none, none, none, none, none, some w1053,
  some w35, some w6506, none, none, none, none, none, none, none, none, some w1129, some w37,
  none, none, none, none, none, none, none, none, none, some w1202, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w955,
  none, none, none, some w1296, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1476
]
private def group11_pathWords44 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 517918173745, 581592896545, 654820256305,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690731860,
  0, 581592814420, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157361, 14335646241, 18630613537, 23211909921, 0, 31837082657, 36344965681,
  40926263841, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27793175874, 0,
  36349556034, 0, 45507564306, 0, 0, 0, 18630613539, 23211909651, 27793171539,
  32369885715, 36349551699, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32369881380, 36349554980, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793170741, 31837065797, 36349550901, 0, 0, 0, 0, 0,
  0, 0, 0, 32373871446, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945605991, 41390589287, 43506821511, 0,
  0, 0, 0, 0, 0, 0, 0, 41373881976, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506821001, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164550945, 0, 0, 0,
  2271847201, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271555876
]⟩

private def group11_seed44 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18047587861271, group11_pathWords44, 3, [0, 3, 7]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group11_pathWords44.checked 18047587861271 = true from checked_of_cells (cells := group11_pathCells44) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells45 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w4394, none, some w603, none, some w110, some w13, none, none,
  none, some w2, some w4396, none, some w3562, none, none, some w12, none, none, none, some w25,
  none, none, some w3872, none, none, none, none, none, none, none, some w77, none,
  some w401, none, none, none, none, none, none, none, none, some w66, some w31102, some w416,
  some w4652, some w3332, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, some w799, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w209, some w14, none, some w902, some w526,
  some w80, some w449, none, none, some w183, some w6889, some w15, none, some w917, some w6484, some w85, some w204,
  none, none, none, some w158, some w111, none, none, some w7374, none, none, none, none,
  none, none, some w264, some w168, some w27366, some w1520, some w7942, some w5599, none, none, none, none,
  none, some w308, some w1480, some w2755, some w4806, some w5052, none, none, none, none, none, none,
  some w336, some w174, none, none, none, none, none, none, none, none, none, some w385,
  some w167, some w2763, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w24132, some w2111, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2527
]
private def group11_pathWords45 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 361627223905, 0, 517918177825, 0, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 361760323090, 0, 517983196690, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 517981955395,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  517983049300, 0, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 517913879365, 581592814405, 654815961925, 728120763205, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 696108018055, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613537, 23211909921, 0, 32369885985, 36344969761,
  40926266145, 45507564593, 0, 0, 14049315234, 18162939410, 23211909906, 0, 32369885970,
  36946859538, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 0,
  0, 36945618243, 0, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 32369617460, 36349550900, 40925997620, 45507547700, 0, 0, 0, 0,
  0, 27793171269, 31837000517, 36349551429, 40925995845, 45507547973, 0, 0, 0,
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
  0, 0, 0, 2023101253, 2309100357, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309169511
]⟩

private def group11_seed45 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18047587862055, group11_pathWords45, 3, [4, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group11_pathWords45.checked 18047587862055 = true from checked_of_cells (cells := group11_pathCells45) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells46 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, some w2691, none, none, none, none, none,
  some w26, some w2, some w4016, none, some w422, none, some w228, some w50, none, none, none, some w25,
  some w3077, none, some w2614, none, some w227, some w56, none, none, none, none, some w27, none,
  some w265, none, none, none, none, none, none, none, none, some w31, some w31105, some w846,
  some w2700, some w374, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w1017, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w209, some w14, none, some w1503, some w4162,
  none, none, none, none, none, some w51, some w15, none, some w1846, some w607, some w124, some w88,
  none, none, none, some w158, some w111, none, some w1817, some w3994, some w123, some w93, none, none,
  none, none, some w563, some w82, some w27368, some w1272, some w4369, some w546, none, none, none, none,
  none, some w675, some w7354, some w4354, some w564, some w1274, none, none, none, none, none, none,
  some w725, some w90, none, none, none, none, none, none, none, none, none, some w781,
  some w113, some w6164, none, none, none, none, none, none, none, none, some w768, some w114,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w8401, some w4970, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w4973
]
private def group11_pathWords46 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 517982086465, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 361102805410, 0, 517983327250, 0,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 361090352995, 0, 517981947235,
  0, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517981943380, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 517916467525, 581592883525, 654818550085, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700637866375, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630613537, 23211909921, 0, 32373957953, 36945749313,
  0, 0, 0, 0, 0, 18630613554, 23211909906, 0, 32369885490,
  36946990098, 40926265650, 45507564562, 0, 0, 0, 18630613539, 23211909651, 0,
  32369885475, 36945610083, 40926265635, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 32369779220, 36349555220, 40926159380, 45507555860, 0, 0, 0, 0,
  0, 27793170757, 32369746245, 36343259461, 40926126405, 45507555653, 0, 0, 0,
  0, 0, 0, 32373871702, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945610087, 41391572327, 43507870087, 0,
  0, 0, 0, 0, 0, 0, 0, 41373947512, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507869577, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 1983521093, 2271420741, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309100391
]⟩

private def group11_seed46 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18047587865103, group11_pathWords46, 3, [4, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 32
  validPaths := (show group11_pathWords46.checked 18047587865103 = true from checked_of_cells (cells := group11_pathCells46) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells47 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, some w137, none, none, none, none, none, none, none,
  some w26, some w2, some w136, none, some w3191, none, some w228, some w50, none, none, none, some w25,
  some w744, none, some w3190, none, some w227, some w56, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, some w833, some w846,
  none, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w1017, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w340, some w14, none, none, none,
  none, none, none, none, some w1478, some w359, some w15, none, none, none, none, none,
  none, none, none, some w1463, some w111, none, none, none, none, none, none, none,
  none, none, some w563, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w17196, some w17214, some w955,
  some w3509, none, none, none, none, none, none, none, some w3805, some w2109, some w7772, none,
  none, none, none, none, none, none, none, some w4534, some w14514, none, none, none,
  none, none, none, none, none, none, some w7256
]
private def group11_pathWords47 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 362514326305, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 362514326290, 0, 517918167970, 0,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 362514326035, 0, 517918167715,
  0, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 517983048805, 581592883525, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700637866375, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18916942625, 23211909921, 0, 0, 0,
  0, 0, 0, 0, 15729124370, 18916942610, 23211909906, 0, 0,
  0, 0, 0, 0, 0, 0, 18916942355, 23211909651, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211909652,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 598304065, 849962305, 1164550945, 1416209185, 0, 0,
  0, 0, 0, 0, 0, 982930450, 1164550930, 1416209170, 0,
  0, 0, 0, 0, 0, 0, 0, 1164550675, 1416208915,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1452945940
]⟩

private def group11_seed47 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18047587869199, group11_pathWords47, 2, [0, 1, 2, 3, 4]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group11_pathWords47.checked 18047587869199 = true from checked_of_cells (cells := group11_pathCells47) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells48 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, none, some w845, some w3191, some w15622, some w228, some w50, none, none, none, some w25,
  none, some w1527, some w3190, some w31304, some w227, some w56, none, none, none, none, some w27, none,
  none, some w311, none, some w13453, none, none, none, none, none, some w31, none, some w846,
  none, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w1017, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w209, some w14, none, none, none,
  none, none, none, none, none, some w12787, some w15, some w6456, some w1846, some w913, some w124, some w88,
  none, none, none, some w14914, some w111, some w3655, some w1817, some w881, some w123, some w93, none, none,
  none, none, some w563, some w82, some w18401, some w1272, some w928, some w19047, none, none, none, none,
  none, some w675, some w1402, some w5555, none, some w19090, none, none, none, none, none, none,
  some w725, some w90, none, none, none, none, none, none, none, none, none, some w781,
  some w113, some w6164, none, none, none, none, none, none, none, none, some w768, some w114,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w4534, none, none, none, some w6853,
  none, none, none, none, none, none, none, none, none, some w17522
]
private def group11_pathWords48 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 434890119730, 517918167970, 580161804850,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 0, 434890119715, 517918167715,
  580161804835, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 591147398740, 0, 700641220180, 0, 0, 0, 0, 0,
  444690800965, 0, 581592883525, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700637866375, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630613537, 23211909921, 0, 0, 0,
  0, 0, 0, 0, 0, 18632700210, 23211909906, 27180632482, 32369885490,
  36344959906, 40926265650, 45507564562, 0, 0, 0, 18632700195, 23211909651, 27180632483,
  32369885475, 36344959651, 40926265635, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 30386329172, 36349555220, 41391584852, 43511223892, 0, 0, 0, 0,
  0, 27793170757, 31837069637, 36349550917, 0, 43790076261, 0, 0, 0,
  0, 0, 0, 32373871702, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945610087, 41391572327, 43507870087, 0,
  0, 0, 0, 0, 0, 0, 0, 41373947512, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507869577, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1164550675, 0,
  0, 0, 2271846931, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271846932
]⟩

private def group11_seed48 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18047587893775, group11_pathWords48, 3, [2, 3, 7]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group11_pathWords48.checked 18047587893775 = true from checked_of_cells (cells := group11_pathCells48) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells49 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w3182, some w603, some w2697, some w110, some w13, none, none,
  none, some w2, none, some w1982, none, some w1880, none, some w12, none, none, none, some w25,
  none, none, none, some w2512, none, some w32382, none, none, none, none, some w77, none,
  none, some w311, none, some w13453, none, none, none, none, none, some w66, none, some w416,
  none, none, none, none, none, none, none, none, some w74, none, some w3567, some w2406,
  none, none, none, none, none, none, none, some w31553, none, some w799, none, none,
  none, none, none, none, none, none, some w31815, some w32866, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w25750, none, some w209, some w14, some w7320, some w902, some w526,
  some w80, some w449, none, none, some w25937, some w12787, some w15, none, some w917, none, some w85, some w204,
  none, none, none, some w14914, some w111, none, some w27043, none, some w4812, none, none, none,
  none, none, some w26503, some w168, some w18401, some w1520, some w928, some w19047, none, none, none, none,
  none, some w26981, some w1480, some w27992, some w28409, some w29868, none, none, none, none, none, none,
  some w336, some w174, some w3164, some w3176, none, none, none, none, none, none, none, some w27986,
  some w28403, some w29860, none, none, none, none, none, none, none, none, some w28402, some w29859,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w250, none, some w1537, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1595
]
private def group11_pathWords49 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 434918561905, 517918177825, 591131858545, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 434926880530, 0, 591149754130,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  591129961795, 0, 696179582275, 0, 0, 0, 0, 371390554420, 0,
  0, 591147398740, 0, 700641220180, 0, 0, 0, 0, 0,
  444690731845, 0, 581592814405, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 654733620310, 728115590230, 0, 0, 0,
  0, 0, 0, 0, 590109450775, 0, 696108018055, 0, 0,
  0, 0, 0, 0, 0, 0, 645658190200, 727548371320, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9468024945, 0, 18630613537, 23211909921, 27182930033, 32369885985, 36344969761,
  40926266145, 45507564593, 0, 0, 14049445650, 18632700210, 23211909906, 0, 32369885970,
  0, 40926266130, 45507564594, 0, 0, 0, 18632700195, 23211909651, 0,
  30377862467, 0, 41374147907, 0, 0, 0, 0, 0, 23245296180,
  27793170740, 30386329172, 36349550900, 41391584852, 43511223892, 0, 0, 0, 0,
  0, 28327355205, 31837000517, 36883735365, 40383980357, 45473669957, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 40920822870, 45507228758, 0, 0,
  0, 0, 0, 0, 0, 36881838615, 40353636887, 45471773207, 0,
  0, 0, 0, 0, 0, 0, 0, 40353603960, 45471773048,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2271560481, 0, 2841985825, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2721339000
]⟩

private def group11_seed49 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18047587893799, group11_pathWords49, 3, [0, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group11_pathWords49.checked 18047587893799 = true from checked_of_cells (cells := group11_pathCells49) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells50 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, some w2402, none, some w32402, none, none,
  some w26, some w2, none, some w3867, some w3191, some w473, some w228, some w10467, none, none, none, some w25,
  none, some w2996, some w3190, some w2560, some w227, some w56, none, none, none, none, some w27, none,
  none, some w426, none, some w4863, none, none, none, none, none, some w31, none, some w846,
  none, none, none, none, none, none, none, none, some w34, none, some w2461, some w457,
  none, none, none, none, none, none, none, some w31552, none, some w1017, none, none,
  none, none, none, none, none, none, some w31814, some w13486, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w12768, none, none, none, none, some w913, none, some w88,
  none, none, none, none, none, none, none, some w881, none, some w93, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w15466,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w3805, none, none, none,
  none, some w2243, none, some w1418, none, none, none, none, none, none, none, some w6853,
  none, some w7828, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2529
]
private def group11_pathWords50 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 591132058945, 0,
  696716453185, 0, 0, 251665994770, 298089816850, 0, 434885855650, 517918167970, 591152960530,
  654820250530, 702102787090, 0, 0, 0, 298089816595, 0, 434885007475, 517918167715,
  591129761395, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 591129704020, 0, 696111371860, 0, 0, 0, 0, 0,
  444690800965, 0, 581592883525, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 654775030870, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 590109289015, 0, 700637866375, 0, 0,
  0, 0, 0, 0, 0, 0, 645655602040, 727548240760, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 14908019730, 0, 0, 0, 0,
  36344959906, 0, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 36344959651, 0, 45507564563, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 45471765368,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 982930450, 0, 0, 0,
  0, 2271847186, 0, 2742440978, 0, 0, 0, 0, 0,
  0, 0, 2271846931, 0, 2841985315, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2719241848
]⟩

private def group11_seed50 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18047587992079, group11_pathWords50, 2, [1, 2, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group11_pathWords50.checked 18047587992079 = true from checked_of_cells (cells := group11_pathCells50) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells51 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w1981, some w8035, some w107, some w614, some w1802, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w25,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w426, none, some w4863, none, none, none, none, none, some w4, none, some w68,
  none, none, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, some w1533, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w3268, some w3385, some w2208, some w14, none, some w5001, some w1375,
  some w418, some w41, none, none, some w17, some w2246, some w15, none, none, some w246, none, some w6176,
  none, none, none, some w158, some w111, some w2537, some w297, some w2149, some w16, some w92, none, none,
  none, none, some w3527, some w22, some w7880, some w503, some w1226, some w7411, none, none, none, none,
  none, some w3832, some w532, some w3668, none, some w3174, none, none, none, none, none, none,
  some w96, some w23, some w181, some w523, none, none, none, none, none, none, none, some w2981,
  some w35, some w2992, none, none, none, none, none, none, none, none, some w3542, some w4829,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1296, none, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group11_pathWords51 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434910103345, 517918173745, 591152960545, 654820256305,
  702102787105, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591129704020, 0, 696111371860, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 727548302200, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754478385, 14908019745, 18632700705, 23211909921, 0, 31047701537, 36344965681,
  41397146657, 45507564577, 0, 0, 15729124674, 18632700690, 23211909906, 0, 0,
  36947060034, 0, 43881424194, 0, 0, 0, 18630613539, 23211909651, 27181881459,
  32369885715, 36945811059, 40926265875, 45507564579, 0, 0, 0, 0, 23245304100,
  27793174820, 30889645652, 36349554980, 41373890132, 43544778324, 0, 0, 0, 0,
  0, 28327481925, 31837065797, 36883862085, 0, 45473796677, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36881834295, 41390589287, 45471768887, 0,
  0, 0, 0, 0, 0, 0, 0, 40353534840, 45471769464,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2271847201, 0, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group11_seed51 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18047587992087, group11_pathWords51, 3, [0, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group11_pathWords51.checked 18047587992087 = true from checked_of_cells (cells := group11_pathCells51) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells52 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, some w84, none, some w666, none, none, none, none,
  some w26, some w2, some w19429, some w83, some w3191, some w665, some w228, some w50, none, none, none, some w25,
  some w19428, some w322, some w3190, some w1732, some w227, some w56, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, none, some w846,
  none, some w9497, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w1017, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w209, some w3526, some w2251, some w3157, some w18592,
  none, none, none, none, none, some w51, some w3525, some w692, some w3156, some w6927, some w124, some w88,
  none, none, none, some w158, some w9217, some w1789, some w9248, some w11403, some w123, some w93, none, none,
  none, none, some w563, some w82, none, some w1272, none, none, none, none, none, none,
  none, some w675, some w1402, some w5555, some w1948, some w19041, none, none, none, none, none, none,
  some w725, some w90, none, some w15391, none, none, none, none, none, none, none, some w781,
  some w113, some w6164, none, none, none, none, none, none, none, none, some w768, some w114,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w17327, none, none, none,
  none, some w7828, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w7815
]
private def group11_pathWords52 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 434991899425, 0, 580985135905, 0,
  0, 0, 0, 251665994770, 298089816850, 371924931490, 434991899410, 517918167970, 580985135890,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 371924931235, 434991899155, 517918167715,
  580985135635, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 581592883525, 0, 700638005605, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700637866375, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630613537, 22672941857, 27186993697, 31229322017, 36311570977,
  0, 0, 0, 0, 0, 18630613554, 22672941842, 27186993714, 31229322002,
  36311570994, 40926265650, 45507564562, 0, 0, 0, 18630613539, 22672941587, 27186993699,
  31229321747, 36311570979, 40926265635, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 0, 36349555220, 0, 0, 0, 0, 0, 0,
  0, 27793170757, 31837069637, 36349550917, 41391572837, 43508009317, 0, 0, 0,
  0, 0, 0, 32373871702, 36946711638, 0, 43789875350, 0, 0,
  0, 0, 0, 0, 0, 36945610087, 41391572327, 43507870087, 0,
  0, 0, 0, 0, 0, 0, 0, 41373947512, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507869577, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1452831763,
  0, 0, 0, 0, 2841985315, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2736867173
]⟩

private def group11_seed52 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18047588123151, group11_pathWords52, 3, [2, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group11_pathWords52.checked 18047588123151 = true from checked_of_cells (cells := group11_pathCells52) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells53 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w697, none, none, none, none, none, some w13, none, none,
  none, none, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w1162,
  none, some w31354, none, none, none, none, none, none, none, some w66, none, some w416,
  none, none, none, none, none, none, none, none, some w74, some w1245, none, some w32332,
  none, none, none, none, none, none, none, some w81, none, some w799, none, none,
  none, none, none, none, none, none, some w94, some w32331, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w25902, some w25941, some w209, some w1282, some w26993, some w902, some w28001,
  some w80, some w29876, none, none, some w183, none, none, some w26992, some w917, some w28000, some w85, some w29875,
  none, none, none, some w26191, some w111, some w1121, none, some w27706, none, none, none, none,
  none, none, some w26535, some w168, some w27129, some w1520, none, none, none, none, none, none,
  none, some w308, some w1480, some w2755, none, none, none, none, none, none, none, none,
  some w336, some w174, some w2762, some w29057, none, none, none, none, none, none, none, some w1521,
  some w167, some w2763, none, none, none, none, none, none, none, none, some w1622, some w161,
  none, none, none, none, none, none, none, none, none, some w28983, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w23982, some w3957, none, some w11174, none, none, none, none,
  none, none, none, some w12585, none, some w2588, none, none, none, none, none, none,
  none, none, none, some w10056
]
private def group11_pathWords53 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816625, 0, 0, 0, 0, 0,
  728121033505, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 435815063860,
  0, 581273526580, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 581592814405, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 591129691510, 0, 696108021910, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 696108018055, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 696108021400, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11432055857, 14050302497, 18630613537, 23211909681, 28327625505, 32369885985, 36884005665,
  40926266145, 45473940257, 0, 0, 14049315234, 0, 0, 28327625490, 32369885970,
  36884005650, 40926266130, 45473940242, 0, 0, 0, 18646409747, 23211909651, 27238441491,
  0, 36329595411, 0, 0, 0, 0, 0, 0, 23464649012,
  27793170740, 31517712692, 36349550900, 0, 0, 0, 0, 0, 0,
  0, 27793171269, 31837000517, 36349551429, 0, 0, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 41373877622, 43541428374, 0, 0,
  0, 0, 0, 0, 0, 36945605719, 41373877607, 43541424519, 0,
  0, 0, 0, 0, 0, 0, 0, 41373877624, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751337, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 1967336086, 2309108822, 0, 2719171958, 0,
  0, 0, 0, 0, 0, 0, 2309108823, 0, 2719171943,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2719171960
]⟩

private def group11_seed53 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17772710478375, group11_pathWords53, 3, [5, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group11_pathWords53.checked 17772710478375 = true from checked_of_cells (cells := group11_pathCells53) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells54 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, some w11638, none, some w11690, none, some w228, some w50, none, none, none, some w25,
  some w13284, none, some w13344, none, some w227, some w56, none, none, none, none, some w27, none,
  some w15594, none, some w598, none, none, none, none, none, none, some w31, none, some w846,
  none, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w1017, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w209, some w14, none, none, none,
  none, none, none, none, none, some w14902, some w15, some w1618, some w1846, some w11396, some w124, some w88,
  none, none, none, some w18076, some w111, some w2287, some w1817, some w12964, some w123, some w93, none, none,
  none, none, some w563, some w82, some w18461, some w1272, some w2449, some w1009, none, none, none, none,
  none, some w675, some w1402, some w5555, some w1057, none, none, none, none, none, none, none,
  some w725, some w90, none, none, none, none, none, none, none, none, none, some w781,
  some w113, some w6164, none, none, none, none, none, none, none, none, some w768, some w114,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w4534, none, none, some w6056, none,
  none, none, none, none, none, none, none, none, some w5488
]
private def group11_pathWords54 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 361187678770, 0, 515737295410, 0,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 361187678755, 0, 515737295395,
  0, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  515717633620, 0, 662265427540, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 581592883525, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700637866375, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630613537, 23211909921, 0, 0, 0,
  0, 0, 0, 0, 0, 17590295090, 23211909906, 27180702258, 32369885490,
  34700958258, 40926265650, 45507564562, 0, 0, 0, 17590295075, 23211909651, 27180702243,
  32369885475, 34700958243, 40926265635, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 32231822932, 36349555220, 41374217812, 43790136916, 0, 0, 0, 0,
  0, 27793170757, 31837069637, 36349550917, 41391589221, 0, 0, 0, 0,
  0, 0, 0, 32373871702, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945610087, 41391572327, 43507870087, 0,
  0, 0, 0, 0, 0, 0, 0, 41373947512, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507869577, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1164550675, 0,
  0, 2023117843, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1989816852
]⟩

private def group11_seed54 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18047589958159, group11_pathWords54, 3, [2, 3, 6]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group11_pathWords54.checked 18047589958159 = true from checked_of_cells (cells := group11_pathCells54) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells55 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, some w3422, none, some w3306, none, none, none, none, none,
  some w26, some w2, some w3421, none, some w3305, none, some w228, some w50, none, none, none, some w25,
  some w11644, none, some w11693, none, some w227, some w56, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, some w31027, some w846,
  some w650, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w1017, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w4987, some w14, none, none, none,
  none, none, none, none, some w18069, some w4986, some w15, none, none, none, none, none,
  none, none, none, some w11284, some w111, none, none, none, none, none, none, none,
  none, none, some w563, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w17196, some w17214, some w955,
  some w1702, none, none, none, none, none, none, none, some w3805, some w2109, some w2065, none,
  none, none, none, none, none, none, none, some w4534, some w7254, none, none, none,
  none, none, none, none, none, none, some w7256
]
private def group11_pathWords55 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 363049100065, 0, 516560626465, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 363049100050, 0, 516560626450, 0,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 363049099795, 0, 516560626195,
  0, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 516489914725, 581592883525, 662265169765, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700637866375, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 19451716385, 23211909921, 0, 0, 0,
  0, 0, 0, 0, 15727035410, 19451716370, 23211909906, 0, 0,
  0, 0, 0, 0, 0, 0, 19451716115, 23211909651, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211909652,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 598304065, 849962305, 1164550945, 1418306337, 0, 0,
  0, 0, 0, 0, 0, 982930450, 1164550930, 1418306322, 0,
  0, 0, 0, 0, 0, 0, 0, 1164550675, 1418306067,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1452945940
]⟩

private def group11_seed55 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18047604638223, group11_pathWords55, 2, [0, 1, 2, 3, 4]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group11_pathWords55.checked 18047604638223 = true from checked_of_cells (cells := group11_pathCells55) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells56 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w3422, none, some w3306, none, some w110, some w13, none, none,
  none, some w2, some w3421, none, some w3305, none, none, some w12, none, none, none, some w25,
  some w11644, none, some w11693, none, none, none, none, none, none, none, some w77, none,
  none, none, none, none, none, none, none, none, none, some w66, some w19568, some w416,
  some w1910, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, some w799, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w18020, some w18036, some w4987, some w14, some w245, some w902, some w4157,
  some w80, some w15471, none, none, some w183, some w4986, some w15, some w258, some w917, some w4352, some w85, some w15470,
  none, none, none, some w11284, some w111, some w1373, some w18473, some w12973, none, none, none, none,
  none, none, some w264, some w168, none, some w1520, none, none, none, none, none, none,
  none, some w308, some w1480, some w2755, some w4004, some w2451, none, none, none, none, none, none,
  some w336, some w174, some w3678, none, none, none, none, none, none, none, none, some w385,
  some w167, some w19029, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w19028, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2111, some w8438, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1868
]
private def group11_pathWords56 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 363049100065, 0, 516560626465, 0, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 363049100050, 0, 516560626450, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 363049099795, 0, 516560626195,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 516521372005, 581592814405, 661982054245, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 696108018055, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11432068145, 14100634145, 19451716385, 23211909921, 27188110113, 32369885985, 35524289313,
  40926266145, 45474136865, 0, 0, 14049315234, 19451716370, 23211909906, 27188110098, 32369885970,
  35524289298, 40926266130, 45474136850, 0, 0, 0, 19451716115, 23211909651, 27188109843,
  32285039139, 35524289043, 0, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 0, 36349550900, 0, 0, 0, 0, 0, 0,
  0, 27793171269, 31837000517, 36349551429, 41376057189, 43506763621, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 41373878390, 0, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 43506764135, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506763625, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309100357, 2587133797, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2587121272
]⟩

private def group11_seed56 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18047604638247, group11_pathWords56, 3, [4, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group11_pathWords56.checked 18047604638247 = true from checked_of_cells (cells := group11_pathCells56) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells57 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w469, none, none, none, none, none, none, none, none,
  some w26, some w468, none, none, some w3191, none, some w228, some w50, none, none, none, some w1436,
  none, none, some w3190, none, some w227, some w56, none, none, none, none, some w5604, none,
  some w5614, none, none, none, none, none, none, none, none, some w31, none, some w846,
  none, none, none, none, none, none, none, none, some w34, none, some w813, none,
  none, none, none, none, none, none, none, some w39, none, some w6584, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w5913, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w11279, some w2385, none, some w2974, none,
  none, none, none, none, none, some w3523, some w2384, some w8494, some w2973, some w913, some w124, some w88,
  none, none, none, some w10120, some w7861, some w7871, some w7888, some w881, some w123, some w93, none, none,
  none, none, some w12839, some w986, some w12929, some w6474, none, none, none, none, none, none,
  none, some w675, some w1402, some w5555, none, none, none, none, none, none, none, none,
  some w725, some w90, some w4811, some w2081, none, none, none, none, none, none, none, some w781,
  some w113, some w15368, none, none, none, none, none, none, none, none, some w768, some w114,
  none, none, none, none, none, none, none, none, none, some w13162, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w4534, none, none, some w6056, none,
  none, none, none, none, none, none, none, none, some w5488
]
private def group11_pathWords57 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298624590625, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298624590610, 0, 0, 517918167970, 0,
  654820250530, 728121033010, 0, 0, 0, 298624590355, 0, 0, 517918167715,
  0, 654820250275, 728121032995, 0, 0, 0, 0, 379946938900, 0,
  516849021460, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 581592883525, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662265157750, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700637874535, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637874025,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18664036897, 23746683681, 0, 32303063841, 0,
  0, 0, 0, 0, 0, 18664036914, 23746683666, 27788579746, 32303063826,
  36344959906, 40926265650, 45507564562, 0, 0, 0, 18664036899, 23746683411, 27788579491,
  32303063571, 36344959651, 40926265635, 45507564563, 0, 0, 0, 0, 23746683412,
  27256304148, 32303063572, 35812684308, 0, 0, 0, 0, 0, 0,
  0, 27793170757, 31837069637, 36349550917, 0, 0, 0, 0, 0,
  0, 0, 0, 32373871702, 36946711638, 41373948022, 43789867126, 0, 0,
  0, 0, 0, 0, 0, 36945610087, 41391572327, 43507878247, 0,
  0, 0, 0, 0, 0, 0, 0, 41373947512, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507877737, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1164550675, 0,
  0, 2023117843, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1989816852
]⟩

private def group11_seed57 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18047621415439, group11_pathWords57, 3, [2, 3, 6]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group11_pathWords57.checked 18047621415439 = true from checked_of_cells (cells := group11_pathCells57) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells58 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, none, none, some w3191, none, some w228, some w50, none, none, none, some w25,
  none, none, some w3190, none, some w227, some w56, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, some w15600, some w846,
  none, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w1102, some w1017, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1570, none, none, none, some w1846, none, some w124, some w88,
  none, none, none, none, none, none, some w1817, none, some w123, some w93, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w113, some w2452, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1525, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w3805, none, none, none,
  some w17455, none, some w398, some w4324, none, none, none, none, none, none, some w24119, none,
  some w611, some w7300, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w4548, some w936, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w5786
]
private def group11_pathWords58 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 0, 517918167970, 0,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 0, 0, 517918167715,
  0, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 517168374085, 581592883525, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662265157255, 700637866375, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 15729054738, 0, 0, 0, 32369885490,
  0, 40926265650, 45507564562, 0, 0, 0, 0, 0, 0,
  32369885475, 0, 40926265635, 45507564563, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 41391572327, 43789866631, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866633, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 982930450, 0, 0, 0,
  2020188946, 0, 2557891602, 2844152850, 0, 0, 0, 0, 0,
  0, 2020188691, 0, 2557891603, 2844152851, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2585871719, 2736866663,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736866665
]⟩

private def group11_seed58 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18047654969871, group11_pathWords58, 2, [1, 2, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group11_pathWords58.checked 18047654969871 = true from checked_of_cells (cells := group11_pathCells58) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells59 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, none, some w603, some w1733, some w110, some w13, none, none,
  none, some w2, none, none, none, some w1559, none, some w12, none, none, none, some w25,
  none, none, none, none, none, some w1495, none, none, none, none, some w77, none,
  none, none, none, some w461, none, none, none, none, none, some w66, none, some w416,
  none, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, some w799, none, none,
  none, none, none, none, none, none, some w94, some w1406, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w2591, none, some w209, some w14, none, some w902, some w526,
  some w80, some w449, none, none, some w1898, some w683, some w15, none, some w917, none, some w85, some w204,
  none, none, none, some w678, some w111, none, none, none, none, none, none, none,
  none, none, some w2593, some w168, none, some w1520, none, some w1588, none, none, none, none,
  none, some w3393, some w1480, some w15185, none, some w1203, none, none, none, none, none, none,
  some w3400, some w174, none, none, none, none, none, none, none, none, none, some w2811,
  some w167, some w2349, none, none, none, none, none, none, none, none, some w2761, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w3130, some w250, none, some w1537, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w11126, none, some w2588, none, none, none, none, none, none,
  none, none, none, some w1595
]
private def group11_pathWords59 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 0, 517918177825, 581519485585, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 581519517970,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 696213005635, 0, 0, 0, 0, 371390554420, 0,
  0, 0, 0, 700643309140, 0, 0, 0, 0, 0,
  444690731845, 0, 581592814405, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 696108018055, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 726154892920, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9468016785, 0, 18630613537, 23211909921, 0, 32369885985, 36344969761,
  40926266145, 45507564593, 0, 0, 14049315090, 18630611250, 23211909906, 0, 32369885970,
  0, 40926266130, 45507564594, 0, 0, 0, 18630611235, 23211909651, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211872820,
  27793170740, 0, 36349550900, 0, 43513312852, 0, 0, 0, 0,
  0, 27792581445, 31837000517, 36348961605, 0, 43790206821, 0, 0, 0,
  0, 0, 0, 32364442710, 36945605718, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36794746215, 41373877607, 45384680807, 0,
  0, 0, 0, 0, 0, 0, 0, 38960125560, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1985231393,
  2271560481, 0, 2841985825, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2299741543, 0, 2719171943,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2721339000
]⟩

private def group11_seed59 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18047856296487, group11_pathWords59, 3, [0, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group11_pathWords59.checked 18047856296487 = true from checked_of_cells (cells := group11_pathCells59) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells60 : List (Option (WordWitness 10)) := [
  none, some w3075, some w166, some w3, none, none, none, none, none, some w2469, none, none,
  some w26, some w2, none, none, some w3191, some w2999, some w228, some w579, none, none, none, some w25,
  none, none, some w3190, some w2837, some w227, some w56, none, none, none, none, some w27, none,
  none, none, none, some w419, none, none, none, none, none, some w31, none, some w846,
  none, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w1017, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w613, none, none, none, none, some w913, some w124, some w88,
  none, none, none, none, none, none, none, some w881, some w123, some w93, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w972, some w114,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w3805, none, none, none,
  none, some w2243, some w398, some w9165, none, none, none, none, none, none, none, some w6853,
  some w611, some w7828, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w7800, some w2529, none, none, none, none, none, none, none, none,
  none, some w5786
]
private def group11_pathWords60 : PathTable 10 := ⟨#[
  0, 181353801025, 217592587585, 298089816865, 0, 0, 0, 0, 0,
  696749876545, 0, 0, 251665994770, 298089816850, 0, 0, 517918167970, 581519358370,
  654820250530, 702637560850, 0, 0, 0, 298089816595, 0, 0, 517918167715,
  581519354515, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 696113460820, 0, 0, 0, 0, 0,
  444690800965, 0, 581592883525, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700637866375, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 15442793490, 0, 0, 0, 0,
  36344959906, 40926265650, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 36344959651, 40926265635, 45507564563, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 39494899320, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507869577, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 982930450, 0, 0, 0,
  0, 2271847186, 2557891602, 2744538130, 0, 0, 0, 0, 0,
  0, 0, 2271846931, 2557891603, 2841985315, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2467583608,
  2719241848, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736866665
]⟩

private def group11_seed60 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18048661602831, group11_pathWords60, 2, [1, 2, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group11_pathWords60.checked 18048661602831 = true from checked_of_cells (cells := group11_pathCells60) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells61 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w8035, some w1592, some w614, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w25,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w419, none, none, none, none, none, some w4, none, some w68,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, none, some w1297, some w1375,
  some w79, some w41, none, none, some w17, some w121, some w15, none, none, none, none, some w456,
  none, none, none, some w158, some w111, none, some w297, some w2170, some w16, some w92, none, none,
  none, none, some w156, some w22, none, some w503, none, some w1036, none, none, none, none,
  none, some w191, some w532, some w2337, none, some w1110, none, none, none, none, none, none,
  some w222, some w23, none, none, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w2142, some w1296, none, some w5788, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2244, none, some w351, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group11_pathWords61 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 517918173745, 581519452465, 654820256305,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 696113460820, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 0, 32369885745, 36344965681,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 0, 0,
  0, 0, 43914847554, 0, 0, 0, 18630613539, 23211909651, 0,
  32369885715, 36344965779, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 36349554980, 0, 43546867284, 0, 0, 0, 0,
  0, 27792708165, 31837065797, 36349088325, 0, 43507091301, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2023117857,
  2271847201, 0, 2744538145, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2301773159, 0, 2735883623,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group11_seed61 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18048661602839, group11_pathWords61, 3, [0, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group11_pathWords61.checked 18048661602839 = true from checked_of_cells (cells := group11_pathCells61) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells62 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, some w70, none, none, none, none,
  some w26, some w2, some w3702, none, some w3191, some w69, some w228, some w50, none, none, none, some w25,
  some w3864, none, some w3190, some w255, some w227, some w56, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, none, some w846,
  none, some w825, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w1017, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w209, some w14, none, some w320, some w4592,
  none, none, none, none, none, some w51, some w15, some w10156, some w328, some w903, some w124, some w88,
  none, none, none, some w158, some w111, some w9237, some w1432, some w2542, some w123, some w93, none, none,
  none, none, some w563, some w82, none, some w1272, none, none, none, none, none, none,
  none, some w675, some w1402, some w5555, none, some w5855, none, none, none, none, none, none,
  some w725, some w90, none, some w1770, none, none, none, none, none, none, none, some w781,
  some w113, some w6164, none, none, none, none, none, none, none, none, some w768, some w114,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w8387, none, none, some w6853,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1686
]
private def group11_pathWords62 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 581519909665, 0,
  0, 0, 0, 251665994770, 298089816850, 371390157730, 0, 517918167970, 581519909650,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 371390157475, 0, 517918167715,
  581519909395, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 581592883525, 0, 700638136165, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700637866375, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630613537, 23211909921, 0, 31764095777, 36344994337,
  0, 0, 0, 0, 0, 18630613554, 23211909906, 27792774050, 31764095762,
  36344994354, 40926265650, 45507564562, 0, 0, 0, 18630613539, 23211909651, 27792773795,
  31764095507, 36344994339, 40926265635, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 0, 36349555220, 0, 0, 0, 0, 0, 0,
  0, 27793170757, 31837069637, 36349550917, 0, 43508139877, 0, 0, 0,
  0, 0, 0, 32373871702, 36946711638, 0, 43789883510, 0, 0,
  0, 0, 0, 0, 0, 36945610087, 41391572327, 43507870087, 0,
  0, 0, 0, 0, 0, 0, 0, 41373947512, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507869577, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1450742803,
  0, 0, 2271846931, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309169477
]⟩

private def group11_seed62 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18049735344655, group11_pathWords62, 3, [2, 4, 7]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group11_pathWords62.checked 18049735344655 = true from checked_of_cells (cells := group11_pathCells62) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells63 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, none, some w3868, some w3191, some w19645, some w228, some w50, none, none, none, some w25,
  none, some w4022, some w3190, some w19644, some w227, some w56, none, none, none, none, some w27, none,
  none, some w689, none, none, none, none, none, none, none, some w31, none, some w846,
  none, none, none, none, none, none, none, none, some w34, none, none, some w1170,
  none, none, none, none, none, none, none, some w39, none, some w1017, none, none,
  none, none, none, none, none, none, some w47, some w13450, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w209, some w14, none, none, some w350,
  none, none, none, none, none, some w51, some w15, some w1689, some w1846, some w360, some w124, some w88,
  none, none, none, some w158, some w111, some w1583, some w1817, some w1217, some w123, some w93, none, none,
  none, none, some w563, some w82, some w1332, some w1272, none, none, none, none, none, none,
  none, some w675, some w1402, some w5555, none, none, none, none, none, none, none, none,
  some w725, some w90, none, some w5574, none, none, none, none, none, none, none, some w781,
  some w113, some w13174, none, none, none, none, none, none, none, none, some w768, some w114,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w6853,
  none, some w7828, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2529
]
private def group11_pathWords63 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 444685620130, 517918167970, 581587702690,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 0, 444685619875, 517918167715,
  581587702435, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 581525189140, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 581592883525, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 700637878390, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700637866375, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 700637877880, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630613537, 23211909921, 0, 0, 36345324321,
  0, 0, 0, 0, 0, 18630613554, 23211909906, 27792851250, 32369885490,
  36345324306, 40926265650, 45507564562, 0, 0, 0, 18630613539, 23211909651, 27792851235,
  32369885475, 36345324051, 40926265635, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 31769375252, 36349555220, 0, 0, 0, 0, 0, 0,
  0, 27793170757, 31837069637, 36349550917, 0, 0, 0, 0, 0,
  0, 0, 0, 32373871702, 36946711638, 0, 43507882102, 0, 0,
  0, 0, 0, 0, 0, 36945610087, 41391572327, 43789867367, 0,
  0, 0, 0, 0, 0, 0, 0, 41373947512, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507869577, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2271846931, 0, 2841985315, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2719241848
]⟩

private def group11_seed63 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18051882828303, group11_pathWords63, 3, [2, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group11_pathWords63.checked 18051882828303 = true from checked_of_cells (cells := group11_pathCells63) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

def batch26 : Array (CliqueBoxSeed 10 3 7 8 (by decide)) :=
  #[group11_seed0, group11_seed1, group11_seed2, group11_seed3, group11_seed4, group11_seed5, group11_seed6, group11_seed7, group11_seed8, group11_seed9, group11_seed10, group11_seed11, group11_seed12, group11_seed13, group11_seed14, group11_seed15, group11_seed16, group11_seed17, group11_seed18, group11_seed19, group11_seed20, group11_seed21, group11_seed22, group11_seed23, group11_seed24, group11_seed25, group11_seed26, group11_seed27, group11_seed28, group11_seed29, group11_seed30, group11_seed31, group11_seed32, group11_seed33, group11_seed34, group11_seed35, group11_seed36, group11_seed37, group11_seed38, group11_seed39, group11_seed40, group11_seed41, group11_seed42, group11_seed43, group11_seed44, group11_seed45, group11_seed46, group11_seed47, group11_seed48, group11_seed49, group11_seed50, group11_seed51, group11_seed52, group11_seed53, group11_seed54, group11_seed55, group11_seed56, group11_seed57, group11_seed58, group11_seed59, group11_seed60, group11_seed61, group11_seed62, group11_seed63]

end RamseyC11.CliqueProfiles.Ear3Length8
end

section
namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 8192
set_option maxHeartbeats 0

open ExactPathReplay TrianglePathBank

private def group12_pathCells0 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w1631, some w603, some w31431, some w110, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, none,
  none, some w1092, none, none, none, none, none, none, none, some w66, none, some w416,
  none, none, none, none, none, none, none, none, some w74, none, none, some w1304,
  none, none, none, none, none, none, none, some w81, none, some w799, none, none,
  none, none, none, none, none, none, some w94, some w13440, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w209, some w14, some w1025, some w902, some w10219,
  some w80, some w449, none, none, some w183, some w51, some w15, some w1043, some w917, some w10218, some w85, some w204,
  none, none, none, some w158, some w111, none, none, some w1217, none, none, none, none,
  none, none, some w264, some w168, some w1791, some w1520, none, none, none, none, none, none,
  none, some w308, some w1480, some w2755, none, none, none, none, none, none, none, none,
  some w336, some w174, none, some w3169, none, none, none, none, none, none, none, some w385,
  some w167, some w15362, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w17433, some w250, none, some w1537, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w3958, none, some w2588, none, none, none, none, none, none,
  none, none, none, some w1595
]
private def group12_pathWords0 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 444685629985, 517918177825, 581587712545, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 581525184820, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 581592814405, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 696108030070, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 696108018055, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 696108029560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613537, 23211909921, 27792851745, 32369885985, 36349231905,
  40926266145, 45507564593, 0, 0, 14049315234, 18630613554, 23211909906, 27792851730, 32369885970,
  36349231890, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 0,
  0, 36345324051, 0, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 31769370932, 36349550900, 0, 0, 0, 0, 0, 0,
  0, 27793171269, 31837000517, 36349551429, 0, 0, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 0, 43541436534, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 43506751847, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1989493537,
  2271560481, 0, 2841985825, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309178727, 0, 2719171943,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2721339000
]⟩

private def group12_seed0 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18051882828327, group12_pathWords0, 3, [0, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group12_pathWords0.checked 18051882828327 = true from checked_of_cells (cells := group12_pathCells0) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells1 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w3865, none, none, some w1859, some w110, some w13, none, none,
  some w26, some w2, some w824, none, none, some w5899, some w228, some w12, none, none, none, some w25,
  some w3557, none, none, some w6206, some w227, some w56, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w1058, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w1291, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w1401, some w1704, none, none, none, none, some w914,
  none, none, none, none, some w1740, none, none, none, none, some w988, none, none,
  none, none, none, none, none, none, none, some w2758, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w17208, some w14472, none,
  none, none, none, some w250, none, none, none, none, some w23404, none, none, none,
  none, some w1021, none, none, none, none, none, none, none, none, none, some w4316
]
private def group12_pathWords1 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 371390554945, 0, 0, 590395750945, 654820260385,
  728121033505, 0, 0, 251665994770, 298089816850, 371390559250, 0, 0, 590395741090,
  654820250530, 728121033490, 0, 0, 0, 298089816595, 371390554435, 0, 0,
  590395740835, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 582407558230, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 700637865880, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11433038897, 14049319457, 0, 0, 0, 0, 36899734305,
  0, 0, 0, 0, 15728006162, 0, 0, 0, 0,
  36899734290, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 36899733795, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 714564929, 983000385, 0, 0, 0, 0,
  2271560481, 0, 0, 0, 0, 878082466, 0, 0, 0,
  0, 2271560466, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2306233363
]⟩

private def group12_seed1 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18056177795631, group12_pathWords1, 2, [0, 1, 2, 7]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group12_pathWords1.checked 18056177795631 = true from checked_of_cells (cells := group12_pathCells1) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells2 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, none, none, none, some w5899, some w228, some w50, none, none, none, some w25,
  none, none, none, some w6206, some w227, some w56, none, none, none, none, some w27, some w344,
  none, none, none, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w1058, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w1291, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1740, none, none, none, none, some w2501, some w124, some w88,
  none, none, none, none, none, none, none, some w2758, some w123, some w93, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w711, some w114,
  none, none, none, none, none, none, none, none, none, some w1647, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w17232, none, none, none,
  none, some w2587, some w398, some w2436, none, none, none, none, none, none, none, some w4316,
  some w611, some w4323, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w11160, some w3962, none, none, none, none, none, none, none, none,
  none, some w25097
]
private def group12_pathWords2 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 0, 0, 590395741090,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 0, 0, 0,
  590395740835, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 444690800980,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 582407558230, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 700637865880, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 15728006162, 0, 0, 0, 0,
  36899733810, 40926265650, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 36899733795, 40926265635, 45507564563, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866617, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 983000338, 0, 0, 0,
  0, 2306233362, 2557891602, 2843104274, 0, 0, 0, 0, 0,
  0, 0, 2306233363, 2557891603, 2843104275, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2585876088,
  2736871032, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736871033
]⟩

private def group12_seed2 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18056177795663, group12_pathWords2, 2, [1, 2, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group12_pathWords2.checked 18056177795663 = true from checked_of_cells (cells := group12_pathCells2) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells3 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w697, none, some w2906, none, none, none, some w13, none, none,
  none, some w10376, none, none, none, none, none, some w12, none, none, none, some w25,
  none, some w2005, none, none, none, none, none, none, none, none, some w77, some w8678,
  none, none, none, some w1781, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, some w1093, none, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, some w1212, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1401, some w1704, some w209, some w1282, some w26923, some w6126, some w914,
  some w80, some w982, none, none, some w14875, some w26139, none, none, none, some w988, some w85, some w1015,
  none, none, none, some w1269, some w111, some w26922, some w5820, some w27829, none, some w1251, none, none,
  none, none, some w1617, some w168, some w12944, some w28015, some w3545, some w3550, none, none, none, none,
  none, some w10157, some w169, some w1848, none, none, none, none, none, none, none, none,
  some w9272, some w27830, none, none, none, none, none, none, none, none, none, some w11441,
  some w167, none, none, none, none, none, none, none, none, none, some w11504, some w161,
  none, none, none, none, none, none, none, none, none, some w1433, none, none,
  none, none, none, none, none, none, none, none, none, some w14458, none, some w7766,
  none, none, none, none, none, some w4556, none, none, none, some w5205, none, none,
  none, none, none, some w1641, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w25658
]
private def group12_pathWords3 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816625, 0, 444690740305, 0, 0, 0,
  728121033505, 0, 0, 0, 288121915810, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 444690732355, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 444690739540,
  0, 0, 0, 728121020980, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 582406452310, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 696108017560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11433038897, 14049319457, 18630613537, 23211909681, 27810477137, 32373879889, 36899734305,
  40926266145, 45489668897, 0, 0, 13244008866, 18007620002, 0, 0, 0,
  36899734290, 40926266130, 45489668882, 0, 0, 0, 18630681107, 23211909651, 27810469187,
  32373871939, 36400403779, 0, 45507563811, 0, 0, 0, 0, 23212990772,
  27793170740, 32373879124, 36899721780, 40926253620, 45507563828, 0, 0, 0, 0,
  0, 27793171221, 32373871429, 36400403269, 0, 0, 0, 0, 0,
  0, 0, 0, 32373879126, 36400410966, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945728871, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41375848056, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751097, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 714634833, 0, 1164417569, 0, 0, 0,
  0, 0, 2843104305, 0, 0, 0, 1164413346, 0, 0,
  0, 0, 0, 2844222738, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2843103540
]⟩

private def group12_seed3 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17781299888743, group12_pathWords3, 3, [0, 1, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group12_pathWords3.checked 17781299888743 = true from checked_of_cells (cells := group12_pathCells3) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells4 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, none, some w31572, some w614, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w25,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w490,
  none, none, none, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w942, some w488, some w369, some w14, some w4336, some w281, some w5269,
  some w2504, some w141, none, none, some w17, some w377, some w15, some w373, none, none, none, some w142,
  none, none, none, some w1269, some w111, some w2597, none, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, some w1322, some w2500, some w162, some w2507, none, none, none, none,
  none, some w752, some w21, some w649, none, none, none, none, none, none, none, none,
  some w862, some w9296, none, none, none, none, none, none, none, none, none, some w1053,
  some w35, none, none, none, none, none, none, none, none, none, some w1129, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w4315, some w772, some w3134, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w6861, some w6864, none, none, none, none, none, none, none, none,
  none, some w17735
]
private def group12_pathWords4 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 0, 590395746865, 654820256305,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690731860,
  0, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157361, 15728006177, 18630681377, 23211909921, 27810550817, 32373953569, 36400485409,
  40926263841, 45507564321, 0, 0, 15729124674, 18630681362, 23211909906, 27793175874, 0,
  0, 0, 45507564306, 0, 0, 0, 18630681107, 23211909651, 27793171539,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 32373871444, 36899729700, 40926261540, 45489664292, 0, 0, 0, 0,
  0, 27793170741, 32373936709, 36400468549, 0, 0, 0, 0, 0,
  0, 0, 0, 32373871446, 36400403286, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945605991, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373881976, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2306233121, 2557891361, 2843104033, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586007160,
  2719176312, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2719176313
]⟩

private def group12_seed4 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18056177795863, group12_pathWords4, 3, [0, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group12_pathWords4.checked 18056177795863 = true from checked_of_cells (cells := group12_pathCells4) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells5 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, some w730, none, none, some w5899, some w228, some w50, none, none, none, some w25,
  some w1589, none, none, some w6206, some w227, some w56, none, none, none, none, some w27, none,
  some w401, some w9456, none, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w1058, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w1291, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1740, none, none, none, none, some w2501, some w124, some w88,
  none, none, none, none, none, none, none, some w2758, some w123, some w93, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w768, some w114,
  none, none, none, none, none, none, none, none, none, some w1647, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w2202, none, none, none,
  none, some w2587, some w398, some w2436, none, none, none, none, none, none, none, some w4316,
  some w611, some w4323, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w4755, some w2529, none, none, none, none, none, none, none, none,
  none, some w12641
]
private def group12_pathWords5 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 361154255410, 0, 0, 590395741090,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 361154255395, 0, 0,
  590395740835, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517983049300, 582407558740, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 582407558230, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 700637865880, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 15728006162, 0, 0, 0, 0,
  36899733810, 40926265650, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 36899733795, 40926265635, 45507564563, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373947512, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866617, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 983070226, 0, 0, 0,
  0, 2306233362, 2557891602, 2843104274, 0, 0, 0, 0, 0,
  0, 0, 2306233363, 2557891603, 2843104275, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586973816,
  2719241848, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2719241849
]⟩

private def group12_seed5 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18056177796623, group12_pathWords5, 2, [1, 2, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group12_pathWords5.checked 18056177796623 = true from checked_of_cells (cells := group12_pathCells5) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells6 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w4394, none, some w4199, some w1859, some w110, some w13, none, none,
  none, some w2, some w4396, none, some w3562, some w31478, none, some w12, none, none, none, some w25,
  none, none, some w3872, some w31472, none, none, none, none, none, none, some w77, none,
  some w401, some w9456, none, none, none, none, none, none, none, some w66, none, some w31564,
  some w4652, some w3332, none, none, none, none, none, none, some w74, some w1093, none, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, some w1212, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w14, none, none, some w914,
  none, some w982, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1848, none, some w5052, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w161,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w2280, none, none, some w250, none, some w4556, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2111, none, some w25651, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1595
]
private def group12_pathWords6 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 361627223905, 0, 517982078305, 590395750945, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 361760323090, 0, 517983196690, 582407706130,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 517981955395,
  582406464835, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  517983049300, 582407558740, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 590391452485, 654815961925, 728120763205, 0, 0, 0, 0,
  0, 0, 517981942870, 582406452310, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 696108017560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 23211909921, 0, 0, 36899734305,
  0, 45489668897, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 36400403269, 0, 45507547973, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450812193, 0, 0,
  2271560481, 0, 2843104305, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309100357, 0, 2843087685, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2721339000
]⟩

private def group12_seed6 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18056177796647, group12_pathWords6, 2, [0, 4, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group12_pathWords6.checked 18056177796647 = true from checked_of_cells (cells := group12_pathCells6) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells7 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, some w2691, some w31473, none, none, none, none,
  some w26, some w2, some w4016, none, some w422, some w8699, some w228, some w50, none, none, none, some w25,
  some w3077, none, some w2614, some w31471, some w227, some w56, none, none, none, none, some w27, none,
  some w265, some w4412, none, none, none, none, none, none, none, some w31, none, some w31568,
  some w2700, some w374, none, none, none, none, none, none, some w34, some w1058, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w1291, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w111, none, none, some w2758, none, some w93, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w7921, none, some w7991, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w114,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w12498, none, none, some w4316,
  none, some w4323, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w4970, none, some w17922, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2529
]
private def group12_pathWords7 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 517982086465, 582406595905, 0,
  0, 0, 0, 251665994770, 298089816850, 361102805410, 0, 517983327250, 582407836690,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 361090352995, 0, 517981947235,
  582406456675, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517981943380, 582406452820, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 590394040645, 654818550085, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 582407558230, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 700637865880, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 23211909651, 0,
  0, 36899733795, 0, 45507564563, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 36899594565, 0, 45489529157, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1450811923,
  0, 0, 2306233363, 0, 2843104275, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2271420741, 0, 2843095365, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2719241848
]⟩

private def group12_seed7 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18056177799695, group12_pathWords7, 2, [2, 4, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group12_pathWords7.checked 18056177799695 = true from checked_of_cells (cells := group12_pathCells7) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells8 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w974, none, some w59, some w1424, some w614, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w25,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w265, some w4412, none, none, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w14, none, some w2390, some w188,
  some w79, some w41, none, none, some w17, some w377, some w15, none, some w254, some w2757, none, none,
  none, none, none, some w1269, some w111, none, some w2674, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, some w6128, some w1143, none, some w165, none, none, none, none,
  none, some w638, some w21, some w1691, some w160, some w1950, none, none, none, none, none, none,
  some w693, some w23, none, none, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w7766,
  none, none, some w6395, some w1089, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w515, some w4752, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w4973
]
private def group12_pathWords8 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361491887665, 0, 517983327265, 582407836705, 654820256305,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517981943380, 582406452820, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23211909921, 0, 32652022817, 36946990113,
  40926265905, 45507564577, 0, 0, 15729124674, 18630681362, 23211909906, 0, 32373957954,
  36400489794, 0, 0, 0, 0, 0, 18630681107, 23211909651, 0,
  32373884259, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 32650638932, 36945606228, 0, 45507555620, 0, 0, 0, 0,
  0, 27810533957, 32373936709, 36899590725, 40926122565, 45489525317, 0, 0, 0,
  0, 0, 0, 32651682902, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164417569, 0, 0, 1985227313,
  2306233377, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2023371044, 2306224420, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309100391
]⟩

private def group12_seed8 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18056177799703, group12_pathWords8, 3, [0, 3, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group12_pathWords8.checked 18056177799703 = true from checked_of_cells (cells := group12_pathCells8) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells9 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, some w137, none, none, none, none, none, none, none,
  some w26, some w2, some w136, none, none, some w5899, some w228, some w50, none, none, none, some w25,
  some w744, none, none, some w6206, some w227, some w56, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, some w833, some w9455,
  none, none, none, none, none, none, none, none, some w34, some w1058, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w1291, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1740, none, some w3825, none, none, some w2501, none, none,
  none, none, none, none, some w11294, none, none, some w2758, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1978, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w23460, none, some w4309, none,
  none, some w2587, none, none, none, none, none, none, some w12498, none, none, some w4316,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1686
]
private def group12_pathWords9 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 362514326305, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 362514326290, 0, 0, 590395741090,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 362514326035, 0, 0,
  590395740835, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 517983048805, 582407558245, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 582407558230, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 700637865880, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 15728006162, 0, 22657213202, 0, 0,
  36899733810, 0, 0, 0, 0, 0, 0, 22657212947, 0,
  0, 36899733795, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 36400472389, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 983000082, 0, 1450812178, 0,
  0, 2306233362, 0, 0, 0, 0, 0, 0, 1450811923,
  0, 0, 2306233363, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309169477
]⟩

private def group12_seed9 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18056177803791, group12_pathWords9, 2, [1, 2, 4, 7]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group12_pathWords9.checked 18056177803791 = true from checked_of_cells (cells := group12_pathCells9) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells10 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w697, none, some w3182, none, some w2697, none, some w13, none, none,
  none, none, none, some w11665, none, none, none, some w12, none, none, none, some w25,
  none, none, none, some w2512, none, none, none, none, none, none, some w77, none,
  none, some w9460, none, none, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, some w1093, none, some w2406,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, some w1212, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1401, some w1704, some w209, some w1282, some w26716, none, some w914,
  some w80, some w982, none, none, some w183, none, some w14955, some w26710, none, some w988, some w85, some w1015,
  none, none, none, some w1269, some w111, none, none, none, some w4812, none, none, none,
  none, none, some w1617, some w168, none, some w2296, some w11505, none, none, none, none, none,
  none, some w1870, some w169, some w1848, none, some w3691, none, none, none, none, none, none,
  some w1977, some w174, some w3164, some w3176, none, none, none, none, none, none, none, some w385,
  some w167, none, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w1433, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w6049, none, some w250, none, some w4556, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w24421, none, some w25637, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1595
]
private def group12_pathWords10 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816625, 0, 434918561905, 0, 591131858545, 0,
  728121033505, 0, 0, 0, 0, 0, 434917312930, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  591129961795, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 591131670100, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 582406452310, 0, 728115590230, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 696108017560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11433038897, 14049319457, 18630613537, 23211909681, 27182410097, 0, 36899734305,
  40926266145, 45489668897, 0, 0, 14049315234, 0, 22600452514, 27182332322, 0,
  36899734290, 40926266130, 45489668882, 0, 0, 0, 18630681107, 23211909651, 0,
  0, 0, 41374147907, 0, 0, 0, 0, 0, 23212990772,
  27793170740, 0, 36945622612, 41375856212, 0, 0, 0, 0, 0,
  0, 27810468677, 32373871429, 36400403269, 0, 45507224389, 0, 0, 0,
  0, 0, 0, 32650638422, 36945605718, 40920822870, 45507228758, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751097, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073201, 0,
  2271560481, 0, 2843104305, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2305897558, 0, 2842768470, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2721339000
]⟩

private def group12_seed10 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17781299921447, group12_pathWords10, 3, [0, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group12_pathWords10.checked 17781299921447 = true from checked_of_cells (cells := group12_pathCells10) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells11 : List (Option (WordWitness 10)) := [
  none, none, some w166, some w697, none, none, none, some w2402, none, none, none, none,
  some w5600, none, none, some w3867, none, none, none, some w50, none, none, none, some w25,
  none, some w2996, none, some w2560, none, some w56, none, none, none, none, some w5058, none,
  none, some w426, none, none, none, none, none, none, none, some w4841, none, none,
  none, none, none, none, none, none, none, none, some w4853, some w19655, none, some w457,
  none, none, none, none, none, none, none, some w4856, none, none, none, none,
  none, none, none, none, none, none, some w5352, some w32391, none, none, none, none,
  none, none, none, none, none, some w5629, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w18033, some w209, some w1282, none, none, none,
  some w4813, none, none, none, some w25904, none, some w14951, some w26675, none, some w2501, some w124, some w88,
  none, none, none, some w1269, some w111, some w26673, none, some w2758, some w123, some w93, none, none,
  none, none, some w563, some w5537, none, some w1522, some w1226, none, none, none, none, none,
  none, some w675, some w5548, some w18643, none, some w739, none, none, none, none, none, none,
  some w725, some w15216, some w761, some w15472, none, none, none, none, none, none, none, some w781,
  some w6495, none, none, none, none, none, none, none, none, none, some w768, some w6508,
  none, none, none, none, none, none, none, none, none, some w19050, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1385, none, some w4316,
  none, some w4323, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w3261, none, some w17918, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2529
]
private def group12_pathWords11 : PathTable 10 := ⟨#[
  0, 0, 217592587585, 298089816625, 0, 0, 0, 591132058945, 0,
  0, 0, 0, 211617810850, 0, 0, 434885855650, 0, 0,
  0, 728121033010, 0, 0, 0, 298089816595, 0, 434885007475, 0,
  591129761395, 0, 728121032995, 0, 0, 0, 0, 371390554900, 0,
  0, 591129704020, 0, 0, 0, 0, 0, 0, 0,
  444690739525, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982065750, 582406575190, 0, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591131657575, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662013499000, 696611334040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696611334025,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 13599466817, 18630613537, 23211909681, 0, 0, 0,
  41376245057, 0, 0, 0, 13226113442, 0, 22568995234, 27180366242, 0,
  36899733810, 40926265650, 45507564562, 0, 0, 0, 18630681107, 23211909651, 27180312947,
  0, 36899733795, 40926265635, 45507564563, 0, 0, 0, 0, 23211909652,
  27793171220, 0, 36945753684, 41373890132, 0, 0, 0, 0, 0,
  0, 27793170757, 32373879109, 36400410949, 0, 45507354949, 0, 0, 0,
  0, 0, 0, 32373871702, 36896379990, 40922911830, 45486314582, 0, 0,
  0, 0, 0, 0, 0, 36945610087, 41375843687, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373947512, 43538208376,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43538208377, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1737073171, 0, 2306233363, 0, 2843104275, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2268206166, 0, 2842891350, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2719241848
]⟩

private def group12_seed11 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17781300019727, group12_pathWords11, 3, [2, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group12_pathWords11.checked 17781300019727 = true from checked_of_cells (cells := group12_pathCells11) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells12 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w1981, none, some w107, some w614, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w25,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w426, none, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w173, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w14, some w15004, none, some w1366,
  some w418, some w41, none, none, some w17, some w377, some w15, none, none, some w246, none, none,
  none, none, none, some w1269, some w111, some w2537, none, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, none, some w1522, some w1226, none, none, none, none, none,
  none, some w638, some w21, some w649, none, some w189, none, none, none, none, none, none,
  some w693, some w2295, some w181, some w2350, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, none, some w1089, none, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1372, none, some w6083, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group12_pathWords12 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434910103345, 0, 591152960545, 654820256305,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591129704020, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23211909921, 27181881137, 0, 36899734065,
  41397146657, 45507564577, 0, 0, 15729124674, 18630681362, 23211909906, 0, 0,
  36947060034, 0, 0, 0, 0, 0, 18630681107, 23211909651, 27181881459,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 0, 36945753684, 41373890132, 0, 0, 0, 0, 0,
  0, 27810533957, 32373936709, 36400468549, 0, 45507351109, 0, 0, 0,
  0, 0, 0, 32651682902, 36896318550, 40922850390, 45486253142, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 0,
  2306233377, 0, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2268144726, 0, 2842895446, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group12_seed12 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18056177926679, group12_pathWords12, 3, [0, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group12_pathWords12.checked 18056177926679 = true from checked_of_cells (cells := group12_pathCells12) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells13 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, some w84, none, none, none, none, none, none,
  some w26, some w2, none, some w83, none, some w5899, some w228, some w50, none, none, none, some w25,
  none, some w322, none, some w6206, some w227, some w56, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, none, some w694,
  none, none, none, none, none, none, none, none, some w34, some w1058, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w1291, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1740, none, none, none, none, some w2501, some w124, some w88,
  none, none, none, none, none, none, none, some w2758, some w123, some w93, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w768, some w114,
  none, none, none, none, none, none, none, none, none, some w1647, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w4532, none, none, none,
  none, some w2587, some w398, some w2436, none, none, none, none, none, none, none, some w4316,
  some w611, some w4323, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w6070, some w2529, none, none, none, none, none, none, none, none,
  none, some w12641
]
private def group12_pathWords13 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 434991899425, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 434991899410, 0, 590395741090,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 0, 434991899155, 0,
  590395740835, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 591147386725, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 582407558230, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 700637865880, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 15728006162, 0, 0, 0, 0,
  36899733810, 40926265650, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 36899733795, 40926265635, 45507564563, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373947512, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866617, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 983069714, 0, 0, 0,
  0, 2306233362, 2557891602, 2843104274, 0, 0, 0, 0, 0,
  0, 0, 2306233363, 2557891603, 2843104275, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586973304,
  2719241848, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2719241849
]⟩

private def group12_seed13 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18056178057743, group12_pathWords13, 2, [1, 2, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group12_pathWords13.checked 18056178057743 = true from checked_of_cells (cells := group12_pathCells13) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells14 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, none, none, none, some w5899, some w228, some w50, none, none, none, some w25,
  none, none, none, some w6206, some w227, some w56, none, none, none, none, some w27, some w782,
  none, none, none, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w1058, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w1291, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1740, none, none, none, none, some w2501, some w124, some w88,
  none, none, none, none, none, none, none, some w2758, some w123, some w93, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w1745, some w114,
  none, none, none, none, none, none, none, none, none, some w1647, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w23459, none, none, none,
  none, some w2587, some w398, some w2436, none, none, none, none, none, none, none, some w4316,
  some w611, some w4323, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w12625, some w5502, none, none, none, none, none, none, none, none,
  none, some w25091
]
private def group12_pathWords14 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 0, 0, 590395741090,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 0, 0, 0,
  590395740835, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 435815068180,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 582407558230, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 700637865880, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 15728006162, 0, 0, 0, 0,
  36899733810, 40926265650, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 36899733795, 40926265635, 45507564563, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572344, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866617, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 982995986, 0, 0, 0,
  0, 2306233362, 2557891602, 2843104274, 0, 0, 0, 0, 0,
  0, 0, 2306233363, 2557891603, 2843104275, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2585871736,
  2736866680, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736866681
]⟩

private def group12_seed14 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18056178319887, group12_pathWords14, 2, [1, 2, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group12_pathWords14.checked 18056178319887 = true from checked_of_cells (cells := group12_pathCells14) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells15 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, none, some w30546, some w1111, some w31227, none, some w50, none, none, none, none,
  none, none, none, none, none, some w56, none, none, none, none, some w27, none,
  none, some w19614, some w598, some w19869, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w1058, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w1291, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w3384, some w130, some w369, some w14, none, none, none,
  none, none, none, none, some w1740, some w377, some w15, some w1618, none, some w2501, some w124, some w88,
  none, none, none, some w18093, none, some w26683, some w4781, some w2758, some w123, some w93, none, none,
  none, none, some w1900, some w82, none, some w18543, some w2986, some w1009, none, none, none, none,
  none, some w2019, some w86, some w1978, some w1057, some w29219, none, none, none, none, none, none,
  some w2121, some w90, none, none, none, none, none, none, none, none, none, some w268,
  some w113, none, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w1647, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w23530, none, none,
  none, some w2587, none, some w2436, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w6060, none, some w7284,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w25662
]
private def group12_pathWords15 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 434891102770, 508217039410, 555215198770,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 554649089620, 662265427540, 700642326100, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 582407558230, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 700637865880, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9572934977, 15729124673, 18630681377, 23211909921, 0, 0, 0,
  0, 0, 0, 0, 15728006162, 18630681362, 23211909906, 27180702258, 0,
  36899733810, 40926265650, 45507564562, 0, 0, 0, 18630672675, 0, 27180693923,
  31763564963, 36899733795, 40926265635, 45507564563, 0, 0, 0, 0, 23212995092,
  27793175060, 0, 34689611348, 41390995028, 43790136916, 0, 0, 0, 0,
  0, 27810537797, 32373940549, 36400472389, 41391589221, 43790145381, 0, 0, 0,
  0, 0, 0, 32651744342, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866617, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1164417042, 0, 0,
  0, 2306233362, 0, 2843104274, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2275029524, 0, 2736289364, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2843104280
]⟩

private def group12_seed15 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17918740939279, group12_pathWords15, 3, [1, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group12_pathWords15.checked 17918740939279 = true from checked_of_cells (cells := group12_pathCells15) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells16 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w697, none, some w19464, some w853, some w31253, none, some w13, none, none,
  none, none, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, none,
  none, some w15615, some w215, some w15708, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, some w1093, none, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, some w1212, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1401, some w1704, some w5237, some w26387, some w1761, none, some w914,
  some w80, some w982, none, none, some w183, some w5798, none, some w26719, some w1871, some w988, some w85, some w1015,
  none, none, none, some w1269, some w111, none, none, none, none, none, none, none,
  none, none, some w1617, some w168, none, some w15150, some w1587, some w1130, none, none, none, none,
  none, some w1870, some w169, some w1848, some w1160, some w29009, none, none, none, none, none, none,
  some w1977, some w174, none, none, none, none, none, none, none, none, none, some w385,
  some w167, none, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w1433, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, none, some w250, none, some w4556, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w3956, none, some w6865,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w17926
]
private def group12_pathWords16 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816625, 0, 434924657185, 508219136545, 563805133345, 0,
  728121033505, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 562953811540, 661982312020, 696112477780, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 582406452310, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 696108017560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11433038897, 14049319457, 18630673185, 22607796769, 27182799393, 0, 36899734305,
  40926266145, 45489668897, 0, 0, 14049315234, 18630673170, 0, 27182791074, 31763696034,
  36899734290, 40926266130, 45489668882, 0, 0, 0, 18630681107, 23211909651, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23212990772,
  27793170740, 0, 35209705044, 41376314964, 43507021396, 0, 0, 0, 0,
  0, 27810468677, 32373871429, 36400403269, 41373894501, 43507029861, 0, 0, 0,
  0, 0, 0, 32650638422, 36945605718, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751097, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 0,
  2271560481, 0, 2843104305, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2275025204, 0, 2721609300, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2843104312
]⟩

private def group12_seed16 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17781308277287, group12_pathWords16, 3, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group12_pathWords16.checked 17781308277287 = true from checked_of_cells (cells := group12_pathCells16) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells17 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, some w4191, some w132, some w4408, none, none, none, none,
  some w26, some w2, some w30433, some w4190, some w131, some w4407, some w228, some w50, none, none, none, some w25,
  some w30432, some w19469, some w921, some w19621, some w227, some w56, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, none, some w31262,
  some w650, some w19867, none, none, none, none, none, none, some w34, some w1058, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w1291, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1740, none, none, none, none, none, some w124, some w88,
  none, none, none, none, none, none, none, none, some w123, some w93, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1647, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w23463, none, none, none,
  none, none, some w398, some w2436, none, none, none, none, none, none, none, none,
  some w611, some w4323, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w12641
]
private def group12_pathWords17 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 435007628065, 508224447265, 568386495265, 0,
  0, 0, 0, 251665994770, 298089816850, 371405886370, 435007628050, 508224447250, 568386495250,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 371405886115, 435007627795, 508224446995,
  568386494995, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 567257241445, 662265169765, 700638074725, 0, 0, 0, 0,
  0, 0, 517983048790, 582407558230, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 700637865880, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 15728006162, 0, 0, 0, 0,
  0, 40926265650, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265635, 45507564563, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866617, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 983008274, 0, 0, 0,
  0, 0, 2557891602, 2843104274, 0, 0, 0, 0, 0,
  0, 0, 0, 2557891603, 2843104275, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2719241849
]⟩

private def group12_seed17 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18056194572815, group12_pathWords17, 2, [1, 2, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group12_pathWords17.checked 18056194572815 = true from checked_of_cells (cells := group12_pathCells17) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells18 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w30434, some w4191, some w132, some w4408, some w110, some w13, none, none,
  none, some w2, none, some w4190, some w131, some w4407, none, some w12, none, none, none, some w25,
  none, some w19469, some w921, some w19621, none, none, none, none, none, none, some w77, none,
  none, none, none, none, none, none, none, none, none, some w66, none, some w31266,
  some w1910, some w32340, none, none, none, none, none, none, some w74, some w1093, none, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, some w1212, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w18209, none, none, some w914,
  some w80, some w982, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1848, some w4004, some w2451, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w1433, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w2325, none, none, some w250, some w2327, some w25666, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2111, some w8438, some w24984, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1868, some w1595, none, none, none, none, none, none, none, none,
  none, some w5224
]
private def group12_pathWords18 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 371405896225, 435007628065, 508224447265, 568386495265, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 435007628050, 508224447250, 568386495250,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 435007627795, 508224446995,
  568386494995, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 567760557925, 661982054245, 696108226405, 0, 0, 0, 0,
  0, 0, 517981942870, 582406452310, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 696108017560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 23212868385, 0, 0, 36899734305,
  40926266145, 45489668897, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 36400403269, 41376057189, 43506763621, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751097, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450722081, 0, 0,
  2271560481, 2539995937, 2843231009, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309100357, 2587133797, 2721351525, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2587121272,
  2721339000, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2721339001
]⟩

private def group12_seed18 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18056194572839, group12_pathWords18, 2, [0, 4, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group12_pathWords18.checked 18056194572839 = true from checked_of_cells (cells := group12_pathCells18) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells19 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, none, none, none, none, none, some w50, none, none, none, none,
  none, none, none, none, none, some w56, none, none, none, none, some w27, some w30617,
  some w699, some w31286, none, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w1058, some w813, some w32518,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w1291, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w3384, some w130, some w369, some w14, some w18295, some w275, some w18563,
  none, none, none, none, some w1740, some w377, some w15, some w18294, some w289, some w18562, some w124, some w88,
  none, none, none, none, none, some w26915, none, some w2758, some w123, some w93, none, none,
  none, none, some w1900, some w986, some w2148, some w27600, none, none, none, none, none, none,
  none, some w2019, some w86, some w1978, none, none, none, none, none, none, none, none,
  some w2121, some w90, some w4612, some w2081, none, none, none, none, none, none, none, some w268,
  some w113, some w29201, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w1647, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w6857, some w1165, some w14756, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w12628, some w1141, none, none, none, none, none, none, none, none,
  none, some w10062
]
private def group12_pathWords19 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 0, 0, 0,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 436066726420,
  508292641300, 572968808980, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 582407558230, 662265157750, 700637874550, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 700637865880, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9572934977, 15729124673, 18630681377, 23211909921, 27254170401, 31768290081, 35810550561,
  0, 0, 0, 0, 15728006162, 18630681362, 23211909906, 27254170386, 31768290066,
  35810550546, 40926265650, 45507564562, 0, 0, 0, 0, 0, 27808579875,
  0, 36899733795, 40926265635, 45507564563, 0, 0, 0, 0, 23212995092,
  27256304148, 31768290068, 35810550548, 0, 0, 0, 0, 0, 0,
  0, 27810537797, 32373940549, 36400472389, 0, 0, 0, 0, 0,
  0, 0, 0, 32651744342, 36946711638, 41390725238, 43789867126, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 43789867159, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866617, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309166166, 2586973270, 2736019574, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586973272,
  2736019064, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736019065
]⟩

private def group12_seed19 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17918772396559, group12_pathWords19, 3, [5, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group12_pathWords19.checked 17918772396559 = true from checked_of_cells (cells := group12_pathCells19) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells20 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w697, none, none, none, none, none, some w13, none, none,
  none, none, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w30615,
  some w633, some w31284, none, none, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, some w1093, some w812, some w32333,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, some w1212, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1401, some w1704, some w209, some w1282, some w26918, some w12911, some w914,
  some w80, some w982, none, none, some w183, none, none, some w26917, none, some w988, some w85, some w1015,
  none, none, none, some w1269, some w111, some w26775, some w1158, some w27598, none, none, none, none,
  none, none, some w1617, some w1571, some w2256, some w27599, none, none, none, none, none, none,
  none, some w1870, some w169, some w1848, none, none, none, none, none, none, none, none,
  some w1977, some w174, some w3287, some w1793, none, none, none, none, none, none, none, some w385,
  some w167, some w28985, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w1433, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w3957, some w1670, some w17744, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w7806, some w1595, none, none, none, none, none, none, none, none,
  none, some w5224
]
private def group12_pathWords20 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816625, 0, 0, 0, 0, 0,
  728121033505, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 436066722100,
  508292636980, 572968804660, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 582406452310, 661982042230, 696108026230, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 696108017560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11433038897, 14049319457, 18630613537, 23211909681, 27808580385, 31768289841, 36899734305,
  40926266145, 45489668897, 0, 0, 14049315234, 0, 0, 27808580370, 0,
  36899734290, 40926266130, 45489668882, 0, 0, 0, 18630681107, 23211909651, 27254170131,
  31768289811, 35810550291, 0, 0, 0, 0, 0, 0, 23212990772,
  27256299828, 31768289844, 35810550324, 0, 0, 0, 0, 0, 0,
  0, 27810468677, 32373871429, 36400403269, 0, 0, 0, 0, 0,
  0, 0, 0, 32650638422, 36945605718, 41376045174, 43506751606, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 43506751639, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751097, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309108822, 2585867350, 2721339510, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2585867352,
  2721339000, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2721339001
]⟩

private def group12_seed20 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17781333443111, group12_pathWords20, 3, [5, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group12_pathWords20.checked 17781333443111 = true from checked_of_cells (cells := group12_pathCells20) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells21 : List (Option (WordWitness 10)) := [
  none, some w24, some w30135, some w2086, none, none, some w31191, some w1859, some w110, some w13, none, none,
  none, some w2085, none, none, none, none, none, some w12, none, none, none, some w13281,
  none, none, none, none, none, none, none, none, none, none, some w30442, none,
  none, none, none, none, none, none, none, none, none, some w30772, some w1557, some w31293,
  none, none, none, none, none, none, none, none, some w74, some w1093, none, none,
  none, none, none, none, none, none, none, some w81, some w1716, some w32329, none, none,
  none, none, none, none, none, none, some w94, some w1212, none, none, none, none,
  none, none, none, none, none, some w32328, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w15134, some w914,
  some w80, some w982, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w385,
  some w167, some w2548, none, none, none, none, none, none, none, none, some w1904, some w161,
  none, none, none, none, none, none, none, none, none, some w1433, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1499, some w250, some w2327, some w4556, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w3958, some w2434, some w2588, none, none, none, none, none, none,
  none, none, some w10049, some w17733, none, none, none, none, none, none, none, none,
  none, some w5224
]
private def group12_pathWords21 : PathTable 10 := ⟨#[
  0, 182946518065, 224790026785, 298105545505, 0, 0, 521944709665, 590395750945, 654820260385,
  728121033505, 0, 0, 0, 298105545490, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298105545235, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371642212660, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  448717263685, 509115241285, 577566282565, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 582406452310, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 661982041735, 696108017815, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 696108017560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017785,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 32621544225, 36899734305,
  40926266145, 45489668897, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 43506751111, 0,
  0, 0, 0, 0, 0, 0, 0, 41373877608, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751097, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2019902241,
  2271560481, 2539995937, 2843104305, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309178727, 2586002791, 2719171943,
  0, 0, 0, 0, 0, 0, 0, 0, 2586002792,
  2719171944, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2721339001
]⟩

private def group12_seed21 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18056244904487, group12_pathWords21, 2, [0, 6, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group12_pathWords21.checked 18056244904487 = true from checked_of_cells (cells := group12_pathCells21) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells22 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w697, none, none, none, some w1733, none, some w13, none, none,
  none, none, none, none, none, some w3308, none, some w12, none, none, none, some w25,
  none, none, none, none, none, some w1495, none, none, none, none, some w77, none,
  none, none, none, some w5367, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, some w1093, none, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, some w1406, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1401, some w1704, some w209, some w1282, none, some w3980, some w914,
  some w80, some w982, none, none, some w1898, some w683, none, none, some w5539, some w988, some w85, some w1015,
  none, none, none, some w1269, some w111, none, none, none, none, some w11550, none, none,
  none, none, some w1617, some w168, none, none, none, some w1588, none, none, none, none,
  none, some w1870, some w169, some w1848, none, some w7966, none, none, none, none, none, none,
  some w1977, some w174, none, none, none, none, none, none, none, none, none, some w2811,
  some w167, some w2349, none, none, none, none, none, none, none, none, some w2761, some w161,
  none, none, none, none, none, none, none, none, none, some w1433, none, none,
  none, none, none, none, none, none, none, none, none, some w23315, none, none,
  none, none, none, some w250, none, some w4556, none, none, none, none, none, none,
  none, some w1021, none, some w12717, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1595
]
private def group12_pathWords22 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816625, 0, 0, 0, 581519485585, 0,
  728121033505, 0, 0, 0, 0, 0, 0, 0, 581519481250,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 696213005635, 0, 0, 0, 0, 371390554420, 0,
  0, 0, 0, 696616777300, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 582406452310, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 726154892920, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11433038897, 14049319457, 18630613537, 23211909681, 0, 31763671697, 36899734305,
  40926266145, 45489668897, 0, 0, 14049315090, 18630611250, 0, 0, 31763667362,
  36899734290, 40926266130, 45489668882, 0, 0, 0, 18630681107, 23211909651, 0,
  0, 0, 0, 43513242947, 0, 0, 0, 0, 23212990772,
  27793170740, 0, 0, 0, 43513312852, 0, 0, 0, 0,
  0, 27810468677, 32373871429, 36400403269, 0, 43538548581, 0, 0, 0,
  0, 0, 0, 32650638422, 36945605718, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36794746215, 41373877607, 45384680807, 0,
  0, 0, 0, 0, 0, 0, 0, 38960125560, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751097, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 591751057, 0, 0, 0, 0, 0,
  2271560481, 0, 2843104305, 0, 0, 0, 0, 0, 0,
  0, 2271560466, 0, 2843104306, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2721339000
]⟩

private def group12_seed22 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17781568324135, group12_pathWords22, 3, [0, 1, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group12_pathWords22.checked 17781568324135 = true from checked_of_cells (cells := group12_pathCells22) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells23 : List (Option (WordWitness 10)) := [
  none, none, some w166, some w697, none, none, none, none, none, some w2469, none, none,
  some w5600, none, none, none, none, some w2999, none, some w50, none, none, none, some w25,
  none, none, none, some w2837, none, some w56, none, none, none, none, some w5058, none,
  none, none, none, some w419, none, none, none, none, none, some w4841, none, none,
  none, none, none, none, none, none, none, none, some w4853, some w19655, none, none,
  none, none, none, none, none, none, none, some w4856, none, none, none, none,
  none, none, none, none, none, none, some w5352, some w446, none, none, none, none,
  none, none, none, none, none, some w5629, none, none, none, none, none, none,
  none, none, none, none, none, some w1309, some w18033, some w116, some w1282, none, none, none,
  none, some w29084, none, none, some w613, some w121, none, none, some w7340, some w2501, some w124, some w88,
  none, none, none, some w1269, some w111, none, some w6118, some w2758, some w123, some w93, none, none,
  none, none, some w656, some w5537, none, none, none, some w1036, none, none, none, none,
  none, some w773, some w5548, some w18643, none, some w1110, none, none, none, none, none, none,
  some w832, some w10222, none, none, none, none, none, none, none, none, none, some w870,
  some w6495, some w795, none, none, none, none, none, none, none, none, some w972, some w6508,
  none, none, none, none, none, none, none, none, none, some w19050, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w17223, none, none, none,
  none, some w2587, none, some w2436, none, none, none, none, none, none, none, some w4316,
  none, some w4323, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2529
]
private def group12_pathWords23 : PathTable 10 := ⟨#[
  0, 0, 217592587585, 298089816625, 0, 0, 0, 0, 0,
  696749876545, 0, 0, 211617810850, 0, 0, 0, 0, 581519358370,
  0, 728121033010, 0, 0, 0, 298089816595, 0, 0, 0,
  581519354515, 0, 728121032995, 0, 0, 0, 0, 371390554900, 0,
  0, 0, 0, 696113460820, 0, 0, 0, 0, 0,
  444690739525, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982065750, 582406575190, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591131657575, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662013499000, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696611334025,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9555109185, 13599466817, 18630611745, 23211909681, 0, 0, 0,
  0, 43546797377, 0, 0, 15442793490, 18630611730, 0, 0, 31763544482,
  36899733810, 40926265650, 45507564562, 0, 0, 0, 18630681107, 23211909651, 0,
  31763540627, 36899733795, 40926265635, 45507564563, 0, 0, 0, 0, 23211880980,
  27793171220, 0, 0, 0, 43546867284, 0, 0, 0, 0,
  0, 27792712005, 32373879109, 36400410949, 0, 43507091301, 0, 0, 0,
  0, 0, 0, 32366531670, 36393063510, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36828169575, 41375843687, 45418104167, 0,
  0, 0, 0, 0, 0, 0, 0, 39494899320, 43538208376,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43538208377, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 964056082, 0, 0, 0,
  0, 2306233362, 0, 2843104274, 0, 0, 0, 0, 0,
  0, 0, 2306233363, 0, 2843104275, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2719241848
]⟩

private def group12_seed23 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17782373630479, group12_pathWords23, 3, [1, 2, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group12_pathWords23.checked 17782373630479 = true from checked_of_cells (cells := group12_pathCells23) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells24 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, none, some w1592, some w614, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w25,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w419, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, none, some w3979, some w1366,
  some w79, some w41, none, none, some w17, some w121, some w15, none, none, none, none, some w456,
  none, none, none, some w1269, some w111, none, none, some w362, some w16, some w381, none, none,
  none, none, some w156, some w22, none, none, none, some w1036, none, none, none, none,
  none, some w191, some w21, some w649, none, some w1110, none, none, none, none, none, none,
  some w222, some w3537, none, none, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, some w14461, some w4747,
  none, none, none, none, none, some w1181, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w12470, none, none, none, none,
  none, some w7830, none, none, none, none, none, none, none, none, none, some w1943
]
private def group12_pathWords24 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 0, 581519452465, 654820256305,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 696113460820, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 0, 31763638577, 36899734065,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 0, 0,
  0, 0, 43914847554, 0, 0, 0, 18630681107, 23211909651, 0,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 0, 0, 43546867284, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36400468549, 0, 43507091301, 0, 0, 0,
  0, 0, 0, 32366470230, 36393002070, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 964056097, 1164415777, 0, 0, 0,
  0, 0, 2843104289, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1164417571, 0,
  0, 0, 0, 0, 2843104291, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2744677972
]⟩

private def group12_seed24 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18057251537431, group12_pathWords24, 3, [0, 2, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group12_pathWords24.checked 18057251537431 = true from checked_of_cells (cells := group12_pathCells24) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells25 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w937, none, none, some w70, some w110, some w13, none, none,
  none, some w2, none, none, none, some w69, none, some w12, none, none, none, some w25,
  none, none, none, some w255, none, none, none, none, none, none, some w77, none,
  none, none, none, none, none, none, none, none, none, some w66, none, none,
  none, some w1151, none, none, none, none, none, none, some w74, some w1093, none, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, some w1212, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1401, some w1704, some w369, some w1156, some w5812, some w320, some w914,
  some w80, some w982, none, none, some w183, some w377, some w1174, none, some w328, some w988, some w85, some w1015,
  none, none, none, some w1269, some w111, none, some w1432, some w2542, none, none, none, none,
  none, none, some w1617, some w168, none, none, none, none, none, none, none, none,
  none, some w1870, some w169, some w1848, none, some w3683, none, none, none, none, none, none,
  some w1977, some w174, none, some w2818, none, none, none, none, none, none, none, some w385,
  some w167, none, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w1433, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w250, some w2327, some w4556, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1868, some w1595, none, none, none, none, none, none, none, none,
  none, some w5224
]
private def group12_pathWords25 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 371390167585, 0, 0, 581519909665, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 581519909650,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  581519909395, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 696108287845, 0, 0, 0, 0,
  0, 0, 517981942870, 582406452310, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 696108017560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11433038897, 14049319457, 18630681377, 23211885345, 27792783905, 31764095777, 36899734305,
  40926266145, 45489668897, 0, 0, 14049315234, 18630681362, 23211885330, 0, 31764095762,
  36899734290, 40926266130, 45489668882, 0, 0, 0, 18630681107, 23211909651, 0,
  31764095507, 36344994339, 0, 0, 0, 0, 0, 0, 23212990772,
  27793170740, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27810468677, 32373871429, 36400403269, 0, 43541694309, 0, 0, 0,
  0, 0, 0, 32650638422, 36945605718, 0, 43506767990, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751097, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2271560481, 2539995937, 2843104305, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2587121272,
  2721339000, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2721339001
]⟩

private def group12_seed25 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18058325279271, group12_pathWords25, 3, [0, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group12_pathWords25.checked 18058325279271 = true from checked_of_cells (cells := group12_pathCells25) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells26 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, none, some w3868, none, some w5899, some w228, some w50, none, none, none, some w25,
  none, some w4022, none, some w6206, some w227, some w56, none, none, none, none, some w27, none,
  none, some w689, none, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w1058, none, some w1170,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w1291, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w369, some w14, none, none, some w350,
  none, none, none, none, some w1740, some w377, some w15, some w1689, some w10187, some w360, some w124, some w88,
  none, none, none, some w1269, some w111, some w1583, some w11375, some w1217, some w123, some w93, none, none,
  none, none, some w1900, some w82, some w1332, some w5554, none, none, none, none, none, none,
  none, some w2019, some w86, some w1978, none, none, none, none, none, none, none, none,
  some w2121, some w90, none, some w5574, none, none, none, none, none, none, none, some w781,
  some w113, some w2172, none, none, none, none, none, none, none, none, some w768, some w114,
  none, none, none, none, none, none, none, none, none, some w1647, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w4316,
  none, some w4323, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2529
]
private def group12_pathWords26 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 444685620130, 0, 590395741090,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 0, 444685619875, 0,
  590395740835, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 581525189140, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 582407558230, 0, 700637878390, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 700637865880, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630681377, 23211909921, 0, 0, 36345324321,
  0, 0, 0, 0, 15728006162, 18630681362, 23211909906, 27792851250, 32368759714,
  36345324306, 40926265650, 45507564562, 0, 0, 0, 18630681107, 23211909651, 27792851235,
  32368759459, 36345324051, 40926265635, 45507564563, 0, 0, 0, 0, 23212995092,
  27793175060, 31769375252, 36345324052, 0, 0, 0, 0, 0, 0,
  0, 27810537797, 32373940549, 36400472389, 0, 0, 0, 0, 0,
  0, 0, 0, 32651744342, 36946711638, 0, 43507882102, 0, 0,
  0, 0, 0, 0, 0, 36945610087, 41391572327, 43789867399, 0,
  0, 0, 0, 0, 0, 0, 0, 41373947512, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866617, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2306233363, 0, 2843104275, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2719241848
]⟩

private def group12_seed26 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18060472762895, group12_pathWords26, 3, [2, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group12_pathWords26.checked 18060472762895 = true from checked_of_cells (cells := group12_pathCells26) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells27 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w1631, none, some w1859, some w110, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, none,
  none, some w1092, none, none, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, some w1093, none, some w1304,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, some w1212, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1401, some w1704, some w369, some w14, some w1025, some w4789, some w914,
  some w80, some w982, none, none, some w183, some w377, some w15, some w1043, none, some w988, some w85, some w1015,
  none, none, none, some w1269, some w111, none, none, some w1217, none, none, none, none,
  none, none, some w1617, some w168, some w1791, some w2600, none, none, none, none, none, none,
  none, some w1870, some w169, some w1848, none, none, none, none, none, none, none, none,
  some w1977, some w174, none, some w3169, none, none, none, none, none, none, none, some w385,
  some w167, some w2450, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w1433, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w250, some w2327, some w4556, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1868, some w1595, none, none, none, none, none, none, none, none,
  none, some w5224
]
private def group12_pathWords27 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 444685629985, 0, 590395750945, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 581525184820, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 582406452310, 0, 696108030070, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 696108017560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11433038897, 14049319457, 18630681377, 23211909921, 27792851745, 32368769569, 36899734305,
  40926266145, 45489668897, 0, 0, 14049315234, 18630681362, 23211909906, 27792851730, 0,
  36899734290, 40926266130, 45489668882, 0, 0, 0, 18630681107, 23211909651, 0,
  0, 36345324051, 0, 0, 0, 0, 0, 0, 23212990772,
  27793170740, 31769370932, 36345324084, 0, 0, 0, 0, 0, 0,
  0, 27810468677, 32373871429, 36400403269, 0, 0, 0, 0, 0,
  0, 0, 0, 32650638422, 36945605718, 0, 43541436534, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 43506751879, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751097, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2271560481, 2539995937, 2843104305, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2587121272,
  2721339000, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2721339001
]⟩

private def group12_seed27 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18060472762919, group12_pathWords27, 3, [0, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group12_pathWords27.checked 18060472762919 = true from checked_of_cells (cells := group12_pathCells27) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells28 : List (Option (WordWitness 10)) := [
  none, some w30090, some w1, some w3, some w592, some w989, none, none, some w152, some w13, none, none,
  none, some w2, some w591, none, none, none, some w151, some w12, none, none, none, some w3301,
  some w195, some w3560, none, none, none, some w0, none, none, none, none, some w7, some w109,
  none, none, some w3881, some w1113, none, none, none, none, none, some w19502, none, none,
  none, none, none, none, none, none, none, none, some w19594, none, none, none,
  none, none, none, none, none, none, none, some w19699, none, none, none, none,
  none, none, none, none, none, none, some w19820, none, none, none, none, none,
  none, none, none, none, none, some w19892, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w5239, some w14, some w1142, some w1644, some w290,
  some w80, some w41, none, none, some w17, some w51, some w15, some w1128, none, some w292, some w85, some w204,
  none, none, none, some w5240, some w1024, some w554, some w5821, none, some w16, some w176, none, none,
  none, none, some w73, some w22, some w352, some w7908, some w1554, some w2175, none, none, none, none,
  none, some w146, some w18505, none, none, none, none, none, none, none, none, none,
  some w159, some w18743, none, none, none, none, none, none, none, none, none, some w200,
  some w18985, none, none, none, none, none, none, none, none, none, some w234, some w19130,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w17288, none, none,
  none, none, some w3810, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w6411
]
private def group12_pathWords28 : PathTable 10 := ⟨#[
  0, 160650863665, 251665994785, 298089816865, 371390563105, 444690810145, 0, 0, 654820287265,
  728121033505, 0, 0, 0, 298089816850, 371390563090, 0, 0, 0,
  654820287250, 728121033490, 0, 0, 0, 320385470995, 371390562835, 444690878995, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 0, 654820119460, 728121024820, 0, 0, 0, 0, 0,
  444690870565, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517984162390, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591165203815, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662550238840, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 705199171465,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 20024091937, 23211909921, 27793179425, 32373949729, 36344996641,
  40926266145, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27793179410, 0,
  36344996626, 40926266130, 45507564594, 0, 0, 0, 20024091939, 23211910179, 27793179155,
  32374018579, 0, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32373936724, 36344828836, 40926257460, 45507564084, 0, 0, 0, 0,
  0, 27793174821, 32374010149, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36947825238, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41409389927, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 44074948216,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1251505746, 0, 0,
  0, 0, 2557891634, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2557891124
]⟩

private def group12_seed28 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451314786999, group12_pathWords28, 3, [1, 3, 8]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group12_pathWords28.checked 18451314786999 = true from checked_of_cells (cells := group12_pathCells28) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells29 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w415, some w884, none, none, some w152, some w11, none, none,
  some w30113, some w2, none, some w5610, none, none, some w151, none, none, none, none, some w6973,
  some w195, some w5889, none, none, some w31946, some w0, none, none, none, none, some w7, some w344,
  none, none, some w8061, some w667, none, none, none, none, none, some w30742, none, none,
  none, none, none, none, none, none, none, none, some w31151, none, none, none,
  none, none, none, none, none, none, none, some w31692, none, none, none, none,
  none, none, none, none, none, none, some w32212, none, none, none, none, none,
  none, none, none, none, none, some w32650, none, none, none, none, none, none,
  none, none, none, none, none, some w971, none, some w139, some w14, some w1764, some w1690, some w290,
  some w79, some w41, none, none, some w436, some w6892, some w15, some w6460, some w15123, some w292, some w1201, some w1132,
  none, none, none, some w5801, some w1024, some w554, some w15122, some w27760, some w16, some w1251, none, none,
  none, none, some w73, some w22, some w895, some w12989, some w1225, some w1131, none, none, none, none,
  none, some w400, some w27403, none, none, none, none, none, none, none, none, none,
  some w479, some w28139, none, none, none, none, none, none, none, none, none, some w662,
  some w28831, none, none, none, none, none, none, none, none, none, some w711, some w29423,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2063, none, none, none, none,
  some w24732, none, none, none, none, none, none, none, none, none, some w2431
]
private def group12_pathWords29 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390562865, 444690801745, 0, 0, 654820287265,
  728121033265, 0, 0, 211904141890, 298089816850, 0, 444690878770, 0, 0,
  654820287250, 0, 0, 0, 0, 320385470755, 371390562835, 444690878755, 0,
  0, 654820058275, 728121033235, 0, 0, 0, 0, 371390558500, 444690800980,
  0, 0, 654820058020, 728121021220, 0, 0, 0, 0, 0,
  444690866965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517984104790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591164282215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662535493240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 704963241865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004881, 0, 18630613553, 23211909921, 27793179185, 32373941329, 36344996641,
  40926265905, 45507564577, 0, 0, 15729124626, 20024091922, 23211909906, 27793179922, 32374018354,
  36344996626, 40926267954, 45507563826, 0, 0, 0, 20024091923, 23211910179, 27793179155,
  32374018339, 36344767651, 40926265875, 45507563811, 0, 0, 0, 0, 23211909924,
  27793174820, 32373940564, 36344767396, 40926253860, 45507563812, 0, 0, 0, 0,
  0, 27793175061, 32374006549, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373940566, 36947767638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 41408468327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 44060202616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1164413347, 0,
  0, 0, 0, 2557890851, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2557890852
]⟩

private def group12_seed29 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451314786903, group12_pathWords29, 3, [2, 3, 8]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group12_pathWords29.checked 18451314786903 = true from checked_of_cells (cells := group12_pathCells29) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells30 : List (Option (WordWitness 10)) := [
  none, some w1488, some w1, some w1235, some w415, some w1262, none, none, some w152, some w11, none, none,
  none, some w1234, none, some w1261, none, none, some w151, none, none, none, none, some w3301,
  some w195, some w3560, none, none, none, some w0, none, none, none, none, some w7, some w109,
  none, none, some w3881, some w67, none, none, none, none, none, some w1471, none, none,
  none, none, none, none, none, none, none, none, some w1492, none, none, none,
  none, none, none, none, none, none, none, some w1493, none, none, none, none,
  none, none, none, none, none, none, some w1530, none, none, none, none, none,
  none, none, none, none, none, some w1563, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w5239, some w14, some w1972, some w1976, some w290,
  some w79, some w141, none, none, some w17, some w2249, some w15, some w4998, some w1975, some w292, some w1201, some w142,
  none, none, none, some w5240, some w1024, some w554, some w5821, none, some w16, some w176, none, none,
  none, none, some w73, some w22, some w352, some w7908, some w162, some w365, none, none, none, none,
  none, some w146, some w2445, none, none, none, none, none, none, none, none, none,
  some w159, some w2602, none, none, none, none, none, none, none, none, none, some w200,
  some w2345, none, none, none, none, none, none, none, none, none, some w234, some w2347,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w17288, none, none,
  none, none, some w1615, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w2432
]
private def group12_pathWords30 : PathTable 10 := ⟨#[
  0, 157463045425, 251665994785, 320385471265, 371390562865, 444690879265, 0, 0, 654820287265,
  728121033265, 0, 0, 0, 320385471250, 0, 444690879250, 0, 0,
  654820287250, 0, 0, 0, 0, 320385470995, 371390562835, 444690878995, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 0, 654820119460, 728121028900, 0, 0, 0, 0, 0,
  444690866485, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517984097110, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591164159335, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662533527160, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 704931784585,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 20024091937, 23211909921, 27793175841, 32374018849, 36344996641,
  40926265905, 45507564321, 0, 0, 15729124674, 20024091954, 23211909906, 27793179954, 32374018834,
  36344996626, 40926267954, 45507564306, 0, 0, 0, 20024091939, 23211910179, 27793179155,
  32374018579, 0, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32373936724, 36344828836, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793174821, 32374006069, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36947759958, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41408345447, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 44058236536,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1251505746, 0, 0,
  0, 0, 2557891346, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2557891364
]⟩

private def group12_seed30 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451314787223, group12_pathWords30, 3, [1, 3, 8]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group12_pathWords30.checked 18451314787223 = true from checked_of_cells (cells := group12_pathCells30) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells31 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w592, none, some w431, none, some w152, some w13, none, none,
  none, some w2, some w591, none, none, none, some w151, some w12, none, none, none, none,
  some w195, none, some w3082, none, none, some w0, none, none, none, none, some w7, none,
  some w72, none, none, none, none, none, none, none, none, some w4, some w19595, none,
  some w3089, some w154, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w25834, none, none, some w14, none, none, none,
  some w80, some w41, none, none, none, none, some w15, none, none, none, some w85, some w204,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1182, some w2128, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w29431, none, none,
  none, none, none, none, none, none, none, none, none, some w3051, none, none,
  some w1410, none, none, none, some w193, some w1815, none, none, none, none, some w829, none,
  none, none, some w3810, some w1760, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w17670, some w1896, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1231
]
private def group12_pathWords31 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390563105, 0, 517983196705, 0, 654820287265,
  728121033505, 0, 0, 0, 298089816850, 371390563090, 0, 0, 0,
  654820287250, 728121033490, 0, 0, 0, 0, 371390562835, 0, 517984313875,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517984162405, 0, 654816918085, 728120824645, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10327008305, 0, 0, 23211909921, 0, 0, 0,
  40926266145, 45507564577, 0, 0, 0, 0, 23211909906, 0, 0,
  0, 40926266130, 45507564594, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 40926057285, 45507552069, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44074952585, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 645438001, 0, 0, 1450744369, 0, 0,
  0, 2557891617, 2844222001, 0, 0, 0, 0, 1450744370, 0,
  0, 0, 2557891634, 2844222786, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2557879109, 2844222021, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735892361
]⟩

private def group12_seed31 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451314788919, group12_pathWords31, 2, [0, 1, 4, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 18
  validPaths := (show group12_pathWords31.checked 18451314788919 = true from checked_of_cells (cells := group12_pathCells31) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells32 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w415, some w4842, some w4027, none, some w152, some w11, none, none,
  none, some w2, none, none, none, none, some w151, none, none, none, none, some w3301,
  some w195, some w3560, some w3082, none, none, some w0, none, none, none, none, some w7, some w109,
  some w72, none, some w3881, none, none, none, none, none, none, some w4, none, none,
  some w3089, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, some w213, some w5239, none, some w6115, some w5262, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w4139, none, some w554, some w5821, none, none, none, none, none,
  none, none, none, some w22, some w352, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w159, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w2655, some w14507,
  none, some w149, some w1814, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w14508, none, some w9115, some w6852, none,
  none, none, none, none, none, none, none, some w472, some w515, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2326
]
private def group12_pathWords32 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390562865, 444690879025, 517984313905, 0, 654820287265,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  654820287250, 0, 0, 0, 0, 320385470995, 371390562835, 444690878995, 517984313875,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  517982987860, 0, 654820119460, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 654816918085, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124641, 20024091937, 0, 27793179937, 32374019617, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 20024091155, 0, 27793179155,
  32374018579, 0, 0, 0, 0, 0, 0, 0, 0,
  27793174820, 32373936724, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 983070241, 1251505697, 0, 1737073441, 1985258273,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1251505699, 0,
  1737073699, 2023375379, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073444, 2023371044, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023371046
]⟩

private def group12_seed32 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451314789015, group12_pathWords32, 2, [0, 2, 3, 5, 6]⟩
  ears := ⟨#[

]⟩
  edges := 18
  validPaths := (show group12_pathWords32.checked 18451314789015 = true from checked_of_cells (cells := group12_pathCells32) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells33 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w415, none, some w1558, none, some w152, some w11, none, none,
  none, some w2, some w19401, none, some w6200, none, some w151, none, none, none, none, none,
  some w195, none, some w5893, none, none, some w0, none, none, none, none, some w7, none,
  some w401, none, none, none, none, none, none, none, none, some w4, some w31152, none,
  some w7485, some w1177, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, some w25923, some w139, some w14, some w1764, none, some w290,
  some w79, some w41, none, none, some w17, some w7853, some w15, none, some w6472, some w292, some w1201, none,
  none, none, none, some w6891, some w26435, some w554, some w6127, some w11451, some w16, some w92, none, none,
  none, none, some w73, some w22, some w2291, some w1109, some w13107, some w1506, none, none, none, none,
  none, some w87, some w21, some w9285, some w1709, some w1676, none, none, none, none, none, none,
  some w27404, some w23, none, none, none, none, none, none, none, none, none, some w28140,
  some w35, none, none, none, none, none, none, none, none, none, some w28832, some w37,
  none, none, none, none, none, none, none, none, none, some w29424, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w1410, none, none, none, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w4317
]
private def group12_pathWords33 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390562865, 0, 517983061345, 0, 654820287265,
  728121033265, 0, 0, 0, 298089816850, 363621474610, 0, 517984313650, 0,
  654820287250, 0, 0, 0, 0, 0, 371390562835, 0, 517984313635,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517983049300, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517984104805, 0, 654815935045, 728120767045, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13499991905, 18630613553, 23211909921, 27793179185, 0, 36344996641,
  40926265905, 45507564577, 0, 0, 15729124674, 20024090930, 23211909906, 0, 32374019602,
  36344996626, 40926267954, 0, 0, 0, 0, 20024090915, 22726342163, 27793179155,
  32374019603, 36947976483, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32373937748, 36946712148, 40925995940, 45507547940, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36340644421, 40925999685, 45507547717, 0, 0, 0,
  0, 0, 0, 32374006550, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36947767655, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41408468600, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44060206985, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450744369, 0, 0,
  0, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2557874757
]⟩

private def group12_seed33 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451314787863, group12_pathWords33, 3, [0, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group12_pathWords33.checked 18451314787863 = true from checked_of_cells (cells := group12_pathCells33) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells34 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w592, none, some w2361, none, some w152, some w13, none, none,
  none, some w2, some w591, none, some w2360, none, some w151, some w12, none, none, none, none,
  some w195, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w4643, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w4560, some w6089, some w2881, some w14, some w1142, some w6923, some w2983,
  some w80, some w3073, none, none, some w17, some w2880, some w15, some w1128, some w4585, some w2982, some w85, some w204,
  none, none, none, none, some w1024, some w554, none, none, some w16, some w92, none, none,
  none, none, some w73, some w22, none, none, none, some w165, none, none, none, none,
  none, some w87, some w21, some w6140, some w160, some w475, none, none, none, none, none, none,
  some w5007, some w23, none, none, none, none, none, none, none, none, none, some w5021,
  some w35, none, none, none, none, none, none, none, none, none, some w6504, some w37,
  none, none, none, none, none, none, none, none, none, some w6524, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w829, none,
  none, none, none, some w806, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w4131
]
private def group12_pathWords34 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390563105, 0, 517984314145, 0, 654820287265,
  728121033505, 0, 0, 0, 298089816850, 371390563090, 0, 517984314130, 0,
  654820287250, 728121033490, 0, 0, 0, 0, 371390562835, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517984097125, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9841440305, 14621975585, 20024091425, 23211909921, 27793179425, 32374019633, 36947976993,
  40926266145, 45507556385, 0, 0, 15729124674, 20024091410, 23211909906, 27793179410, 32374019634,
  36947976978, 40926266130, 45507564594, 0, 0, 0, 0, 23211910179, 27793179155,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 0, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36947759973, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32374006070, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36947759975, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41408345720, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44058240905, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1450744370, 0,
  0, 0, 0, 2844222226, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844222277
]⟩

private def group12_seed34 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451314790967, group12_pathWords34, 3, [1, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group12_pathWords34.checked 18451314790967 = true from checked_of_cells (cells := group12_pathCells34) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells35 : List (Option (WordWitness 10)) := [
  none, some w30085, some w1, some w3, some w3555, some w4842, some w2361, none, some w152, some w11, none, none,
  none, some w2, some w3554, none, some w2360, none, some w151, none, none, none, none, some w3301,
  some w195, some w3560, none, none, none, some w0, none, none, none, none, some w7, some w109,
  none, none, some w3881, some w801, none, none, none, none, none, some w4, some w4643, none,
  none, some w18, none, none, none, none, none, none, some w31155, none, none, none,
  none, none, none, none, none, none, none, some w31697, none, none, none, none,
  none, none, none, none, none, none, some w32216, none, none, none, none, none,
  none, none, none, none, none, some w32655, none, none, none, none, none, none,
  none, none, none, none, none, some w4560, some w6089, some w2881, some w14, some w6115, some w1673, some w2983,
  some w7397, some w41, none, none, some w17, some w2880, some w15, none, some w4585, some w2982, some w1201, none,
  none, none, none, some w5240, some w1024, some w554, some w5821, none, some w16, some w176, none, none,
  none, none, some w73, some w22, some w1541, some w7908, some w2214, some w165, none, none, none, none,
  none, some w146, some w21, some w6140, some w28598, some w897, none, none, none, none, none, none,
  some w5007, some w28143, none, none, none, none, none, none, none, none, none, some w5021,
  some w28838, none, none, none, none, none, none, none, none, none, some w6504, some w29436,
  none, none, none, none, none, none, none, none, none, some w6524, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w1410, none, none, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w4326
]
private def group12_pathWords35 : PathTable 10 := ⟨#[
  0, 160165295665, 251665994785, 298089816865, 363621475105, 444690879025, 517984314145, 0, 654820287265,
  728121033265, 0, 0, 0, 298089816850, 363621475090, 0, 517984314130, 0,
  654820287250, 0, 0, 0, 0, 320385470995, 371390562835, 444690878995, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 0, 654820119460, 728120889940, 0, 0, 0, 0, 0,
  444690797125, 517984097125, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517984297270, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591167361895, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662584768120, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 705751639945,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9841440305, 14621975585, 20024091425, 23211909921, 27793179937, 32373957921, 36947976993,
  40926159905, 45507564577, 0, 0, 15729124674, 20024091410, 23211909906, 0, 32374019634,
  36947976978, 40926267954, 0, 0, 0, 0, 20024091939, 23211910179, 27793179155,
  32374018579, 0, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32373957924, 36344828836, 40926122580, 45507555620, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36947759973, 40926159909, 45507555621, 0, 0, 0,
  0, 0, 0, 32374006070, 36947960118, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36947759975, 41411548007, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41408345720, 44109477496,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44058240905, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450744369, 0, 0,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844222245
]⟩

private def group12_seed35 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451314791063, group12_pathWords35, 3, [0, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group12_pathWords35.checked 18451314791063 = true from checked_of_cells (cells := group12_pathCells35) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells36 : List (Option (WordWitness 10)) := [
  none, some w1488, some w1, some w1235, some w3555, some w1262, some w2361, none, some w152, some w542, none, none,
  none, some w1234, some w3554, some w1261, some w2360, none, some w151, none, none, none, none, none,
  some w195, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w67, none, none, none, none, none, some w1471, some w4643, none,
  none, some w18, none, none, none, none, none, none, some w1492, none, none, none,
  none, none, none, none, none, none, none, some w1493, none, none, none, none,
  none, none, none, none, none, none, some w1530, none, none, none, none, none,
  none, none, none, none, none, some w1563, none, none, none, none, none, none,
  none, none, none, none, none, some w4560, some w6089, some w2881, some w14, some w1764, some w1976, some w2983,
  some w1448, some w141, none, none, some w17, some w2880, some w15, some w4998, some w1975, some w2982, some w1201, some w142,
  none, none, none, none, some w1024, some w554, none, none, some w16, some w92, none, none,
  none, none, some w73, some w22, none, none, some w162, some w165, none, none, none, none,
  none, some w3529, some w2445, some w6140, some w160, some w475, none, none, none, none, none, none,
  some w5007, some w2602, none, none, none, none, none, none, none, none, none, some w5021,
  some w2345, none, none, none, none, none, none, none, none, none, some w6504, some w2347,
  none, none, none, none, none, none, none, none, none, some w6524, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w1410, none, some w1814, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w17476
]
private def group12_pathWords36 : PathTable 10 := ⟨#[
  0, 157463045425, 251665994785, 320385471265, 363621475105, 444690879265, 517984314145, 0, 654820287265,
  728120906785, 0, 0, 0, 320385471250, 363621475090, 444690879250, 517984314130, 0,
  654820287250, 0, 0, 0, 0, 0, 371390562835, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690866485, 517984097125, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517984097110, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591164159335, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662533527160, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 704931784585,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9841440305, 14621975585, 20024091425, 23211909921, 27793179185, 32374018849, 36947976993,
  40926139425, 45507564321, 0, 0, 15729124674, 20024091410, 23211909906, 27793179954, 32374018834,
  36947976978, 40926267954, 45507564306, 0, 0, 0, 0, 23211910179, 27793179155,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 40926261540, 45507555620, 0, 0, 0, 0,
  0, 27793179189, 32374006069, 36947759973, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32374006070, 36947759958, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36947759975, 41408345447, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41408345720, 44058236536,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44058240905, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450744369, 0, 1985258273,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2023375413
]⟩

private def group12_seed36 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451314791191, group12_pathWords36, 3, [0, 4, 6]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group12_pathWords36.checked 18451314791191 = true from checked_of_cells (cells := group12_pathCells36) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells37 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w3555, none, some w2361, none, some w152, some w11, none, none,
  none, some w2, some w3554, none, some w2360, none, some w151, none, none, none, none, none,
  some w195, none, some w3082, none, none, some w0, none, none, none, none, some w7, none,
  some w72, none, none, none, none, none, none, none, none, some w4, some w4643, none,
  some w3089, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w4560, some w6089, some w2881, some w14, some w1764, some w5262, some w2983,
  some w7397, some w41, none, none, some w17, some w2880, some w15, none, some w4585, some w2982, some w1201, none,
  none, none, none, some w4139, some w1024, some w554, some w6473, some w4797, some w16, some w92, none, none,
  none, none, some w73, some w22, some w582, some w266, some w6940, some w165, none, none, none, none,
  none, some w87, some w21, some w5552, some w160, some w475, none, none, none, none, none, none,
  some w5007, some w23, none, none, none, none, none, none, none, none, none, some w5021,
  some w35, none, none, none, none, none, none, none, none, none, some w6504, some w37,
  none, none, none, none, none, none, none, none, none, some w6524, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w1410, none, none, none, some w7810, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w4121
]
private def group12_pathWords37 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 363621475105, 0, 517984314145, 0, 654820287265,
  728121033265, 0, 0, 0, 298089816850, 363621475090, 0, 517984314130, 0,
  654820287250, 0, 0, 0, 0, 0, 371390562835, 0, 517984313875,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517984097125, 0, 654816918085, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9841440305, 14621975585, 20024091425, 23211909921, 27793179185, 32374019617, 36947976993,
  40926159905, 45507564577, 0, 0, 15729124674, 20024091410, 23211909906, 0, 32374019634,
  36947976978, 40926267954, 0, 0, 0, 0, 20024091155, 23211910179, 27793179155,
  32374019619, 36947976723, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32373941844, 36946650708, 40926057380, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36341627461, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32374006070, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36947759975, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41408345720, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44058240905, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450744369, 0, 0,
  0, 2588238625, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2557882949
]⟩

private def group12_seed37 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451314792983, group12_pathWords37, 3, [0, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group12_pathWords37.checked 18451314792983 = true from checked_of_cells (cells := group12_pathCells37) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells38 : List (Option (WordWitness 10)) := [
  none, some w1452, some w4628, some w3, some w137, some w4842, some w31159, none, some w152, some w5635, none, none,
  none, some w2, some w136, none, none, none, some w151, none, none, none, none, some w3301,
  none, some w3560, some w31158, none, none, some w4664, none, none, none, none, some w10380, some w109,
  some w1699, none, some w3881, none, none, none, none, none, none, none, none, none,
  some w31944, none, none, none, none, none, none, none, some w1454, none, none, none,
  none, none, none, none, none, none, none, some w1529, none, none, none, none,
  none, none, none, none, none, none, some w1512, none, none, none, none, none,
  none, none, none, none, none, some w1532, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w340, some w14, some w6115, some w27410, some w290,
  some w4605, some w8645, none, none, some w11257, some w359, some w15, none, none, some w292, some w4604, none,
  none, none, none, some w5240, none, some w18355, some w5821, some w28149, some w7944, some w176, none, none,
  none, none, some w11287, some w9240, some w352, some w4599, some w11487, none, none, none, none, none,
  none, some w146, none, some w27757, some w28604, none, none, none, none, none, none, none,
  some w12946, some w2759, none, none, none, none, none, none, none, none, none, some w13036,
  some w2896, none, none, none, none, none, none, none, none, none, some w15334, some w3292,
  none, none, none, none, none, none, none, none, none, some w15397, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w6386,
  none, none, none, none, some w14698, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w24785
]
private def group12_pathWords38 : PathTable 10 := ⟨#[
  0, 160096098865, 251665990945, 298089816865, 362514326305, 444690879025, 517984375345, 0, 654820287265,
  728120971825, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  654820287250, 0, 0, 0, 0, 320385470995, 0, 444690878995, 517984375315,
  0, 0, 728120971795, 0, 0, 0, 0, 352517195620, 444690797140,
  517982987620, 0, 654820119460, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 654819602725, 0, 0, 0, 0, 0,
  0, 0, 517982987590, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146407015, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249490040, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700387190665,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18916942625, 23211909921, 27793179937, 32374023457, 36344996641,
  40926225185, 45507560737, 0, 0, 15729124434, 18916942610, 23211909906, 0, 0,
  36344996626, 40926225170, 0, 0, 0, 0, 20024091939, 0, 27793179939,
  32374018579, 36948038163, 40926204435, 45507564051, 0, 0, 0, 0, 22073149284,
  27793175124, 32373936724, 36946650468, 40926258084, 0, 0, 0, 0, 0,
  0, 27793174821, 0, 36344312101, 40926225189, 0, 0, 0, 0,
  0, 0, 0, 32373941574, 36946650438, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946728039, 41390593127, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391834744, 43774199416,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43794065289, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1182308913, 0, 0, 0,
  0, 2557887777, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2586912100
]⟩

private def group12_seed38 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451314795143, group12_pathWords38, 3, [0, 3, 8]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group12_pathWords38.checked 18451314795143 = true from checked_of_cells (cells := group12_pathCells38) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells39 : List (Option (WordWitness 10)) := [
  none, some w1488, some w1, some w1235, some w137, some w1262, some w19597, none, some w152, some w2624, none, none,
  none, some w1234, some w136, some w1261, some w19596, none, some w151, some w2623, none, none, none, none,
  some w195, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w67, none, none, none, none, none, some w1471, some w211, none,
  none, some w3012, none, none, none, none, none, none, some w1492, none, none, none,
  none, none, none, none, none, none, none, some w1493, none, none, none, none,
  none, none, none, none, none, none, some w1530, none, none, none, none, none,
  none, none, none, none, none, some w1563, none, none, none, none, none, none,
  none, none, none, none, none, some w617, some w599, some w340, some w14, some w1764, some w1976, some w18749,
  some w5032, some w141, none, none, some w17, some w359, some w15, some w4998, some w1975, some w18748, some w4807, some w142,
  none, none, none, none, some w1024, some w554, none, none, some w16, some w445, none, none,
  none, none, some w73, some w22, none, none, some w162, some w365, none, none, none, none,
  none, some w3529, some w2445, some w871, some w5031, some w4388, none, none, none, none, none, none,
  some w321, some w2602, none, none, none, none, none, none, none, none, none, some w376,
  some w2345, none, none, none, none, none, none, none, none, none, some w509, some w2347,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w1410, none, some w1814, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w17476
]
private def group12_pathWords39 : PathTable 10 := ⟨#[
  0, 157463045425, 251665994785, 320385471265, 362514326305, 444690879265, 517984375585, 0, 654820287265,
  728120972065, 0, 0, 0, 320385471250, 362514326290, 444690879250, 517984375570, 0,
  654820287250, 728120972050, 0, 0, 0, 0, 371390562835, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690866485, 517982987365, 0, 0, 728120959285, 0, 0, 0, 0,
  0, 0, 517984097110, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591164159335, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662533527160, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 704931784585,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 15729124385, 18916942625, 23211909921, 27793179185, 32374018849, 36948038433,
  40926204705, 45507564321, 0, 0, 15729124674, 18916942610, 23211909906, 27793179954, 32374018834,
  36948038418, 40926204690, 45507564306, 0, 0, 0, 0, 23211910179, 27793179155,
  0, 0, 40926265875, 45507559955, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793179189, 32374006069, 36946650213, 40926191925, 45507559989, 0, 0, 0,
  0, 0, 0, 32373936710, 36947759958, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41408345447, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 44058236536,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450744369, 0, 1985258273,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2023375413
]⟩

private def group12_seed39 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451314795287, group12_pathWords39, 3, [0, 4, 6]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group12_pathWords39.checked 18451314795287 = true from checked_of_cells (cells := group12_pathCells39) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells40 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, some w4027, none, some w152, some w11, none, none,
  none, some w2, some w136, none, none, none, some w151, none, none, none, none, none,
  some w195, none, some w3082, none, none, some w0, none, none, none, none, some w7, none,
  some w72, none, none, none, none, none, none, none, none, some w4, some w1244, none,
  some w3089, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w617, some w599, some w340, some w14, some w1764, some w5262, some w290,
  some w4605, some w41, none, none, some w17, some w359, some w15, none, none, some w292, some w4604, none,
  none, none, none, some w4139, some w1024, some w554, some w27407, some w4797, some w16, some w445, none, none,
  none, none, some w73, some w22, some w582, some w266, some w6940, none, none, none, none, none,
  none, some w87, some w21, some w2813, some w6492, none, none, none, none, none, none, none,
  some w321, some w23, none, none, none, none, none, none, none, none, none, some w376,
  some w35, none, none, none, none, none, none, none, none, none, some w509, some w37,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, none, some w2655, none,
  some w1410, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w8383
]
private def group12_pathWords40 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 517984313905, 0, 654820287265,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  654820287250, 0, 0, 0, 0, 0, 371390562835, 0, 517984313875,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987845, 0, 654816918085, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 15729124385, 18916942625, 23211909921, 27793179185, 32374019617, 36344996641,
  40926225185, 45507564577, 0, 0, 15729124674, 18916942610, 23211909906, 0, 0,
  36344996626, 40926225170, 0, 0, 0, 0, 20024091155, 23211910179, 27793179155,
  32374022675, 36947976723, 40926265875, 45507559955, 0, 0, 0, 0, 23211909924,
  27793174820, 32373941844, 36946650708, 40926057380, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650693, 40926067269, 0, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 983070241, 0, 1450744369, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1416071587
]⟩

private def group12_seed40 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451314797079, group12_pathWords40, 3, [0, 2, 4]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group12_pathWords40.checked 18451314797079 = true from checked_of_cells (cells := group12_pathCells40) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells41 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w415, some w2689, none, some w2561, some w152, some w11, none, none,
  some w26, some w2, some w769, some w636, none, some w549, some w151, some w50, none, none, none, none,
  some w195, some w2034, none, some w2045, none, some w0, none, none, none, none, some w27, none,
  none, some w97, none, none, none, none, none, none, none, some w31, none, some w6566,
  none, none, none, none, none, none, none, none, some w34, none, some w2266, some w506,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w14, some w3974, none, some w290,
  some w79, some w41, none, none, some w17, some w51, some w15, some w2076, none, some w292, some w124, some w88,
  none, none, none, none, some w3145, some w554, none, some w4360, some w16, some w93, none, none,
  none, none, some w201, some w82, none, some w407, some w343, none, none, none, none, none,
  none, some w239, some w86, some w284, some w4366, some w929, none, none, none, none, none, none,
  some w232, some w90, some w774, some w943, none, none, none, none, none, none, none, some w268,
  some w113, none, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w894, some w398, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w11169
]
private def group12_pathWords41 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390562865, 435043201585, 0, 591167648305, 654820287265,
  728121033265, 0, 0, 251665994770, 298089816850, 371390562610, 434886056050, 0, 591146538610,
  654820287250, 728121033010, 0, 0, 0, 0, 371390562835, 435043201555, 0,
  591167648275, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 591146415700, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 591163238245, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 654748918870, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211909921, 27190200097, 0, 36344996641,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27793178930, 0,
  36344996626, 40926265650, 45507564562, 0, 0, 0, 0, 22726341139, 27793179155,
  0, 36947978019, 40926265875, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 0, 36946736724, 41390601812, 0, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36946650981, 40921807429, 45507293509, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 40921928790, 45507286102, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2271559986, 2557891602, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2587964024
]⟩

private def group12_seed41 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451314852383, group12_pathWords41, 3, [1, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group12_pathWords41.checked 18451314852383 = true from checked_of_cells (cells := group12_pathCells41) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells42 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, some w592, some w797, none, some w721, some w152, some w13, none, none,
  some w26, some w2, some w591, some w636, none, some w549, some w151, some w12, none, none, none, none,
  some w1010, some w2034, none, some w2045, none, some w56, none, none, none, none, some w27, none,
  none, some w97, none, none, none, none, none, none, none, some w31, none, some w15652,
  none, none, none, none, none, none, none, none, some w34, none, some w2266, some w506,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w14, some w1142, none, some w290,
  some w80, some w449, none, none, none, some w51, some w15, some w1128, none, some w292, some w85, some w88,
  none, none, none, none, some w3145, some w2288, none, some w4360, some w6159, some w93, none, none,
  none, none, some w201, some w82, none, some w407, some w343, none, none, none, none, none,
  none, some w239, some w86, some w284, some w4366, some w929, none, none, none, none, none, none,
  some w232, some w90, some w774, some w943, none, none, none, none, none, none, none, some w268,
  some w113, none, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w250, some w17720, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w24861
]
private def group12_pathWords42 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 371390563105, 434926880545, 0, 591149754145, 654820287265,
  728121033505, 0, 0, 251665994770, 298089816850, 371390563090, 434886056050, 0, 591146538610,
  654820287250, 728121033490, 0, 0, 0, 0, 371390562595, 435043201555, 0,
  591167648275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 591146415700, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 591165204325, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 654748918870, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211909921, 27793179425, 0, 36344996641,
  40926266145, 45507564593, 0, 0, 0, 18630613554, 23211909906, 27793179410, 0,
  36344996626, 40926266130, 45507564562, 0, 0, 0, 0, 22726341139, 27793178915,
  0, 36947978019, 41411834387, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 0, 36946736724, 41390601812, 0, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36946650981, 40921807429, 45507293509, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 40921928790, 45507286102, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2271560481, 2588239649, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2588086904
]⟩

private def group12_seed42 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451314852399, group12_pathWords42, 3, [0, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 18
  validPaths := (show group12_pathWords42.checked 18451314852399 = true from checked_of_cells (cells := group12_pathCells42) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells43 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w592, some w797, none, some w721, some w152, some w13, none, none,
  none, some w2, some w591, none, none, none, some w151, some w12, none, none, none, none,
  some w195, some w2034, none, some w2045, none, some w0, none, none, none, none, some w7, none,
  none, some w97, none, none, none, none, none, none, none, some w4, none, some w15652,
  none, none, none, none, none, none, none, none, some w5, none, some w2266, some w758,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w139, some w14, some w1142, none, some w290,
  some w80, some w41, none, none, some w17, some w51, some w15, some w1128, none, some w292, some w85, some w204,
  none, none, none, none, some w3145, some w554, none, some w4360, some w16, some w92, none, none,
  none, none, some w73, some w22, none, some w407, some w343, none, none, none, none, none,
  none, some w87, some w21, some w284, some w4366, some w1100, none, none, none, none, none, none,
  some w96, some w23, some w1175, some w1875, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, none, none, some w193, some w2165, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w612, some w2206, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w25250
]
private def group12_pathWords43 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390563105, 434926880545, 0, 591149754145, 654820287265,
  728121033505, 0, 0, 0, 298089816850, 371390563090, 0, 0, 0,
  654820287250, 728121033490, 0, 0, 0, 0, 371390562835, 435043201555, 0,
  591167648275, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591165204325, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 654748918870, 728116573270, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 23211909921, 27793179425, 0, 36344996641,
  40926266145, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27793179410, 0,
  36344996626, 40926266130, 45507564594, 0, 0, 0, 0, 22726341139, 27793179155,
  0, 36947978019, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36946736724, 41390601812, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650981, 40921807429, 45507285829, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40921805910, 45507294294, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 0,
  0, 2557891617, 2739234593, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2586911830, 2844206166, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2754684809
]⟩

private def group12_seed43 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451314852407, group12_pathWords43, 3, [0, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group12_pathWords43.checked 18451314852407 = true from checked_of_cells (cells := group12_pathCells43) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells44 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w2689, none, some w2561, some w152, none, none, none,
  some w26, some w2, some w769, some w5610, none, some w549, some w151, some w50, none, none, none, some w6973,
  some w1010, some w2034, none, some w2045, none, some w56, none, none, none, none, some w27, some w344,
  none, some w3311, some w8061, none, none, none, none, none, none, some w31, none, some w6566,
  none, none, none, none, none, none, none, none, some w34, some w31696, some w31898, some w506,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w6460, none, some w292, some w124, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w27649, some w774, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w28837, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w312,
  none, some w894, some w398, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w6407, some w12614, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w24864
]
private def group12_pathWords44 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 435043201585, 0, 591167648305, 654820287265,
  0, 0, 0, 251665994770, 298089816850, 371390562610, 444690878770, 0, 591146538610,
  654820287250, 728121033010, 0, 0, 0, 320385470755, 371390562595, 435043201555, 0,
  591167648275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690800980,
  0, 591147787540, 654820058020, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 591163238245, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591167304310, 654751449430, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 27793179922, 0,
  36344996626, 40926265650, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 36276158806, 40921928790, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41411490424, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1737073426,
  0, 2271559986, 2557891602, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309169494, 2557620566, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2588217976
]⟩

private def group12_seed44 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451314852431, group12_pathWords44, 2, [1, 5, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 18
  validPaths := (show group12_pathWords44.checked 18451314852431 = true from checked_of_cells (cells := group12_pathCells44) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells45 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w415, some w4842, none, some w2561, some w152, some w11, none, none,
  none, some w2, none, none, none, none, some w151, none, none, none, none, some w3301,
  some w195, some w3560, none, some w2045, none, some w0, none, none, none, none, some w7, some w109,
  none, some w97, some w3881, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w2266, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, some w213, some w5239, some w14, some w6115, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w5240, some w3145, some w554, none, none, none, none, none, none,
  none, none, some w73, some w22, none, none, none, none, none, none, none, none,
  none, some w146, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w9959, some w23623,
  some w12487, some w149, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w14506, some w23697, some w9115, none, none,
  none, none, none, none, none, none, some w23718, some w472, none, none, none, none,
  none, none, none, none, none, some w1787
]
private def group12_pathWords45 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390562865, 444690879025, 0, 591167648305, 654820287265,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  654820287250, 0, 0, 0, 0, 320385470995, 371390562835, 444690878995, 0,
  591167648275, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 591146415700, 654820119460, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 654748918870, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124641, 20024091937, 23211909921, 27793179937, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 20024091939, 22726341139, 27793179155,
  0, 0, 0, 0, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793174821, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 977626913, 1251504689, 1420396321, 1737073441, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1251504659, 1420396323,
  1737073699, 0, 0, 0, 0, 0, 0, 0, 0,
  1450316708, 1737073444, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737073445
]⟩

private def group12_seed45 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451314852503, group12_pathWords45, 2, [0, 2, 3, 4, 5]⟩
  ears := ⟨#[

]⟩
  edges := 18
  validPaths := (show group12_pathWords45.checked 18451314852503 = true from checked_of_cells (cells := group12_pathCells45) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells46 : List (Option (WordWitness 10)) := [
  none, some w30066, none, some w1235, none, some w1262, none, some w2561, none, none, none, none,
  some w30146, some w1234, some w769, some w1261, none, some w31691, none, some w50, none, none, none, none,
  some w1010, some w2034, none, some w2045, none, some w56, none, none, none, none, none, some w19453,
  none, none, none, some w397, none, none, none, none, none, some w30740, none, some w6566,
  none, none, none, none, none, none, none, none, some w31148, some w19700, none, some w506,
  none, none, none, none, none, none, none, some w31688, none, none, none, none,
  none, none, none, none, none, none, some w32200, none, none, none, none, none,
  none, none, none, none, none, some w32635, none, none, none, none, none, none,
  none, none, none, none, none, some w18001, some w18038, some w3524, some w18184, some w3974, some w1976, some w28147,
  some w9362, some w141, none, none, none, some w2249, some w12825, some w2076, some w1975, none, some w124, some w142,
  none, none, none, none, some w3145, some w2288, none, some w4360, some w6159, some w93, none, none,
  none, none, some w26345, some w26662, none, none, some w684, some w1276, none, none, none, none,
  none, some w7876, some w27399, some w28134, some w28826, some w929, none, none, none, none, none, none,
  some w7895, some w28131, some w774, some w1195, none, none, none, none, none, none, none, some w18745,
  some w28822, none, none, none, none, none, none, none, none, none, some w18986, some w29406,
  none, none, none, none, none, none, none, none, none, some w19131, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w23899,
  none, none, none, some w2207, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3055
]
private def group12_pathWords46 : PathTable 10 := ⟨#[
  0, 151774599745, 0, 320385471265, 0, 444690879265, 0, 591167648305, 0,
  0, 0, 0, 229370340370, 320385471250, 371390562610, 444690879250, 0, 591163250290,
  0, 728121033010, 0, 0, 0, 0, 371390562595, 435043201555, 0,
  591167648275, 0, 728121032995, 0, 0, 0, 0, 0, 434616371620,
  0, 0, 0, 728121029140, 0, 0, 0, 0, 0,
  444690862645, 0, 591163238245, 0, 0, 0, 0, 0, 0,
  0, 0, 517984035670, 591167427190, 0, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591163176295, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662517798520, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 704680126345,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10613310769, 14305298209, 20024091953, 22726341169, 27190200097, 32374018849, 36947978017,
  41411834417, 45507564321, 0, 0, 0, 20024091954, 23211910162, 27793178930, 32374018834,
  0, 40926265650, 45507564306, 0, 0, 0, 0, 22726341139, 27793178915,
  0, 36947978019, 41411834387, 45507564563, 0, 0, 0, 0, 22299511204,
  27164903844, 0, 0, 40926261780, 45507564308, 0, 0, 0, 0,
  0, 27793178933, 32374002229, 36947699557, 41407424357, 45507293509, 0, 0, 0,
  0, 0, 0, 32374002518, 36947698518, 40921928790, 45507285846, 0, 0,
  0, 0, 0, 0, 0, 36947964199, 41407362407, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41411613304, 44042507896,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44110522249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1737073682,
  0, 0, 0, 2844222770, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844205910
]⟩

private def group12_seed46 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18176436945679, group12_pathWords46, 3, [1, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group12_pathWords46.checked 18176436945679 = true from checked_of_cells (cells := group12_pathCells46) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells47 : List (Option (WordWitness 10)) := [
  none, some w1488, some w1, some w1235, some w415, some w1262, none, some w2561, some w152, some w11, none, none,
  none, some w1234, none, some w1261, none, none, some w151, none, none, none, none, none,
  some w195, some w2034, none, some w2045, none, some w0, none, none, none, none, some w7, some w19453,
  none, some w97, none, some w67, none, none, none, none, none, some w1471, none, none,
  none, none, none, none, none, none, none, none, some w1492, some w19700, some w2266, none,
  none, none, none, none, none, none, none, some w1493, none, none, none, none,
  none, none, none, none, none, none, some w1530, none, none, none, none, none,
  none, none, none, none, none, some w1563, none, none, none, none, none, none,
  none, none, none, none, none, some w18001, some w18038, some w1443, some w14, some w1688, some w1976, some w290,
  some w79, some w141, none, none, some w17, some w2249, some w15, some w4998, some w1975, some w292, some w1201, some w142,
  none, none, none, none, some w3145, some w554, none, some w4360, some w16, some w92, none, none,
  none, none, some w73, some w22, none, some w1585, some w162, some w365, none, none, none, none,
  none, some w3529, some w2445, some w284, some w4366, none, none, none, none, none, none, none,
  some w3533, some w2602, some w28557, some w1195, none, none, none, none, none, none, none, some w18745,
  some w2345, none, none, none, none, none, none, none, none, none, some w18986, some w2347,
  none, none, none, none, none, none, none, none, none, some w19131, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w24470, some w6415, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w24865
]
private def group12_pathWords47 : PathTable 10 := ⟨#[
  0, 157463045425, 251665994785, 320385471265, 371390562865, 444690879265, 0, 591167648305, 654820287265,
  728121033265, 0, 0, 0, 320385471250, 0, 444690879250, 0, 0,
  654820287250, 0, 0, 0, 0, 0, 371390562835, 435043201555, 0,
  591167648275, 0, 728121033235, 0, 0, 0, 0, 371390558500, 434616371620,
  0, 591146415700, 0, 728121028900, 0, 0, 0, 0, 0,
  444690866485, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517984097110, 591167427190, 654748918870, 0, 0, 0, 0,
  0, 0, 0, 0, 591164159335, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662533527160, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 704931784585,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10613310769, 14305298209, 18583488289, 23211909921, 27173422881, 32374018849, 36344996641,
  40926265905, 45507564321, 0, 0, 15729124674, 20024091954, 23211909906, 27793179954, 32374018834,
  36344996626, 40926267954, 45507564306, 0, 0, 0, 0, 22726341139, 27793179155,
  0, 36947978019, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36946929444, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793179189, 32374006069, 36946650981, 40921807429, 0, 0, 0, 0,
  0, 0, 0, 32374006614, 36947759958, 40922030934, 45507285846, 0, 0,
  0, 0, 0, 0, 0, 36947964199, 41408345447, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41411613304, 44058236536,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44110522249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309235542, 2588021590, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2588226168
]⟩

private def group12_seed47 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451314852631, group12_pathWords47, 3, [5, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group12_pathWords47.checked 18451314852631 = true from checked_of_cells (cells := group12_pathCells47) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells48 : List (Option (WordWitness 10)) := [
  none, some w65, some w30123, some w3, none, some w2689, none, some w2561, some w152, none, none, none,
  some w26, some w2, some w769, some w636, some w6200, some w549, some w151, some w50, none, none, none, some w1952,
  some w1010, some w2034, some w5893, some w2045, some w31897, some w56, none, none, none, none, some w27, none,
  some w401, some w97, none, some w2570, none, none, none, none, none, some w31, none, some w3436,
  some w7485, none, none, none, none, none, none, none, some w34, none, some w2266, some w506,
  none, none, none, none, none, none, none, some w31699, none, none, none, none,
  none, none, none, none, none, none, some w32219, none, none, none, none, none,
  none, none, none, none, none, some w32658, none, none, none, none, none, none,
  none, none, none, none, none, some w25849, some w130, some w139, some w14, some w3974, none, some w290,
  some w9362, none, none, none, none, some w7853, some w15, some w2076, some w6472, some w292, some w124, some w88,
  none, none, none, some w6891, some w3145, some w2288, some w6127, some w11451, some w6159, some w93, none, none,
  none, none, some w201, some w82, some w2291, some w5276, some w3544, some w7433, none, none, none, none,
  none, some w239, some w86, some w9285, some w5851, some w929, none, none, none, none, none, none,
  some w232, some w90, some w28550, some w943, none, none, none, none, none, none, none, some w28145,
  some w28842, none, none, none, none, none, none, none, none, none, some w28841, some w29442,
  none, none, none, none, none, none, none, none, none, some w29441, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1165, some w7837, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w17822
]
private def group12_pathWords48 : PathTable 10 := ⟨#[
  0, 153168078145, 216771741025, 298089816865, 0, 435043201585, 0, 591167648305, 654820287265,
  0, 0, 0, 251665994770, 298089816850, 371390562610, 434886056050, 517984313650, 591146538610,
  654820287250, 728121033010, 0, 0, 0, 297982724515, 371390562595, 435043201555, 517984313635,
  591167648275, 654749095075, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517983049300, 591146415700, 0, 728116696660, 0, 0, 0, 0, 0,
  444690800965, 0, 591147786565, 654815935045, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 654748918870, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591167623975, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662588961400, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 705818732425,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10613310817, 15729124673, 18630613553, 23211909921, 27190200097, 0, 36344996641,
  41411834417, 0, 0, 0, 0, 20024090930, 23211909906, 27793178930, 32374019602,
  36344996626, 40926265650, 45507564562, 0, 0, 0, 20024090915, 22726341139, 27793178915,
  32374019603, 36947976483, 41411834387, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 32373937748, 36946736660, 40921929300, 45507286612, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36340644421, 41391972677, 45507293509, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 40921965590, 45507286102, 0, 0,
  0, 0, 0, 0, 0, 36947976487, 41411810087, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41411809912, 44113670776,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44113667977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2586973270, 2844205846, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2752718729
]⟩

private def group12_seed48 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451314853391, group12_pathWords48, 3, [5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group12_pathWords48.checked 18451314853391 = true from checked_of_cells (cells := group12_pathCells48) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells49 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w415, some w2689, some w4027, some w2561, some w152, some w11, none, none,
  none, some w2, none, none, none, none, some w151, none, none, none, none, none,
  some w195, some w2034, some w3082, some w2045, none, some w0, none, none, none, none, some w7, none,
  some w72, some w97, none, none, none, none, none, none, none, some w4, none, none,
  some w3089, none, none, none, none, none, none, none, some w5, none, some w2266, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w6445, some w14, some w3974, some w5262, some w290,
  some w79, some w41, none, none, some w17, some w51, some w15, none, none, some w292, some w1201, none,
  none, none, none, some w4139, some w3145, some w554, some w6473, some w4797, some w16, some w92, none, none,
  none, none, some w73, some w22, some w582, some w266, some w343, none, none, none, none, none,
  none, some w87, some w21, some w5552, some w4366, none, none, none, none, none, none, none,
  some w96, some w23, some w8573, none, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w17581, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w24868
]
private def group12_pathWords49 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390562865, 435043201585, 517984313905, 591167648305, 654820287265,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  654820287250, 0, 0, 0, 0, 0, 371390562835, 435043201555, 517984313875,
  591167648275, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 591146415700, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 654816918085, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 654748918870, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 20024091185, 23211909921, 27190200097, 32374019617, 36344996641,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  36344996626, 40926267954, 0, 0, 0, 0, 20024091155, 22726341139, 27793179155,
  32374019619, 36947976723, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32373941844, 36946650708, 41390601812, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36341627461, 40921807429, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40921965654, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2309248545, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2588238456
]⟩

private def group12_seed49 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451314854423, group12_pathWords49, 3, [0, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group12_pathWords49.checked 18451314854423 = true from checked_of_cells (cells := group12_pathCells49) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells50 : List (Option (WordWitness 10)) := [
  none, some w19339, some w30148, none, some w3555, some w2689, some w2361, some w2561, none, some w2707, none, none,
  none, none, some w3554, none, some w2360, none, none, some w50, none, none, none, none,
  some w1010, some w2034, none, some w2045, none, some w56, none, none, none, none, some w30375, none,
  none, none, none, some w790, none, none, none, none, none, some w30507, some w19593, some w6566,
  none, some w374, none, none, none, none, none, none, none, none, none, some w506,
  none, none, none, none, none, none, none, some w19702, none, none, none, none,
  none, none, none, none, none, none, some w19822, none, none, none, none, none,
  none, none, none, none, none, some w19894, none, none, none, none, none, none,
  none, none, none, none, none, some w25754, none, some w2881, some w18184, some w3974, some w6923, some w2983,
  some w9362, none, none, none, some w18045, some w2880, some w12825, some w2076, some w4585, some w2982, some w124, some w88,
  none, none, none, none, some w3145, some w2288, none, some w4360, some w6159, some w93, none, none,
  none, none, some w26448, some w26619, none, none, some w1403, some w546, none, none, none, none,
  none, some w26622, some w27402, some w28132, some w564, some w929, none, none, none, none, none, none,
  some w18504, some w28137, some w774, some w943, none, none, none, none, none, none, none, some w18747,
  some w18989, none, none, none, none, none, none, none, none, none, some w18990, some w19135,
  none, none, none, none, none, none, none, none, none, some w19136, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w12487, none, none, some w24475, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w4970
]
private def group12_pathWords50 : PathTable 10 := ⟨#[
  0, 169812973105, 233348630305, 0, 363621475105, 435043201585, 517984314145, 591167648305, 0,
  728116716865, 0, 0, 0, 0, 363621475090, 0, 517984314130, 0,
  0, 728121033010, 0, 0, 0, 0, 371390562595, 435043201555, 0,
  591167648275, 0, 728121032995, 0, 0, 0, 0, 370191862180, 0,
  0, 0, 0, 728116573780, 0, 0, 0, 0, 0,
  425511656005, 517984035685, 591163238245, 0, 728120893765, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591167631655, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662589084280, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 705820698505,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9503808065, 0, 20024091425, 22726341169, 27190200097, 32374019633, 36947976993,
  41411834417, 0, 0, 0, 14621975570, 20024091410, 23211910162, 27793178930, 32374019634,
  36947976978, 40926265650, 45507564562, 0, 0, 0, 0, 22726341139, 27793178915,
  0, 36947978019, 41411834387, 45507564563, 0, 0, 0, 0, 23138372004,
  26594478500, 0, 0, 40921806420, 45507555860, 0, 0, 0, 0,
  0, 26616568389, 32374002533, 36947698533, 40926126405, 45507293509, 0, 0, 0,
  0, 0, 0, 32374002230, 36947702390, 40921928790, 45507286102, 0, 0,
  0, 0, 0, 0, 0, 36947976999, 41411817767, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41411818104, 44113793656,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44113799049, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1420396321, 0, 0,
  2309248561, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2271420741
]⟩

private def group12_seed50 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18176436949519, group12_pathWords50, 3, [0, 4, 7]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group12_pathWords50.checked 18176436949519 = true from checked_of_cells (cells := group12_pathCells50) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells51 : List (Option (WordWitness 10)) := [
  none, some w19339, some w1, some w3, some w3555, some w2689, some w2361, some w2561, some w152, some w11, none, none,
  none, some w2, some w3554, none, some w2360, none, some w151, none, none, none, none, none,
  some w195, some w2034, none, some w2045, none, some w0, none, none, none, none, some w7, none,
  none, some w97, none, some w790, none, none, none, none, none, some w4, some w4643, none,
  none, some w18, none, none, none, none, none, none, some w5, none, some w2266, none,
  none, none, none, none, none, none, none, some w19702, none, none, none, none,
  none, none, none, none, none, none, some w19822, none, none, none, none, none,
  none, none, none, none, none, some w19894, none, none, none, none, none, none,
  none, none, none, none, none, some w4560, some w6089, some w2881, some w14, some w3974, some w6923, some w2983,
  some w7397, some w41, none, none, some w17, some w2880, some w15, none, some w4585, some w2982, some w1201, none,
  none, none, none, none, some w3145, some w554, none, some w4360, some w16, some w92, none, none,
  none, none, some w73, some w22, none, some w407, some w1403, some w165, none, none, none, none,
  none, some w87, some w21, some w1553, some w160, some w475, none, none, none, none, none, none,
  some w5007, some w23, some w8573, none, none, none, none, none, none, none, none, some w18747,
  some w18989, none, none, none, none, none, none, none, none, none, some w18990, some w19135,
  none, none, none, none, none, none, none, none, none, some w19136, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w23693, none, none, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w17952
]
private def group12_pathWords51 : PathTable 10 := ⟨#[
  0, 169812973105, 251665994785, 298089816865, 363621475105, 435043201585, 517984314145, 591167648305, 654820287265,
  728121033265, 0, 0, 0, 298089816850, 363621475090, 0, 517984314130, 0,
  654820287250, 0, 0, 0, 0, 0, 371390562835, 435043201555, 0,
  591167648275, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 0, 728116573780, 0, 0, 0, 0, 0,
  444690797125, 517984097125, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 654748918870, 0, 0, 0, 0,
  0, 0, 0, 0, 591167631655, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662589084280, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 705820698505,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9841440305, 14621975585, 20024091425, 23211909921, 27190200097, 32374019633, 36947976993,
  40926159905, 45507564577, 0, 0, 15729124674, 20024091410, 23211909906, 0, 32374019634,
  36947976978, 40926267954, 0, 0, 0, 0, 0, 22726341139, 27793179155,
  0, 36947978019, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36946736724, 40921806420, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946997829, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32374006070, 36946650198, 40921965654, 0, 0, 0,
  0, 0, 0, 0, 0, 36947976999, 41411817767, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41411818104, 44113793656,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44113799049, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1419994913, 0, 0,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844205925
]⟩

private def group12_seed51 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451314856471, group12_pathWords51, 3, [0, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group12_pathWords51.checked 18451314856471 = true from checked_of_cells (cells := group12_pathCells51) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells52 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, some w137, some w2689, none, some w2561, some w152, none, none, none,
  some w26, some w2, some w136, some w636, none, some w549, some w151, some w50, none, none, none, none,
  some w30390, some w2034, none, some w2045, none, some w56, none, none, none, none, some w27, none,
  none, some w97, none, none, none, none, none, none, none, some w31, some w833, some w1176,
  some w19753, some w7513, none, none, none, none, none, none, some w34, none, some w2266, some w506,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w15, some w2076, none, none, none, some w88,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w239, none, none, none, some w929, none, none, none, none, none, none,
  none, none, none, some w5051, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w829, some w312,
  none, none, none, some w2964, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w14547, none, none, none, some w4979, none, none,
  none, none, none, none, none, none, none, some w7836
]
private def group12_pathWords52 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 362514326305, 435043201585, 0, 591167648305, 654820287265,
  0, 0, 0, 251665994770, 298089816850, 362514326290, 434886056050, 0, 591146538610,
  654820287250, 728121033010, 0, 0, 0, 0, 370618692115, 435043201555, 0,
  591167648275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 591146415700, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 517983048805, 591146415685, 654748918885, 728116696165, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 654748918870, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 23211909906, 27793178930, 0,
  0, 0, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793174853, 0, 0, 0, 45507293509, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 45507293510, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1450744370, 1737073426,
  0, 0, 0, 2844222482, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1730230853, 0, 0, 0, 2844205381, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844205382
]⟩

private def group12_seed52 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451314860559, group12_pathWords52, 2, [1, 4, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 18
  validPaths := (show group12_pathWords52.checked 18451314860559 = true from checked_of_cells (cells := group12_pathCells52) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells53 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, some w2689, none, some w2561, some w152, some w11, none, none,
  none, some w2, some w136, none, none, none, some w151, none, none, none, none, none,
  some w195, some w2034, none, some w2045, none, some w0, none, none, none, none, some w7, none,
  none, some w97, none, none, none, none, none, none, none, some w4, some w211, some w1176,
  some w19753, none, none, none, none, none, none, none, some w5, none, some w2266, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w617, some w599, some w340, some w14, some w3974, none, some w290,
  some w4605, some w41, none, none, some w17, some w359, some w15, none, none, some w292, some w4604, none,
  none, none, none, none, some w3145, some w554, none, some w28150, some w16, some w445, none, none,
  none, none, some w73, some w22, none, some w407, some w343, none, none, none, none, none,
  none, some w87, some w21, some w2677, some w2545, none, none, none, none, none, none, none,
  some w321, some w23, some w28548, none, none, none, none, none, none, none, none, some w376,
  some w35, none, none, none, none, none, none, none, none, none, some w509, some w37,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w12487, none, none, some w7792, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w631, some w11164, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w4756
]
private def group12_pathWords53 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 435043201585, 0, 591167648305, 654820287265,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  654820287250, 0, 0, 0, 0, 0, 371390562835, 435043201555, 0,
  591167648275, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 591146415685, 654748918885, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 654748918870, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 15729124385, 18916942625, 23211909921, 27190200097, 0, 36344996641,
  40926225185, 45507564577, 0, 0, 15729124674, 18916942610, 23211909906, 0, 0,
  36344996626, 40926225170, 0, 0, 0, 0, 0, 22726341139, 27793179155,
  0, 36948046355, 40926265875, 45507559955, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36946736724, 41390601812, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946736709, 41390601797, 0, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 40921807430, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1420396321, 0, 0,
  2271519521, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309165637, 2586998341, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586986104
]⟩

private def group12_seed53 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451314860567, group12_pathWords53, 3, [0, 4, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group12_pathWords53.checked 18451314860567 = true from checked_of_cells (cells := group12_pathCells53) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells54 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w415, some w2689, none, some w2561, some w152, some w11, none, none,
  none, some w2, none, some w6192, none, some w5621, some w151, none, none, none, none, none,
  some w195, some w2034, none, some w2045, none, some w0, none, none, none, none, some w7, none,
  none, some w311, none, none, none, none, none, none, none, some w4, none, some w31693,
  none, none, none, none, none, none, none, none, some w5, some w2263, some w2266, some w789,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w139, some w14, some w3974, none, some w290,
  some w79, some w41, none, none, some w17, some w51, some w15, some w7322, none, some w292, some w15347, none,
  none, none, none, none, some w3145, some w554, none, some w7380, some w16, some w92, none, none,
  none, none, some w73, some w22, none, some w1820, some w928, none, none, none, none, none,
  none, some w87, some w21, some w3669, some w4366, some w1241, none, none, none, none, none, none,
  some w96, some w23, some w1200, some w1390, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2658, some w612, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w24859
]
private def group12_pathWords54 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390562865, 435043201585, 0, 591167648305, 654820287265,
  728121033265, 0, 0, 0, 298089816850, 0, 435043201330, 0, 591167648050,
  654820287250, 0, 0, 0, 0, 0, 371390562835, 435043201555, 0,
  591167648275, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591147398740, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591164282725, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146722390, 654748918870, 728115651670, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 23211909921, 27190200097, 0, 36344996641,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27190200082, 0,
  36344996626, 41411834162, 0, 0, 0, 0, 0, 22726341139, 27793179155,
  0, 36947978003, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36946671188, 41391584852, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946670149, 40921807429, 45507228229, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40920884310, 45507224662, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2266178646, 2586911830, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2588029304
]⟩

private def group12_seed54 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451314885143, group12_pathWords54, 3, [5, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 32
  validPaths := (show group12_pathWords54.checked 18451314885143 = true from checked_of_cells (cells := group12_pathCells54) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells55 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w592, some w1927, none, some w1752, some w152, some w13, none, none,
  none, some w2, some w591, some w1926, none, some w1751, some w151, some w12, none, none, none, none,
  some w195, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, some w2265,
  none, none, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w139, some w2250, some w1142, none, some w290,
  some w80, some w41, none, none, some w17, some w51, some w2331, some w1128, none, some w292, some w85, some w204,
  none, none, none, none, some w1024, some w554, none, none, some w16, some w92, none, none,
  none, none, some w73, some w22, none, none, none, none, none, none, none, none,
  none, some w87, some w21, some w6935, some w5853, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w523, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w11068, some w312,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1614
]
private def group12_pathWords55 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390563105, 435043201825, 0, 591167648545, 654820287265,
  728121033505, 0, 0, 0, 298089816850, 371390563090, 435043201810, 0, 591167648530,
  654820287250, 728121033490, 0, 0, 0, 0, 371390562835, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591164159845, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 22726341409, 27793179425, 0, 36344996641,
  40926266145, 45507564577, 0, 0, 15729124674, 18630613554, 22726341394, 27793179410, 0,
  36344996626, 40926266130, 45507564594, 0, 0, 0, 0, 23211910179, 27793179155,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36947769189, 41408345957, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1420396338, 1737073426,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737073477
]⟩

private def group12_seed55 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451314917943, group12_pathWords55, 3, [1, 4, 5]⟩
  ears := ⟨#[

]⟩
  edges := 16
  validPaths := (show group12_pathWords55.checked 18451314917943 = true from checked_of_cells (cells := group12_pathCells55) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells56 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w415, some w1927, none, some w1752, some w152, some w11, none, none,
  none, some w2, none, some w1926, none, some w1751, some w151, none, none, none, none, some w3301,
  some w195, some w3560, none, none, none, some w0, none, none, none, none, some w7, some w109,
  none, none, some w3881, none, none, none, none, none, none, some w4, none, some w2265,
  none, none, none, none, none, none, none, none, some w5, some w31698, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, some w26007, some w5239, some w2250, some w6115, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w5240, some w1024, some w554, none, none, none, none, none, none,
  none, none, some w73, some w22, none, none, none, none, none, none, none, none,
  none, some w146, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w11044, some w12477,
  some w9104, some w149, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2063, some w23642, some w9115, none, none,
  none, none, none, none, none, none, some w23640, some w472, none, none, none, none,
  none, none, none, none, none, some w1787
]
private def group12_pathWords56 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390562865, 435043201825, 0, 591167648545, 654820287265,
  728121033265, 0, 0, 0, 298089816850, 0, 435043201810, 0, 591167648530,
  654820287250, 0, 0, 0, 0, 320385470995, 371390562835, 444690878995, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 0, 654820119460, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591164159845, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591167361910, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 14908278049, 20024091937, 22726341409, 27793179937, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 20024091939, 23211910179, 27793179155,
  0, 0, 0, 0, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793174821, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 931767329, 1251504929, 1450419233, 1737073441, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1164413347, 1380620403,
  1737073699, 0, 0, 0, 0, 0, 0, 0, 0,
  1379371428, 1737073444, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737073445
]⟩

private def group12_seed56 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451314918039, group12_pathWords56, 2, [0, 2, 3, 4, 5]⟩
  ears := ⟨#[

]⟩
  edges := 18
  validPaths := (show group12_pathWords56.checked 18451314918039 = true from checked_of_cells (cells := group12_pathCells56) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells57 : List (Option (WordWitness 10)) := [
  none, some w19333, some w1, some w3, some w415, some w1927, some w4027, some w1752, some w152, some w11, none, none,
  none, some w2, none, some w1926, none, some w1751, some w151, none, none, none, none, none,
  some w195, none, some w3082, none, none, some w0, none, none, none, none, some w7, none,
  some w72, none, none, some w705, none, none, none, none, none, some w4, none, some w2265,
  some w3089, none, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w19701, none, none, none, none,
  none, none, none, none, none, none, some w19821, none, none, none, none, none,
  none, none, none, none, none, some w19893, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w6445, some w2250, some w1764, some w5262, some w290,
  some w3167, some w41, none, none, some w17, some w51, some w2331, some w7323, none, some w292, some w3290, none,
  none, none, none, some w4139, some w1024, some w554, some w6473, some w4797, some w16, some w92, none, none,
  none, none, some w73, some w22, some w582, some w266, some w1239, some w4184, none, none, none, none,
  none, some w87, some w21, some w1447, some w6492, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w523, none, none, none, none, none, none, none, some w18746,
  some w18987, none, none, none, none, none, none, none, none, none, some w18988, some w19133,
  none, none, none, none, none, none, none, none, none, some w19134, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w631, some w2068, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w10051
]
private def group12_pathWords57 : PathTable 10 := ⟨#[
  0, 164629153585, 251665994785, 298089816865, 371390562865, 435043201825, 517984313905, 591167648545, 654820287265,
  728121033265, 0, 0, 0, 298089816850, 0, 435043201810, 0, 591167648530,
  654820287250, 0, 0, 0, 0, 0, 371390562835, 0, 517984313875,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 0, 728117618260, 0, 0, 0, 0, 0,
  444690797125, 0, 591164159845, 654816918085, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591167627575, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662589019000, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 705819654025,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 20024091185, 22726341409, 27793179185, 32374019617, 36344996641,
  41411834657, 45507564577, 0, 0, 15729124674, 18630613554, 22726341394, 27190200114, 0,
  36344996626, 41411834642, 0, 0, 0, 0, 20024091155, 23211910179, 27793179155,
  32374019619, 36947976723, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32373941844, 36946650708, 40922850900, 45507356244, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36947059269, 40926067269, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36947976759, 41411813687, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41411814264, 44113728376,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44113737609, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309165637, 2557678149, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2588021624
]⟩

private def group12_seed57 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451314919959, group12_pathWords57, 3, [4, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 18
  validPaths := (show group12_pathWords57.checked 18451314919959 = true from checked_of_cells (cells := group12_pathCells57) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells58 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w3555, some w1927, some w2361, some w1752, some w152, some w1046, none, none,
  none, some w2, some w3554, some w1926, some w2360, some w1751, some w151, none, none, none, none, none,
  some w195, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w4643, some w2265,
  none, some w18, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w4560, none, none, some w2250, none, some w6923, some w2983,
  none, none, none, none, none, none, some w2331, none, some w4585, some w2982, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w21, some w6140, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w5021,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w8377, none, none,
  some w9104, none, some w1814, some w6059, none, none, none, none, none, none, some w11068, none,
  some w3260, some w17582, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1139, some w2429, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w24469
]
private def group12_pathWords58 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 363621475105, 435043201825, 517984314145, 591167648545, 654820287265,
  728117957665, 0, 0, 0, 298089816850, 363621475090, 435043201810, 517984314130, 591167648530,
  654820287250, 0, 0, 0, 0, 0, 371390562835, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517984097125, 591164159845, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9841440305, 0, 0, 22726341409, 0, 32374019633, 36947976993,
  0, 0, 0, 0, 0, 0, 22726341394, 0, 32374019634,
  36947976978, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 32373936709, 36947759973, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36947759975, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 615089969, 0, 0, 1450419233, 0, 1985258273,
  2268484641, 0, 0, 0, 0, 0, 0, 1420396338, 0,
  1985258258, 2309248562, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2023371333, 2271416901, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309234999
]⟩

private def group12_seed58 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451314922007, group12_pathWords58, 2, [0, 1, 4, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 18
  validPaths := (show group12_pathWords58.checked 18451314922007 = true from checked_of_cells (cells := group12_pathCells58) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells59 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w15529, some w1927, none, some w1752, some w152, some w11, none, none,
  none, some w2, some w15528, some w1926, none, some w1751, some w151, none, none, none, none, none,
  some w195, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w211, some w2265,
  none, some w1913, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w617, some w599, some w340, some w2250, some w26657, none, some w15237,
  some w3167, some w41, none, none, some w17, some w359, some w2331, some w26656, none, some w15236, some w3290, none,
  none, none, none, none, some w1024, some w554, none, none, some w16, some w445, none, none,
  none, none, some w73, some w22, none, none, none, none, none, none, none, none,
  none, some w87, some w21, some w871, some w4803, some w189, none, none, none, none, none, none,
  some w321, some w23, some w181, some w1487, none, none, none, none, none, none, none, some w376,
  some w35, none, none, none, none, none, none, none, none, none, some w509, some w37,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, none, some w11044, none,
  some w9104, none, none, none, none, some w5507, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w17316, none, none, none,
  none, some w12745, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1539
]
private def group12_pathWords59 : PathTable 10 := ⟨#[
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
  0, 0, 9772243505, 15729124385, 18916942625, 22726341409, 27021308705, 0, 36948046625,
  41411834657, 45507564577, 0, 0, 15729124674, 18916942610, 22726341394, 27021308690, 0,
  36948046610, 41411834642, 0, 0, 0, 0, 0, 23211910179, 27793179155,
  0, 0, 40926265875, 45507559955, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650213, 40922850405, 45507351109, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 40922850390, 45507351110, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 931767329, 0, 1450419233, 0, 0,
  0, 0, 2757128993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1447729267,
  0, 0, 0, 0, 2844222499, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844209733
]⟩

private def group12_seed59 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451314926103, group12_pathWords59, 3, [0, 2, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group12_pathWords59.checked 18451314926103 = true from checked_of_cells (cells := group12_pathCells59) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells60 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w1927, none, some w1752, some w152, none, none, none,
  some w26, some w2, some w769, some w1926, none, some w1751, some w151, some w50, none, none, none, none,
  some w1010, some w2034, none, some w2045, none, some w56, none, none, none, none, some w27, none,
  none, some w97, none, none, none, none, none, none, none, some w31, none, some w6566,
  none, none, none, none, none, none, none, none, some w34, some w2698, some w2266, some w457,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w2250, some w3974, none, some w290,
  some w3167, none, none, none, none, some w51, some w2331, some w2076, none, some w292, some w3290, some w88,
  none, none, none, none, some w3145, some w2288, none, some w4360, some w6159, some w93, none, none,
  none, none, some w201, some w82, none, some w407, some w343, none, none, none, none, none,
  none, some w239, some w86, some w4166, some w4366, some w739, none, none, none, none, none, none,
  some w232, some w90, some w761, some w943, none, none, none, none, none, none, none, some w268,
  some w113, none, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w3261, some w1165, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w11169
]
private def group12_pathWords60 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 435043201825, 0, 591167648545, 654820287265,
  0, 0, 0, 251665994770, 298089816850, 371390562610, 435043201810, 0, 591167648530,
  654820287250, 728121033010, 0, 0, 0, 0, 371390562595, 435043201555, 0,
  591167648275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 591146415700, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 591163238245, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591152682070, 654748918870, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 22726341409, 27190200097, 0, 36344996641,
  41411834657, 0, 0, 0, 0, 18630613554, 22726341394, 27793178930, 0,
  36344996626, 41411834642, 45507564562, 0, 0, 0, 0, 22726341139, 27793178915,
  0, 36947978019, 41411834387, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 0, 36946736724, 41390601812, 0, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36947042629, 40921807429, 45507354949, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 40922911830, 45507286102, 0, 0,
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
  0, 0, 0, 0, 0, 2268206166, 2586973270, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2587964024
]⟩

private def group12_seed60 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451314983439, group12_pathWords60, 3, [5, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 32
  validPaths := (show group12_pathWords60.checked 18451314983439 = true from checked_of_cells (cells := group12_pathCells60) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells61 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w415, some w1927, none, some w1752, some w152, some w11, none, none,
  none, some w2, none, some w1926, none, some w1751, some w151, none, none, none, none, none,
  some w195, some w2034, none, some w2045, none, some w0, none, none, none, none, some w7, none,
  none, some w97, none, none, none, none, none, none, none, some w4, none, some w2265,
  none, none, none, none, none, none, none, none, some w5, none, some w2266, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w139, some w2250, some w3974, none, some w290,
  some w3167, some w41, none, none, some w17, some w51, some w2331, some w7323, none, some w292, some w3290, none,
  none, none, none, none, some w3145, some w554, none, some w4360, some w16, some w92, none, none,
  none, none, some w73, some w22, none, some w407, some w343, none, none, none, none, none,
  none, some w87, some w21, some w284, some w4366, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w523, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, none, none, some w193, some w5507, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w612, some w2206, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w11197
]
private def group12_pathWords61 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390562865, 435043201825, 0, 591167648545, 654820287265,
  728121033265, 0, 0, 0, 298089816850, 0, 435043201810, 0, 591167648530,
  654820287250, 0, 0, 0, 0, 0, 371390562835, 435043201555, 0,
  591167648275, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591164159845, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 654748918870, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 22726341409, 27190200097, 0, 36344996641,
  41411834657, 45507564577, 0, 0, 15729124674, 18630613554, 22726341394, 27190200114, 0,
  36344996626, 41411834642, 0, 0, 0, 0, 0, 22726341139, 27793179155,
  0, 36947978019, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36946736724, 41390601812, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650981, 40921807429, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 0,
  0, 2557891617, 2757128993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2586911830, 2844206166, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2753640329
]⟩

private def group12_seed61 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451314983447, group12_pathWords61, 3, [0, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group12_pathWords61.checked 18451314983447 = true from checked_of_cells (cells := group12_pathCells61) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells62 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w415, some w84, none, some w31702, some w152, some w11, none, none,
  none, some w2, none, some w83, none, none, some w151, none, none, none, none, some w3301,
  some w195, some w3560, none, some w31701, none, some w0, none, none, none, none, some w7, some w109,
  none, some w4032, some w3881, none, none, none, none, none, none, some w4, none, some w127,
  none, none, none, none, none, none, none, none, some w5, some w4201, some w31920, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w5239, none, some w6115, none, some w290,
  some w79, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w22, none, some w7378, some w7401, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w27692, some w28587, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w5281, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2110,
  none, some w149, none, some w751, some w7805, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472, none, some w2661, some w14711, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2143, some w612, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1867
]
private def group12_pathWords62 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390562865, 434991899425, 0, 591169737265, 654820287265,
  728121033265, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  654820287250, 0, 0, 0, 0, 320385470995, 371390562835, 444690878995, 0,
  591169737235, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 591146407540, 654820119460, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146407030, 654791873110, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 20024091937, 0, 27793179937, 0, 36344996641,
  40926265905, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  27793174820, 0, 36946728564, 41390593652, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 36316582486, 40924492374, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593144, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1200202529, 0, 1737073441, 0,
  2271560241, 2557780769, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073444, 0, 2309165652, 2586990196, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309165654, 2586911830, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586911864
]⟩

private def group12_seed62 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451315049111, group12_pathWords62, 2, [0, 3, 5, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 18
  validPaths := (show group12_pathWords62.checked 18451315049111 = true from checked_of_cells (cells := group12_pathCells62) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells63 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w3555, some w84, some w2361, none, some w152, some w208, none, none,
  none, some w2, some w3554, some w83, some w2360, none, some w151, some w207, none, none, none, none,
  some w195, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w4643, some w127,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w4560, none, none, some w202, some w3389, some w6923, none,
  none, none, none, none, none, none, some w203, some w692, some w4585, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w87, some w21, none, none, none, none, none, none, none, none, none,
  some w5007, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1813, none, none,
  some w5207, some w149, some w1814, none, none, none, none, none, none, none, some w5484, some w312,
  some w3260, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w5769, some w1139, none, none, none, none, none,
  none, none, none, none, some w24149
]
private def group12_pathWords63 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 363621475105, 434991899425, 517984314145, 0, 654820287265,
  728118944545, 0, 0, 0, 298089816850, 363621475090, 434991899410, 517984314130, 0,
  654820287250, 728118944530, 0, 0, 0, 0, 371390562835, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517984097125, 591146403685, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9841440305, 0, 0, 22675039009, 26752873505, 32374019633, 0,
  0, 0, 0, 0, 0, 0, 22675038994, 27186993714, 32374019634,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32374006070, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 611883569, 0, 0, 1450484513, 1737073441, 1985258273,
  0, 0, 0, 0, 0, 0, 0, 1450484498, 1737073426,
  1985258258, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1672054597, 2023371333, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023375414
]⟩

private def group12_seed63 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451315053079, group12_pathWords63, 2, [0, 1, 4, 5, 6]⟩
  ears := ⟨#[

]⟩
  edges := 18
  validPaths := (show group12_pathWords63.checked 18451315053079 = true from checked_of_cells (cells := group12_pathCells63) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

def batch27 : Array (CliqueBoxSeed 10 3 7 8 (by decide)) :=
  #[group12_seed0, group12_seed1, group12_seed2, group12_seed3, group12_seed4, group12_seed5, group12_seed6, group12_seed7, group12_seed8, group12_seed9, group12_seed10, group12_seed11, group12_seed12, group12_seed13, group12_seed14, group12_seed15, group12_seed16, group12_seed17, group12_seed18, group12_seed19, group12_seed20, group12_seed21, group12_seed22, group12_seed23, group12_seed24, group12_seed25, group12_seed26, group12_seed27, group12_seed28, group12_seed29, group12_seed30, group12_seed31, group12_seed32, group12_seed33, group12_seed34, group12_seed35, group12_seed36, group12_seed37, group12_seed38, group12_seed39, group12_seed40, group12_seed41, group12_seed42, group12_seed43, group12_seed44, group12_seed45, group12_seed46, group12_seed47, group12_seed48, group12_seed49, group12_seed50, group12_seed51, group12_seed52, group12_seed53, group12_seed54, group12_seed55, group12_seed56, group12_seed57, group12_seed58, group12_seed59, group12_seed60, group12_seed61, group12_seed62, group12_seed63]

end RamseyC11.CliqueProfiles.Ear3Length8
end
