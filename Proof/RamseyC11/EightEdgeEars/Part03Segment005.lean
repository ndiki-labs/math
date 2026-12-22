module
import all RamseyC11.EightEdgeEars.Part01
import all RamseyC11.CliqueEarChecking

import all RamseyC11.EightEdgeEars.Part03Segment004


section
namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 8192
set_option maxHeartbeats 0

open ExactPathReplay TrianglePathBank

private def group9_pathCells0 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w299, some w440, some w70, none, some w13, none, none,
  none, some w2, none, some w298, none, some w69, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w112, none, none, some w1220, none, none, none, none, none, some w4, none, none,
  none, some w178, none, none, none, none, none, none, some w5, none, some w129, some w91,
  none, none, none, none, none, none, none, some w6, none, some w888, none, none,
  none, none, none, none, none, none, some w8, some w4661, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w12753, some w14885, some w12804, some w1156, some w1790, some w7346, some w1765,
  some w80, some w1772, none, none, some w17, some w12803, some w1174, some w1762, some w7345, some w1743, some w85, some w1748,
  none, none, none, none, some w280, none, some w2599, none, some w16, some w92, none, none,
  none, none, some w73, some w406, some w956, none, some w2679, some w3690, none, none, none, none,
  none, some w87, some w21, some w2391, none, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w523, none, none, none, none, none, none, none, some w115,
  some w35, some w2606, none, none, none, none, none, none, none, none, some w13074, some w15455,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w3513, some w250, none, some w1538, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w3958, none, some w17942, none, none, none, none, none, none,
  none, none, none, some w25556
]
private def group9_pathWords0 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 444617827105, 508292641825, 581519909665, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 444617827090, 0, 581519909650,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  508292641060, 0, 0, 728087605540, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386477415, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726958044760, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9823414065, 14870418465, 19735671585, 23211885345, 27189080865, 31768265505, 36848431905,
  40926266145, 45438366497, 0, 0, 15729124674, 19735671570, 23211885330, 27189080850, 31768265490,
  36848431890, 40926266130, 45438366482, 0, 0, 0, 0, 23211885075, 0,
  31768265235, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27256303908, 31768290084, 0, 40892838180, 45505475364, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36844943205, 0, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 45505323319, 0,
  0, 0, 0, 0, 0, 0, 0, 39763277400, 45435024984,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2023371809,
  2271560481, 0, 2844082977, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309178727, 0, 2844082743,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2839770712
]⟩

private def group9_seed0 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903740142135, group9_pathWords0, 3, [0, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group9_pathWords0.checked 17903740142135 = true from checked_of_cells (cells := group9_pathCells0) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells1 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1027, some w299, some w3187, some w70, some w38, some w616, none, none,
  none, some w2, none, some w298, none, some w69, none, some w615, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w112, none, none, some w1220, none, none, none, none, none, some w4, none, none,
  none, some w1331, none, none, none, none, none, none, some w5, none, some w129, some w91,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w4661, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w12753, some w14885, some w12804, some w14, some w1790, some w1995, some w1765,
  some w1980, some w1772, none, none, some w17, some w12803, some w15, some w1762, some w2119, some w1743, some w1997, some w1748,
  none, none, none, none, some w280, none, some w2599, none, some w16, some w92, none, none,
  none, none, some w73, some w406, some w956, none, some w2679, some w3690, none, none, none, none,
  none, some w87, some w21, some w2391, some w4170, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w192, none, none, none, none, none, none, none, some w115,
  some w170, some w2606, none, none, none, none, none, none, none, none, some w13074, some w15455,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w6401, some w8423, some w10085, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w3811, some w14817, none, none, none, none, none, none, none, none,
  none, some w4553
]
private def group9_pathWords1 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371384292385, 444617827105, 508286374945, 581519909665, 662372242465,
  727013884705, 0, 0, 0, 298089816850, 0, 444617827090, 0, 581519909650,
  0, 727013884690, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  508292641060, 0, 0, 728087605540, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 726958049125, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726958044760, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9823414065, 14870418465, 19735671585, 23211909921, 27189080865, 31764087585, 36848431905,
  39819117345, 45438366497, 0, 0, 15729124674, 19735671570, 23211909906, 27189080850, 31764087570,
  36848431890, 39819117330, 45438366482, 0, 0, 0, 0, 23211885075, 0,
  31768265235, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27256303908, 31768290084, 0, 40892838180, 45505475364, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36844943205, 39763281765, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45505323319, 0,
  0, 0, 0, 0, 0, 0, 0, 39763277400, 45435024984,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2236195617, 2488693537, 2839905057, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586911832,
  2839897912, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2743559497
]⟩

private def group9_seed1 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903748530711, group9_pathWords1, 3, [0, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group9_pathWords1.checked 17903748530711 = true from checked_of_cells (cells := group9_pathCells1) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells2 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1228, some w299, some w10411, some w70, none, some w11, none, none,
  some w26, some w2, some w1227, some w298, some w10410, some w69, none, some w50, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w27, none,
  some w699, none, none, none, none, none, none, none, none, some w31, none, none,
  some w650, some w825, none, none, none, none, none, none, some w34, none, some w813, none,
  none, none, none, none, none, none, none, some w39, some w5908, some w8083, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w14, some w11325, some w320, some w1818,
  some w79, some w41, none, none, some w17, some w51, some w15, some w11324, some w328, some w903, some w124, some w88,
  none, none, none, none, some w280, none, some w2599, none, some w16, some w93, none, none,
  none, none, some w201, some w986, some w2148, none, none, none, none, none, none, none,
  none, some w239, some w86, none, some w4814, some w1542, none, none, none, none, none, none,
  some w232, some w90, some w10290, some w11571, none, none, none, none, none, none, none, some w268,
  some w113, some w13175, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w9999, none, none, some w3816, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w936
]
private def group9_pathWords2 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371385279265, 444617827105, 508287361825, 581519909665, 0,
  728121033265, 0, 0, 251665994770, 298089816850, 371385279250, 444617827090, 508287361810, 581519909650,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  508292641300, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 662265169765, 700638136165, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662265157750, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662265169255, 700638135655, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211909921, 27251024673, 31764095777, 36344994353,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27251024658, 31764095762,
  36344994354, 40926265650, 45507564562, 0, 0, 0, 0, 23211885075, 0,
  31768265235, 0, 40926265875, 45507564563, 0, 0, 0, 0, 23211909908,
  27256304148, 31768290068, 0, 0, 0, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 0, 41390737253, 43789879141, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 41391573078, 43789883478, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 43789878631, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2018091794, 0, 0, 2844082482, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2736866663
]⟩

private def group9_seed2 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903756788255, group9_pathWords2, 3, [1, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group9_pathWords2.checked 17903756788255 = true from checked_of_cells (cells := group9_pathCells2) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells3 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1228, some w299, some w10411, some w70, none, some w13, none, none,
  none, some w2, some w1227, some w298, some w10410, some w69, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w112, none, none, none, none, none, none, none, none, some w4, none, none,
  some w196, some w178, none, none, none, none, none, none, some w5, none, some w129, none,
  none, none, none, none, none, none, none, some w6, some w2617, some w888, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w139, some w1156, some w11325, some w7346, some w1818,
  some w80, some w41, none, none, some w17, some w51, some w1174, some w11324, some w7345, some w903, some w85, some w204,
  none, none, none, none, some w280, none, some w2599, none, some w16, some w92, none, none,
  none, none, some w73, some w406, some w956, none, none, none, none, none, none, none,
  none, some w87, some w21, none, some w1484, some w734, none, none, none, none, none, none,
  some w96, some w23, some w4608, some w5579, none, none, none, none, none, none, none, some w115,
  some w35, some w7413, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w12539, none, none, some w3519, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w351
]
private def group9_pathWords3 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371385279265, 444617827105, 508287361825, 581519909665, 0,
  728121033505, 0, 0, 0, 298089816850, 371385279250, 444617827090, 508287361810, 581519909650,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  508292641060, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249440615, 700386477415, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 23211885345, 27251024673, 31768265505, 36344994353,
  40926266145, 45507564577, 0, 0, 15729124674, 18630613554, 23211885330, 27251024658, 31768265490,
  36344994354, 40926266130, 45507564594, 0, 0, 0, 0, 23211885075, 0,
  31768265235, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27256303908, 31768290084, 0, 0, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 41391785829, 43774150501, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390590038, 43774154838, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774149991, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1985495826, 0, 0, 2844082962, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2735883623
]⟩

private def group9_seed3 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903756788279, group9_pathWords3, 3, [1, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group9_pathWords3.checked 17903756788279 = true from checked_of_cells (cells := group9_pathCells3) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells4 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1228, some w299, some w10411, some w70, some w38, some w616, none, none,
  none, some w2, some w1227, some w298, some w10410, some w69, none, some w615, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w112, none, none, none, none, none, none, none, none, some w4, none, none,
  some w196, some w1331, none, none, none, none, none, none, some w5, none, some w129, none,
  none, none, none, none, none, none, none, some w6, some w2617, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w139, some w14, some w11325, some w1995, some w1818,
  some w1980, some w283, none, none, some w17, some w51, some w15, some w11324, some w2119, some w903, some w1997, some w3689,
  none, none, none, none, some w280, none, some w2599, none, some w16, some w92, none, none,
  none, none, some w73, some w406, some w956, none, none, none, none, none, none, none,
  none, some w87, some w21, none, some w4170, some w7428, none, none, none, none, none, none,
  some w96, some w23, some w4608, some w192, none, none, none, none, none, none, none, some w115,
  some w170, some w619, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w2737, none, some w193, some w10085, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2113, some w351, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4553
]
private def group9_pathWords4 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371385279265, 444617827105, 508287361825, 581519909665, 662372242465,
  727013884705, 0, 0, 0, 298089816850, 371385279250, 444617827090, 508287361810, 581519909650,
  0, 727013884690, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  508292641060, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 726958049125, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249440615, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 23211909921, 27251024673, 31764087585, 36344994353,
  39819117345, 43896951841, 0, 0, 15729124674, 18630613554, 23211909906, 27251024658, 31764087570,
  36344994354, 39819117330, 45438367794, 0, 0, 0, 0, 23211885075, 0,
  31768265235, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27256303908, 31768290084, 0, 0, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 39763281765, 45435029349, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390590038, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1985250081,
  0, 2557891617, 2839905057, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2553431399, 2735883623,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2743559497
]⟩

private def group9_seed4 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903765176855, group9_pathWords4, 3, [0, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 34
  validPaths := (show group9_pathWords4.checked 17903765176855 = true from checked_of_cells (cells := group9_pathCells4) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells5 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, none, some w2038, some w70, none, some w11, none, none,
  some w26, some w2, some w285, none, some w2037, some w69, none, some w50, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, some w944, none,
  none, some w374, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w1102, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w1597, some w1249, some w1444, some w2892,
  some w79, some w41, none, none, some w1570, some w349, some w1616, some w1035, some w1465, some w2975, some w124, some w88,
  none, none, none, none, some w280, none, none, none, some w16, some w392, none, none,
  none, none, some w1687, some w82, some w1672, none, none, some w546, none, none, none, none,
  none, some w1816, some w86, none, some w564, some w8636, none, none, none, none, none, none,
  some w232, some w90, none, some w1770, none, none, none, none, none, none, none, some w268,
  some w113, some w10323, none, none, none, none, none, none, none, none, some w1576, some w1999,
  none, none, none, none, none, none, none, none, none, some w1525, none, none,
  none, none, none, none, none, none, none, none, none, some w8376, none, none,
  none, none, none, none, none, some w1993, none, none, none, none, none, none,
  none, none, none, some w3814
]
private def group9_pathWords5 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 0, 517095400225, 581519909665, 0,
  728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 0, 517095400210, 581519909650,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 509115310405, 0, 0, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662265157255, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 22708445985, 27793175105, 32367797025, 36059063073,
  40926265905, 45507564577, 0, 0, 15729054738, 18631729938, 22708445970, 27793174850, 32367797010,
  36059063058, 40926265650, 45507564562, 0, 0, 0, 0, 23211885075, 0,
  0, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23229772308,
  27793175060, 31819706900, 0, 0, 45507555860, 0, 0, 0, 0,
  0, 28078973253, 32373940549, 0, 40926126405, 45506306373, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 0, 43789883510, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 43789883495, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572328, 45434877560,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866633, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 613971505, 0, 0, 0, 0, 0,
  0, 0, 2839896865, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2839896850
]⟩

private def group9_seed5 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903773569567, group9_pathWords5, 3, [0, 1, 9]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group9_pathWords5.checked 17903773569567 = true from checked_of_cells (cells := group9_pathCells5) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells6 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, none, some w2038, some w70, none, some w13, none, none,
  none, some w2, none, none, some w2037, some w69, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w198, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w1156, some w448, some w1444, some w2892,
  some w80, some w1334, none, none, some w17, some w349, some w1174, none, some w1465, some w2975, some w85, some w1358,
  none, none, none, none, some w280, none, none, none, some w16, some w392, none, none,
  none, none, some w510, some w22, some w484, none, none, some w165, none, none, none, none,
  none, some w671, some w21, none, some w160, some w2084, none, none, none, none, none, none,
  some w96, some w23, none, some w918, none, none, none, none, none, none, none, some w115,
  some w35, some w5286, none, none, none, none, none, none, none, none, some w348, some w1999,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, some w8376, none, none,
  none, none, some w1499, some w250, none, none, none, none, none, none, none, none,
  some w6054, some w1021, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w6855
]
private def group9_pathWords6 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 0, 517095400225, 581519909665, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 517095400210, 581519909650,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23211885345, 27793175585, 32367797025, 36059063073,
  40926266145, 45506446113, 0, 0, 15729124674, 18631729938, 23211885330, 0, 32367797010,
  36059063058, 40926266130, 45506446098, 0, 0, 0, 0, 23211885075, 0,
  0, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27793174820, 31819706660, 0, 0, 45507555620, 0, 0, 0, 0,
  0, 28078969413, 32373936709, 0, 40926122565, 45506302533, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 43774154870, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774154855, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 45434877560,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 613971505, 0, 0, 0, 0, 2019902241,
  2271560481, 0, 0, 0, 0, 0, 0, 0, 0,
  2019902226, 2271560466, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2302808935
]⟩

private def group9_seed6 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903773569591, group9_pathWords6, 3, [0, 1, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group9_pathWords6.checked 17903773569591 = true from checked_of_cells (cells := group9_pathCells6) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells7 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, some w2038, some w70, none, some w11, none, none,
  some w26, some w2, some w136, none, some w2037, some w69, none, some w50, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, some w944, none,
  none, some w825, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w1102, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w2535, some w1249, some w320, some w2892,
  some w79, some w41, none, none, some w1570, some w349, some w2592, some w1035, some w328, some w2975, some w124, some w88,
  none, none, none, none, some w280, none, none, none, some w16, some w392, none, none,
  none, none, some w1687, some w82, some w1672, none, none, none, none, none, none, none,
  none, some w1816, some w86, some w2339, none, some w3172, none, none, none, none, none, none,
  some w1420, some w90, none, some w1770, none, none, none, none, none, none, none, some w1645,
  some w113, some w10323, none, none, none, none, none, none, none, none, some w1576, some w114,
  none, none, none, none, none, none, none, none, none, some w1525, none, none,
  none, none, none, none, none, none, none, none, none, some w6043, none, none,
  none, none, none, none, none, some w1918, none, none, none, none, none, none,
  none, none, none, some w4324
]
private def group9_pathWords7 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 517095400225, 581519909665, 0,
  728121033265, 0, 0, 251665994770, 298089816850, 362514326290, 0, 517095400210, 581519909650,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 509115310405, 0, 0, 700638136165, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662265157255, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 22658261793, 27793175105, 31764095777, 36059063073,
  40926265905, 45507564577, 0, 0, 15729054738, 18631729938, 22658261778, 27793174850, 31764095762,
  36059063058, 40926265650, 45507564562, 0, 0, 0, 0, 23211885075, 0,
  0, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23229772308,
  27793175060, 31819706900, 0, 0, 0, 0, 0, 0, 0,
  0, 28078973253, 32373940549, 36946711653, 0, 43776575333, 0, 0, 0,
  0, 0, 0, 32373940550, 36946711638, 0, 43789883510, 0, 0,
  0, 0, 0, 0, 0, 36946711655, 41391572327, 43789883495, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572328, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866633, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 610834993, 0, 0, 0, 0, 0,
  0, 0, 2844152865, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2844152850
]⟩

private def group9_seed7 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903773573663, group9_pathWords7, 3, [0, 1, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group9_pathWords7.checked 17903773573663 = true from checked_of_cells (cells := group9_pathCells7) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells8 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, some w2038, some w70, none, some w13, none, none,
  none, some w2, some w136, none, some w2037, some w69, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w198, none,
  none, some w178, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w1156, some w448, some w320, some w2892,
  some w80, some w1334, none, none, some w17, some w349, some w1174, none, some w328, some w2975, some w85, some w1358,
  none, none, none, none, some w280, none, none, none, some w16, some w392, none, none,
  none, none, some w510, some w22, some w484, none, none, none, none, none, none, none,
  none, some w671, some w21, some w871, none, some w1168, none, none, none, none, none, none,
  some w321, some w23, none, some w918, none, none, none, none, none, none, none, some w376,
  some w35, some w5286, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, some w6043, none, none,
  some w17325, none, none, none, none, some w11234, none, none, none, none, some w23744, none,
  none, none, none, some w11233, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w5504
]
private def group9_pathWords8 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 517095400225, 581519909665, 0,
  728121033505, 0, 0, 0, 298089816850, 362514326290, 0, 517095400210, 581519909650,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23211885345, 27793175585, 31764095777, 36059063073,
  40926266145, 45506446113, 0, 0, 15729124674, 18631729938, 23211885330, 0, 31764095762,
  36059063058, 40926266130, 45506446098, 0, 0, 0, 0, 23211885075, 0,
  0, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27793174820, 31819706660, 0, 0, 0, 0, 0, 0, 0,
  0, 28078969413, 32373936709, 36946650213, 0, 43793352549, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 0, 43774154870, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 43774154855, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 610834993, 0, 0, 1451836193, 0, 0,
  0, 0, 2844148513, 0, 0, 0, 0, 1451836178, 0,
  0, 0, 0, 2844148498, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2739504997
]⟩

private def group9_seed8 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903773573687, group9_pathWords8, 3, [0, 1, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group9_pathWords8.checked 17903773573687 = true from checked_of_cells (cells := group9_pathCells8) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells9 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, some w2038, some w70, none, some w11, none, none,
  none, some w2, some w136, none, some w2037, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w198, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w1597, none, some w1444, some w2892,
  some w79, some w41, none, none, some w17, some w349, some w1616, none, some w1465, some w2975, none, none,
  none, none, none, none, some w280, none, none, none, some w16, some w392, none, none,
  none, none, some w510, some w22, some w484, none, none, some w165, none, none, none, none,
  none, some w671, some w21, some w871, some w160, some w2084, none, none, none, none, none, none,
  some w321, some w23, none, some w918, none, none, none, none, none, none, none, some w376,
  some w35, some w5286, none, none, none, none, none, none, none, none, some w348, some w1999,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, some w8376, none, none,
  some w23688, none, some w12550, none, none, none, none, none, none, none, some w23687, none,
  some w24130, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w3377
]
private def group9_pathWords9 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 517095400225, 581519909665, 0,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 517095400210, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 22708445985, 0, 32367797025, 36059063073,
  40926265905, 45507564577, 0, 0, 15729124674, 18631729938, 22708445970, 0, 32367797010,
  36059063058, 0, 0, 0, 0, 0, 0, 23211885075, 0,
  0, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27793174820, 31819706660, 0, 0, 45507555620, 0, 0, 0, 0,
  0, 28078969413, 32373936709, 36946650213, 40926122565, 45506302533, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 0, 43774154870, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 43774154855, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 45434877560,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 613971505, 0, 0, 1419272993, 0, 2022990625,
  0, 0, 0, 0, 0, 0, 0, 1419272978, 0,
  2022990610, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2019758661
]⟩

private def group9_seed9 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903773577751, group9_pathWords9, 3, [0, 1, 4, 6]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group9_pathWords9.checked 17903773577751 = true from checked_of_cells (cells := group9_pathCells9) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells10 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1228, none, some w2038, some w70, none, some w11, none, none,
  none, some w2, some w1227, none, some w2037, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w198, none,
  some w196, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w1597, some w2147, some w1444, some w2892,
  some w4615, some w1750, none, none, some w17, some w349, some w1616, some w2146, some w1465, some w2975, none, some w1749,
  none, none, none, none, some w280, none, none, none, some w16, some w392, none, none,
  none, none, some w510, some w22, some w484, none, none, some w165, none, none, none, none,
  none, some w671, some w21, none, some w160, some w2084, none, none, none, none, none, none,
  some w96, some w23, some w882, some w918, none, none, none, none, none, none, none, some w115,
  some w35, some w1796, none, none, none, none, none, none, none, none, some w348, some w1999,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, some w8376, none, none,
  some w3952, none, some w3955, none, none, none, none, none, none, none, some w6045, none,
  some w8404, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w3377
]
private def group9_pathWords10 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371385279265, 0, 517095400225, 581519909665, 0,
  728121033265, 0, 0, 0, 298089816850, 371385279250, 0, 517095400210, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 662249441125, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 22708445985, 27787895585, 32367797025, 36059063073,
  41396175905, 45504357153, 0, 0, 15729124674, 18631729938, 22708445970, 27787895570, 32367797010,
  36059063058, 0, 45504357138, 0, 0, 0, 0, 23211885075, 0,
  0, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27793174820, 31819706660, 0, 0, 45507555620, 0, 0, 0, 0,
  0, 28078969413, 32373936709, 0, 40926122565, 45506302533, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390590070, 43774154870, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 45504140135, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 45434877560,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 613971505, 0, 0, 1418158881, 0, 2017813281,
  0, 0, 0, 0, 0, 0, 0, 1418158866, 0,
  2017813266, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2019758661
]⟩

private def group9_seed10 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903790346775, group9_pathWords10, 3, [0, 1, 4, 6]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group9_pathWords10.checked 17903790346775 = true from checked_of_cells (cells := group9_pathCells10) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells11 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1228, none, some w2038, some w70, none, some w11, none, none,
  none, some w2, some w1227, none, some w2037, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w198, none,
  some w196, some w178, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w18212, some w2147, some w320, some w2892,
  some w79, some w41, none, none, some w17, some w349, some w18211, some w2146, some w328, some w2975, none, none,
  none, none, none, none, some w280, none, none, none, some w16, some w392, none, none,
  none, none, some w510, some w22, some w484, none, none, none, none, none, none, none,
  none, some w671, some w21, some w871, some w1484, some w734, none, none, none, none, none, none,
  some w321, some w23, some w882, some w918, none, none, none, none, none, none, none, some w376,
  some w35, some w5286, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w5206, none, none, none, none, some w1918, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w6419
]
private def group9_pathWords11 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371385279265, 0, 517095400225, 581519909665, 0,
  728121033265, 0, 0, 0, 298089816850, 371385279250, 0, 517095400210, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 662249441125, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23224492833, 27787895585, 31764095777, 36059063073,
  40926265905, 45507564577, 0, 0, 15729124674, 18631729938, 23224492818, 27787895570, 31764095762,
  36059063058, 0, 0, 0, 0, 0, 0, 23211885075, 0,
  0, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27793174820, 31819706660, 0, 0, 0, 0, 0, 0, 0,
  0, 28078969413, 32373936709, 36946650213, 41391785829, 43774150501, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 41390590070, 43774154870, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 43774154855, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1447666465, 0, 0,
  0, 0, 2844152865, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2737080165
]⟩

private def group9_seed11 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903790350871, group9_pathWords11, 3, [0, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group9_pathWords11.checked 17903790350871 = true from checked_of_cells (cells := group9_pathCells11) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells12 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, some w59, some w70, none, some w542, none, none,
  none, some w2, none, none, none, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w67, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w1665, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w2877, some w4136, some w2804, some w1597, some w3154, some w1444, some w188,
  some w1448, some w141, none, none, some w17, some w2879, some w1616, some w3271, some w1465, some w903, none, some w142,
  none, none, none, some w134, some w280, none, none, some w1574, some w16, some w92, none, none,
  none, none, some w73, some w22, some w1643, some w1996, some w162, some w165, none, none, none, none,
  none, some w3394, some w21, some w1872, some w160, some w475, none, none, none, none, none, none,
  some w3835, some w23, none, some w3414, none, none, none, none, none, none, none, some w3667,
  some w35, some w3415, none, none, none, none, none, none, none, none, some w4169, some w1999,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w3262, none, some w1993, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2961
]
private def group9_pathWords12 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 517983327265, 581519909665, 0,
  728120906785, 0, 0, 0, 298089816850, 0, 0, 0, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726958036600, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9823544625, 14335644705, 19737760545, 22708445985, 27792790305, 32367797025, 36946990113,
  40926139425, 45507564321, 0, 0, 15729124674, 19737760530, 22708445970, 27792790290, 32367797010,
  36344994354, 0, 45507564306, 0, 0, 0, 18630611475, 23211885075, 0,
  0, 36344992275, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32365426260, 36344932644, 40926261540, 45507555620, 0, 0, 0, 0,
  0, 27792777525, 32373936709, 36343288389, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32367579990, 36946650198, 0, 43843229814, 0, 0,
  0, 0, 0, 0, 0, 36844942695, 41390589287, 45434877287, 0,
  0, 0, 0, 0, 0, 0, 0, 39763269240, 45434877560,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2303025953, 0, 2839896865, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2837526136
]⟩

private def group9_seed12 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17904243331863, group9_pathWords12, 3, [0, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group9_pathWords12.checked 17904243331863 = true from checked_of_cells (cells := group9_pathCells12) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells13 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, none, some w70, none, some w11, none, none,
  none, some w2, some w136, none, none, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, none, none, some w135, none, none, none, none, none, some w4, some w1244, some w931,
  none, some w1680, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w1278, none, none,
  none, none, none, none, none, none, some w8, some w1381, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w617, some w599, some w340, some w14, none, some w320, some w3536,
  some w79, some w41, none, none, some w17, some w359, some w15, none, some w328, some w3535, none, none,
  none, none, none, some w134, some w280, none, some w3279, some w1574, some w16, some w445, none, none,
  none, none, some w73, some w22, some w582, some w266, none, some w474, none, none, none, none,
  none, some w87, some w21, some w2813, none, some w3069, none, none, none, none, none, none,
  some w321, some w23, none, some w918, none, none, none, none, none, none, none, some w376,
  some w35, some w2346, none, none, none, none, none, none, none, none, some w509, some w13167,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1139, some w631, none, some w1896, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1230, none, some w14754, none, none, none, none, none, none,
  none, none, none, some w2589
]
private def group9_pathWords13 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 0, 581519909665, 0,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 0, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 517982987845, 581466040645, 0, 700391650885, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700388297095, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700391380600, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 15729124385, 18916942625, 23211909921, 0, 31764095777, 36344275745,
  40926265905, 45507564577, 0, 0, 15729124674, 18916942610, 23211909906, 0, 31764095762,
  36344275730, 0, 0, 0, 0, 0, 18630611475, 23211885075, 0,
  32367796755, 36344992275, 40926265875, 45507559955, 0, 0, 0, 0, 23211909924,
  27793174820, 32373941844, 36946650708, 0, 43798525524, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650693, 0, 43798525509, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 0, 43774154870, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 43774461287, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 43774461560,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2023371333, 2309165637, 0, 2844222021, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309165671, 0, 2735903847,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2735883896
]⟩

private def group9_seed13 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17904243337751, group9_pathWords13, 3, [4, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group9_pathWords13.checked 17904243337751 = true from checked_of_cells (cells := group9_pathCells13) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells14 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, none, none, some w70, none, some w13, none, none,
  none, some w2, none, none, none, some w69, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w135, none, none, none, none, none, some w4, none, none,
  none, some w178, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w1804, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w1596, some w2072, some w2117, some w1156, some w1790, some w320, some w1765,
  some w80, some w1772, none, none, some w17, some w51, some w1174, some w1762, some w328, some w1743, some w85, some w1748,
  none, none, none, some w134, some w280, none, none, some w1574, some w16, some w92, none, none,
  none, none, some w73, some w22, none, some w2294, none, some w2083, none, none, none, none,
  none, some w87, some w21, some w2391, none, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w523, none, none, none, none, none, none, none, some w115,
  some w35, some w2549, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, some w23370, none, none,
  none, none, none, some w250, none, some w2532, none, none, none, none, none, none,
  none, some w1021, none, some w25570, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w6427
]
private def group9_pathWords14 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 0, 0, 581519909665, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 581519909650,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726406551160, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11147826225, 14049315105, 18630289697, 23211885345, 27189080865, 31764095777, 36848431905,
  40926266145, 45438366497, 0, 0, 15729124674, 18630613554, 23211885330, 27189080850, 31764095762,
  36848431890, 40926266130, 45438366482, 0, 0, 0, 18630611475, 23211885075, 0,
  0, 36344992275, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36810487380, 0, 45400421972, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36844943205, 0, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 45400409447, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 692414257, 0, 0, 0, 0, 0,
  2271560481, 0, 2844210209, 0, 0, 0, 0, 0, 0,
  0, 2271560466, 0, 2839897906, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2839679864
]⟩

private def group9_seed14 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17904243458615, group9_pathWords14, 3, [0, 1, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 41
  validPaths := (show group9_pathWords14.checked 17904243458615 = true from checked_of_cells (cells := group9_pathCells14) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells15 : List (Option (WordWitness 10)) := [
  none, some w658, some w1, some w3, some w1207, some w84, none, some w70, none, some w11, none, none,
  none, some w2, none, some w83, none, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, none, none, some w135, none, none, none, none, none, some w4, none, some w252,
  none, some w1458, none, none, none, none, none, none, some w5, none, none, some w1254,
  none, none, none, none, none, none, none, some w186, none, some w1278, none, none,
  none, none, none, none, none, none, some w429, some w1381, none, none, none, none,
  none, none, none, none, none, some w530, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w291, some w2745, some w3149, some w320, some w2541,
  some w79, some w41, none, none, some w17, some w51, some w2744, some w692, some w328, some w903, none, none,
  none, none, none, some w134, some w280, some w1311, some w3279, some w1574, some w16, some w92, none, none,
  none, none, some w73, some w22, some w582, some w266, none, some w474, none, none, none, none,
  none, some w87, some w21, some w4358, some w3679, some w2217, none, none, none, none, none, none,
  some w96, some w18595, none, some w2082, none, none, none, none, none, none, none, some w2502,
  some w2024, some w2346, none, none, none, none, none, none, none, none, some w2546, some w1769,
  none, none, none, none, none, none, none, none, none, some w2300, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w3645, none, none, some w4969, none, some w3818, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w631, none, some w1896, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w11189
]
private def group9_pathWords15 : PathTable 10 := ⟨#[
  0, 164625947185, 251665994785, 298089816865, 369979071025, 434991899425, 0, 581519909665, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 434991899410, 0, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 591146411845, 0, 700388444485, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 700391650390, 0, 0, 0,
  0, 0, 0, 0, 591146411335, 0, 700388297095, 0, 0,
  0, 0, 0, 0, 0, 0, 662249559160, 700391380600, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700388296585,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611505, 23207715617, 27186991665, 31764095777, 36344992305,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23207715602, 27186993714, 31764095762,
  36344994354, 0, 0, 0, 0, 0, 18630611475, 23211885075, 27186991635,
  32367796755, 36344992275, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32373941844, 36946650708, 0, 43798525524, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946732869, 41390597957, 43774478149, 0, 0, 0,
  0, 0, 0, 32373941334, 36316000550, 0, 43798525014, 0, 0,
  0, 0, 0, 0, 0, 36946732359, 41390597447, 43774461287, 0,
  0, 0, 0, 0, 0, 0, 0, 41391903864, 43774268536,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43795171209, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450742817, 0, 0,
  2269750049, 0, 2844213809, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309165637, 0, 2844222021, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737198200
]⟩

private def group9_seed15 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17904243591703, group9_pathWords15, 3, [0, 4, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group9_pathWords15.checked 17904243591703 = true from checked_of_cells (cells := group9_pathCells15) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells16 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, none, some w70, none, some w11, none, none,
  none, some w2, none, none, none, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, none, none, some w135, none, none, none, none, none, some w4, none, none,
  none, some w178, none, none, none, none, none, none, some w5, some w185, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w1381, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w14, some w1790, some w320, some w1765,
  some w418, some w1772, none, none, some w17, some w273, some w15, some w1762, some w328, some w1743, none, some w1748,
  none, none, none, some w134, some w280, some w2595, none, some w1574, some w16, some w333, none, none,
  none, none, some w432, some w22, none, some w2294, none, some w2083, none, none, none, none,
  none, some w87, some w21, some w2391, none, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w523, none, none, none, none, none, none, none, some w286,
  some w35, some w2346, none, none, none, none, none, none, none, none, some w355, some w11565,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w3510, some w472, none, none, none, some w642,
  none, none, none, none, none, some w12520, none, none, none, some w1539, none, none,
  none, none, none, none, none, none, none, some w11180
]
private def group9_pathWords16 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 0, 581519909665, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700391380600, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23211909921, 27189080865, 31764095777, 36848431905,
  41397146657, 45438366497, 0, 0, 15729124674, 18648507154, 23211909906, 27189080850, 31764095762,
  36848431890, 0, 45438366482, 0, 0, 0, 18630611475, 23211885075, 27238416915,
  0, 36344992275, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 0, 36810487380, 0, 45400421972, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36844943205, 0, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 43774461287, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774461304,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1468637988, 1737073444, 0, 0, 0, 2844209444, 0, 0, 0,
  0, 0, 1731891781, 0, 0, 0, 2844209733, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2735903830
]⟩

private def group9_seed16 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17904243982871, group9_pathWords16, 3, [3, 4, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group9_pathWords16.checked 17904243982871 = true from checked_of_cells (cells := group9_pathCells16) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells17 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w84, none, some w70, none, some w11, none, none,
  none, some w2, none, some w83, none, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, none, none, some w135, none, none, none, none, none, some w4, none, some w127,
  none, some w178, none, none, none, none, none, none, some w5, some w1560, none, some w1254,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w1381, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w2745, some w2972, some w320, some w2810,
  some w79, some w41, none, none, some w17, some w273, some w2744, some w2971, some w328, some w2752, none, none,
  none, none, none, some w134, some w280, some w2595, none, some w1574, some w16, some w333, none, none,
  none, none, some w432, some w22, none, none, none, some w474, none, none, none, none,
  none, some w87, some w21, some w1066, some w896, some w2217, none, none, none, none, none, none,
  some w96, some w23, some w5567, some w2082, none, none, none, none, none, none, none, some w286,
  some w35, some w2346, none, none, none, none, none, none, none, none, some w355, some w11565,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1917, none, some w4969, none, some w1671, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1140, none, some w11180, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w11182
]
private def group9_pathWords17 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434991899425, 0, 581519909665, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 434991899410, 0, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403670, 0, 700391650390, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700391380600, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23207715617, 27737563937, 31764095777, 36327498529,
  40926265905, 45507564577, 0, 0, 15729124674, 18648507154, 23207715602, 27737563922, 31764095762,
  36327498514, 0, 0, 0, 0, 0, 18630611475, 23211885075, 27238416915,
  0, 36344992275, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 0, 0, 0, 43798525524, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946724709, 41390589797, 43774478149, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390589782, 43798525014, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 43774461287, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774461304,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1699324705, 0,
  2269750049, 0, 2844218401, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309170262, 0, 2735903830, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2735903864
]⟩

private def group9_seed17 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17904244113943, group9_pathWords17, 3, [0, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group9_pathWords17.checked 17904244113943 = true from checked_of_cells (cells := group9_pathCells17) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells18 : List (Option (WordWitness 10)) := [
  none, some w597, some w1, some w3, some w1799, none, some w7459, some w70, none, some w11, none, none,
  none, some w2, none, none, none, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, none, some w62, some w135, none, none, none, none, none, some w4, none, some w931,
  none, some w1458, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w1279, none, none,
  none, none, none, none, none, none, some w8, some w1381, none, none, none, none,
  none, none, none, none, none, some w306, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w291, some w14, some w7328, some w320, some w2541,
  some w79, some w41, none, none, some w17, some w51, some w15, none, some w328, some w903, none, none,
  none, none, none, some w134, some w280, none, some w3279, some w1574, some w16, some w92, none, none,
  none, none, some w73, some w22, some w582, some w266, some w584, some w326, none, none, none, none,
  none, some w87, some w21, some w6929, some w282, some w7976, none, none, none, none, none, none,
  some w96, some w23, none, some w4009, none, none, none, none, none, none, none, some w115,
  some w35, some w2346, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w2301, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w11110, some w5777, none, some w7295, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1230, none, some w351, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group9_pathWords18 : PathTable 10 := ⟨#[
  0, 173783947825, 251665994785, 298089816865, 371382852145, 0, 516039154225, 581519909665, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 662249698900, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 581466040645, 0, 700388444485, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700390655335, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700391380600, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700390532425,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611505, 23211909921, 27785468465, 31764095777, 36344992305,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 31764095762,
  36344994354, 0, 0, 0, 0, 0, 18630611475, 23211885075, 0,
  32367796755, 36344992275, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32373941844, 36946650708, 41392043604, 43774408276, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36341786949, 41390606181, 43795319109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 43774415958, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774461287, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43797407049, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2022987297,
  2271562017, 0, 2839896625, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309165671, 0, 2735883623,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group9_seed18 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17904247523863, group9_pathWords18, 3, [0, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group9_pathWords18.checked 17904247523863 = true from checked_of_cells (cells := group9_pathCells18) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells19 : List (Option (WordWitness 10)) := [
  none, some w597, some w1, some w3, some w6189, none, some w59, some w70, none, some w11, none, none,
  none, some w2, none, none, none, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, some w62, some w135, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w1279, none, none,
  none, none, none, none, none, none, some w8, some w1381, none, none, none, none,
  none, none, none, none, none, some w306, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w14946, some w1597, some w7328, some w1444, some w188,
  some w79, some w41, none, none, some w17, some w51, some w1616, none, some w1465, some w903, none, none,
  none, none, none, some w134, some w280, none, some w2289, some w1574, some w16, some w92, none, none,
  none, none, some w73, some w22, some w1643, none, some w584, some w165, none, none, none, none,
  none, some w87, some w21, some w1872, some w160, some w475, none, none, none, none, none, none,
  some w96, some w23, none, some w4009, none, none, none, none, none, none, none, some w115,
  some w35, some w2346, none, none, none, none, none, none, none, none, some w140, some w11604,
  none, none, none, none, none, none, none, none, none, some w2301, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w17408, some w3262, none, some w1993, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w6855, none, some w6426, none, none, none, none, none, none,
  none, none, none, some w12712
]
private def group9_pathWords19 : PathTable 10 := ⟨#[
  0, 173783947825, 251665994785, 298089816865, 363364513825, 0, 517983327265, 581519909665, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 662249698900, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700390655335, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700391380600, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700390532425,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 19767130145, 22708445985, 27785468465, 32367797025, 36946990113,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 22708445970, 0, 32367797010,
  36344994354, 0, 0, 0, 0, 0, 18630611475, 23211885075, 0,
  31764087315, 36344992275, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32365426260, 0, 41392043604, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36343288389, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 43774415958, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774461287, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 45438349608,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43797407049, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1983550497,
  2303025953, 0, 2839896865, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2302808935, 0, 2839679847,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2839896872
]⟩

private def group9_seed19 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17904247525911, group9_pathWords19, 3, [0, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group9_pathWords19.checked 17904247525911 = true from checked_of_cells (cells := group9_pathCells19) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells20 : List (Option (WordWitness 10)) := [
  none, some w597, some w1, some w3, some w1799, some w84, some w143, some w70, none, some w11, none, none,
  none, some w2, none, some w83, none, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, some w62, some w135, none, none, none, none, none, some w4, none, some w127,
  none, some w6222, none, none, none, none, none, none, some w5, none, some w260, some w1254,
  none, none, none, none, none, none, none, some w6, none, some w1279, none, none,
  none, none, none, none, none, none, some w8, some w1381, none, none, none, none,
  none, none, none, none, none, some w306, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w291, some w2745, some w3149, some w320, some w2541,
  some w79, some w41, none, none, some w17, some w51, some w2744, some w692, some w328, some w903, none, none,
  none, none, none, some w134, some w280, some w1311, some w2289, some w1574, some w16, some w92, none, none,
  none, none, some w73, some w22, none, none, some w584, some w326, none, none, none, none,
  none, some w87, some w21, some w1066, some w1922, some w2217, none, none, none, none, none, none,
  some w96, some w23, some w3288, some w3411, none, none, none, none, none, none, none, some w115,
  some w35, some w2346, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w2301, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w9996, some w4969, none, some w3818, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w4753, none, some w17768, none, none, none, none, none, none,
  none, none, none, some w11182
]
private def group9_pathWords20 : PathTable 10 := ⟨#[
  0, 173783947825, 251665994785, 298089816865, 371382852145, 434991899425, 508218087985, 581519909665, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 434991899410, 0, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 662249698900, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 700390655845, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249698390, 700391650390, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700390655335, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700391380600, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700390532425,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611505, 23207715617, 27186991665, 31764095777, 36344992305,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23207715602, 27186993714, 31764095762,
  36344994354, 0, 0, 0, 0, 0, 18630611475, 23211885075, 27186991635,
  31764087315, 36344992275, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 41392043604, 43774408276, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946724709, 41390606149, 43774478149, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41392043094, 43774407766, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774461287, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43797407049, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1985255457,
  2269750049, 0, 2844213809, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309165639, 0, 2735900999,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2735903864
]⟩

private def group9_seed20 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17904247783959, group9_pathWords20, 3, [0, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group9_pathWords20.checked 17904247783959 = true from checked_of_cells (cells := group9_pathCells20) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells21 : List (Option (WordWitness 10)) := [
  none, some w597, some w1, some w3, some w1799, some w15554, some w143, some w70, none, some w11, none, none,
  none, some w2, none, none, none, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, none, some w62, some w135, none, none, none, none, none, some w4, none, none,
  none, some w178, none, none, none, none, none, none, some w5, some w185, none, some w2230,
  none, none, none, none, none, none, none, some w6, none, some w1279, none, none,
  none, none, none, none, none, none, some w8, some w1381, none, none, none, none,
  none, none, none, none, none, some w306, none, none, none, none, none, none,
  none, none, none, none, none, some w10105, some w414, some w274, some w14, some w2972, some w320, some w2810,
  some w79, some w41, none, none, some w17, some w273, some w15, some w2971, some w328, some w2752, none, none,
  none, none, none, some w134, some w280, some w2595, some w2289, some w1574, some w16, some w333, none, none,
  none, none, some w432, some w22, none, none, some w584, some w326, none, none, none, none,
  none, some w87, some w21, none, some w282, some w588, none, none, none, none, none, none,
  some w96, some w23, some w2025, some w4009, none, none, none, none, none, none, none, some w286,
  some w35, some w10316, none, none, none, none, none, none, none, none, some w355, some w11565,
  none, none, none, none, none, none, none, none, none, some w2301, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w11098, some w5777, none, some w1671, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w5216, none, some w25045, none, none, none, none, none, none,
  none, none, none, some w2018
]
private def group9_pathWords21 : PathTable 10 := ⟨#[
  0, 173783947825, 251665994785, 298089816865, 371382852145, 435807361585, 508218087985, 581519909665, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 662249698900, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 0, 700386477910, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700390655335, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700391380600, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700390532425,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10860403249, 15729120289, 18648507169, 23211909921, 27737563937, 31764095777, 36327498529,
  40926265905, 45507564577, 0, 0, 15729124674, 18648507154, 23211909906, 27737563922, 31764095762,
  36327498514, 0, 0, 0, 0, 0, 18630611475, 23211885075, 27238416915,
  31764087315, 36344992275, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 0, 0, 41392043604, 43774408276, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 41390606181, 43774478181, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390606166, 43774415958, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 43774415959, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774461304,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43797407049, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1967760161,
  2271562017, 0, 2844218401, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309170263, 0, 2735903831,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2735883640
]⟩

private def group9_seed21 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17904248046103, group9_pathWords21, 3, [0, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group9_pathWords21.checked 17904248046103 = true from checked_of_cells (cells := group9_pathCells21) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells22 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1027, none, some w8034, some w70, some w38, some w616, none, none,
  none, some w2, none, none, none, some w69, none, some w615, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, none, none, some w907, none, none, none, none, none, some w4, none, some w931,
  none, some w1458, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w1381, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w6436, some w6437, some w26301, some w14, some w5534, some w1995, some w27554,
  some w1980, some w283, none, none, some w17, some w51, some w15, none, some w2119, some w903, some w1997, some w3689,
  none, none, none, some w134, some w280, none, some w3279, some w1574, some w16, some w92, none, none,
  none, none, some w73, some w22, some w582, some w266, some w1849, some w2220, none, none, none, none,
  none, some w87, some w21, some w6929, some w1577, some w29367, none, none, none, none, none, none,
  some w96, some w23, none, some w192, none, none, none, none, none, none, none, some w115,
  some w170, some w619, none, none, none, none, none, none, none, none, some w140, some w19245,
  none, none, none, none, none, none, none, none, none, some w1183, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w5777, none, some w7295, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w17899
]
private def group9_pathWords22 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371384292385, 0, 516378875425, 581519909665, 662372242465,
  727013884705, 0, 0, 0, 298089816850, 0, 0, 0, 581519909650,
  0, 727013884690, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 0, 726406821460, 0, 0, 0, 0, 0,
  444690797125, 0, 581466040645, 0, 700388444485, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700391380600, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11078629425, 15156463905, 19767260705, 23211909921, 27786908705, 31764087585, 35342538273,
  39819117345, 43896951841, 0, 0, 15729124674, 18630613554, 23211909906, 0, 31764087570,
  36344994354, 39819117330, 45438367794, 0, 0, 0, 18630611475, 23211885075, 0,
  32367796755, 36344992275, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32373941844, 36946650708, 39212054100, 45503030868, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36341786949, 41398264389, 43896940869, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 45438345528,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43896951849, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2271562017, 0, 2839896625, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2839896632
]⟩

private def group9_seed22 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17904251718167, group9_pathWords22, 3, [0, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group9_pathWords22.checked 17904251718167 = true from checked_of_cells (cells := group9_pathCells22) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells23 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1027, none, some w59, some w70, some w38, some w616, none, none,
  none, some w2, none, none, none, some w69, none, some w615, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w907, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w1381, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w6436, some w6437, some w291, some w1597, some w5534, some w1444, some w188,
  some w1980, some w1404, none, none, some w17, some w51, some w1616, none, some w1465, some w903, some w1997, some w3689,
  none, none, none, some w134, some w280, none, none, some w1574, some w16, some w92, none, none,
  none, none, some w73, some w22, some w1643, none, some w1849, some w165, none, none, none, none,
  none, some w87, some w21, some w1872, some w160, some w475, none, none, none, none, none, none,
  some w96, some w23, none, some w192, none, none, none, none, none, none, none, some w115,
  some w170, some w619, none, none, none, none, none, none, none, none, some w140, some w1999,
  none, none, none, none, none, none, none, none, none, some w1183, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w3262, none, some w1993, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w11211
]
private def group9_pathWords23 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371384292385, 0, 517983327265, 581519909665, 662372242465,
  727013884705, 0, 0, 0, 298089816850, 0, 0, 0, 581519909650,
  0, 727013884690, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 726406821460, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700391380600, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11078629425, 15156463905, 18630611505, 22708445985, 27786908705, 32367797025, 36946990113,
  39819117345, 45503370273, 0, 0, 15729124674, 18630613554, 22708445970, 0, 32367797010,
  36344994354, 39819117330, 45438367794, 0, 0, 0, 18630611475, 23211885075, 0,
  0, 36344992275, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32365426260, 0, 39212054100, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36343288389, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 45434877560,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43896951849, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2303025953, 0, 2839896865, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2837730872
]⟩

private def group9_seed23 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17904251720215, group9_pathWords23, 3, [0, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group9_pathWords23.checked 17904251720215 = true from checked_of_cells (cells := group9_pathCells23) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells24 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1027, none, none, some w70, some w38, some w616, none, none,
  none, some w2, none, none, none, some w69, none, some w615, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w907, none, none, none, none, none, some w4, none, none,
  none, some w1331, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w1381, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w6436, some w6437, some w5519, some w14, some w1790, some w1995, some w1765,
  some w1980, some w1772, none, none, some w17, some w51, some w15, some w1762, some w2119, some w1743, some w1997, some w1748,
  none, none, none, some w134, some w280, none, none, some w1574, some w16, some w92, none, none,
  none, none, some w73, some w22, none, some w2294, some w1849, some w2083, none, none, none, none,
  none, some w87, some w21, some w2391, some w4170, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w192, none, none, none, none, none, none, none, some w115,
  some w170, some w619, none, none, none, none, none, none, none, none, some w140, some w5297,
  none, none, none, none, none, none, none, none, none, some w1183, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w5214, none, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w14817
]
private def group9_pathWords24 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371384292385, 0, 0, 581519909665, 662372242465,
  727013884705, 0, 0, 0, 298089816850, 0, 0, 0, 581519909650,
  0, 727013884690, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 726406821460, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 726958049125, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700391380600, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11078629425, 15156463905, 18630281505, 23211909921, 27189080865, 31764087585, 36848431905,
  39819117345, 45438366497, 0, 0, 15729124674, 18630613554, 23211909906, 27189080850, 31764087570,
  36848431890, 39819117330, 45438366482, 0, 0, 0, 18630611475, 23211885075, 0,
  0, 36344992275, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36810487380, 39212054100, 45400421972, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36844943205, 39763281765, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 45403694904,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43896951849, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2205570081, 0, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2839897912
]⟩

private def group9_seed24 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17904251847191, group9_pathWords24, 3, [0, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group9_pathWords24.checked 17904251847191 = true from checked_of_cells (cells := group9_pathCells24) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells25 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1027, some w84, none, some w70, some w38, some w616, none, none,
  none, some w2, none, some w83, none, some w69, none, some w615, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w907, none, none, none, none, none, some w4, none, some w127,
  none, some w568, none, none, none, none, none, none, some w5, none, none, some w6226,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w1381, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w6436, some w6437, some w291, some w7315, some w5534, some w1995, some w2541,
  some w1980, some w283, none, none, some w17, some w51, some w7314, some w692, some w2119, some w903, some w1997, some w3689,
  none, none, none, some w134, some w280, some w1311, none, some w1574, some w16, some w92, none, none,
  none, none, some w73, some w22, none, none, some w1849, some w2900, none, none, none, none,
  none, some w87, some w21, some w1066, some w2392, some w7425, none, none, none, none, none, none,
  some w96, some w23, some w7934, some w192, none, none, none, none, none, none, none, some w115,
  some w170, some w619, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w1183, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w4969, none, some w8452, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w11182
]
private def group9_pathWords25 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371384292385, 434991899425, 0, 581519909665, 662372242465,
  727013884705, 0, 0, 0, 298089816850, 0, 434991899410, 0, 581519909650,
  0, 727013884690, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 726406821460, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 728048486245, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 726406820950, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700391380600, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11078629425, 15156463905, 18630611505, 23207707425, 27786908705, 31764087585, 36344992305,
  39819117345, 43896951841, 0, 0, 15729124674, 18630613554, 23207707410, 27186993714, 31764087570,
  36344994354, 39819117330, 45438367794, 0, 0, 0, 18630611475, 23211885075, 27186991635,
  0, 36344992275, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 39212054100, 45402846804, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946724709, 40853718885, 45400426309, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 39212053590, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43896951849, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2269750049, 0, 2840036129, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2735903864
]⟩

private def group9_seed25 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17904251978263, group9_pathWords25, 3, [0, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group9_pathWords25.checked 17904251978263 = true from checked_of_cells (cells := group9_pathCells25) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells26 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, some w1228, none, some w132, some w70, none, some w13, none, none,
  some w26, some w2, some w1227, none, some w131, some w69, none, some w12, none, none, none, none,
  some w2687, none, none, some w279, none, some w56, none, none, none, none, some w27, none,
  none, none, none, some w135, none, none, none, none, none, some w31, none, none,
  some w650, some w4866, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w1679, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w1596, some w2072, some w291, some w1156, some w2147, some w320, some w2541,
  some w80, some w449, none, none, some w950, some w51, some w1174, some w2146, some w328, some w903, some w85, some w88,
  none, none, none, some w134, some w12823, some w5535, some w1742, some w1574, some w123, some w93, none, none,
  none, none, some w787, some w82, none, none, none, some w474, none, none, none, none,
  none, some w992, some w86, none, some w9333, some w1542, none, none, none, none, none, none,
  some w1022, some w90, some w1873, some w3412, none, none, none, none, none, none, none, some w904,
  some w113, some w838, none, none, none, none, none, none, none, none, some w1002, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w11108, some w250, none, some w2664, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w4118, none, some w936, none, none, none, none, none, none,
  none, none, none, some w1141
]
private def group9_pathWords26 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 371385279265, 0, 508224447265, 581519909665, 0,
  728121033505, 0, 0, 251665994770, 298089816850, 371385279250, 0, 508224447250, 581519909650,
  0, 728121033490, 0, 0, 0, 0, 371384723875, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 662265169765, 726438020965, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700391638375, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11147826225, 14049315105, 18630611505, 23211885345, 27787895585, 31764095777, 36344992305,
  40926266145, 45507564593, 0, 0, 13226113170, 18630613554, 23211885330, 27787895570, 31764095762,
  36344994354, 40926266130, 45507564562, 0, 0, 0, 18630611475, 23211577875, 27787340195,
  31764025875, 36344992275, 40926265635, 45507564563, 0, 0, 0, 0, 23211877140,
  27793175060, 0, 0, 0, 43798525524, 0, 0, 0, 0,
  0, 27792650565, 32373940549, 0, 39243253605, 43789879141, 0, 0, 0,
  0, 0, 0, 32365548630, 36946711638, 41391573110, 43774477398, 0, 0,
  0, 0, 0, 0, 0, 36812440935, 41391572327, 45402375527, 0,
  0, 0, 0, 0, 0, 0, 0, 39243241080, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2018091809,
  2271560481, 0, 2844222785, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2300659047, 0, 2736866663,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2736019064
]⟩

private def group9_seed26 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17904260104751, group9_pathWords26, 3, [0, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 37
  validPaths := (show group9_pathWords26.checked 17904260104751 = true from checked_of_cells (cells := group9_pathCells26) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells27 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1228, none, some w132, some w70, none, some w13, none, none,
  none, some w2, some w1227, none, some w131, some w69, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w135, none, none, none, none, none, some w4, none, none,
  some w196, some w13477, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w1679, none, none,
  none, none, none, none, none, none, some w8, some w1804, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w1596, some w2072, some w291, some w1156, some w2147, some w320, some w2541,
  some w80, some w41, none, none, some w17, some w51, some w1174, some w2146, some w328, some w903, some w85, some w204,
  none, none, none, some w134, some w280, none, some w1742, some w1574, some w16, some w92, none, none,
  none, none, some w73, some w22, none, none, none, some w474, none, none, none, none,
  none, some w87, some w21, none, some w1484, some w734, none, none, none, none, none, none,
  some w96, some w23, some w882, some w3412, none, none, none, none, none, none, none, some w115,
  some w35, some w2549, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w9999, some w1021, none, some w1760, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w24355, none, some w351, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group9_pathWords27 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371385279265, 0, 508224447265, 581519909665, 0,
  728121033505, 0, 0, 0, 298089816850, 371385279250, 0, 508224447250, 581519909650,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 726406563685, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700391638375, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726406551160, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11147826225, 14049315105, 18630611505, 23211885345, 27787895585, 31764095777, 36344992305,
  40926266145, 45507564577, 0, 0, 15729124674, 18630613554, 23211885330, 27787895570, 31764095762,
  36344994354, 40926266130, 45507564594, 0, 0, 0, 18630611475, 23211885075, 0,
  31764025875, 36344992275, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 0, 43798525524, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 41391785829, 43774150501, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390590070, 43774477398, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 45400409447, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2018091794, 2271560466, 0, 2844222786, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2300790119, 0, 2735883623,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group9_seed27 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17904260104759, group9_pathWords27, 3, [1, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 37
  validPaths := (show group9_pathWords27.checked 17904260104759 = true from checked_of_cells (cells := group9_pathCells27) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells28 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1228, some w84, some w132, some w70, none, some w11, none, none,
  none, some w2, some w1227, some w83, some w131, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w135, none, none, none, none, none, some w4, none, some w127,
  some w196, some w11760, none, none, none, none, none, none, some w5, none, none, some w1254,
  none, none, none, none, none, none, none, some w6, none, some w1679, none, none,
  none, none, none, none, none, none, some w8, some w1381, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w291, some w2745, some w2147, some w320, some w2541,
  some w79, some w41, none, none, some w17, some w51, some w2744, some w2146, some w328, some w903, none, none,
  none, none, none, some w134, some w280, some w1311, some w1742, some w1574, some w16, some w92, none, none,
  none, none, some w73, some w22, none, none, none, some w474, none, none, none, none,
  none, some w87, some w21, some w1066, some w896, some w2217, none, none, none, none, none, none,
  some w96, some w23, some w882, some w2082, none, none, none, none, none, none, none, some w115,
  some w35, some w4823, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w631, some w8436, some w9160, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1867, some w11182, none, none, none, none, none, none, none, none,
  none, some w1842
]
private def group9_pathWords28 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371385279265, 434991899425, 508224447265, 581519909665, 0,
  728121033265, 0, 0, 0, 298089816850, 371385279250, 434991899410, 508224447250, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 662249441125, 700391638885, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 700391650390, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700391638375, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700391380600, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611505, 23207715617, 27787895585, 31764095777, 36344992305,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23207715602, 27787895570, 31764095762,
  36344994354, 0, 0, 0, 0, 0, 18630611475, 23211885075, 27186991635,
  31764025875, 36344992275, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 0, 43798525524, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946724709, 41390589797, 43774478149, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390590070, 43798525014, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43798512999, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309165637, 2586986341, 2737407813, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586911864,
  2735903864, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735884169
]⟩

private def group9_seed28 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17904260366871, group9_pathWords28, 3, [4, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group9_pathWords28.checked 17904260366871 = true from checked_of_cells (cells := group9_pathCells28) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells29 : List (Option (WordWitness 10)) := [
  none, some w1678, none, some w3, some w1228, none, some w132, some w70, none, some w616, none, none,
  some w26, some w2, some w1227, none, some w131, some w69, some w354, some w615, none, none, none, none,
  some w2687, none, none, some w279, none, some w56, none, none, none, none, some w27, none,
  none, none, none, some w907, none, none, none, none, none, some w31, none, none,
  some w650, some w9504, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w408, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w1662, none, none, none, none, none, none,
  none, none, none, none, none, some w6436, some w6437, some w291, some w14, some w2147, some w1995, some w2541,
  some w1980, some w15457, none, none, some w950, some w51, some w15, some w2146, some w2119, some w903, some w1997, some w771,
  none, none, none, some w134, some w12823, some w5535, some w1742, some w1574, some w123, some w93, none, none,
  none, none, some w787, some w82, none, none, some w1849, some w2900, none, none, none, none,
  none, some w992, some w86, none, some w18817, some w1851, none, none, none, none, none, none,
  some w1022, some w90, some w1873, some w679, none, none, none, none, none, none, none, some w904,
  some w657, some w838, none, none, none, none, none, none, none, none, some w1002, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w2737, some w5777, none, some w11196, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w10012, none, some w936, none, none, none, none, none, none,
  none, none, none, some w1141
]
private def group9_pathWords29 : PathTable 10 := ⟨#[
  0, 178837218625, 0, 298089816865, 371385279265, 0, 508224447265, 581519909665, 0,
  727013884705, 0, 0, 251665994770, 298089816850, 371385279250, 0, 508224447250, 581519909650,
  662372242450, 727013884690, 0, 0, 0, 0, 371384723875, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 726406821460, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 662265169765, 726942320485, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 702351229225,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11078629425, 15156463905, 18630611505, 23211909921, 27787895585, 31764087585, 36344992305,
  39819117345, 45438367793, 0, 0, 13226113170, 18630613554, 23211909906, 27787895570, 31764087570,
  36344994354, 39819117330, 43896951826, 0, 0, 0, 18630611475, 23211577875, 27787340195,
  31764025875, 36344992275, 40926265635, 45507564563, 0, 0, 0, 0, 23211877140,
  27793175060, 0, 0, 39212054100, 45402846804, 0, 0, 0, 0,
  0, 27792650565, 32373940549, 0, 39747553125, 45400426341, 0, 0, 0,
  0, 0, 0, 32365548630, 36946711638, 41391573110, 45503091798, 0, 0,
  0, 0, 0, 0, 0, 36812440935, 40854701415, 45402375527, 0,
  0, 0, 0, 0, 0, 0, 0, 39243241080, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1985250081,
  2271562017, 0, 2743559489, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2199995751, 0, 2736866663,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2736019064
]⟩

private def group9_seed29 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17904268493327, group9_pathWords29, 3, [0, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 37
  validPaths := (show group9_pathWords29.checked 17904268493327 = true from checked_of_cells (cells := group9_pathCells29) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells30 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1228, none, some w132, some w70, some w38, some w616, none, none,
  none, some w2, some w1227, none, some w131, some w69, none, some w615, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w907, none, none, none, none, none, some w4, none, none,
  some w196, some w1331, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w1381, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w6436, some w6437, some w291, some w14, some w2147, some w1995, some w2541,
  some w1980, some w283, none, none, some w17, some w51, some w15, some w2146, some w2119, some w903, some w1997, some w3689,
  none, none, none, some w134, some w280, none, some w1742, some w1574, some w16, some w92, none, none,
  none, none, some w73, some w22, none, none, some w1849, some w2900, none, none, none, none,
  none, some w87, some w21, none, some w4170, some w1851, none, none, none, none, none, none,
  some w96, some w23, some w882, some w192, none, none, none, none, none, none, none, some w115,
  some w170, some w619, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w1183, none, none,
  none, none, none, none, none, none, none, none, none, some w1812, none, some w295,
  some w1702, none, none, none, none, none, none, none, none, some w1498, some w2065, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1990
]
private def group9_pathWords30 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371385279265, 0, 508224447265, 581519909665, 662372242465,
  727013884705, 0, 0, 0, 298089816850, 371385279250, 0, 508224447250, 581519909650,
  0, 727013884690, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 726406821460, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 726958049125, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700391380600, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11078629425, 15156463905, 18630611505, 23211909921, 27787895585, 31764087585, 36344992305,
  39819117345, 43896951841, 0, 0, 15729124674, 18630613554, 23211909906, 27787895570, 31764087570,
  36344994354, 39819117330, 45438367794, 0, 0, 0, 18630611475, 23211885075, 0,
  31764025875, 36344992275, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 39212054100, 45402846804, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 39763281765, 45400426341, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390590070, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43896951849, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609646641, 0, 1164411681, 1418306337, 0, 0,
  0, 0, 0, 0, 0, 0, 1164411666, 1418306322, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450717476
]⟩

private def group9_seed30 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17904268493335, group9_pathWords30, 3, [0, 1, 3, 4]⟩
  ears := ⟨#[

]⟩
  edges := 37
  validPaths := (show group9_pathWords30.checked 17904268493335 = true from checked_of_cells (cells := group9_pathCells30) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells31 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w299, none, some w70, none, some w2776, none, none,
  none, some w2, none, some w298, none, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w112, none, none, some w67, none, none, none, none, none, some w4, none, none,
  none, some w178, none, none, none, none, none, none, some w5, none, some w129, some w7509,
  none, none, none, none, none, none, none, some w6, none, some w888, none, none,
  none, none, none, none, none, none, some w8, some w1665, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w2877, some w4136, some w2804, some w14, some w3154, some w320, some w1421,
  some w79, some w141, none, none, some w17, some w2879, some w15, some w3271, some w328, some w903, none, some w142,
  none, none, none, some w134, some w280, some w6904, some w2599, some w1574, some w16, some w92, none, none,
  none, none, some w73, some w406, some w956, some w1996, some w162, some w365, none, none, none, none,
  none, some w3394, some w21, none, none, some w588, none, none, none, none, none, none,
  some w3835, some w23, some w18818, some w5579, none, none, none, none, none, none, none, some w3667,
  some w35, some w3415, none, none, none, none, none, none, none, none, some w4169, some w1485,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1917, none, none, none, some w17802, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w8451
]
private def group9_pathWords31 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444617827105, 0, 581519909665, 0,
  701530412065, 0, 0, 0, 298089816850, 0, 444617827090, 0, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  508292641060, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 726958037110, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386477415, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726958036600, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9823544625, 14335644705, 19737760545, 23211909921, 27792790305, 31764095777, 36344932641,
  40926265905, 45507564321, 0, 0, 15729124674, 19737760530, 23211909906, 27792790290, 31764095762,
  36344994354, 0, 45507564306, 0, 0, 0, 18630611475, 23211885075, 27788612115,
  31768265235, 36344992275, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27256303908, 31768290084, 36344932644, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27792777525, 32373936709, 0, 0, 43774478181, 0, 0, 0,
  0, 0, 0, 32367579990, 36946650198, 39763269750, 43774154838, 0, 0,
  0, 0, 0, 0, 0, 36844942695, 41390589287, 45434877287, 0,
  0, 0, 0, 0, 0, 0, 0, 39763269240, 45400413816,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1699324705, 0,
  0, 0, 2740491297, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2839679830
]⟩

private def group9_seed31 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17904276882199, group9_pathWords31, 3, [0, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group9_pathWords31.checked 17904276882199 = true from checked_of_cells (cells := group9_pathCells31) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells32 : List (Option (WordWitness 10)) := [
  none, some w2684, some w1, some w3, some w5059, some w299, some w5070, some w70, none, some w11, none, none,
  none, some w2, none, some w298, none, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w112, none, some w757, some w135, none, none, none, none, none, some w4, none, some w931,
  none, some w1458, none, none, none, none, none, none, some w1005, none, some w129, some w7499,
  none, none, none, none, none, none, none, some w1124, none, some w888, none, none,
  none, none, none, none, none, none, some w8, some w1381, none, none, none, none,
  none, none, none, none, none, some w1881, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w291, some w14, some w15036, some w320, some w2541,
  some w79, some w41, none, none, some w17, some w51, some w15, some w6112, some w328, some w903, none, none,
  none, none, none, some w134, some w280, some w6904, some w2599, some w1574, some w16, some w92, none, none,
  none, none, some w73, some w406, some w956, some w266, some w6946, some w474, none, none, none, none,
  none, some w87, some w21, some w6929, some w4610, some w7976, none, none, none, none, none, none,
  some w18476, some w18559, some w1710, some w5579, none, none, none, none, none, none, none, some w18560,
  some w35, some w2346, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w19098, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w17429, some w6401, none, some w3267, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1230, none, some w11231, none, none, none, none, none, none,
  none, none, none, some w11181
]
private def group9_pathWords32 : PathTable 10 := ⟨#[
  0, 165227567665, 251665994785, 298089816865, 379939232305, 444617827105, 516841314865, 581519909665, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 444617827090, 0, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  508292641060, 0, 662249568340, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 581466040645, 0, 700388444485, 0, 0, 0, 0,
  0, 0, 516815466790, 0, 662249429110, 700391381110, 0, 0, 0,
  0, 0, 0, 0, 572466074215, 0, 700386477415, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700391380600, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700388443465,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611505, 23211909921, 27788612145, 31764095777, 36344992305,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27788614194, 31764095762,
  36344994354, 0, 0, 0, 0, 0, 18630611475, 23211885075, 27788612115,
  31768265235, 36344992275, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27256303908, 31768290084, 36946650708, 41391913044, 43798525524, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36341786949, 41390598021, 43795319109, 0, 0, 0,
  0, 0, 0, 32300966694, 35779129638, 41391773814, 43774154838, 0, 0,
  0, 0, 0, 0, 0, 35779129959, 41390589287, 43774461287, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43795318089, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1985516577,
  2236195617, 0, 2844082737, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309165671, 0, 2844082791,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2735903832
]⟩

private def group9_seed32 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17904276883991, group9_pathWords32, 3, [0, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group9_pathWords32.checked 17904276883991 = true from checked_of_cells (cells := group9_pathCells32) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells33 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w3181, some w299, some w59, some w70, some w695, some w1912, none, none,
  none, some w2, none, some w298, none, some w69, none, some w1911, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w112, none, none, some w135, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, some w129, some w7499,
  none, none, none, none, none, none, none, some w6, none, some w309, none, none,
  none, none, none, none, none, none, some w8, some w1381, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w18007, some w18041, some w291, some w1597, some w2806, some w1444, some w188,
  some w11469, some w41, none, none, some w17, some w51, some w1616, some w6112, some w1465, some w903, some w11468, some w15458,
  none, none, none, some w134, some w280, some w6904, some w2599, some w1574, some w16, some w92, none, none,
  none, none, some w73, some w406, some w956, none, some w11462, some w2550, none, none, none, none,
  none, some w87, some w21, some w1872, some w160, some w475, none, none, none, none, none, none,
  some w18475, some w23, some w1710, some w2303, none, none, none, none, none, none, none, some w18558,
  some w2393, some w4183, none, none, none, none, none, none, none, none, some w140, some w13223,
  none, none, none, none, none, none, none, none, none, some w9387, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w3262, none, some w1993, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w11181
]
private def group9_pathWords33 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 379940672545, 444617827105, 517983327265, 581519909665, 662338819105,
  727015973665, 0, 0, 0, 298089816850, 0, 444617827090, 0, 581519909650,
  0, 727015973650, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  508292641060, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 700391381110, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728085173095, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700391380600, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11078759985, 14621690145, 18630611505, 22708445985, 26752865313, 32367797025, 36946990113,
  39821206305, 45507564577, 0, 0, 15729124674, 18630613554, 22708445970, 27788614194, 32367797010,
  36344994354, 39821206290, 45438498354, 0, 0, 0, 18630611475, 23211885075, 27788612115,
  31768265235, 36344992275, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27256303908, 31768290084, 0, 39211923540, 45505458468, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36343288389, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32300933430, 36946650198, 41391773814, 45505323318, 0, 0,
  0, 0, 0, 0, 0, 35778597735, 40890405735, 45505323879, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 45434877528,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43863528489, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2303025953, 0, 2839896865, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2735903832
]⟩

private def group9_seed33 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17904276886039, group9_pathWords33, 3, [0, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group9_pathWords33.checked 17904276886039 = true from checked_of_cells (cells := group9_pathCells33) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells34 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w299, none, some w70, none, some w8085, none, none,
  none, some w2, none, some w298, none, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w112, none, none, some w1220, none, none, none, none, none, some w4, none, none,
  none, some w178, none, none, none, none, none, none, some w5, none, some w129, some w91,
  none, none, none, none, none, none, none, some w6, none, some w888, none, none,
  none, none, none, none, none, none, some w8, some w4661, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w12753, some w14885, some w12804, some w14, some w1790, some w320, some w1765,
  some w418, some w1772, none, none, some w17, some w12803, some w15, some w1762, some w328, some w1743, none, some w1748,
  none, none, none, some w134, some w280, some w6904, some w2599, some w1574, some w16, some w92, none, none,
  none, none, some w73, some w406, some w956, some w10202, some w2679, some w3690, none, none, none, none,
  none, some w87, some w21, some w2391, none, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w523, none, none, none, none, none, none, none, some w115,
  some w35, some w2606, none, none, none, none, none, none, none, none, some w13074, some w19208,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w6401, none, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w11181
]
private def group9_pathWords34 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444617827105, 0, 581519909665, 0,
  702065185825, 0, 0, 0, 298089816850, 0, 444617827090, 0, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  508292641060, 0, 0, 728087605540, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386477415, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726958044760, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9823414065, 14870418465, 19735671585, 23211909921, 27189080865, 31764095777, 36848431905,
  41397146657, 45438366497, 0, 0, 15729124674, 19735671570, 23211909906, 27189080850, 31764095762,
  36848431890, 0, 45438366482, 0, 0, 0, 18630611475, 23211885075, 27788612115,
  31768265235, 36344992275, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27256303908, 31768290084, 35810158884, 40892838180, 45505475364, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36844943205, 0, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 45505323319, 0,
  0, 0, 0, 0, 0, 0, 0, 39763277400, 45400421976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2236195617, 0, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2735903832
]⟩

private def group9_seed34 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17904277013015, group9_pathWords34, 3, [0, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group9_pathWords34.checked 17904277013015 = true from checked_of_cells (cells := group9_pathCells34) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells35 : List (Option (WordWitness 10)) := [
  none, some w597, some w1, some w3, some w1799, some w299, some w5613, some w70, none, some w11, none, none,
  none, some w2, none, some w298, none, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w112, none, some w62, some w135, none, none, none, none, none, some w4, none, none,
  none, some w178, none, none, none, none, none, none, some w5, none, some w129, some w7499,
  none, none, none, none, none, none, none, some w6, none, some w1279, none, none,
  none, none, none, none, none, none, some w8, some w1381, none, none, none, none,
  none, none, none, none, none, some w306, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w291, some w14, some w15036, some w320, some w2541,
  some w79, some w41, none, none, some w17, some w51, some w15, some w6112, some w328, some w903, none, none,
  none, none, none, some w134, some w280, some w6904, some w2599, some w1574, some w16, some w92, none, none,
  none, none, some w73, some w406, some w956, none, some w584, some w326, none, none, none, none,
  none, some w87, some w21, none, some w282, some w588, none, none, none, none, none, none,
  some w96, some w23, some w1710, some w4009, none, none, none, none, none, none, none, some w115,
  some w35, some w2346, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w2301, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1008,
  none, none, some w17429, none, none, some w3267, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w515, none, none, some w2802,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w351
]
private def group9_pathWords35 : PathTable 10 := ⟨#[
  0, 173783947825, 251665994785, 298089816865, 371382852145, 444617827105, 508284934705, 581519909665, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 444617827090, 0, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  508292641060, 0, 662249698900, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 700391381110, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700390655335, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700391380600, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700390532425,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611505, 23211909921, 27788612145, 31764095777, 36344992305,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27788614194, 31764095762,
  36344994354, 0, 0, 0, 0, 0, 18630611475, 23211885075, 27788612115,
  31768265235, 36344992275, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27256303908, 31768290084, 0, 41392043604, 43774408276, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 41390606181, 43774478181, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41391773814, 43774415958, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774461287, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43797407049, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1166648097, 0, 0, 1985516577,
  0, 0, 2844082737, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2023371044, 0, 0, 2737337940, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2735883623
]⟩

private def group9_seed35 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17904281076247, group9_pathWords35, 3, [0, 3, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group9_pathWords35.checked 17904281076247 = true from checked_of_cells (cells := group9_pathCells35) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells36 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1027, some w299, some w3187, some w70, some w38, some w616, none, none,
  none, some w2, none, some w298, none, some w69, none, some w615, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w112, none, none, some w907, none, none, none, none, none, some w4, none, none,
  none, some w1331, none, none, none, none, none, none, some w5, none, some w129, some w7499,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w1381, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w6436, some w6437, some w291, some w14, some w18292, some w1995, some w2541,
  some w1980, some w283, none, none, some w17, some w51, some w15, some w6112, some w2119, some w903, some w1997, some w3689,
  none, none, none, some w134, some w280, some w6904, some w2599, some w1574, some w16, some w92, none, none,
  none, none, some w73, some w406, some w956, none, some w1849, some w2900, none, none, none, none,
  none, some w87, some w21, none, some w4170, some w1851, none, none, none, none, none, none,
  some w96, some w23, some w1710, some w192, none, none, none, none, none, none, none, some w115,
  some w170, some w619, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w1183, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w6401, none, some w10085, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w11181
]
private def group9_pathWords36 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371384292385, 444617827105, 508286374945, 581519909665, 662372242465,
  727013884705, 0, 0, 0, 298089816850, 0, 444617827090, 0, 581519909650,
  0, 727013884690, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  508292641060, 0, 0, 726406821460, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 726958049125, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 700391381110, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700391380600, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11078629425, 15156463905, 18630611505, 23211909921, 27250037793, 31764087585, 36344992305,
  39819117345, 43896951841, 0, 0, 15729124674, 18630613554, 23211909906, 27788614194, 31764087570,
  36344994354, 39819117330, 45438367794, 0, 0, 0, 18630611475, 23211885075, 27788612115,
  31768265235, 36344992275, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27256303908, 31768290084, 0, 39212054100, 45402846804, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 39763281765, 45400426341, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41391773814, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43896951849, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2236195617, 0, 2839905057, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2735903832
]⟩

private def group9_seed36 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17904285270551, group9_pathWords36, 3, [0, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group9_pathWords36.checked 17904285270551 = true from checked_of_cells (cells := group9_pathCells36) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells37 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w2038, some w70, none, some w11, none, none,
  none, some w2, none, none, some w2037, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w135, none, none, none, none, none, some w4, some w198, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, some w15711, none, none,
  none, none, none, none, none, none, some w8, some w1381, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w1597, none, some w1444, some w2892,
  some w79, some w41, none, none, some w17, some w349, some w1616, none, some w1465, some w2975, none, none,
  none, none, none, some w134, some w280, none, some w12934, some w1574, some w16, some w392, none, none,
  none, none, some w510, some w22, some w484, none, none, some w165, none, none, none, none,
  none, some w671, some w21, some w1872, some w160, some w2084, none, none, none, none, none, none,
  some w96, some w23, none, some w918, none, none, none, none, none, none, none, some w115,
  some w35, some w2346, none, none, none, none, none, none, none, none, some w348, some w15381,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w850, some w3262, none, some w1993, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w6855, none, some w6426, none, none, none, none, none, none,
  none, none, none, some w14813
]
private def group9_pathWords37 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 517095400225, 581519909665, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 517095400210, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 700391380615, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700391380600, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 22708445985, 0, 32367797025, 36059063073,
  40926265905, 45507564577, 0, 0, 15729124674, 18631729938, 22708445970, 0, 32367797010,
  36059063058, 0, 0, 0, 0, 0, 18630611475, 23211885075, 0,
  32318460435, 36344992275, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27793174820, 31819706660, 0, 0, 45507555620, 0, 0, 0, 0,
  0, 28078969413, 32373936709, 36343288389, 40926122565, 45506302533, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 43774154870, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774461287, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774461288,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1988731681,
  2303025953, 0, 2839896865, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2302808935, 0, 2839679847,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2839679848
]⟩

private def group9_seed37 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17904310440471, group9_pathWords37, 3, [0, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group9_pathWords37.checked 17904310440471 = true from checked_of_cells (cells := group9_pathCells37) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells38 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, some w2038, some w70, none, some w11, none, none,
  none, some w2, some w136, none, some w2037, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w135, none, none, none, none, none, some w4, some w198, none,
  none, some w1680, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, some w15711, none, none,
  none, none, none, none, none, none, some w8, some w1381, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w2535, none, some w320, some w2892,
  some w79, some w41, none, none, some w17, some w349, some w2592, none, some w328, some w2975, none, none,
  none, none, none, some w134, some w280, none, some w12934, some w1574, some w16, some w392, none, none,
  none, none, some w510, some w22, some w484, none, none, some w474, none, none, none, none,
  none, some w671, some w21, some w871, none, some w3069, none, none, none, none, none, none,
  some w321, some w23, none, some w918, none, none, none, none, none, none, none, some w376,
  some w35, some w2346, none, none, none, none, none, none, none, none, some w348, some w15381,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w12535, some w14620, none, some w1918, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w4119, none, some w14754, none, none, none, none, none, none,
  none, none, none, some w25046
]
private def group9_pathWords38 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 517095400225, 581519909665, 0,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 517095400210, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 700391650885, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 700391380615, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700391380600, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 22658261793, 0, 31764095777, 36059063073,
  40926265905, 45507564577, 0, 0, 15729124674, 18631729938, 22658261778, 0, 31764095762,
  36059063058, 0, 0, 0, 0, 0, 18630611475, 23211885075, 0,
  32318460435, 36344992275, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27793174820, 31819706660, 0, 0, 43798525524, 0, 0, 0, 0,
  0, 28078969413, 32373936709, 36946650213, 0, 43798525509, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 0, 43774154870, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 43774461287, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774461288,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1984537377,
  2252972833, 0, 2844152865, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309170279, 0, 2735903847,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2735903848
]⟩

private def group9_seed38 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17904310444567, group9_pathWords38, 3, [0, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group9_pathWords38.checked 17904310444567 = true from checked_of_cells (cells := group9_pathCells38) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells39 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w529, none, some w70, none, some w5915, none, none,
  some w26, some w2, none, some w600, none, some w69, none, some w50, none, none, none, some w476,
  none, none, none, some w5076, none, some w56, none, none, none, none, some w27, some w109,
  none, some w19639, none, some w580, none, none, none, none, none, some w31, none, none,
  none, some w825, none, none, none, none, none, none, some w34, none, none, some w13455,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w4212, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w4988, some w14, some w5536, some w320, some w1818,
  none, some w1037, none, none, some w18029, some w683, some w15, none, some w328, some w5826, some w124, some w88,
  none, none, none, some w3651, some w3146, some w4778, some w18426, some w5553, some w123, some w176, none, none,
  none, none, some w201, some w82, some w18427, some w27768, some w1116, some w920, none, none, none, none,
  none, some w146, some w86, none, none, some w1203, none, none, none, none, none, none,
  some w159, some w90, none, some w1770, none, none, none, none, none, none, none, some w200,
  some w113, some w15452, none, none, none, none, none, none, none, none, some w234, some w7427,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w17212, some w2799, none, none,
  none, some w14633, none, none, none, none, none, some w2800, none, none, none, some w12569,
  none, none, none, none, none, none, none, none, none, some w3379
]
private def group9_pathWords39 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 444690801985, 0, 581519909665, 0,
  700707211585, 0, 0, 251665994770, 298089816850, 0, 444690797650, 0, 581519909650,
  0, 728121033010, 0, 0, 0, 279800416675, 0, 0, 0,
  581517265315, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690797140,
  0, 581517420820, 0, 728121025300, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 700638136165, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 700704725110, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726943291000, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 19737760305, 23211909921, 27792790065, 31764095777, 36344994353,
  0, 45507564081, 0, 0, 13230437970, 18630611250, 23211909906, 0, 31764095762,
  36344992050, 40926265650, 45507564562, 0, 0, 0, 19737760275, 23211884835, 27792790035,
  31761451427, 36344992035, 40926265635, 45507564051, 0, 0, 0, 0, 23211909908,
  27793175060, 31761606932, 36344836500, 40926257940, 45507564052, 0, 0, 0, 0,
  0, 27793174821, 32373940549, 0, 0, 43790206821, 0, 0, 0,
  0, 0, 0, 32373936726, 36946711638, 0, 43789883510, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41391572327, 45433955687, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 45433902712,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 832075346, 1164413202, 0, 0,
  0, 2271562002, 0, 0, 0, 0, 0, 1164413203, 0,
  0, 0, 2271562003, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271552276
]⟩

private def group9_seed39 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903974892175, group9_pathWords39, 3, [1, 2, 3, 7]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group9_pathWords39.checked 17903974892175 = true from checked_of_cells (cells := group9_pathCells39) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells40 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, none, some w70, none, some w2776, none, none,
  none, some w2, none, none, none, some w69, none, some w1103, none, none, none, none,
  none, none, none, some w874, none, some w0, none, none, none, none, some w7, none,
  none, some w5897, none, some w67, none, none, none, none, none, some w4, none, none,
  none, some w178, none, none, none, none, none, none, some w5, none, none, some w7502,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w1665, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w2877, none, some w2804, none, none, none, some w1818,
  none, some w141, none, none, none, some w2879, none, none, none, some w5266, none, some w142,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w27773, none, some w365, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w6180,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w17194, none, some w9975,
  none, none, none, some w2067, none, some w2437, none, none, none, some w2799, none, none,
  none, some w14633, none, some w2207, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1476, none, some w10070,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w12701
]
private def group9_pathWords40 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 0, 581519909665, 0,
  701530412065, 0, 0, 0, 298089816850, 0, 0, 0, 581519909650,
  0, 700507972930, 0, 0, 0, 0, 0, 0, 0,
  581519415715, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 581518922020, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 701491157110, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726958036600, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9823544625, 0, 19737760545, 0, 0, 0, 36344994353,
  0, 45507564321, 0, 0, 0, 19737760530, 0, 0, 0,
  36344932626, 0, 45507564306, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 36344897940, 0, 45507564324, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 45384685176,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 592869521, 0, 1233610033, 0, 0, 0,
  2309182497, 0, 2844222769, 0, 0, 0, 1164413202, 0, 0,
  0, 2271562002, 0, 2844222770, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271555876, 0, 2740353172, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2836616824
]⟩

private def group9_seed40 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903974892311, group9_pathWords40, 2, [0, 1, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group9_pathWords40.checked 17903974892311 = true from checked_of_cells (cells := group9_pathCells40) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells41 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, none, some w70, none, some w11, none, none,
  none, some w2, none, none, none, some w69, none, some w1103, none, none, none, none,
  none, none, none, some w874, none, some w0, none, none, none, none, some w7, none,
  some w72, none, none, some w461, none, none, none, none, none, some w4, none, some w931,
  none, some w5630, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w1278, none, none,
  none, none, none, none, none, none, some w8, some w794, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1739, some w1310, some w14, none, some w320, some w10209,
  some w79, some w41, none, none, some w1268, some w683, some w15, none, some w328, some w5826, none, none,
  none, none, none, some w678, some w280, none, some w3279, some w5553, some w16, some w92, none, none,
  none, none, some w1320, some w22, some w4583, some w266, none, some w6516, none, none, none, none,
  none, some w1479, some w21, some w27731, none, some w7976, none, none, none, none, none, none,
  some w1502, some w23, none, some w918, none, none, none, none, none, none, none, some w1467,
  some w35, some w1347, none, none, none, none, none, none, none, none, some w1505, some w29177,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w3645, none, none, some w751, none, some w7295, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w631, none, some w1896, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w7292
]
private def group9_pathWords41 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 0, 581519909665, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 581519909650,
  0, 700507972930, 0, 0, 0, 0, 0, 0, 0,
  581519415715, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 0, 700643309140, 0, 0, 0, 0, 0,
  444690797125, 0, 581466040645, 0, 700507972165, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700388297095, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726170621560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13494548625, 17825307185, 23211909921, 0, 31764095777, 36341848625,
  40926265905, 45507564577, 0, 0, 13313205570, 18630611250, 23211909906, 0, 31764095762,
  36344992050, 0, 0, 0, 0, 0, 18630611235, 23211885075, 0,
  32367796755, 36344992035, 40926265875, 45507564579, 0, 0, 0, 0, 23211873060,
  27793174820, 32364504660, 36946650708, 0, 43781748260, 0, 0, 0, 0,
  0, 27792585285, 32373936709, 36341750085, 0, 43795319109, 0, 0, 0,
  0, 0, 0, 32364504150, 36946650198, 0, 43774154870, 0, 0,
  0, 0, 0, 0, 0, 36795729255, 41390589287, 45385663847, 0,
  0, 0, 0, 0, 0, 0, 0, 38975854200, 43781465720,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450742817, 0, 0,
  2271560241, 0, 2839896625, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309165637, 0, 2844222021, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2836604536
]⟩

private def group9_seed41 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903974894103, group9_pathWords41, 3, [0, 4, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group9_pathWords41.checked 17903974894103 = true from checked_of_cells (cells := group9_pathCells41) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells42 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w59, some w70, none, some w11, none, none,
  none, some w2, none, none, none, some w69, none, some w1103, none, none, none, none,
  none, none, none, some w874, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w461, none, none, none, none, none, some w4, none, some w4644,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w5916, none, none,
  none, none, none, none, none, none, some w8, some w794, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1739, some w139, some w1597, none, some w1444, some w188,
  some w79, some w41, none, none, some w1268, some w683, some w1616, none, some w1465, some w5826, none, none,
  none, none, none, some w678, some w280, none, some w6919, some w5553, some w16, some w92, none, none,
  none, none, some w1320, some w22, some w4788, some w5264, none, some w165, none, none, none, none,
  none, some w1479, some w21, some w18611, some w160, some w475, none, none, none, none, none, none,
  some w1502, some w23, none, some w918, none, none, none, none, none, none, none, some w1467,
  some w35, some w1347, none, none, none, none, none, none, none, none, some w1505, some w1999,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w17408, some w3262, none, some w1993, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w6855, none, some w6426, none, none, none, none, none, none,
  none, none, none, some w6082
]
private def group9_pathWords42 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 517983327265, 581519909665, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 581519909650,
  0, 700507972930, 0, 0, 0, 0, 0, 0, 0,
  581519415715, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 700643309140, 0, 0, 0, 0, 0,
  444690797125, 0, 581492609605, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 701778499975, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726170621560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13494548625, 18630613553, 22708445985, 0, 32367797025, 36946990113,
  40926265905, 45507564577, 0, 0, 13313205570, 18630611250, 22708445970, 0, 32367797010,
  36344992050, 0, 0, 0, 0, 0, 18630611235, 23211885075, 0,
  32364447075, 36344992035, 40926265875, 45507564579, 0, 0, 0, 0, 23211873060,
  27793174820, 32364443220, 36343288100, 0, 45507555620, 0, 0, 0, 0,
  0, 27792585285, 32373936709, 36342733125, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32364504150, 36946650198, 0, 43774154870, 0, 0,
  0, 0, 0, 0, 0, 36795729255, 41390589287, 45385663847, 0,
  0, 0, 0, 0, 0, 0, 0, 38975854200, 45434877560,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1983550497,
  2303025953, 0, 2839896865, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2302808935, 0, 2839679847,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2836543096
]⟩

private def group9_seed42 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903974896151, group9_pathWords42, 3, [0, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group9_pathWords42.checked 17903974896151 = true from checked_of_cells (cells := group9_pathCells42) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells43 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w84, none, some w70, none, some w11, none, none,
  none, some w2, none, some w83, none, some w69, none, some w1103, none, none, none, none,
  none, none, none, some w874, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w461, none, none, none, none, none, some w4, none, some w127,
  none, some w178, none, none, none, none, none, none, some w5, none, none, some w3885,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w794, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1739, some w139, some w2745, some w2075, some w320, some w1818,
  some w79, some w41, none, none, some w1268, some w683, some w2744, some w4774, some w328, some w5826, none, none,
  none, none, none, some w678, some w280, some w4335, some w2333, some w5553, some w16, some w92, none, none,
  none, none, some w1320, some w22, none, none, none, some w1746, none, none, none, none,
  none, some w1479, some w21, some w9299, some w896, some w5289, none, none, none, none, none, none,
  some w1502, some w23, none, some w9379, none, none, none, none, none, none, none, some w1467,
  some w35, some w1347, none, none, none, none, none, none, none, none, some w1505, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, some w7762, none,
  none, none, none, some w4969, none, some w3818, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1223,
  none, some w6085, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w9173
]
private def group9_pathWords43 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434991899425, 0, 581519909665, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 434991899410, 0, 581519909650,
  0, 700507972930, 0, 0, 0, 0, 0, 0, 0,
  581519415715, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 700643309140, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 700643308630, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726170621560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13494548625, 18630613553, 23207715617, 27186993713, 31764095777, 36344994353,
  40926265905, 45507564577, 0, 0, 13313205570, 18630611250, 23207715602, 27186991410, 31764095762,
  36344992050, 0, 0, 0, 0, 0, 18630611235, 23211885075, 27186991395,
  31763601827, 36344992035, 40926265875, 45507564579, 0, 0, 0, 0, 23211873060,
  27793174820, 0, 0, 0, 43781748308, 0, 0, 0, 0,
  0, 27792585285, 32373936709, 36795729765, 41390589797, 43790206789, 0, 0, 0,
  0, 0, 0, 32364504150, 36946650198, 0, 43781747798, 0, 0,
  0, 0, 0, 0, 0, 36795729255, 41390589287, 45385663847, 0,
  0, 0, 0, 0, 0, 0, 0, 38975854200, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 983069729, 0, 0, 0, 0,
  2269750049, 0, 2844213809, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2271560211, 0, 2844213779, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2836604024
]⟩

private def group9_seed43 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903975154199, group9_pathWords43, 3, [0, 2, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group9_pathWords43.checked 17903975154199 = true from checked_of_cells (cells := group9_pathCells43) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells44 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1228, none, some w132, some w70, none, some w11, none, none,
  none, some w2, some w1227, none, some w131, some w69, none, some w1103, none, none, none, none,
  some w5881, none, none, some w874, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w461, none, none, none, none, none, some w4, none, none,
  some w196, some w7505, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w3445, none, none,
  none, none, none, none, none, none, some w8, some w794, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1739, some w139, some w14, some w2147, some w320, some w1818,
  some w79, some w41, none, none, some w1268, some w683, some w15, some w2146, some w328, some w5826, none, none,
  none, none, none, some w678, some w280, some w8493, some w5540, some w5553, some w16, some w92, none, none,
  none, none, some w1320, some w22, none, none, none, some w1746, none, none, none, none,
  none, some w1479, some w21, none, some w11459, some w734, none, none, none, none, none, none,
  some w1502, some w23, some w882, some w5581, none, none, none, none, none, none, none, some w1467,
  some w35, some w1347, none, none, none, none, none, none, none, none, some w1505, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w7267, none, some w351, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group9_pathWords44 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371385279265, 0, 508224447265, 581519909665, 0,
  728121033265, 0, 0, 0, 298089816850, 371385279250, 0, 508224447250, 581519909650,
  0, 700507972930, 0, 0, 0, 0, 371384785315, 0, 0,
  581519415715, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 700643309140, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 726170634085, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700643296615, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726170621560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13494548625, 18630613553, 23211909921, 27787895585, 31764095777, 36344994353,
  40926265905, 45507564577, 0, 0, 13313205570, 18630611250, 23211909906, 27787895570, 31764095762,
  36344992050, 0, 0, 0, 0, 0, 18630611235, 23211885075, 27787401635,
  31764025635, 36344992035, 40926265875, 45507564579, 0, 0, 0, 0, 23211873060,
  27793174820, 0, 0, 0, 43781748308, 0, 0, 0, 0,
  0, 27792585285, 32373936709, 0, 38975866725, 43774150501, 0, 0, 0,
  0, 0, 0, 32364504150, 36946650198, 41390590070, 43790206038, 0, 0,
  0, 0, 0, 0, 0, 36795729255, 41390589287, 45385663847, 0,
  0, 0, 0, 0, 0, 0, 0, 38975854200, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2299676007, 0, 2735883623,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group9_seed44 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903991669271, group9_pathWords44, 3, [6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group9_pathWords44.checked 17903991669271 = true from checked_of_cells (cells := group9_pathCells44) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells45 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w299, none, some w70, none, some w11, none, none,
  none, some w2, none, some w298, none, some w69, none, some w1103, none, none, none, none,
  none, some w6984, none, some w874, none, some w0, none, none, none, none, some w7, none,
  some w112, none, none, some w461, none, none, none, none, none, some w4, none, none,
  none, some w178, none, none, none, none, none, none, some w5, none, some w129, some w7504,
  none, none, none, none, none, none, none, some w6, none, some w888, none, none,
  none, none, none, none, none, none, some w8, some w794, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1739, some w139, some w14, some w12874, some w320, some w1818,
  some w79, some w41, none, none, some w1268, some w683, some w15, some w18342, some w328, some w5826, none, none,
  none, none, none, some w678, some w280, some w18341, some w2599, some w5553, some w16, some w92, none, none,
  none, none, some w1320, some w406, some w8508, none, none, some w1746, none, none, none, none,
  none, some w1479, some w21, none, none, some w1203, none, none, none, none, none, none,
  some w1502, some w23, some w10255, some w5579, none, none, none, none, none, none, none, some w1467,
  some w35, some w1347, none, none, none, none, none, none, none, none, some w1505, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, some w4746, none,
  none, none, none, some w6401, none, some w3267, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1223,
  none, some w5792, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w11209
]
private def group9_pathWords45 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444617827105, 0, 581519909665, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 444617827090, 0, 581519909650,
  0, 700507972930, 0, 0, 0, 0, 0, 444617333155, 0,
  581519415715, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  508292641060, 0, 0, 700643309140, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 726170622070, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386477415, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726170621560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13494548625, 18630613553, 23211909921, 27788614193, 31764095777, 36344994353,
  40926265905, 45507564577, 0, 0, 13313205570, 18630611250, 23211909906, 27788611890, 31764095762,
  36344992050, 0, 0, 0, 0, 0, 18630611235, 23211885075, 27788611875,
  31768265235, 36344992035, 40926265875, 45507564579, 0, 0, 0, 0, 23211873060,
  27256303908, 31768253220, 0, 0, 43781748308, 0, 0, 0, 0,
  0, 27792585285, 32373936709, 0, 0, 43790206821, 0, 0, 0,
  0, 0, 0, 32364504150, 36946650198, 38975854710, 43774154838, 0, 0,
  0, 0, 0, 0, 0, 36795729255, 41390589287, 45385663847, 0,
  0, 0, 0, 0, 0, 0, 0, 38975854200, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 983061537, 0, 0, 0, 0,
  2236195617, 0, 2844082737, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2271560211, 0, 2844082707, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2836603992
]⟩

private def group9_seed45 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17904008446487, group9_pathWords45, 3, [0, 2, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group9_pathWords45.checked 17904008446487 = true from checked_of_cells (cells := group9_pathCells45) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells46 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, none, some w59, some w70, none, some w117, none, none,
  some w26, some w2, some w285, none, some w422, some w69, none, some w579, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, none, none,
  none, some w374, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w1597, some w1249, some w1444, some w1323,
  some w79, some w41, none, none, some w613, some w121, some w1616, some w1035, some w1465, some w1333, some w124, some w88,
  none, none, none, none, some w280, none, none, none, some w16, some w93, none, none,
  none, none, some w656, some w82, none, none, none, some w546, none, none, none, none,
  none, some w773, some w86, none, some w564, some w1274, none, none, none, none, none, none,
  some w832, some w90, none, some w1770, none, none, none, none, none, none, none, some w870,
  some w113, some w795, none, none, none, none, none, none, none, none, some w972, some w1999,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w1840, none,
  none, none, none, some w3814, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w6870
]
private def group9_pathWords46 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 0, 517983327265, 581519909665, 0,
  702637560865, 0, 0, 251665994770, 298089816850, 371390558530, 0, 517983327250, 581519909650,
  0, 702637560850, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 22708445985, 27793175105, 32367797025, 36344992545,
  40926265905, 45507564577, 0, 0, 15442793490, 18630611730, 22708445970, 27793174850, 32367797010,
  36344992530, 40926265650, 45507564562, 0, 0, 0, 0, 23211885075, 0,
  0, 0, 40926265875, 45507564563, 0, 0, 0, 0, 23211880980,
  27793175060, 0, 0, 0, 45507555860, 0, 0, 0, 0,
  0, 27792712005, 32373940549, 0, 40926126405, 45507555653, 0, 0, 0,
  0, 0, 0, 32366531670, 36946711638, 0, 43789883510, 0, 0,
  0, 0, 0, 0, 0, 36828169575, 41391572327, 45418104167, 0,
  0, 0, 0, 0, 0, 0, 0, 39494899320, 45434877560,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1450742546, 0,
  0, 0, 0, 2839896850, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2741471557
]⟩

private def group9_seed46 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17904780202527, group9_pathWords46, 3, [1, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group9_pathWords46.checked 17904780202527 = true from checked_of_cells (cells := group9_pathCells46) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells47 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, none, some w59, some w70, none, some w13, none, none,
  none, some w2, none, none, none, some w69, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w1156, some w448, some w1444, some w1323,
  some w80, some w3073, none, none, some w17, some w121, some w1174, none, some w1465, some w1333, some w85, some w204,
  none, none, none, none, some w280, none, none, none, some w16, some w92, none, none,
  none, none, some w156, some w22, none, none, none, some w165, none, none, none, none,
  none, some w191, some w21, none, some w160, some w475, none, none, none, none, none, none,
  some w222, some w23, none, some w918, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w1999,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, some w8376, none, none,
  none, none, none, some w250, none, some w1993, none, none, none, none, none, none,
  none, some w1021, none, some w3814, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w6428
]
private def group9_pathWords47 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 0, 517983327265, 581519909665, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 581519909650,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211885345, 27793175585, 32367797025, 36344992545,
  40926266145, 45507556385, 0, 0, 15729124674, 18630611730, 23211885330, 0, 32367797010,
  36344992530, 40926266130, 45507564594, 0, 0, 0, 0, 23211885075, 0,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 0, 0, 45507555620, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 0, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 0, 43774154870, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 45434877560,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 613971505, 0, 0, 0, 0, 0,
  2271560481, 0, 2839896865, 0, 0, 0, 0, 0, 0,
  0, 2271560466, 0, 2839896850, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2839688824
]⟩

private def group9_seed47 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17904780202551, group9_pathWords47, 3, [0, 1, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group9_pathWords47.checked 17904780202551 = true from checked_of_cells (cells := group9_pathCells47) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells48 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, none, some w70, none, some w117, none, none,
  some w26, some w2, some w136, none, none, some w69, none, some w579, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, some w833, none,
  none, some w825, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w1319, some w1249, some w320, some w1323,
  some w79, some w41, none, none, some w613, some w121, some w1412, some w1035, some w328, some w1333, some w124, some w88,
  none, none, none, none, some w280, none, none, none, some w16, some w445, none, none,
  none, none, some w656, some w82, none, none, none, none, none, none, none, none,
  none, some w773, some w86, some w2339, none, some w3172, none, none, none, none, none, none,
  some w1420, some w90, none, some w1770, none, none, none, none, none, none, none, some w1645,
  some w113, some w795, none, none, none, none, none, none, none, none, some w1768, some w10345,
  none, none, none, none, none, none, none, none, none, some w1624, none, none,
  none, none, none, none, none, none, none, none, none, some w4529, none, none,
  none, none, none, none, none, some w1843, none, none, none, none, none, none,
  none, none, none, some w2964
]
private def group9_pathWords48 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 0, 581519909665, 0,
  702637560865, 0, 0, 251665994770, 298089816850, 362514326290, 0, 0, 581519909650,
  0, 702637560850, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 517983048805, 0, 0, 700638136165, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 22657143585, 27793175105, 31764095777, 36344992545,
  40926265905, 45507564577, 0, 0, 15442793490, 18630611730, 22657143570, 27793174850, 31764095762,
  36344992530, 40926265650, 45507564562, 0, 0, 0, 0, 23211885075, 0,
  0, 0, 40926265875, 45507559955, 0, 0, 0, 0, 23211880980,
  27793175060, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27792712005, 32373940549, 36946711653, 0, 43776575333, 0, 0, 0,
  0, 0, 0, 32373940550, 36946711638, 0, 43789883510, 0, 0,
  0, 0, 0, 0, 0, 36946711655, 41391572327, 45418104167, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572600, 45418104440,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789870985, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 610765105, 0, 0, 0, 0, 0,
  0, 0, 2844222497, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2844222482
]⟩

private def group9_seed48 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17904780206623, group9_pathWords48, 3, [0, 1, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group9_pathWords48.checked 17904780206623 = true from checked_of_cells (cells := group9_pathCells48) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells49 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, none, some w70, none, some w13, none, none,
  none, some w2, some w136, none, none, some w69, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w211, none,
  none, some w178, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w1156, some w448, some w320, some w1323,
  some w80, some w1275, none, none, some w17, some w121, some w1174, none, some w328, some w1333, some w85, some w1349,
  none, none, none, none, some w280, none, none, none, some w16, some w445, none, none,
  none, none, some w156, some w22, none, none, none, none, none, none, none, none,
  none, some w191, some w21, some w871, none, some w1168, none, none, none, none, none, none,
  some w321, some w23, none, some w918, none, none, none, none, none, none, none, some w376,
  some w35, some w187, none, none, none, none, none, none, none, none, some w509, some w1795,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, some w4529, none, none,
  some w1106, none, none, none, none, some w1843, none, none, none, none, some w1840, none,
  none, none, none, some w8466, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w3264
]
private def group9_pathWords49 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 0, 581519909665, 0,
  728121033505, 0, 0, 0, 298089816850, 362514326290, 0, 0, 581519909650,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 0, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211885345, 27793175585, 31764095777, 36344992545,
  40926266145, 45507560225, 0, 0, 15729124674, 18630611730, 23211885330, 0, 31764095762,
  36344992530, 40926266130, 45507560210, 0, 0, 0, 0, 23211885075, 0,
  0, 0, 40926265875, 45507559955, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36946650213, 0, 43793352549, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 0, 43774154870, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 45417121400,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 610765105, 0, 0, 1450742561, 0, 0,
  0, 0, 2844222497, 0, 0, 0, 0, 1450742546, 0,
  0, 0, 0, 2844222514, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2744677957
]⟩

private def group9_seed49 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17904780206647, group9_pathWords49, 3, [0, 1, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group9_pathWords49.checked 17904780206647 = true from checked_of_cells (cells := group9_pathCells49) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells50 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, some w59, some w70, none, some w117, none, none,
  none, some w2, some w136, none, none, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w211, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w1597, none, some w1444, some w1323,
  some w79, some w41, none, none, some w17, some w121, some w1616, none, some w1465, some w1333, none, some w456,
  none, none, none, none, some w280, none, none, none, some w16, some w445, none, none,
  none, none, some w156, some w22, none, none, none, some w165, none, none, none, none,
  none, some w191, some w21, some w871, some w160, some w475, none, none, none, none, none, none,
  some w321, some w23, none, some w918, none, none, none, none, none, none, none, some w376,
  some w35, some w187, none, none, none, none, none, none, none, none, some w509, some w1999,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w1106, none, none, none, none, some w1993, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w3264
]
private def group9_pathWords50 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 517983327265, 581519909665, 0,
  702637560865, 0, 0, 0, 298089816850, 362514326290, 0, 0, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 22708445985, 0, 32367797025, 36344992545,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 22708445970, 0, 32367797010,
  36344992530, 0, 43914847554, 0, 0, 0, 0, 23211885075, 0,
  0, 0, 40926265875, 45507559955, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 0, 0, 45507555620, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36946650213, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 0, 43774154870, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 45434877560,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450742561, 0, 0,
  0, 0, 2839896865, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2744677957
]⟩

private def group9_seed50 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17904780210711, group9_pathWords50, 3, [0, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group9_pathWords50.checked 17904780210711 = true from checked_of_cells (cells := group9_pathCells50) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells51 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, none, none, some w70, none, some w117, none, none,
  some w26, some w2, some w285, none, none, some w69, none, some w579, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, none, none,
  none, some w825, none, none, none, none, none, none, some w34, none, none, some w457,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w1790, some w320, some w1765,
  some w418, some w1772, none, none, some w613, some w121, some w15, some w1762, some w328, some w1743, some w1091, some w1748,
  none, none, none, none, some w280, none, none, none, some w16, some w93, none, none,
  none, none, some w656, some w82, none, none, none, none, none, none, none, none,
  none, some w773, some w86, some w2391, none, some w739, none, none, none, none, none, none,
  some w832, some w90, some w761, some w1434, none, none, none, none, none, none, none, some w870,
  some w113, some w795, none, none, none, none, none, none, none, none, some w972, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w7774, none,
  none, none, none, some w1418, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w4761
]
private def group9_pathWords51 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 0, 0, 581519909665, 0,
  702637560865, 0, 0, 251665994770, 298089816850, 371390558530, 0, 0, 581519909650,
  0, 702637560850, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 700638136165, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27189080865, 31764095777, 36848431905,
  41397146657, 45438366497, 0, 0, 15442793490, 18630611730, 23211909906, 27189080850, 31764095762,
  36848431890, 41397146642, 45438366482, 0, 0, 0, 0, 23211885075, 0,
  0, 0, 40926265875, 45507564563, 0, 0, 0, 0, 23211880980,
  27793175060, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27792712005, 32373940549, 36844943205, 0, 45507354949, 0, 0, 0,
  0, 0, 0, 32366531670, 36946711638, 40922911830, 45507351638, 0, 0,
  0, 0, 0, 0, 0, 36828169575, 41391572327, 45418104167, 0,
  0, 0, 0, 0, 0, 0, 0, 39494899320, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1419277074, 0,
  0, 0, 0, 2742440978, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844209477
]⟩

private def group9_seed51 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17904780329503, group9_pathWords51, 3, [1, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group9_pathWords51.checked 17904780329503 = true from checked_of_cells (cells := group9_pathCells51) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells52 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, none, some w70, none, some w117, none, none,
  none, some w2, some w136, none, none, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w211, none,
  none, some w1913, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w12820, some w1790, some w320, some w1765,
  some w418, some w1772, none, none, some w17, some w121, some w12819, some w1762, some w328, some w1743, none, some w1748,
  none, none, none, none, some w280, none, none, none, some w16, some w445, none, none,
  none, none, some w156, some w22, none, none, none, none, none, none, none, none,
  none, some w191, some w21, some w871, some w4803, some w189, none, none, none, none, none, none,
  some w321, some w23, some w181, some w1487, none, none, none, none, none, none, none, some w376,
  some w35, some w187, none, none, none, none, none, none, none, none, some w509, some w1795,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w5482, none, none, none, none, some w14818, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1539
]
private def group9_pathWords52 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 0, 581519909665, 0,
  702637560865, 0, 0, 0, 298089816850, 362514326290, 0, 0, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 0, 0, 728117617765, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23162549025, 27189080865, 31764095777, 36848431905,
  41397146657, 45438366497, 0, 0, 15729124674, 18630611730, 23162549010, 27189080850, 31764095762,
  36848431890, 0, 45438366482, 0, 0, 0, 0, 23211885075, 0,
  0, 0, 40926265875, 45507559955, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36946650213, 40922850405, 45507351109, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 40922850390, 45507351110, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 45417121400,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1419277089, 0, 0,
  0, 0, 2839966497, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844209733
]⟩

private def group9_seed52 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17904780337687, group9_pathWords52, 3, [0, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group9_pathWords52.checked 17904780337687 = true from checked_of_cells (cells := group9_pathCells52) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells53 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, some w84, none, some w70, none, some w117, none, none,
  some w26, some w2, some w285, some w83, none, some w69, none, some w579, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, none, some w694,
  none, some w825, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w153, none, none, some w2745, none, none, some w1323,
  none, some w41, none, none, none, none, some w2744, none, none, some w1333, none, some w88,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w7916, none, some w10346, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w114,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1813, none, none,
  some w12493, none, none, some w4969, none, some w7819, none, none, none, none, some w23724, none,
  none, some w8411, none, some w9166, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1686, none, some w7815, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w10082
]
private def group9_pathWords53 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 434991899425, 0, 581519909665, 0,
  702637560865, 0, 0, 251665994770, 298089816850, 371390558530, 434991899410, 0, 581519909650,
  0, 702637560850, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 591147386725, 0, 700638136165, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 0, 0, 23207715617, 0, 0, 36344992545,
  0, 45507564577, 0, 0, 0, 0, 23207715602, 0, 0,
  36344992530, 0, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 36828170085, 0, 45418104677, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 611883569, 0, 0, 1450480417, 0, 0,
  2269750049, 0, 2744677409, 0, 0, 0, 0, 1450480402, 0,
  0, 2269750034, 0, 2744677394, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309169477, 0, 2736867173, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2838631544
]⟩

private def group9_seed53 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17904780460575, group9_pathWords53, 2, [0, 1, 4, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group9_pathWords53.checked 17904780460575 = true from checked_of_cells (cells := group9_pathCells53) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells54 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w84, none, some w70, none, some w13, none, none,
  none, some w2, none, some w83, none, some w69, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, some w127,
  none, some w178, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w1156, some w1216, some w320, some w1323,
  some w80, some w41, none, none, some w17, some w121, some w1174, some w1232, some w328, some w1333, some w85, some w204,
  none, none, none, none, some w280, none, none, none, some w16, some w92, none, none,
  none, none, some w156, some w22, none, none, none, none, none, none, none, none,
  none, some w191, some w21, some w2338, some w896, some w5869, none, none, none, none, none, none,
  some w222, some w23, none, some w918, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w12493, none, none, some w250, none, some w1944, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w631, none, some w4758, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2435
]
private def group9_pathWords54 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 434991899425, 0, 581519909665, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 434991899410, 0, 581519909650,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211885345, 27186991905, 31764095777, 36344992545,
  40926266145, 45507564577, 0, 0, 15729124674, 18630611730, 23211885330, 27186991890, 31764095762,
  36344992530, 40926266130, 45507564594, 0, 0, 0, 0, 23211885075, 0,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36827187045, 41390589797, 45417121637, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 0, 43774154870, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450480417, 0, 0,
  2271560481, 0, 2844214049, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309165637, 0, 2735884133, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2838570104
]⟩

private def group9_seed54 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17904780460599, group9_pathWords54, 3, [0, 4, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group9_pathWords54.checked 17904780460599 = true from checked_of_cells (cells := group9_pathCells54) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells55 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w915, some w84, some w59, some w70, none, some w208, none, none,
  none, some w2, none, some w83, none, some w69, none, some w207, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, some w127,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w1597, some w1216, some w1444, some w1323,
  some w1646, some w41, none, none, some w17, some w121, some w1616, some w1232, some w1465, some w1333, some w1621, some w3692,
  none, none, none, none, some w280, none, none, none, some w16, some w92, none, none,
  none, none, some w156, some w22, none, none, none, some w165, none, none, none, none,
  none, some w191, some w21, some w2338, some w160, some w475, none, none, none, none, none, none,
  some w222, some w23, none, some w1923, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w1999,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w12493, none, none, some w4751, none, some w1993, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2429, none, some w6870, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2435
]
private def group9_pathWords55 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 370350257185, 434991899425, 517983327265, 581519909665, 0,
  728118944545, 0, 0, 0, 298089816850, 0, 434991899410, 0, 581519909650,
  0, 728118944530, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 22708445985, 27186991905, 32367797025, 36344992545,
  40924177185, 45507564577, 0, 0, 15729124674, 18630611730, 22708445970, 27186991890, 32367797010,
  36344992530, 40924177170, 45507434034, 0, 0, 0, 0, 23211885075, 0,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 0, 0, 45507555620, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36827187045, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 0, 45507420470, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 45434877560,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450480417, 0, 0,
  2269471521, 0, 2839896865, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2271416901, 0, 2741471557, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2838570104
]⟩

private def group9_seed55 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17904780464663, group9_pathWords55, 3, [0, 4, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group9_pathWords55.checked 17904780464663 = true from checked_of_cells (cells := group9_pathCells55) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells56 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w1606, none, some w70, none, some w13, none, none,
  none, some w2, none, none, none, some w69, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, none, none, none, none, none, none, none, none, some w4, none, none,
  none, some w178, none, none, none, none, none, none, some w5, some w185, none, some w2230,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w1156, some w7867, some w320, some w1323,
  some w80, some w973, none, none, some w17, some w121, some w1174, some w7866, some w328, some w1333, some w85, some w993,
  none, none, none, none, some w280, some w2595, none, none, some w16, some w333, none, none,
  none, none, some w156, some w1970, none, none, none, none, none, none, none, none,
  none, some w191, some w21, none, none, some w1168, none, none, none, none, none, none,
  some w222, some w23, some w1250, some w4013, none, none, none, none, none, none, none, some w286,
  some w35, some w187, none, none, none, none, none, none, none, none, some w355, some w1771,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w5210, none, some w250, none, some w1671, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1942, none, some w926, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2018
]
private def group9_pathWords56 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 435815068705, 0, 581519909665, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 581519909650,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 0, 700386477910, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211885345, 27238417185, 31764095777, 36344992545,
  40926266145, 45507494689, 0, 0, 15729124674, 18630611730, 23211885330, 27238417170, 31764095762,
  36344992530, 40926266130, 45507494674, 0, 0, 0, 0, 23211885075, 27238416915,
  0, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23211880740,
  27238412580, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 0, 0, 43793352549, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 41390589302, 43793352534, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 45417121144,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737048865, 0,
  2271560481, 0, 2844218401, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2301699158, 0, 2838570070, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2735883640
]⟩

private def group9_seed56 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17904780722743, group9_pathWords56, 3, [0, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group9_pathWords56.checked 17904780722743 = true from checked_of_cells (cells := group9_pathCells56) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells57 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w84, none, some w70, none, some w117, none, none,
  none, some w2, none, some w83, none, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, none, none, none, none, none, none, none, none, some w4, none, some w127,
  none, some w178, none, none, none, none, none, none, some w5, some w1560, none, some w2230,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w2745, some w1216, some w320, some w1323,
  some w79, some w41, none, none, some w17, some w121, some w2744, some w1232, some w328, some w1333, none, some w456,
  none, none, none, none, some w280, some w2595, none, none, some w16, some w333, none, none,
  none, none, some w156, some w1970, none, none, none, none, none, none, none, none,
  none, some w191, some w21, some w2338, some w896, some w5869, none, none, none, none, none, none,
  some w222, some w23, some w5567, some w15446, none, none, none, none, none, none, none, some w286,
  some w35, some w187, none, none, none, none, none, none, none, none, some w355, some w1771,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w12521, none, some w10014, none, some w1671, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1942, none, some w926, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2435
]
private def group9_pathWords57 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434991899425, 0, 581519909665, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 434991899410, 0, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403670, 0, 700386477910, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23207715617, 27186991905, 31764095777, 36344992545,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 23207715602, 27186991890, 31764095762,
  36344992530, 0, 43914847554, 0, 0, 0, 0, 23211885075, 27238416915,
  0, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23211880740,
  27238412580, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36827187045, 41390589797, 45417121637, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 41390589782, 45417121622, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 45417121144,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1733595937, 0,
  2270466849, 0, 2844218401, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2301699158, 0, 2838570070, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2838570104
]⟩

private def group9_seed57 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17904780984855, group9_pathWords57, 3, [0, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group9_pathWords57.checked 17904780984855 = true from checked_of_cells (cells := group9_pathCells57) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells58 : List (Option (WordWitness 10)) := [
  none, some w597, some w1, some w3, some w6189, none, some w59, some w70, none, some w117, none, none,
  none, some w2, none, none, none, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, some w62, some w659, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w1279, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w306, none, none, none, none, none, none,
  none, none, none, none, none, some w11246, some w150, some w116, some w1597, some w7328, some w1444, some w1323,
  some w79, some w41, none, none, some w17, some w121, some w1616, none, some w1465, some w1333, none, some w456,
  none, none, none, none, some w280, none, some w2289, none, some w16, some w92, none, none,
  none, none, some w156, some w22, none, none, some w1345, some w165, none, none, none, none,
  none, some w191, some w21, none, some w160, some w475, none, none, none, none, none, none,
  some w222, some w23, none, some w4009, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w11604,
  none, none, none, none, none, none, none, none, none, some w2301, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w4539, some w3262, none, some w1993, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w6855, none, some w6426, none, none, none, none, none, none,
  none, none, none, some w12712
]
private def group9_pathWords58 : PathTable 10 := ⟨#[
  0, 173783947825, 251665994785, 298089816865, 363364513825, 0, 517983327265, 581519909665, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 662249698900, 726674208340, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700390655335, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700390532425,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10861496625, 15442793505, 18630611745, 22708445985, 27785468465, 32367797025, 36344992545,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 22708445970, 0, 32367797010,
  36344992530, 0, 43914847554, 0, 0, 0, 0, 23211885075, 0,
  31764087315, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 0, 39479440980, 45507555620, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 0, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 0, 43774415958, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 45438349608,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43797407049, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1985254177,
  2303025953, 0, 2839896865, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2302808935, 0, 2839679847,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2839896872
]⟩

private def group9_seed58 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17904784396823, group9_pathWords58, 3, [0, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group9_pathWords58.checked 17904784396823 = true from checked_of_cells (cells := group9_pathCells58) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells59 : List (Option (WordWitness 10)) := [
  none, some w597, some w1, some w3, some w1799, some w84, some w143, some w70, none, some w117, none, none,
  none, some w2, none, some w83, none, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, some w62, some w659, none, none, none, none, none, some w4, none, some w127,
  none, some w6222, none, none, none, none, none, none, some w5, none, some w260, some w4438,
  none, none, none, none, none, none, none, some w6, none, some w1279, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w306, none, none, none, none, none, none,
  none, none, none, none, none, some w11246, some w150, some w116, some w2745, some w1216, some w320, some w1323,
  some w79, some w41, none, none, some w17, some w121, some w2744, some w1232, some w328, some w1333, none, some w456,
  none, none, none, none, some w280, none, some w2289, none, some w16, some w92, none, none,
  none, none, some w156, some w22, none, none, some w1345, some w326, none, none, none, none,
  none, some w191, some w21, some w2338, some w1922, some w7985, none, none, none, none, none, none,
  some w222, some w23, some w7388, some w3411, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w2301, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w4539, some w4969, none, some w7819, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w4753, none, some w17768, none, none, none, none, none, none,
  none, none, none, some w2435
]
private def group9_pathWords59 : PathTable 10 := ⟨#[
  0, 173783947825, 251665994785, 298089816865, 371382852145, 434991899425, 508218087985, 581519909665, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 434991899410, 0, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 662249698900, 726674208340, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 700390655845, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249698390, 726674207830, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700390655335, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700390532425,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10861496625, 15442793505, 18630611745, 23207715617, 27186991905, 31764095777, 36344992545,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 23207715602, 27186991890, 31764095762,
  36344992530, 0, 43914847554, 0, 0, 0, 0, 23211885075, 0,
  31764087315, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 0, 39479440980, 43774408276, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36827187045, 41390606149, 45417137989, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 39479440470, 43774407766, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43797407049, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1985254177,
  2269750049, 0, 2744677409, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309165639, 0, 2735900999,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2838570104
]⟩

private def group9_seed59 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17904784654871, group9_pathWords59, 3, [0, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group9_pathWords59.checked 17904784654871 = true from checked_of_cells (cells := group9_pathCells59) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells60 : List (Option (WordWitness 10)) := [
  none, some w597, some w1, some w3, some w1799, some w15554, some w143, some w70, none, some w117, none, none,
  none, some w2, none, none, none, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, none, some w62, some w659, none, none, none, none, none, some w4, none, none,
  none, some w178, none, none, none, none, none, none, some w5, some w185, none, some w2230,
  none, none, none, none, none, none, none, some w6, none, some w1279, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w306, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w2972, some w320, some w1323,
  none, some w41, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w222, some w23, none, some w4009, none, none, none, none, none, none, none, some w286,
  none, some w10316, none, none, none, none, none, none, none, none, none, some w1771,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w12521, some w4539, some w10014, none, some w1671, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w4541, some w1942, none, some w926, none, none, none, none,
  none, none, none, some w7795, none, some w8448, none, none, none, none, none, none,
  none, none, none, some w2018
]
private def group9_pathWords60 : PathTable 10 := ⟨#[
  0, 173783947825, 251665994785, 298089816865, 371382852145, 435807361585, 508218087985, 581519909665, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 662249698900, 726674208340, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 0, 700386477910, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700390655335, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700390532425,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 27737563937, 31764095777, 36344992545,
  0, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 0, 43774415958, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 0, 43774415959, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 45417121144,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1733595937, 1985254177,
  2270466849, 0, 2844218401, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2022909014, 2301699158, 0, 2838570070, 0,
  0, 0, 0, 0, 0, 0, 2301699159, 0, 2838570071,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2735883640
]⟩

private def group9_seed60 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17904784917015, group9_pathWords60, 2, [0, 5, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group9_pathWords60.checked 17904784917015 = true from checked_of_cells (cells := group9_pathCells60) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells61 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1027, none, none, some w70, some w38, some w616, none, none,
  some w26, some w2, some w5057, none, none, some w69, some w354, some w615, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, none, none,
  none, some w1331, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w408, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w153, none, none, none, none, none, some w1323,
  some w1980, some w283, none, none, none, none, none, none, none, some w1333, some w1997, some w771,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w972, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, some w1812, none, none,
  none, none, none, some w751, some w193, some w11196, none, none, none, none, none, none,
  none, some w894, some w398, some w6872, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w7800, some w1141, none, none, none, none, none, none, none, none,
  none, some w4553
]
private def group9_pathWords61 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371384292385, 0, 0, 581519909665, 662372242465,
  727013884705, 0, 0, 251665994770, 298089816850, 371384292370, 0, 0, 581519909650,
  662372242450, 727013884690, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 726958049125, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 0, 0, 0, 0, 0, 36344992545,
  39819117345, 43896951841, 0, 0, 0, 0, 0, 0, 0,
  36344992530, 39819117330, 43896951826, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 39494899320, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609646641, 0, 0, 0, 0, 0,
  2271560241, 2557891617, 2743559489, 0, 0, 0, 0, 0, 0,
  0, 2271559986, 2557891602, 2743559490, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2467583608,
  2736019064, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2743559497
]⟩

private def group9_seed61 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17904788587039, group9_pathWords61, 2, [0, 1, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group9_pathWords61.checked 17904788587039 = true from checked_of_cells (cells := group9_pathCells61) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells62 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1027, none, some w59, some w70, some w38, some w616, none, none,
  none, some w2, none, none, none, some w69, none, some w615, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w1597, some w5534, some w1444, some w1323,
  some w1980, some w1404, none, none, some w17, some w121, some w1616, none, some w1465, some w1333, some w1997, some w3689,
  none, none, none, none, some w280, none, none, none, some w16, some w92, none, none,
  none, none, some w156, some w22, none, none, none, some w165, none, none, none, none,
  none, some w191, some w21, none, some w160, some w475, none, none, none, none, none, none,
  some w222, some w23, none, some w192, none, none, none, none, none, none, none, some w272,
  some w170, some w187, none, none, none, none, none, none, none, none, some w347, some w1999,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w3262, some w2528, some w1993, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w24576, some w6428, none, none, none, none, none, none, none, none,
  none, some w4553
]
private def group9_pathWords62 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371384292385, 0, 517983327265, 581519909665, 662372242465,
  727013884705, 0, 0, 0, 298089816850, 0, 0, 0, 581519909650,
  0, 727013884690, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 22708445985, 27786908705, 32367797025, 36344992545,
  39819117345, 45503370273, 0, 0, 15729124674, 18630611730, 22708445970, 0, 32367797010,
  36344992530, 39819117330, 45438367794, 0, 0, 0, 0, 23211885075, 0,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 0, 0, 45507555620, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 0, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 0, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 40853718375, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 45434877560,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2303025953, 2553697313, 2839896865, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2485204600,
  2839688824, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2743559497
]⟩

private def group9_seed62 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17904788591127, group9_pathWords62, 3, [0, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group9_pathWords62.checked 17904788591127 = true from checked_of_cells (cells := group9_pathCells62) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells63 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1027, none, none, some w70, some w38, some w616, none, none,
  none, some w2, none, none, none, some w69, none, some w615, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, none,
  none, some w1331, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w1790, some w1995, some w1765,
  some w1980, some w1772, none, none, some w17, some w121, some w15, some w1762, some w2119, some w1743, some w1997, some w1748,
  none, none, none, none, some w280, none, none, none, some w16, some w92, none, none,
  none, none, some w156, some w22, none, none, none, none, none, none, none, none,
  none, some w191, some w21, some w2391, some w4170, some w189, none, none, none, none, none, none,
  some w222, some w23, some w181, some w192, none, none, none, none, none, none, none, some w272,
  some w170, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w5214, some w8423, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1991, some w14817, none, none, none, none, none, none, none, none,
  none, some w4553
]
private def group9_pathWords63 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371384292385, 0, 0, 581519909665, 662372242465,
  727013884705, 0, 0, 0, 298089816850, 0, 0, 0, 581519909650,
  0, 727013884690, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 726958049125, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27189080865, 31764087585, 36848431905,
  39819117345, 45438366497, 0, 0, 15729124674, 18630611730, 23211909906, 27189080850, 31764087570,
  36848431890, 39819117330, 45438366482, 0, 0, 0, 0, 23211885075, 0,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36844943205, 39763281765, 45507351109, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 40922850390, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 40853718375, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2205570081, 2488693537, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2468632184,
  2839897912, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2743559497
]⟩

private def group9_seed63 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17904788718103, group9_pathWords63, 3, [0, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group9_pathWords63.checked 17904788718103 = true from checked_of_cells (cells := group9_pathCells63) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

def batch57 : Array (CliqueBoxSeed 10 3 7 8 (by decide)) :=
  #[group9_seed0, group9_seed1, group9_seed2, group9_seed3, group9_seed4, group9_seed5, group9_seed6, group9_seed7, group9_seed8, group9_seed9, group9_seed10, group9_seed11, group9_seed12, group9_seed13, group9_seed14, group9_seed15, group9_seed16, group9_seed17, group9_seed18, group9_seed19, group9_seed20, group9_seed21, group9_seed22, group9_seed23, group9_seed24, group9_seed25, group9_seed26, group9_seed27, group9_seed28, group9_seed29, group9_seed30, group9_seed31, group9_seed32, group9_seed33, group9_seed34, group9_seed35, group9_seed36, group9_seed37, group9_seed38, group9_seed39, group9_seed40, group9_seed41, group9_seed42, group9_seed43, group9_seed44, group9_seed45, group9_seed46, group9_seed47, group9_seed48, group9_seed49, group9_seed50, group9_seed51, group9_seed52, group9_seed53, group9_seed54, group9_seed55, group9_seed56, group9_seed57, group9_seed58, group9_seed59, group9_seed60, group9_seed61, group9_seed62, group9_seed63]

end RamseyC11.CliqueProfiles.Ear3Length8
end

section
namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 8192
set_option maxHeartbeats 0

open ExactPathReplay TrianglePathBank

private def group10_pathCells0 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1027, some w84, none, some w70, some w38, some w616, none, none,
  none, some w2, none, some w83, none, some w69, none, some w615, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, some w127,
  none, some w568, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w7315, some w1216, some w1995, some w1323,
  some w1980, some w283, none, none, some w17, some w121, some w7314, some w1232, some w2119, some w1333, some w1997, some w3689,
  none, none, none, none, some w280, none, none, none, some w16, some w92, none, none,
  none, none, some w156, some w22, none, none, none, none, none, none, none, none,
  none, some w191, some w21, some w2338, some w2392, some w5869, none, none, none, none, none, none,
  some w222, some w23, none, some w192, none, none, none, none, none, none, none, some w272,
  some w170, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w4969, some w193, some w8452, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1867, some w2435, none, none, none, none, none, none, none, none,
  none, some w4553
]
private def group10_pathWords0 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371384292385, 434991899425, 0, 581519909665, 662372242465,
  727013884705, 0, 0, 0, 298089816850, 0, 434991899410, 0, 581519909650,
  0, 727013884690, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 728048486245, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23207707425, 27186991905, 31764087585, 36344992545,
  39819117345, 43896951841, 0, 0, 15729124674, 18630611730, 23207707410, 27186991890, 31764087570,
  36344992530, 39819117330, 45438367794, 0, 0, 0, 0, 23211885075, 0,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36827187045, 40853718885, 45417121637, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 0, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 40853718375, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2269750049, 2557891617, 2840036129, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586911864,
  2838570104, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2743559497
]⟩

private def group10_seed0 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17904788849175, group10_pathWords0, 3, [0, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group10_pathWords0.checked 17904788849175 = true from checked_of_cells (cells := group10_pathCells0) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells1 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1228, none, some w132, some w70, none, some w117, none, none,
  some w26, some w2, some w1227, none, some w131, some w69, none, some w579, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, none, none,
  some w650, some w3576, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w6897, some w2147, some w1108, some w1323,
  some w79, some w41, none, none, some w613, some w121, some w6896, some w2146, some w1157, some w1333, some w124, some w88,
  none, none, none, none, some w280, none, none, none, some w16, some w93, none, none,
  none, none, some w656, some w82, none, none, none, none, none, none, none, none,
  none, some w773, some w86, none, some w6936, some w1542, none, none, none, none, none, none,
  some w832, some w90, some w1873, some w10347, none, none, none, none, none, none, none, some w870,
  some w113, some w795, none, none, none, none, none, none, none, none, some w972, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w1840, none,
  none, none, none, some w1760, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w12652
]
private def group10_pathWords1 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371385279265, 0, 508224447265, 581519909665, 0,
  702637560865, 0, 0, 251665994770, 298089816850, 371385279250, 0, 508224447250, 581519909650,
  0, 702637560850, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 662265169765, 726689679205, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211578145, 27787895585, 31764026145, 36344992545,
  40926265905, 45507564577, 0, 0, 15442793490, 18630611730, 23211578130, 27787895570, 31764026130,
  36344992530, 40926265650, 45507564562, 0, 0, 0, 0, 23211885075, 0,
  0, 0, 40926265875, 45507564563, 0, 0, 0, 0, 23211880980,
  27793175060, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27792712005, 32373940549, 0, 39494911845, 43789879141, 0, 0, 0,
  0, 0, 0, 32366531670, 36946711638, 41391573110, 45418104950, 0, 0,
  0, 0, 0, 0, 0, 36828169575, 41391572327, 45418104167, 0,
  0, 0, 0, 0, 0, 0, 0, 39494899320, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1450742546, 0,
  0, 0, 0, 2844222786, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2736031589
]⟩

private def group10_seed1 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17904796975647, group10_pathWords1, 3, [1, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group10_pathWords1.checked 17904796975647 = true from checked_of_cells (cells := group10_pathCells1) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells2 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1228, none, some w132, some w70, none, some w117, none, none,
  none, some w2, some w1227, none, some w131, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, none,
  some w196, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w1597, some w2147, some w1444, some w1323,
  some w4615, some w1750, none, none, some w17, some w121, some w1616, some w2146, some w1465, some w1333, none, some w1749,
  none, none, none, none, some w280, none, none, none, some w16, some w92, none, none,
  none, none, some w156, some w22, none, none, none, some w165, none, none, none, none,
  none, some w191, some w21, none, some w160, some w475, none, none, none, none, none, none,
  some w222, some w23, some w882, some w4181, none, none, none, none, none, none, none, some w272,
  some w35, some w1796, none, none, none, none, none, none, none, none, some w347, some w1999,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w3952, none, none, none, none, some w1993, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w12704
]
private def group10_pathWords2 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371385279265, 0, 508224447265, 581519909665, 0,
  702637560865, 0, 0, 0, 298089816850, 371385279250, 0, 508224447250, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 22708445985, 27787895585, 32367797025, 36344992545,
  41396175905, 45504357153, 0, 0, 15729124674, 18630611730, 22708445970, 27787895570, 32367797010,
  36344992530, 0, 45504357138, 0, 0, 0, 0, 23211885075, 0,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 0, 0, 45507555620, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 0, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 41390590070, 45417121910, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45504140135, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 45434877560,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1418158881, 0, 0,
  0, 0, 2839896865, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2838919237
]⟩

private def group10_seed2 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17904796979735, group10_pathWords2, 3, [0, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group10_pathWords2.checked 17904796979735 = true from checked_of_cells (cells := group10_pathCells2) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells3 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1228, none, some w132, some w70, none, some w117, none, none,
  none, some w2, some w1227, none, some w131, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w211, none,
  some w196, some w1425, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w6897, some w2147, some w1108, some w1323,
  some w79, some w41, none, none, some w17, some w121, some w6896, some w2146, some w1157, some w1333, none, some w456,
  none, none, none, none, some w280, none, none, none, some w16, some w445, none, none,
  none, none, some w156, some w22, none, none, none, none, none, none, none, none,
  none, some w191, some w21, some w871, some w3065, some w734, none, none, none, none, none, none,
  some w321, some w23, some w882, some w4181, none, none, none, none, none, none, none, some w376,
  some w35, some w187, none, none, none, none, none, none, none, none, some w509, some w1795,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w12492, none, none, none, none, some w1843, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w3264
]
private def group10_pathWords3 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371385279265, 0, 508224447265, 581519909665, 0,
  702637560865, 0, 0, 0, 298089816850, 371385279250, 0, 508224447250, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 0, 662249441125, 726673950565, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211578145, 27787895585, 31764026145, 36344992545,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 23211578130, 27787895570, 31764026130,
  36344992530, 0, 43914847554, 0, 0, 0, 0, 23211885075, 0,
  0, 0, 40926265875, 45507559955, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36946650213, 39479183205, 43774150501, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 41390590070, 45417121910, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 45417121400,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1447596833, 0, 0,
  0, 0, 2844222497, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2744677957
]⟩

private def group10_seed3 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17904796983831, group10_pathWords3, 3, [0, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group10_pathWords3.checked 17904796983831 = true from checked_of_cells (cells := group10_pathCells3) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells4 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1228, none, some w132, some w70, none, some w1516, none, none,
  none, some w2, some w1227, none, some w131, some w69, none, some w1515, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, none,
  some w196, some w1937, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w6897, some w1790, some w1108, some w1765,
  some w2023, some w1772, none, none, some w17, some w121, some w6896, some w1762, some w1157, some w1743, some w2298, some w1748,
  none, none, none, none, some w280, none, none, none, some w16, some w92, none, none,
  none, none, some w156, some w22, none, none, none, none, none, none, none, none,
  none, some w191, some w21, some w2391, some w3408, some w189, none, none, none, none, none, none,
  some w222, some w23, some w181, some w523, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w5482, none, none, none, none, some w17902, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1539
]
private def group10_pathWords4 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371385279265, 0, 508224447265, 581519909665, 0,
  728069731105, 0, 0, 0, 298089816850, 371385279250, 0, 508224447250, 581519909650,
  0, 728069731090, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 728066242405, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211578145, 27189080865, 31764026145, 36848431905,
  40874963745, 45438366497, 0, 0, 15729124674, 18630611730, 23211578130, 27189080850, 31764026130,
  36848431890, 40874963730, 45438366482, 0, 0, 0, 0, 23211885075, 0,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36844943205, 40871475045, 45507351109, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1419277089, 0, 0,
  0, 0, 2840097569, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844209733
]⟩

private def group10_seed4 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17904797106711, group10_pathWords4, 3, [0, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group10_pathWords4.checked 17904797106711 = true from checked_of_cells (cells := group10_pathCells4) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells5 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1228, some w84, some w132, some w70, none, some w117, none, none,
  none, some w2, some w1227, some w83, some w131, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, some w127,
  some w196, some w1425, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w6897, some w1216, some w1108, some w1323,
  some w79, some w41, none, none, some w17, some w121, some w6896, some w1232, some w1157, some w1333, none, some w456,
  none, none, none, none, some w280, none, none, none, some w16, some w92, none, none,
  none, none, some w156, some w22, none, none, none, none, none, none, none, none,
  none, some w191, some w21, some w2338, some w896, some w5869, none, none, none, none, none, none,
  some w222, some w23, some w882, some w4181, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w12493, none, none, none, none, some w7819, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w4758
]
private def group10_pathWords5 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371385279265, 434991899425, 508224447265, 581519909665, 0,
  702637560865, 0, 0, 0, 298089816850, 371385279250, 434991899410, 508224447250, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 662249441125, 726673950565, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211578145, 27186991905, 31764026145, 36344992545,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 23211578130, 27186991890, 31764026130,
  36344992530, 0, 43914847554, 0, 0, 0, 0, 23211885075, 0,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36827187045, 41390589797, 45417121637, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 41390590070, 45417121910, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450480417, 0, 0,
  0, 0, 2744677409, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2735884133
]⟩

private def group10_seed5 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17904797237783, group10_pathWords5, 3, [0, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group10_pathWords5.checked 17904797237783 = true from checked_of_cells (cells := group10_pathCells5) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells6 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1228, some w9427, some w132, some w70, none, some w117, none, none,
  none, some w2, some w1227, some w9426, some w131, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, none, none, none, none, none, none, none, none, some w4, none, none,
  some w196, some w1425, none, none, none, none, none, none, some w5, some w185, some w1986, some w10473,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, none, none, none, some w26761, some w1108, some w1323,
  none, none, none, none, none, none, none, some w26760, some w1157, some w1333, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w222, some w23, none, none, none, none, none, none, none, none, none, some w286,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w7759, none, none,
  none, some w12521, some w4539, some w10014, none, none, none, none, none, none, none, some w23875,
  some w9995, some w17510, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w4541, some w1942, none, none, none, none, none, none,
  none, none, none, some w7795
]
private def group10_pathWords6 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371385279265, 435809788705, 508224447265, 581519909665, 0,
  702637560865, 0, 0, 0, 298089816850, 371385279250, 435809788690, 508224447250, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 726673950565, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 662249441110, 726673950550, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 0, 0, 0, 27238109985, 31764026145, 36344992545,
  0, 0, 0, 0, 0, 0, 0, 27238109970, 31764026130,
  36344992530, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609716529, 0, 0, 0, 1733595937, 1985254177,
  2270466849, 0, 0, 0, 0, 0, 0, 0, 1733595922,
  1985254162, 2270466834, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2022909014, 2301699158, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2301699159
]⟩

private def group10_seed6 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17904797499927, group10_pathWords6, 2, [0, 1, 5, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group10_pathWords6.checked 17904797499927 = true from checked_of_cells (cells := group10_pathCells6) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells7 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1228, none, some w132, some w70, some w38, some w616, none, none,
  none, some w2, some w1227, none, some w131, some w69, none, some w615, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, none,
  some w196, some w1331, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w6897, some w2147, some w1995, some w1323,
  some w1980, some w283, none, none, some w17, some w121, some w6896, some w2146, some w2119, some w1333, some w1997, some w3689,
  none, none, none, none, some w280, none, none, none, some w16, some w92, none, none,
  none, none, some w156, some w22, none, none, none, none, none, none, none, none,
  none, some w191, some w21, none, some w4170, some w7428, none, none, none, none, none, none,
  some w222, some w23, some w882, some w192, none, none, none, none, none, none, none, some w272,
  some w170, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, some w1812, none, some w295,
  some w1106, none, none, none, none, none, none, none, none, some w1498, some w1840, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1990
]
private def group10_pathWords7 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371385279265, 0, 508224447265, 581519909665, 662372242465,
  727013884705, 0, 0, 0, 298089816850, 371385279250, 0, 508224447250, 581519909650,
  0, 727013884690, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 726958049125, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211578145, 27787895585, 31764087585, 36344992545,
  39819117345, 43896951841, 0, 0, 15729124674, 18630611730, 23211578130, 27787895570, 31764087570,
  36344992530, 39819117330, 45438367794, 0, 0, 0, 0, 23211885075, 0,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 0, 39763281765, 45435029349, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 41390590070, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 40853718375, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609646641, 0, 1164411681, 1450742561, 0, 0,
  0, 0, 0, 0, 0, 0, 1164411666, 1450742546, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450717476
]⟩

private def group10_seed7 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17904805364247, group10_pathWords7, 3, [0, 1, 3, 4]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group10_pathWords7.checked 17904805364247 = true from checked_of_cells (cells := group10_pathCells7) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells8 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, some w299, some w2907, some w70, none, some w117, none, none,
  some w26, some w2, some w285, some w298, some w2834, some w69, none, some w579, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w27, none,
  some w699, none, none, none, none, none, none, none, none, some w31, none, none,
  none, some w825, none, none, none, none, none, none, some w34, none, some w813, some w5919,
  none, none, none, none, none, none, none, some w39, none, some w8083, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w153, none, none, none, none, some w320, some w1323,
  none, some w41, none, none, none, none, none, none, some w328, some w1333, none, some w88,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w870,
  none, some w795, none, none, none, none, none, none, none, none, none, some w114,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w2958, none, none,
  none, none, some w4539, some w6401, none, some w4977, none, none, none, none, none, none,
  some w9995, some w10013, none, some w6873, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w8418, none, some w936, none, none, none, none, none, none,
  none, none, none, some w14808
]
private def group10_pathWords8 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 444617827105, 508292641345, 581519909665, 0,
  702637560865, 0, 0, 251665994770, 298089816850, 371390558530, 444617827090, 508292641090, 581519909650,
  0, 702637560850, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  508292641300, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 700638136165, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662265157750, 726689667190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700638135655, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 0, 0, 0, 0, 31764095777, 36344992545,
  0, 45507564577, 0, 0, 0, 0, 0, 0, 31764095762,
  36344992530, 0, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36828169575, 0, 45418104167, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609786417, 0, 0, 0, 0, 1985254177,
  2236195617, 0, 2744669217, 0, 0, 0, 0, 0, 0,
  1985254162, 2236195602, 0, 2744669202, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2301707623, 0, 2736866663,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2838631512
]⟩

private def group10_seed8 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17904813752863, group10_pathWords8, 2, [0, 1, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group10_pathWords8.checked 17904813752863 = true from checked_of_cells (cells := group10_pathCells8) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells9 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w299, some w440, some w70, none, some w13, none, none,
  none, some w2, none, some w298, none, some w69, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w112, none, none, none, none, none, none, none, none, some w4, none, none,
  none, some w178, none, none, none, none, none, none, some w5, none, some w129, some w1094,
  none, none, none, none, none, none, none, some w6, none, some w888, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w1156, some w6906, some w7346, some w1323,
  some w80, some w41, none, none, some w17, some w121, some w1174, some w6905, some w7345, some w1333, some w85, some w204,
  none, none, none, none, some w280, none, some w2599, none, some w16, some w92, none, none,
  none, none, some w156, some w406, some w1705, none, none, none, none, none, none, none,
  none, some w191, some w21, none, none, some w1168, none, none, none, none, none, none,
  some w222, some w23, some w2894, some w5579, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1895, some w4539, none, none, some w1538, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w4541, none, none, some w926, none, none, none, none,
  none, none, none, none, none, some w351
]
private def group10_pathWords9 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 444617827105, 508292641825, 581519909665, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 444617827090, 0, 581519909650,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  508292641060, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 726673938550, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386477415, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211885345, 27788612385, 31768265505, 36344992545,
  40926266145, 45507564577, 0, 0, 15729124674, 18630611730, 23211885330, 27788612370, 31768265490,
  36344992530, 40926266130, 45507564594, 0, 0, 0, 0, 23211885075, 0,
  31768265235, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27256303908, 31768260900, 0, 0, 0, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 0, 0, 43793352549, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 39479171190, 43774154838, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1736786721, 1985254177,
  0, 0, 2844082977, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2022909014, 0, 0, 2838570070, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2735883623
]⟩

private def group10_seed9 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17904813752887, group10_pathWords9, 3, [0, 5, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group10_pathWords9.checked 17904813752887 = true from checked_of_cells (cells := group10_pathCells9) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells10 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w3181, some w299, some w59, some w70, some w695, some w1912, none, none,
  none, some w2, none, some w298, none, some w69, none, some w1911, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w112, none, none, none, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, some w129, some w1094,
  none, none, none, none, none, none, none, some w6, none, some w309, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w1597, some w6906, some w1444, some w1323,
  some w11469, some w41, none, none, some w17, some w121, some w1616, some w6905, some w1465, some w1333, some w11468, some w15458,
  none, none, none, none, some w280, none, some w2599, none, some w16, some w92, none, none,
  none, none, some w156, some w406, some w1705, none, none, some w2550, none, none, none, none,
  none, some w191, some w21, none, some w160, some w475, none, none, none, none, none, none,
  some w222, some w23, some w2894, some w2303, none, none, none, none, none, none, none, some w272,
  some w2393, some w4183, none, none, none, none, none, none, none, none, some w347, some w13223,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w3262, some w2017, some w1993, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w3811, some w5508, none, none, none, none, none, none, none, none,
  none, some w17806
]
private def group10_pathWords10 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 379940672545, 444617827105, 517983327265, 581519909665, 662338819105,
  727015973665, 0, 0, 0, 298089816850, 0, 444617827090, 0, 581519909650,
  0, 727015973650, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  508292641060, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 726673938550, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728085173095, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 22708445985, 27788612385, 32367797025, 36344992545,
  39821206305, 45507564577, 0, 0, 15729124674, 18630611730, 22708445970, 27788612370, 32367797010,
  36344992530, 39821206290, 45438498354, 0, 0, 0, 0, 23211885075, 0,
  31768265235, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27256303908, 31768260900, 0, 0, 45505458468, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 0, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 39479171190, 45505323318, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 40890405735, 45505323879, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 45434877528,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2303025953, 2587251745, 2839896865, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586911832,
  2838570072, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2741470537
]⟩

private def group10_seed10 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17904813756951, group10_pathWords10, 3, [0, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group10_pathWords10.checked 17904813756951 = true from checked_of_cells (cells := group10_pathCells10) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells11 : List (Option (WordWitness 10)) := [
  none, some w597, some w1, some w3, some w1799, some w299, some w5613, some w70, none, some w117, none, none,
  none, some w2, none, some w298, none, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w112, none, some w62, some w659, none, none, none, none, none, some w4, none, none,
  none, some w178, none, none, none, none, none, none, some w5, none, some w129, some w1094,
  none, none, none, none, none, none, none, some w6, none, some w1279, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w306, none, none, none, none, none, none,
  none, none, none, none, none, some w11246, some w150, some w116, some w14, some w6906, some w320, some w1323,
  some w79, some w41, none, none, some w17, some w121, some w15, some w6905, some w328, some w1333, none, some w456,
  none, none, none, none, some w280, none, some w2599, none, some w16, some w92, none, none,
  none, none, some w156, some w406, some w1705, none, some w1345, some w326, none, none, none, none,
  none, some w191, some w21, none, some w282, some w1603, none, none, none, none, none, none,
  some w222, some w23, some w2894, some w4009, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w2301, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w4539, some w6401, none, some w4977, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2244, none, some w351, none, none, none, none, none, none,
  none, none, none, some w5508
]
private def group10_pathWords11 : PathTable 10 := ⟨#[
  0, 173783947825, 251665994785, 298089816865, 371382852145, 444617827105, 508284934705, 581519909665, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 444617827090, 0, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  508292641060, 0, 662249698900, 726674208340, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 726673938550, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700390655335, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700390532425,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10861496625, 15442793505, 18630611745, 23211909921, 27788612385, 31764095777, 36344992545,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 27788612370, 31764095762,
  36344992530, 0, 43914847554, 0, 0, 0, 0, 23211885075, 0,
  31768265235, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27256303908, 31768260900, 0, 39479440980, 43774408276, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 0, 41390606181, 45417138021, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 39479171190, 43774415958, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43797407049, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1985254177,
  2236195617, 0, 2744669217, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2301773159, 0, 2735883623,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2838570072
]⟩

private def group10_seed11 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17904817947159, group10_pathWords11, 3, [0, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group10_pathWords11.checked 17904817947159 = true from checked_of_cells (cells := group10_pathCells11) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells12 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1027, some w299, some w3187, some w70, some w38, some w616, none, none,
  none, some w2, none, some w298, none, some w69, none, some w615, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w112, none, none, none, none, none, none, none, none, some w4, none, none,
  none, some w1331, none, none, none, none, none, none, some w5, none, some w129, some w1094,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w6906, some w1995, some w1323,
  some w1980, some w283, none, none, some w17, some w121, some w15, some w6905, some w2119, some w1333, some w1997, some w3689,
  none, none, none, none, some w280, none, some w2599, none, some w16, some w92, none, none,
  none, none, some w156, some w406, some w1705, none, none, none, none, none, none, none,
  none, some w191, some w21, none, some w4170, some w7428, none, none, none, none, none, none,
  some w222, some w23, some w2894, some w192, none, none, none, none, none, none, none, some w272,
  some w170, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w9108, none, none, some w193, some w10085, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1386, some w926, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4553
]
private def group10_pathWords12 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371384292385, 444617827105, 508286374945, 581519909665, 662372242465,
  727013884705, 0, 0, 0, 298089816850, 0, 444617827090, 0, 581519909650,
  0, 727013884690, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  508292641060, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 726958049125, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 726673938550, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27788612385, 31764087585, 36344992545,
  39819117345, 43896951841, 0, 0, 15729124674, 18630611730, 23211909906, 27788612370, 31764087570,
  36344992530, 39819117330, 45438367794, 0, 0, 0, 0, 23211885075, 0,
  31768265235, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27256303908, 31768260900, 0, 0, 0, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 0, 39763281765, 45435029349, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 39479171190, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 40853718375, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1699316513, 0,
  0, 2557891617, 2839905057, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2553357398, 2838570070, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2743559497
]⟩

private def group10_seed12 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17904822141463, group10_pathWords12, 3, [0, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group10_pathWords12.checked 17904822141463 = true from checked_of_cells (cells := group10_pathCells12) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells13 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1228, some w299, some w10411, some w70, none, some w117, none, none,
  none, some w2, some w1227, some w298, some w10410, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w112, none, none, none, none, none, none, none, none, some w4, none, none,
  some w196, some w1425, none, none, none, none, none, none, some w5, none, some w129, some w1094,
  none, none, none, none, none, none, none, some w6, some w2617, some w11770, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w6897, some w6906, some w27215, some w1323,
  some w79, some w41, none, none, some w17, some w121, some w6896, some w6905, some w27214, some w1333, none, some w456,
  none, none, none, none, some w280, none, some w2599, none, some w16, some w92, none, none,
  none, none, some w156, some w406, some w1705, none, none, none, none, none, none, none,
  none, some w191, some w21, none, some w3065, some w734, none, none, none, none, none, none,
  some w222, some w23, some w4608, some w13218, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w4539, none, none, some w4977, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w351
]
private def group10_pathWords13 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371385279265, 444617827105, 508287361825, 581519909665, 0,
  702637560865, 0, 0, 0, 298089816850, 371385279250, 444617827090, 508287361810, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  508292641060, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 726673950565, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 726673938550, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249440615, 726673950055, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211578145, 27788612385, 31767958305, 36344992545,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 23211578130, 27788612370, 31767958290,
  36344992530, 0, 43914847554, 0, 0, 0, 0, 23211885075, 0,
  31768265235, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27256303908, 31768260900, 0, 0, 0, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 0, 39479183205, 43774150501, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 41390590038, 45417121878, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1985254177,
  0, 0, 2744669217, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2735883623
]⟩

private def group10_seed13 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17904830530071, group10_pathWords13, 3, [0, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group10_pathWords13.checked 17904830530071 = true from checked_of_cells (cells := group10_pathCells13) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells14 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, none, some w2038, some w70, none, some w117, none, none,
  some w26, some w2, some w285, none, some w2037, some w69, none, some w579, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, some w944, none,
  none, some w825, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w1102, some w7508, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w153, none, none, none, none, some w9266, some w1323,
  none, some w41, none, none, none, none, none, none, some w9265, some w1333, none, some w88,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w870,
  none, some w795, none, none, none, none, none, none, none, none, none, some w11599,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w7758, none, none,
  none, none, some w4539, some w24243, none, some w1918, none, none, none, none, none, none,
  some w9995, some w24242, none, some w4324, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w8418, none, some w936, none, none, none, none, none, none,
  none, none, none, some w9156
]
private def group10_pathWords14 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 0, 517095400225, 581519909665, 0,
  702637560865, 0, 0, 251665994770, 298089816850, 371390558530, 0, 517095400210, 581519909650,
  0, 702637560850, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 509115310405, 0, 0, 700638136165, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662265157255, 726689666695, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 0, 0, 0, 0, 32318460705, 36344992545,
  0, 45507564577, 0, 0, 0, 0, 0, 0, 32318460690,
  36344992530, 0, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36828169575, 0, 45418104167, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 45418104168,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609650993, 0, 0, 0, 0, 1985254177,
  2253689633, 0, 2844152865, 0, 0, 0, 0, 0, 0,
  1985254162, 2253689618, 0, 2844152850, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2301707623, 0, 2736866663,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2736866664
]⟩

private def group10_seed14 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17904847307295, group10_pathWords14, 2, [0, 1, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group10_pathWords14.checked 17904847307295 = true from checked_of_cells (cells := group10_pathCells14) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells15 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, none, some w2038, some w70, none, some w13, none, none,
  none, some w2, none, none, some w2037, some w69, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w198, none,
  none, some w178, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, some w1594, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, none, none, none, none, some w9266, some w1323,
  none, some w1334, none, none, none, none, none, none, some w9265, some w1333, none, some w1358,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w272,
  none, some w187, none, none, none, none, none, none, none, none, none, some w1648,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w7758, none, none,
  none, none, some w1499, some w250, none, some w1918, none, none, none, none, none, none,
  some w6054, some w1021, none, some w12735, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2244, none, some w351, none, none, none, none, none, none,
  none, none, none, some w2245
]
private def group10_pathWords15 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 0, 517095400225, 581519909665, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 517095400210, 581519909650,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 726673938055, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 0, 0, 0, 0, 32318460705, 36344992545,
  0, 45506446113, 0, 0, 0, 0, 0, 0, 32318460690,
  36344992530, 0, 45506446098, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 0, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 45417121128,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609650993, 0, 0, 0, 0, 2019902241,
  2271560481, 0, 2844152865, 0, 0, 0, 0, 0, 0,
  2019902226, 2271560466, 0, 2844152882, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2301773159, 0, 2735883623,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2735883624
]⟩

private def group10_seed15 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17904847307319, group10_pathWords15, 2, [0, 1, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group10_pathWords15.checked 17904847307319 = true from checked_of_cells (cells := group10_pathCells15) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells16 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w2038, some w70, none, some w117, none, none,
  none, some w2, none, none, some w2037, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w198, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, some w1594, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w1597, none, some w1444, some w1323,
  some w79, some w41, none, none, some w17, some w121, some w1616, none, some w1465, some w1333, none, some w456,
  none, none, none, none, some w280, none, none, none, some w16, some w392, none, none,
  none, none, some w156, some w22, some w484, none, none, some w165, none, none, none, none,
  none, some w191, some w1974, none, some w160, some w2084, none, none, none, none, none, none,
  some w222, some w23, none, some w918, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w348, some w1648,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w4539, some w3262, none, some w1993, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w6855, none, some w6426, none, none, none, none, none, none,
  none, none, none, some w14813
]
private def group10_pathWords16 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 517095400225, 581519909665, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 517095400210, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 726673938055, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 22708445985, 0, 32367797025, 36344992545,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 22708445970, 0, 32367797010,
  36344992530, 0, 43914847554, 0, 0, 0, 0, 23211885075, 0,
  0, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23211880740,
  27793174820, 31819706660, 0, 0, 45507555620, 0, 0, 0, 0,
  0, 27792708165, 31819240005, 0, 40926122565, 45506302533, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 0, 43774154870, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 45417121128,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1985254177,
  2303025953, 0, 2839896865, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2302808935, 0, 2839679847,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2839679848
]⟩

private def group10_seed16 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17904847311383, group10_pathWords16, 3, [0, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group10_pathWords16.checked 17904847311383 = true from checked_of_cells (cells := group10_pathCells16) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells17 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, some w2038, some w70, none, some w117, none, none,
  none, some w2, some w136, none, some w2037, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w198, none,
  none, some w178, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, some w1594, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w1319, none, some w9266, some w1323,
  some w79, some w41, none, none, some w17, some w121, some w1412, none, some w9265, some w1333, none, some w456,
  none, none, none, none, some w280, none, none, none, some w16, some w392, none, none,
  none, none, some w156, some w22, some w484, none, none, none, none, none, none, none,
  none, some w191, some w1974, some w871, none, some w1168, none, none, none, none, none, none,
  some w321, some w23, none, some w918, none, none, none, none, none, none, none, some w376,
  some w35, some w187, none, none, none, none, none, none, none, none, some w348, some w1648,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w9102, none, some w4539, none, none, some w1918, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w3378, none, none, some w3264, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w3965
]
private def group10_pathWords17 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 517095400225, 581519909665, 0,
  702637560865, 0, 0, 0, 298089816850, 362514326290, 0, 517095400210, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 726673938055, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 22657143585, 0, 32318460705, 36344992545,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 22657143570, 0, 32318460690,
  36344992530, 0, 43914847554, 0, 0, 0, 0, 23211885075, 0,
  0, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23211880740,
  27793174820, 31819706660, 0, 0, 0, 0, 0, 0, 0,
  0, 27792708165, 31819240005, 36946650213, 0, 43793352549, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 0, 43774154870, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 45417121128,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1416139553, 0, 1985254177,
  0, 0, 2844152865, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2022904389, 0, 0, 2744677957, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2838570087
]⟩

private def group10_seed17 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17904847315479, group10_pathWords17, 3, [0, 4, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group10_pathWords17.checked 17904847315479 = true from checked_of_cells (cells := group10_pathCells17) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells18 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1228, none, some w2038, some w70, none, some w117, none, none,
  none, some w2, some w1227, none, some w2037, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w198, none,
  some w196, some w1425, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, some w1594, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w6897, some w2147, some w9266, some w1323,
  some w79, some w41, none, none, some w17, some w121, some w6896, some w2146, some w9265, some w1333, none, some w456,
  none, none, none, none, some w280, none, none, none, some w16, some w392, none, none,
  none, none, some w156, some w22, some w484, none, none, none, none, none, none, none,
  none, some w191, some w1974, none, some w3065, some w734, none, none, none, none, none, none,
  some w222, some w23, some w882, some w4181, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w348, some w1648,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w23742, none, some w4539, none, none, some w1918, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w3378, none, none, some w6419, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w351
]
private def group10_pathWords18 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371385279265, 0, 517095400225, 581519909665, 0,
  702637560865, 0, 0, 0, 298089816850, 371385279250, 0, 517095400210, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 662249441125, 726673950565, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 726673938055, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211578145, 27787895585, 32318460705, 36344992545,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 23211578130, 27787895570, 32318460690,
  36344992530, 0, 43914847554, 0, 0, 0, 0, 23211885075, 0,
  0, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23211880740,
  27793174820, 31819706660, 0, 0, 0, 0, 0, 0, 0,
  0, 27792708165, 31819240005, 0, 39479183205, 43774150501, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 41390590070, 45417121910, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 45417121128,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1451528993, 0, 1985254177,
  0, 0, 2844152865, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2022904389, 0, 0, 2737080165, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2735883623
]⟩

private def group10_seed18 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17904864084503, group10_pathWords18, 3, [0, 4, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group10_pathWords18.checked 17904864084503 = true from checked_of_cells (cells := group10_pathCells18) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells19 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, none, some w70, none, some w117, none, none,
  none, some w2, some w136, none, none, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w135, none, none, none, none, none, some w4, some w211, none,
  none, some w1680, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w1319, none, some w320, some w1323,
  some w79, some w41, none, none, some w17, some w121, some w1412, none, some w328, some w1333, none, some w456,
  none, none, none, some w134, some w280, none, none, some w1574, some w16, some w445, none, none,
  none, none, some w156, some w22, none, none, none, some w474, none, none, none, none,
  none, some w191, some w21, some w871, none, some w3069, none, none, none, none, none, none,
  some w321, some w23, none, some w918, none, none, none, none, none, none, none, some w376,
  some w35, some w187, none, none, none, none, none, none, none, none, some w509, some w1795,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w3508,
  some w1106, none, none, none, none, some w1843, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1916, none, none, none, none, some w1943,
  none, none, none, none, none, none, none, none, none, some w3264
]
private def group10_pathWords19 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 0, 581519909665, 0,
  702637560865, 0, 0, 0, 298089816850, 362514326290, 0, 0, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 0, 0, 700391650885, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 22657143585, 0, 31764095777, 36344992545,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 22657143570, 0, 31764095762,
  36344992530, 0, 43914847554, 0, 0, 0, 18630611475, 23211885075, 0,
  0, 36344992275, 40926265875, 45507559955, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 0, 0, 43798525524, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36946650213, 0, 43798525509, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 0, 43774154870, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 45417121400,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1182307105, 1450742561, 0, 0,
  0, 0, 2844222497, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450742564, 0, 0, 0, 0, 2744677972, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2744677957
]⟩

private def group10_seed19 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17905317077527, group10_pathWords19, 3, [0, 3, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group10_pathWords19.checked 17905317077527 = true from checked_of_cells (cells := group10_pathCells19) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells20 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, none, some w70, none, some w117, none, none,
  none, some w2, none, none, none, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, none, none, some w135, none, none, none, none, none, some w4, none, none,
  none, some w178, none, none, none, none, none, none, some w5, some w185, none, some w2230,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w2972, some w320, some w1323,
  some w79, some w41, none, none, some w17, some w121, some w15, some w2971, some w328, some w1333, none, some w456,
  none, none, none, some w134, some w280, some w2595, none, some w1574, some w16, some w333, none, none,
  none, none, some w156, some w1970, none, none, none, some w474, none, none, none, none,
  none, some w191, some w21, none, none, some w588, none, none, none, none, none, none,
  some w222, some w23, some w1250, some w2899, none, none, none, none, none, none, none, some w286,
  some w35, some w187, none, none, none, none, none, none, none, none, some w355, some w1771,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w14529, some w2426, none, none, none, some w1943,
  none, none, none, none, none, some w3511, none, none, none, some w4550, none, none,
  none, none, none, none, none, none, none, some w926
]
private def group10_pathWords20 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 0, 581519909665, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 0, 700386477910, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27737563937, 31764095777, 36344992545,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 27737563922, 31764095762,
  36344992530, 0, 43914847554, 0, 0, 0, 18630611475, 23211885075, 27238416915,
  0, 36344992275, 40926265875, 45507494419, 0, 0, 0, 0, 23211880740,
  27238412580, 0, 0, 0, 43798525524, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 0, 0, 43774478181, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 41390589302, 43774478166, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 45417121144,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1468608804, 1737044260, 0, 0, 0, 2744677972, 0, 0, 0,
  0, 0, 1737044549, 0, 0, 0, 2737407845, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2838570070
]⟩

private def group10_seed20 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17905317593623, group10_pathWords20, 3, [3, 4, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group10_pathWords20.checked 17905317593623 = true from checked_of_cells (cells := group10_pathCells20) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells21 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, some w1228, none, some w132, some w70, none, some w464, none, none,
  some w26, some w2, some w1227, none, some w131, some w69, none, some w579, none, none, none, none,
  some w2687, none, none, some w279, none, some w56, none, none, none, none, some w27, none,
  none, none, none, some w135, none, none, none, none, none, some w31, none, none,
  some w650, some w3576, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w1679, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w1309, some w691, some w116, some w6897, some w2147, some w1108, some w1323,
  none, some w2765, none, none, some w613, some w121, some w6896, some w2146, some w1157, some w1333, some w124, some w88,
  none, none, none, some w134, some w12823, some w5535, some w1742, some w1574, some w123, some w93, none, none,
  none, none, some w656, some w82, none, none, none, some w474, none, none, none, none,
  none, some w773, some w86, none, some w6936, some w1542, none, none, none, none, none, none,
  some w832, some w90, some w1873, some w3412, none, none, none, none, none, none, none, some w870,
  some w113, some w795, none, none, none, none, none, none, none, none, some w972, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w4539, some w5777, none, some w2664, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w4118, none, some w936, none, none, none, none, none, none,
  none, none, none, some w1141
]
private def group10_pathWords21 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 371385279265, 0, 508224447265, 581519909665, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 371385279250, 0, 508224447250, 581519909650,
  0, 702637560850, 0, 0, 0, 0, 371384723875, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 662265169765, 726689679205, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700391638375, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9555109185, 13581641025, 18630611745, 23211578145, 27787895585, 31764026145, 36344992545,
  0, 43914847553, 0, 0, 15442793490, 18630611730, 23211578130, 27787895570, 31764026130,
  36344992530, 40926265650, 45507564562, 0, 0, 0, 18630611475, 23211577875, 27787340195,
  31764025875, 36344992275, 40926265635, 45507564563, 0, 0, 0, 0, 23211880980,
  27793175060, 0, 0, 0, 43798525524, 0, 0, 0, 0,
  0, 27792712005, 32373940549, 0, 39494911845, 43789879141, 0, 0, 0,
  0, 0, 0, 32366531670, 36946711638, 41391573110, 43774477398, 0, 0,
  0, 0, 0, 0, 0, 36828169575, 41391572327, 45418104167, 0,
  0, 0, 0, 0, 0, 0, 0, 39494899320, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1985254177,
  2271562017, 0, 2844222785, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2300659047, 0, 2736866663,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2736019064
]⟩

private def group10_seed21 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17905333846543, group10_pathWords21, 3, [0, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group10_pathWords21.checked 17905333846543 = true from checked_of_cells (cells := group10_pathCells21) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells22 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1228, none, some w132, some w70, none, some w117, none, none,
  none, some w2, some w1227, none, some w131, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w135, none, none, none, none, none, some w4, none, none,
  some w196, some w1425, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w1679, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w6897, some w2147, some w1108, some w1323,
  some w79, some w41, none, none, some w17, some w121, some w6896, some w2146, some w1157, some w1333, none, some w456,
  none, none, none, some w134, some w280, none, some w1742, some w1574, some w16, some w92, none, none,
  none, none, some w156, some w22, none, none, none, some w474, none, none, none, none,
  none, some w191, some w21, none, some w3065, some w734, none, none, none, none, none, none,
  some w222, some w23, some w882, some w3412, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2244, none, some w351, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group10_pathWords22 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371385279265, 0, 508224447265, 581519909665, 0,
  702637560865, 0, 0, 0, 298089816850, 371385279250, 0, 508224447250, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 726673950565, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700391638375, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211578145, 27787895585, 31764026145, 36344992545,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 23211578130, 27787895570, 31764026130,
  36344992530, 0, 43914847554, 0, 0, 0, 18630611475, 23211885075, 0,
  31764025875, 36344992275, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 0, 0, 43798525524, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 0, 39479183205, 43774150501, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 41390590070, 43774477398, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2301773159, 0, 2735883623,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group10_seed22 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17905333846551, group10_pathWords22, 3, [6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group10_pathWords22.checked 17905333846551 = true from checked_of_cells (cells := group10_pathCells22) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells23 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w299, none, some w70, none, some w117, none, none,
  none, some w2, none, some w298, none, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w112, none, none, some w135, none, none, none, none, none, some w4, none, none,
  none, some w178, none, none, none, none, none, none, some w5, none, some w129, some w1094,
  none, none, none, none, none, none, none, some w6, none, some w888, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w6906, some w320, some w1323,
  some w79, some w41, none, none, some w17, some w121, some w15, some w6905, some w328, some w1333, none, some w456,
  none, none, none, some w134, some w280, some w6904, some w2599, some w1574, some w16, some w92, none, none,
  none, none, some w156, some w406, some w1705, none, none, some w474, none, none, none, none,
  none, some w191, some w21, none, none, some w588, none, none, none, none, none, none,
  some w222, some w23, some w2894, some w5579, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1917, none, none, none, some w4977, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w926
]
private def group10_pathWords23 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444617827105, 0, 581519909665, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 444617827090, 0, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  508292641060, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 726673938550, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386477415, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27788612385, 31764095777, 36344992545,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 27788612370, 31764095762,
  36344992530, 0, 43914847554, 0, 0, 0, 18630611475, 23211885075, 27788612115,
  31768265235, 36344992275, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27256303908, 31768260900, 0, 0, 43798525524, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 0, 0, 43774478181, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 39479171190, 43774154838, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1699324705, 0,
  0, 0, 2744669217, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2838570070
]⟩

private def group10_seed23 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17905350623767, group10_pathWords23, 3, [0, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group10_pathWords23.checked 17905350623767 = true from checked_of_cells (cells := group10_pathCells23) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells24 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w2038, some w70, none, some w117, none, none,
  none, some w2, none, none, some w2037, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w135, none, none, none, none, none, some w4, some w198, none,
  none, some w178, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, some w1594, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, none, some w9266, some w1323,
  some w79, some w41, none, none, some w17, some w121, some w15, none, some w9265, some w1333, none, some w456,
  none, none, none, some w134, some w280, none, some w12934, some w1574, some w16, some w392, none, none,
  none, none, some w156, some w22, some w484, none, none, some w474, none, none, none, none,
  none, some w191, some w1974, none, none, some w588, none, none, none, none, none, none,
  some w222, some w23, none, some w918, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w348, some w1648,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2244, none, some w351, none, none, none, none, none, none,
  none, none, none, some w2245
]
private def group10_pathWords24 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 517095400225, 581519909665, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 517095400210, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 726673938055, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 0, 32318460705, 36344992545,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 0, 32318460690,
  36344992530, 0, 43914847554, 0, 0, 0, 18630611475, 23211885075, 0,
  32318460435, 36344992275, 40926265875, 45506445843, 0, 0, 0, 0, 23211880740,
  27793174820, 31819706660, 0, 0, 43798525524, 0, 0, 0, 0,
  0, 27792708165, 31819240005, 0, 0, 43774478181, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 0, 43774154870, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 45417121128,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2301773159, 0, 2735883623,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2735883624
]⟩

private def group10_seed24 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17905384178199, group10_pathWords24, 3, [6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group10_pathWords24.checked 17905384178199 = true from checked_of_cells (cells := group10_pathCells24) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells25 : List (Option (WordWitness 10)) := [
  none, some w15506, none, some w3, some w823, none, some w431, none, none, some w13, none, none,
  none, some w2, none, some w1491, none, none, none, some w12, none, none, none, some w1360,
  none, none, none, none, none, some w9509, none, none, none, none, some w15520, some w344,
  some w72, some w31374, none, some w1781, none, none, none, none, none, none, none, none,
  none, some w154, none, none, none, none, none, none, some w5335, none, none, none,
  none, none, none, none, none, none, none, some w5344, none, none, none, none,
  none, none, none, none, none, none, some w5360, some w13485, none, none, none, none,
  none, none, none, none, none, some w5370, none, none, none, none, none, none,
  none, none, none, none, none, some w12760, some w12765, some w1501, some w14, some w1025, some w8521, some w350,
  some w80, some w449, none, none, some w436, some w51, some w15, some w1043, some w4351, some w360, some w85, some w1132,
  none, none, none, some w3387, some w2073, none, none, some w15171, some w15300, some w1251, none, none,
  none, none, some w18231, some w26891, some w18488, some w266, some w3545, some w1196, none, none, none, none,
  none, some w400, some w3984, some w5013, some w1182, some w2304, none, none, none, none, none, none,
  some w12941, some w11447, none, some w5860, none, none, none, none, none, none, none, some w13017,
  some w11522, some w13226, none, none, none, none, none, none, none, none, some w13076, some w10329,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w17554, none, some w17907,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w25576
]
private def group10_pathWords25 : PathTable 10 := ⟨#[
  0, 165232129105, 0, 298089816865, 361760323105, 0, 517983196705, 0, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 444690810130, 0, 0,
  0, 728121033490, 0, 0, 0, 296661518755, 0, 0, 0,
  0, 0, 728120825155, 0, 0, 0, 0, 348537788980, 444690800980,
  517982987860, 581466167860, 0, 728121020980, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 728120824645, 0, 0, 0, 0,
  0, 0, 517983195430, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591149732455, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662302697080, 727261980280, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 701238503305,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10326987825, 14052521505, 18162939425, 23211909921, 27792851745, 32373941841, 36345324321,
  40926266145, 45507564593, 0, 0, 15729124626, 18630613554, 23211909906, 27792851730, 32373949714,
  36345324306, 40926266130, 45507563826, 0, 0, 0, 18681913875, 21783611811, 0,
  0, 36341635491, 40926057795, 45507563811, 0, 0, 0, 0, 24032715060,
  27792839220, 32368894260, 36946650708, 40926253620, 45507551540, 0, 0, 0, 0,
  0, 27793175061, 32373936741, 36341627541, 40926057285, 45507552021, 0, 0, 0,
  0, 0, 0, 32368767270, 36946858278, 0, 43789949046, 0, 0,
  0, 0, 0, 0, 0, 36863939175, 41393918567, 45453873767, 0,
  0, 0, 0, 0, 0, 0, 0, 40067212920, 43827406456,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2304123188, 0, 2840994100, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2840667768
]⟩

private def group10_seed25 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17905853942375, group10_pathWords25, 3, [3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group10_pathWords25.checked 17905853942375 = true from checked_of_cells (cells := group10_pathCells25) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells26 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, none, some w431, some w1392, none, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, some w172, none, some w3730, none, none, none, none, none, some w4, none, none,
  none, some w154, none, none, none, none, none, none, some w5, none, none, some w301,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w13485, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w12760, some w12765, some w1501, some w14, some w1025, some w3398, some w350,
  some w80, some w41, none, none, some w17, some w51, some w15, some w1043, some w1387, some w360, some w85, some w204,
  none, none, none, some w3387, some w319, some w368, none, some w6130, some w16, some w92, none, none,
  none, none, some w73, some w22, some w622, some w1284, none, some w1196, none, none, none, none,
  none, some w87, some w21, some w5013, some w1182, some w2128, none, none, none, none, none, none,
  some w12941, some w23, none, some w1377, none, none, none, none, none, none, none, some w13017,
  some w35, some w13226, none, none, none, none, none, none, none, none, some w13076, some w15463,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w23513,
  none, none, none, some w250, none, some w1815, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w17554, none, some w17907,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w10086
]
private def group10_pathWords26 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 0, 517983196705, 581525189665, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 581525188900, 0, 700388444500, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120824645, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 727261980280, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10326987825, 14052521505, 18162939425, 23211909921, 27792851745, 31769375777, 36345324321,
  40926266145, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27792851730, 32373949794,
  36345324306, 40926266130, 45507564594, 0, 0, 0, 18681913875, 22588918179, 27792851475,
  0, 36341832099, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 31769375012, 36345324324, 0, 45507551540, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36341627541, 40926057285, 45507552069, 0, 0, 0,
  0, 0, 0, 32368767270, 36946650198, 0, 43793094774, 0, 0,
  0, 0, 0, 0, 0, 36863939175, 41390589287, 45453873767, 0,
  0, 0, 0, 0, 0, 0, 0, 40067212920, 45453878904,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1135171105, 0, 0, 0,
  2271560481, 0, 2844222001, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2304123188, 0, 2840994100, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2840864376
]⟩

private def group10_seed26 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17905853942327, group10_pathWords26, 3, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 45
  validPaths := (show group10_pathWords26.checked 17905853942327 = true from checked_of_cells (cells := group10_pathCells26) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells27 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w884, none, some w3565, none, some w11, none, none,
  none, some w2, none, some w661, none, none, none, none, none, none, none, some w1360,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w2832,
  some w2182, some w172, none, some w667, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w1955, none, none, some w301,
  none, none, none, none, none, none, none, some w1957, none, none, none, none,
  none, none, none, none, none, none, some w1958, none, none, none, none, none,
  none, none, none, none, none, some w1959, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w5520, some w14, some w1233, some w6463, some w350,
  some w79, some w41, none, none, some w436, some w51, some w15, some w3274, some w1413, some w360, none, some w1132,
  none, none, none, some w3387, some w2073, some w368, none, some w15171, some w16, some w176, none, none,
  none, none, some w73, some w22, some w622, some w1284, some w1225, some w1131, none, none, none, none,
  none, some w400, some w21, some w5013, none, some w2304, none, none, none, none, none, none,
  some w9274, some w3995, none, some w5860, none, none, none, none, none, none, none, some w9313,
  some w4815, some w1161, none, none, none, none, none, none, none, none, some w9352, some w19250,
  none, none, none, none, none, none, none, none, none, some w9377, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w6385,
  none, some w149, none, none, none, some w1119, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1684, none, none, none, some w1198,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w17772
]
private def group10_pathWords27 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 444690801745, 0, 581469313585, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 444690797890, 0, 0,
  0, 0, 0, 0, 0, 296661518755, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797860,
  517983000100, 581525188900, 0, 728121021220, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982999590, 0, 0, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146599015, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662252562040, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700436342665,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18681913905, 23211909921, 27792851505, 31713499697, 36345324321,
  40926265905, 45507564577, 0, 0, 15729124626, 18630613554, 23211909906, 27793174866, 32373937474,
  36345324306, 0, 45507563826, 0, 0, 0, 18681913875, 21783611811, 27792851475,
  0, 36341635491, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 31769375012, 36345324324, 40926253860, 45507563812, 0, 0, 0, 0,
  0, 27793175061, 32373936709, 36341627541, 0, 45507552021, 0, 0, 0,
  0, 0, 0, 32373937446, 36946662438, 0, 43789949046, 0, 0,
  0, 0, 0, 0, 0, 36946661991, 41390785127, 43774138759, 0,
  0, 0, 0, 0, 0, 0, 0, 41390777976, 45450733176,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43777157001, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1167619617, 0, 1737073441, 0,
  0, 0, 2844222753, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1704603940, 0, 0, 0, 2844222756, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2736101494
]⟩

private def group10_seed27 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17905853942487, group10_pathWords27, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 45
  validPaths := (show group10_pathWords27.checked 17905853942487 = true from checked_of_cells (cells := group10_pathCells27) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells28 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w100, none, some w3565, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w72, some w172, none, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w301,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w5520, some w14, some w1972, some w281, some w350,
  some w79, some w141, none, none, some w17, some w51, some w15, some w373, none, some w360, none, some w142,
  none, none, none, some w3387, some w319, some w368, none, some w6130, some w16, some w176, none, none,
  none, none, some w73, some w3272, some w622, some w1284, some w162, some w365, none, none, none, none,
  none, some w146, some w21, some w5013, none, some w919, none, none, none, none, none, none,
  some w1283, some w23, none, some w3170, none, none, none, none, none, none, none, some w1468,
  some w35, some w1161, none, none, none, none, none, none, none, none, some w1711, some w29820,
  none, none, none, none, none, none, none, none, none, some w1874, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w6385,
  none, some w4749, none, none, none, some w1119, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1684, none, none, none, some w1198,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w10065
]
private def group10_pathWords28 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 444690813985, 0, 581469313585, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  517982987860, 581525188900, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18681913905, 23211909921, 27793175841, 32373953569, 36345324321,
  40926265905, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27793175874, 0,
  36345324306, 0, 45507564306, 0, 0, 0, 18681913875, 22588918179, 27792851475,
  0, 36341832099, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27792847140, 31769375012, 36345324324, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36341627541, 0, 45507551541, 0, 0, 0,
  0, 0, 0, 32373953574, 36946650198, 0, 43774220406, 0, 0,
  0, 0, 0, 0, 0, 36946920039, 41390589287, 43774138759, 0,
  0, 0, 0, 0, 0, 0, 0, 41394906744, 45452699256,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43843217289, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1167619617, 0, 1737052961, 0,
  0, 0, 2844222753, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1704603940, 0, 0, 0, 2844222756, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2737150070
]⟩

private def group10_seed28 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17905853942679, group10_pathWords28, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 41
  validPaths := (show group10_pathWords28.checked 17905853942679 = true from checked_of_cells (cells := group10_pathCells28) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells29 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, none, none, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  none, some w172, none, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w301,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w1443, some w14, some w1972, some w281, some w350,
  some w79, some w141, none, none, some w17, some w51, some w15, some w373, none, some w360, none, some w142,
  none, none, none, some w522, none, some w368, none, none, some w16, some w176, none, none,
  none, none, some w73, some w3272, some w622, some w1284, some w162, some w365, none, none, none, none,
  none, some w146, some w21, some w284, none, none, none, none, none, none, none, none,
  some w159, some w23, none, some w1195, none, none, none, none, none, none, none, some w200,
  some w35, some w1161, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w11056,
  none, some w4749, none, none, none, some w1119, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1684, none, none, none, some w1198,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3055
]
private def group10_pathWords29 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 0, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 581525188900, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18583488289, 23211909921, 27793175841, 32373953569, 36345324321,
  40926265905, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27793175874, 0,
  36345324306, 0, 45507564306, 0, 0, 0, 17807411619, 0, 27792851475,
  0, 0, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27792847140, 31769375012, 36345324324, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36946650981, 0, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 0, 45507285846, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 43774138759, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1167618609, 0, 1737052961, 0,
  0, 0, 2844222753, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1704603940, 0, 0, 0, 2844222756, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844205910
]⟩

private def group10_seed29 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17905854006167, group10_pathWords29, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group10_pathWords29.checked 17905854006167 = true from checked_of_cells (cells := group10_pathCells29) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells30 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w182, none, some w3565, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w72, some w172, none, some w3730, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w301,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w5520, some w14, some w1233, some w6463, some w350,
  some w79, some w41, none, none, some w17, some w51, some w15, none, none, some w360, none, none,
  none, none, none, some w3387, some w319, some w368, none, some w6130, some w16, some w176, none, none,
  none, none, some w73, some w22, some w622, some w1284, some w343, some w7417, none, none, none, none,
  none, some w146, some w21, some w284, none, some w6512, none, none, none, none, none, none,
  some w159, some w23, none, some w6171, none, none, none, none, none, none, none, some w200,
  some w35, some w1161, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w6385,
  none, some w149, none, none, none, some w1119, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1684, none, none, none, some w1198,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2206
]
private def group10_pathWords30 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 434906896945, 0, 581469313585, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  517982987860, 581525188900, 0, 700388444500, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18681913905, 23211909921, 27792851505, 31713499697, 36345324321,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  36345324306, 0, 0, 0, 0, 0, 18681913875, 22588918179, 27792851475,
  0, 36341832099, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 31769375012, 36345324324, 41390601812, 43774347604, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36946650981, 0, 43774277781, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 0, 43774347606, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 43774138759, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1167619617, 0, 1737073441, 0,
  0, 0, 2844222753, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1704603940, 0, 0, 0, 2844222756, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844206166
]⟩

private def group10_seed30 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17905854007959, group10_pathWords30, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group10_pathWords30.checked 17905854007959 = true from checked_of_cells (cells := group10_pathCells30) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells31 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w1370, none, some w1392, none, some w13, none, none,
  none, some w2, none, some w1982, none, some w1880, none, some w12, none, none, none, none,
  none, some w859, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w172, none, none, none, none, none, none, none, some w4, none, some w6208,
  none, none, none, none, none, none, none, none, some w5, some w31298, none, some w789,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w32571, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w25768, none, none, none, some w1025, none, some w350,
  none, some w41, none, none, none, none, none, some w1043, none, some w360, none, some w29298,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w23, none, some w1390, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w29831,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w17195, none, none,
  none, some w149, none, some w250, none, some w5225, none, none, none, none, none, some w312,
  none, some w1021, none, some w6868, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2658, none, some w14759, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w14820
]
private def group10_pathWords31 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 434902833265, 0, 581525189665, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 434926880530, 0, 591149754130,
  0, 728121033490, 0, 0, 0, 0, 0, 434900535715, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 581525188900, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591149537125, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 580127009110, 0, 728115651670, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 701188498840, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9725105777, 0, 0, 0, 27792851745, 0, 36345324321,
  0, 45507564577, 0, 0, 0, 0, 0, 27792851730, 0,
  36345324306, 0, 43827955474, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 36946650198, 0, 45507224662, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 45453877624,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 598300273, 0, 0, 0, 1737073441, 0,
  2271560481, 0, 2737067633, 0, 0, 0, 0, 0, 1737073426,
  0, 2271560466, 0, 2739234578, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2266178646, 0, 2736228694, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2840863096
]⟩

private def group10_seed31 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17905853973047, group10_pathWords31, 2, [0, 1, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group10_pathWords31.checked 17905853973047 = true from checked_of_cells (cells := group10_pathCells31) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells32 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w1370, none, some w3565, none, some w11, none, none,
  none, some w2, none, none, none, some w745, none, none, none, none, none, some w4015,
  none, some w859, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, some w172, none, some w32507, none, none, none, none, none, some w4, none, some w3085,
  none, none, none, none, none, none, none, none, some w5, some w31303, none, some w32506,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w32501, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, some w26082, some w5520, some w14, some w1233, some w6463, some w350,
  some w79, some w41, none, none, some w17, some w51, some w15, some w18311, none, some w360, some w1694, some w13171,
  none, none, none, some w3387, some w1741, some w368, none, some w27964, some w16, some w29828, none, none,
  none, none, some w73, some w22, some w622, some w11434, some w3409, some w10352, none, none, none, none,
  none, some w87, some w21, some w958, some w6155, some w1241, none, none, none, none, none, none,
  some w27047, some w23, some w1200, some w1390, none, none, none, none, none, none, none, some w115,
  some w35, some w1161, none, none, none, none, none, none, none, none, some w140, some w13225,
  none, none, none, none, none, none, none, none, none, some w29169, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, none, some w751, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2658
]
private def group10_pathWords32 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 434902833265, 0, 581469313585, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 591146739010,
  0, 0, 0, 0, 0, 297998453155, 0, 434900535715, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 581525188900, 0, 700474545700, 0, 0, 0, 0, 0,
  444690797125, 0, 591146738245, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 580150449190, 0, 700474545190, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700471985560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15725766257, 18681913905, 23211909921, 27792851505, 31713499697, 36345324321,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27669468482, 0,
  36345324306, 41390925122, 43779659074, 0, 0, 0, 18681913875, 22583675299, 27792851475,
  0, 36863895315, 40926265875, 45453829907, 0, 0, 0, 0, 23211909924,
  27793174820, 31769375012, 36866298660, 40920884820, 45456233252, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946712421, 41390924357, 45507228229, 0, 0, 0,
  0, 0, 0, 30394635302, 36946650198, 40920884310, 45507224662, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774138759, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 45453816184,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43779499097, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 0,
  2271560241, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2266178646
]⟩

private def group10_seed32 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17905853975063, group10_pathWords32, 3, [0, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group10_pathWords32.checked 17905853975063 = true from checked_of_cells (cells := group10_pathCells32) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells33 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w989, none, some w1392, none, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  none, some w172, none, some w1113, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w139, some w14, some w1025, some w3398, some w350,
  some w80, some w19255, none, none, some w17, some w51, some w15, some w1043, none, some w360, some w85, some w204,
  none, none, none, some w522, none, some w368, none, none, some w16, some w176, none, none,
  none, none, some w73, some w3392, some w622, some w2812, some w1554, some w2901, none, none, none, none,
  none, some w146, some w21, none, none, some w189, none, none, none, none, none, none,
  some w159, some w23, some w181, some w1003, none, none, none, none, none, none, none, some w200,
  some w35, some w1161, none, none, none, none, none, none, none, none, some w234, some w2681,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w3507,
  none, some w6047, none, none, none, some w3266, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1684, none, none, none, some w642,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2144
]
private def group10_pathWords33 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 444690810145, 0, 581525189665, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 581525188900, 0, 728121024820, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630613553, 23211909921, 27792851745, 31769375777, 36345324321,
  40926266145, 45456241697, 0, 0, 15729124674, 18630613554, 23211909906, 27792851730, 0,
  36345324306, 40926266130, 45507564594, 0, 0, 0, 17807411619, 0, 27792851475,
  0, 0, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27271835940, 31769375012, 36866306340, 40926257460, 45456240932, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 0, 45507351109, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 40922850390, 45507351126, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 43774138759, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 45453808504,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1167618849, 0, 1704489761, 0,
  0, 0, 2841015073, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1704603940, 0, 0, 0, 2844209444, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844209750
]⟩

private def group10_seed33 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17905854071479, group10_pathWords33, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 43
  validPaths := (show group10_pathWords33.checked 17905854071479 = true from checked_of_cells (cells := group10_pathCells33) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells34 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w884, none, some w107, none, some w11, none, none,
  none, some w2, none, some w661, none, none, none, none, none, none, none, some w1026,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w344,
  none, some w172, none, some w667, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w971, none, some w139, some w14, some w6111, some w1690, some w350,
  some w418, some w41, none, none, some w436, some w51, some w15, none, some w1413, some w360, none, some w1132,
  none, none, none, none, none, some w368, none, none, some w16, some w1251, none, none,
  none, none, some w73, some w3392, some w622, some w2812, some w6949, some w2901, none, none, none, none,
  none, some w400, some w21, none, none, some w189, none, none, none, none, none, none,
  some w479, some w23, some w181, some w3416, none, none, none, none, none, none, none, some w662,
  some w35, some w1161, none, none, none, none, none, none, none, none, some w711, some w2681,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w3507,
  none, some w6047, none, none, none, some w3266, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1684, none, none, none, some w642,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w11237
]
private def group10_pathWords34 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690801745, 0, 591152960545, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 444690797890, 0, 0,
  0, 0, 0, 0, 0, 283826948515, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690800980,
  0, 581525188900, 0, 728121021220, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004881, 0, 18630613553, 23211909921, 27710280737, 32373941329, 36345324321,
  41397146657, 45507564577, 0, 0, 15729124626, 18630613554, 23211909906, 0, 32373937474,
  36345324306, 0, 45507563826, 0, 0, 0, 0, 0, 27792851475,
  0, 0, 40926265875, 45507563811, 0, 0, 0, 0, 23211909924,
  27271835940, 31769375012, 36866306340, 41397145892, 45456240932, 0, 0, 0, 0,
  0, 27793175061, 32373936709, 0, 0, 45507351109, 0, 0, 0,
  0, 0, 0, 32373940566, 36946650198, 40922850390, 45507354966, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 41390589287, 43774138759, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 45453808504,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1167618849, 0, 1704489761, 0,
  0, 0, 2841015073, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1704603940, 0, 0, 0, 2844209444, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844209494
]⟩

private def group10_seed34 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17905854071383, group10_pathWords34, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 41
  validPaths := (show group10_pathWords34.checked 17905854071383 = true from checked_of_cells (cells := group10_pathCells34) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells35 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, some w100, none, some w107, none, some w11, none, none,
  some w26, some w2, some w285, some w477, none, some w473, none, some w50, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w27, none,
  none, some w689, none, some w397, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, none, some w457,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w14, some w6111, some w281, some w350,
  some w418, some w141, none, none, some w17, some w51, some w15, some w12861, some w851, some w360, some w1091, some w142,
  none, none, none, none, none, some w368, none, none, some w16, some w93, none, none,
  none, none, some w201, some w12877, some w1332, some w8544, some w684, some w9397, none, none, none, none,
  none, some w239, some w86, none, none, some w739, none, none, none, none, none, none,
  some w232, some w90, some w761, some w1434, none, none, none, none, none, none, none, some w268,
  some w113, some w2172, none, none, none, none, none, none, none, none, some w337, some w2681,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w12525,
  none, none, none, some w10087, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w17903
]
private def group10_pathWords35 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 444690813985, 0, 591152960545, 0,
  728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 444690813970, 0, 591152960530,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 581525189140, 0, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211909921, 27710280737, 32373953569, 36345324321,
  41397146657, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27710280722, 32373953554,
  36345324306, 41397146642, 45507564306, 0, 0, 0, 0, 0, 27792851475,
  0, 0, 40926265875, 45507564563, 0, 0, 0, 0, 23211909908,
  27792847380, 31769375252, 36866306580, 40926261780, 45456241172, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 0, 0, 45507354949, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 40922911830, 45507351638, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 43789867399, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 45453808504,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1737052946,
  0, 0, 0, 2841015058, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2840859510
]⟩

private def group10_seed35 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17905854071583, group10_pathWords35, 3, [1, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group10_pathWords35.checked 17905854071583 = true from checked_of_cells (cells := group10_pathCells35) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells36 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, none, some w107, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  none, some w172, none, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w139, some w14, some w6111, some w281, some w350,
  some w418, some w141, none, none, some w17, some w51, some w15, some w373, none, some w360, none, some w142,
  none, none, none, some w522, none, some w368, none, none, some w16, some w176, none, none,
  none, none, some w73, some w3272, some w622, some w2812, some w162, some w2901, none, none, none, none,
  none, some w146, some w21, none, none, some w189, none, none, none, none, none, none,
  some w159, some w23, some w181, some w1003, none, none, none, none, none, none, none, some w200,
  some w35, some w1161, none, none, none, none, none, none, none, none, some w234, some w2681,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w3507,
  none, some w4749, none, none, none, some w3266, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1684, none, none, none, some w642,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2144
]
private def group10_pathWords36 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 0, 591152960545, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 581525188900, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630613553, 23211909921, 27710280737, 32373953569, 36345324321,
  41397146657, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27793175874, 0,
  36345324306, 0, 45507564306, 0, 0, 0, 17807411619, 0, 27792851475,
  0, 0, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27792847140, 31769375012, 36866306340, 40926261540, 45456240932, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 0, 45507351109, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 40922850390, 45507351126, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 43774138759, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 45453808504,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1167618849, 0, 1737052961, 0,
  0, 0, 2841015073, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1704603940, 0, 0, 0, 2844209444, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844209750
]⟩

private def group10_seed36 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17905854071703, group10_pathWords36, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group10_pathWords36.checked 17905854071703 = true from checked_of_cells (cells := group10_pathCells36) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells37 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, none, some w107, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w72, some w172, none, some w705, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w26207, some w14, some w6111, some w6463, some w350,
  some w418, some w41, none, none, some w17, some w51, some w15, none, none, some w360, none, none,
  none, none, none, some w3387, some w319, some w368, none, some w6130, some w16, some w176, none, none,
  none, none, some w73, some w3392, some w622, some w2812, some w1239, some w2901, none, none, none, none,
  none, some w146, some w21, some w1447, none, some w189, none, none, none, none, none, none,
  some w159, some w27673, some w181, some w29352, none, none, none, none, none, none, none, some w200,
  some w35, some w1161, none, none, none, none, none, none, none, none, some w234, some w2681,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w3507,
  none, none, none, some w4543, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w8419
]
private def group10_pathWords37 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 0, 591152960545, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  517982987860, 581525188900, 0, 728117618260, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18683754017, 23211909921, 27710280737, 31713499697, 36345324321,
  41397146657, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  36345324306, 0, 0, 0, 0, 0, 18681913875, 22588918179, 27792851475,
  0, 36341832099, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27271835940, 31769375012, 36866306340, 40922850900, 45456240932, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36947059269, 0, 45507351109, 0, 0, 0,
  0, 0, 0, 32373936726, 36300215334, 40922850390, 43881419814, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 43774138759, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 45453808504,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1167618849, 0, 0, 0,
  2304144161, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2304144164
]⟩

private def group10_seed37 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17905854073495, group10_pathWords37, 3, [0, 3, 7]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group10_pathWords37.checked 17905854073495 = true from checked_of_cells (cells := group10_pathCells37) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells38 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, none, some w59, some w107, none, some w1046, none, none,
  some w26, some w2, some w285, none, some w422, some w473, none, some w3452, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w27, none,
  none, some w689, none, none, none, none, none, none, none, some w31, none, none,
  none, some w374, none, none, none, none, none, none, some w34, none, none, some w457,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w2928, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w4559, some w5517, some w2665, some w14, some w26626, some w7336, some w350,
  some w1483, some w41, none, none, some w11254, some w2878, some w15, some w26625, some w12899, some w360, some w4804, some w88,
  none, none, none, none, none, some w368, none, none, some w16, some w93, none, none,
  none, none, some w11307, some w9230, some w11376, some w8544, none, some w546, none, none, none, none,
  none, some w239, some w86, none, some w564, some w739, none, none, none, none, none, none,
  some w4584, some w90, some w761, some w1434, none, none, none, none, none, none, none, some w5019,
  some w113, some w4386, none, none, none, none, none, none, none, none, some w5279, some w2681,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, some w12444, none, none,
  none, none, none, none, none, some w244, none, none, none, none, none, none,
  none, none, none, some w806
]
private def group10_pathWords38 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 0, 517983327265, 591152960545, 0,
  728117957665, 0, 0, 251665994770, 298089816850, 371390558530, 0, 517983327250, 591152960530,
  0, 728117957650, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 581525189140, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 727260935800, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9757554225, 14621955105, 18681914145, 23211909921, 26701550625, 31736812577, 36345324321,
  40923190305, 45507564577, 0, 0, 14621955090, 18681914130, 23211909906, 26701550610, 31736812562,
  36345324306, 40923190290, 45507564562, 0, 0, 0, 0, 0, 27792851475,
  0, 0, 40926265875, 45507564563, 0, 0, 0, 0, 24032719380,
  27271836180, 32368898580, 36866306580, 0, 45507555860, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 0, 40926126405, 45507354949, 0, 0, 0,
  0, 0, 0, 32368763190, 36946711638, 40922911830, 45507351638, 0, 0,
  0, 0, 0, 0, 0, 36863873895, 41391572327, 45453808487, 0,
  0, 0, 0, 0, 0, 0, 0, 40066168440, 45453808504,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609847089, 0, 0, 0, 0, 0,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2844222226
]⟩

private def group10_seed38 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17905854075423, group10_pathWords38, 3, [0, 1, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group10_pathWords38.checked 17905854075423 = true from checked_of_cells (cells := group10_pathCells38) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells39 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, some w499, none, none, none, none,
  some w26, some w2, some w730, some w636, none, some w9447, none, some w50, none, none, none, some w1952,
  none, some w458, none, none, none, some w56, none, none, none, none, some w27, none,
  some w401, some w689, none, some w19877, none, none, none, none, none, some w31, none, some w3436,
  none, none, none, none, none, none, none, none, some w34, some w19629, none, some w19876,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w19874, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w14, some w11330, none, some w350,
  some w1299, some w8606, none, none, some w18067, some w7850, some w15, some w1689, some w10165, some w360, some w124, some w88,
  none, none, none, some w8473, some w767, some w1583, none, some w18684, some w123, some w93, none, none,
  none, none, some w201, some w82, some w1332, some w6137, some w3544, some w6183, none, none, none, none,
  none, some w239, some w86, some w284, some w5851, some w929, none, none, none, none, none, none,
  some w18404, some w90, some w774, some w943, none, none, none, none, none, none, none, some w268,
  some w113, some w2172, none, none, none, none, none, none, none, none, some w337, some w5871,
  none, none, none, none, none, none, none, none, none, some w19099, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w312,
  none, some w894, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1866
]
private def group10_pathWords39 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 591147787585, 0,
  0, 0, 0, 251665994770, 298089816850, 361154255410, 434886056050, 0, 581452536370,
  0, 728121033010, 0, 0, 0, 297982724515, 0, 434884807075, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517983049300, 581525189140, 0, 700742981140, 0, 0, 0, 0, 0,
  444690800965, 0, 591147786565, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 580418884630, 0, 700742980630, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 700740355480, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211909921, 27686245697, 0, 36345324321,
  41391973697, 43796436289, 0, 0, 15725762162, 18681913650, 23211909906, 27792851250, 31696722482,
  36345324306, 40926265650, 45507564562, 0, 0, 0, 18681913635, 22567946659, 27792851235,
  0, 36863829795, 40926265635, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 31769375252, 36866302740, 40921929300, 45456237332, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36946650981, 41391972677, 45507293509, 0, 0, 0,
  0, 0, 0, 30663070742, 36946711638, 40921928790, 45507286102, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 43789867399, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 45453750904,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43796272217, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1737073426,
  0, 2271559986, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2267223126
]⟩

private def group10_seed39 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17905854006799, group10_pathWords39, 3, [1, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group10_pathWords39.checked 17905854006799 = true from checked_of_cells (cells := group10_pathCells39) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells40 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w84, none, some w1125, none, some w11, none, none,
  none, some w2, none, some w83, none, some w745, none, none, none, none, none, none,
  none, some w859, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w172, none, none, none, none, none, none, none, some w4, none, some w127,
  none, none, none, none, none, none, none, none, some w5, some w3001, none, some w789,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w4864, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w6088, some w6091, some w4771, some w202, some w4573, none, some w4589,
  some w79, some w41, none, none, some w17, some w4770, some w203, some w4997, none, some w4588, some w1694, some w13171,
  none, none, none, some w18078, some w1741, some w368, none, some w5832, some w16, some w5592, none, none,
  none, none, some w73, some w22, some w622, some w11434, some w928, some w10352, none, none, none, none,
  none, some w87, some w21, some w4164, some w896, some w1241, none, none, none, none, none, none,
  some w96, some w23, some w1200, some w1390, none, none, none, none, none, none, none, some w115,
  some w35, some w1161, none, none, none, none, none, none, none, none, some w140, some w13225,
  none, none, none, none, none, none, none, none, none, some w5285, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, none, some w12582, none, some w12713, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2658, none, some w12657, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w14820
]
private def group10_pathWords40 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434991899425, 0, 591147587185, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 434991899410, 0, 591146739010,
  0, 0, 0, 0, 0, 0, 0, 434900535715, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 581525188900, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591147398230, 0, 728115651670, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386338200, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9787775537, 15725917217, 19165455137, 22675039009, 27721835297, 0, 36311769889,
  40926265905, 45507564577, 0, 0, 15729124674, 19165455122, 22675038994, 27721835282, 0,
  36311769874, 41390925122, 43779659074, 0, 0, 0, 17741273507, 22583675299, 27792851475,
  0, 36866310675, 40926265875, 45456245267, 0, 0, 0, 0, 23211909924,
  27793174820, 31769375012, 36866298660, 41391584852, 45456233252, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946712389, 41390589797, 45507228229, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40920884310, 45507224662, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774138759, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 45453816184,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774146137, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 0,
  2304144417, 0, 2841015329, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2266178646, 0, 2736878678, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2840863096
]⟩

private def group10_seed40 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17905854235159, group10_pathWords40, 3, [0, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 45
  validPaths := (show group10_pathWords40.checked 17905854235159 = true from checked_of_cells (cells := group10_pathCells40) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells41 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w84, none, none, none, none, none, none,
  some w26, some w2, none, some w83, none, some w473, none, some w50, none, none, none, none,
  none, none, none, none, none, some w56, none, none, none, none, some w27, none,
  none, some w689, none, none, none, none, none, none, none, some w31, none, some w694,
  none, none, none, none, none, none, none, none, some w34, some w15627, none, some w457,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w13451, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w12747, some w130, some w4771, some w202, some w4573, none, some w4589,
  none, none, none, none, some w11256, some w4770, some w203, some w4997, none, some w4588, some w1091, some w88,
  none, none, none, none, none, some w1583, none, some w13019, some w123, some w93, none, none,
  none, none, some w201, some w9230, some w1332, some w8544, none, some w9397, none, none, none, none,
  none, some w239, some w86, some w2601, some w1948, some w739, none, none, none, none, none, none,
  some w232, some w90, some w761, some w1434, none, none, none, none, none, none, none, some w268,
  some w113, some w2172, none, none, none, none, none, none, none, none, some w337, some w15461,
  none, none, none, none, none, none, none, none, none, some w11569, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w14544,
  none, some w24394, none, some w25584, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w3261, none, some w17903, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w25582
]
private def group10_pathWords41 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 434991899425, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 434991899410, 0, 591152960530,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 581525189140, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 591147386725, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 580913441110, 0, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 700637996440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9572804417, 15729124673, 19165455137, 22675039009, 27721835297, 0, 36311769889,
  0, 0, 0, 0, 15725917202, 19165455122, 22675038994, 27721835282, 0,
  36311769874, 41397146642, 45507564562, 0, 0, 0, 0, 0, 27792851235,
  0, 36866310435, 40926265635, 45507564563, 0, 0, 0, 0, 23211909908,
  27271836180, 31769375252, 36866306580, 0, 45456241172, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36946659173, 41391572837, 45507354949, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 40922911830, 45507351638, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 43789867399, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 45453747064,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789874777, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1704489746,
  0, 2304013074, 0, 2840883986, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2268206166, 0, 2840859510, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2840859512
]⟩

private def group10_seed41 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17905854333455, group10_pathWords41, 3, [1, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group10_pathWords41.checked 17905854333455 = true from checked_of_cells (cells := group10_pathCells41) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells42 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w1606, none, some w1392, none, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, some w172, none, some w1113, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, none, some w301,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w14, some w1025, some w3398, some w350,
  some w80, some w973, none, none, some w17, some w273, some w15, some w1043, none, some w360, some w85, some w993,
  none, none, none, some w522, none, some w368, none, none, some w16, some w333, none, none,
  none, none, some w432, some w3975, some w622, some w4591, some w1554, some w6970, none, none, none, none,
  none, some w146, some w21, none, none, none, none, none, none, none, none, none,
  some w159, some w23, some w1250, some w3170, none, none, none, none, none, none, none, some w286,
  some w35, some w1161, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2485,
  none, some w5770, none, none, none, some w1671, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1684, none, none, none, some w1198,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3960
]
private def group10_pathWords42 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 435815068705, 0, 581525189665, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 581525188900, 0, 728121024820, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 0, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23211909921, 27792851745, 31769375777, 36345324321,
  40926266145, 45507494689, 0, 0, 15729124674, 18648507154, 23211909906, 27792851730, 0,
  36345324306, 40926266130, 45507494674, 0, 0, 0, 17807411619, 0, 27792851475,
  0, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27742843172, 31769375012, 36332777764, 40926257460, 45507486004, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 41390589302, 43774220406, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 43774138759, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1165531697, 0, 1733927713, 0,
  0, 0, 2844218401, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1704603940, 0, 0, 0, 2844222756, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2735883638
]⟩

private def group10_seed42 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17905854464695, group10_pathWords42, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group10_pathWords42.checked 17905854464695 = true from checked_of_cells (cells := group10_pathCells42) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells43 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w884, none, none, none, some w11, none, none,
  none, some w2, none, some w661, none, none, none, none, none, none, none, some w1026,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, some w172, none, some w667, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, none, some w301,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w14, some w302, some w1690, some w350,
  some w79, some w41, none, none, some w436, some w273, some w15, some w303, some w1413, some w360, none, some w1132,
  none, none, none, some w10114, none, some w368, none, none, some w16, some w333, none, none,
  none, none, some w432, some w3975, some w622, some w4591, some w1225, some w1131, none, none, none, none,
  none, some w400, some w21, none, none, none, none, none, none, none, none, none,
  some w479, some w23, some w1250, some w5860, none, none, none, none, none, none, none, some w286,
  some w35, some w1161, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2485,
  none, some w5770, none, none, none, some w1671, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1684, none, none, none, some w14854,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3960
]
private def group10_pathWords43 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690801745, 0, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 444690797890, 0, 0,
  0, 0, 0, 0, 0, 283826948515, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 581525188900, 0, 728121021220, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 0, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23211909921, 27238441761, 32373941329, 36345324321,
  40926265905, 45507564577, 0, 0, 15729124626, 18648507154, 23211909906, 27238441746, 32373937474,
  36345324306, 0, 45507563826, 0, 0, 0, 17739254179, 0, 27792851475,
  0, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27742843172, 31769375012, 36332777764, 40926253860, 45507563812, 0, 0, 0, 0,
  0, 27793175061, 32373936709, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373940566, 36946650198, 41390589302, 43789949046, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 43774138759, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1165531697, 0, 1733927713, 0,
  0, 0, 2844218401, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1704603940, 0, 0, 0, 2844217636, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2735883638
]⟩

private def group10_seed43 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17905854464599, group10_pathWords43, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 41
  validPaths := (show group10_pathWords43.checked 17905854464599 = true from checked_of_cells (cells := group10_pathCells43) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells44 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w1606, none, some w1392, none, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, some w172, none, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, none, some w758,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w14, some w1025, some w3398, some w350,
  some w80, some w973, none, none, some w17, some w273, some w15, some w1043, none, some w360, some w85, some w993,
  none, none, none, none, none, some w368, none, none, some w16, some w333, none, none,
  none, none, some w432, some w3975, some w622, some w4591, some w343, some w8622, none, none, none, none,
  none, some w87, some w21, some w284, none, some w1100, none, none, none, none, none, none,
  some w96, some w23, some w1175, some w1875, none, none, none, none, none, none, none, some w286,
  some w35, some w1161, none, none, none, none, none, none, none, none, some w355, some w8621,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w17246,
  none, some w5770, none, some w250, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1684, none, some w11120, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1140
]
private def group10_pathWords44 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 435815068705, 0, 581525189665, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 581525188900, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 0, 728116573270, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23211909921, 27792851745, 31769375777, 36345324321,
  40926266145, 45507494689, 0, 0, 15729124674, 18648507154, 23211909906, 27792851730, 0,
  36345324306, 40926266130, 45507494674, 0, 0, 0, 0, 0, 27792851475,
  0, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27742843172, 31769375012, 36332777764, 41390601812, 45456236852, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650981, 0, 45507285829, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40921805910, 45507294294, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 43774138759, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 45453873784,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1135171361, 0, 1733927713, 0,
  2271560481, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1704603940, 0, 2270798628, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309170262
]⟩

private def group10_seed44 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17905854530103, group10_pathWords44, 3, [0, 3, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group10_pathWords44.checked 17905854530103 = true from checked_of_cells (cells := group10_pathCells44) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells45 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w1370, none, some w1125, none, some w11, none, none,
  none, some w2, none, none, none, some w745, none, none, none, none, none, none,
  none, some w859, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, some w172, none, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, none, some w789,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w14, some w302, none, some w350,
  some w79, some w41, none, none, some w17, some w273, some w15, some w303, none, some w360, some w1694, some w13171,
  none, none, none, some w18078, some w1741, some w368, none, some w18575, some w16, some w333, none, none,
  none, none, some w432, some w3975, some w622, some w4591, some w928, some w10352, none, none, none, none,
  none, some w87, some w21, some w958, none, some w1241, none, none, none, none, none, none,
  some w96, some w23, some w1200, some w1390, none, none, none, none, none, none, none, some w286,
  some w35, some w1161, none, none, none, none, none, none, none, none, some w355, some w13225,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, some w23393, none,
  none, some w5770, none, none, none, some w1671, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w23853, none, none,
  none, some w11216, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w14759
]
private def group10_pathWords45 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434902833265, 0, 591147587185, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 591146739010,
  0, 0, 0, 0, 0, 0, 0, 434900535715, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 581525188900, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 0, 728115651670, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23211909921, 27238441761, 0, 36345324321,
  40926265905, 45507564577, 0, 0, 15729124674, 18648507154, 23211909906, 27238441746, 0,
  36345324306, 41390925122, 43779659074, 0, 0, 0, 17741273507, 22583675299, 27792851475,
  0, 36257946019, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27742843172, 31769375012, 36332777764, 41391584852, 45456233252, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946712421, 0, 45507228229, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40920884310, 45507224662, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 43774138759, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 45453816184,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 843421809, 0, 0, 1733927713, 0,
  0, 0, 2844218401, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1704489251, 0, 0, 0, 2841014563, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2736228694
]⟩

private def group10_seed45 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17905854497303, group10_pathWords45, 3, [0, 2, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group10_pathWords45.checked 17905854497303 = true from checked_of_cells (cells := group10_pathCells45) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells46 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w5606, some w59, some w4650, none, some w4435, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, some w172, none, some w4663, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, some w185, none, some w4442,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w2928, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2665, none, some w302, none, some w350,
  none, some w4185, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w3975, none, some w27979, none, some w29849, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w23, none, some w5301, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w6182,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w14494,
  none, some w5770, none, some w24409, none, some w17909, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1684, none, some w24279, none, some w9175,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w14632, none, some w9174, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2018
]
private def group10_pathWords46 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 428045980705, 517983327265, 591151977505, 0,
  701816722465, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 581525188900, 0, 728120045860, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 0, 728119910710, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 727260935800, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18681914145, 0, 27238441761, 0, 36345324321,
  0, 45507502881, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  27742843172, 0, 36867289380, 0, 45457223972, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 36946650198, 0, 45507494454, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 45453817464,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1167619633, 0, 1733927713, 0,
  2304205601, 0, 2841076513, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1704603940, 0, 2270572836, 0, 2840998180, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2270437686, 0, 2840863030, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2735883640
]⟩

private def group10_seed46 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17905854468631, group10_pathWords46, 2, [0, 3, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group10_pathWords46.checked 17905854468631 = true from checked_of_cells (cells := group10_pathCells46) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells47 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, some w499, none, none, none, none,
  some w26, some w2, none, some w636, none, some w549, none, some w50, none, none, none, none,
  none, some w458, none, none, none, some w56, none, none, none, none, some w27, some w782,
  none, some w689, none, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w906, none, some w506,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w4763, some w130, some w274, some w14, some w302, none, some w350,
  some w1299, some w8606, none, none, some w1477, some w273, some w15, some w303, none, some w360, some w124, some w88,
  none, none, none, some w7307, some w767, some w1583, none, some w9282, some w123, some w93, none, none,
  none, none, some w1582, some w12869, some w1332, some w12983, some w343, some w6183, none, none, none, none,
  none, some w239, some w86, some w284, none, some w929, none, none, none, none, none, none,
  some w232, some w90, some w774, some w943, none, none, none, none, none, none, none, some w1552,
  some w113, some w2172, none, none, none, none, none, none, none, none, some w1745, some w5871,
  none, none, none, none, none, none, none, none, none, some w1602, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w12450, none, none, some w14550,
  none, none, none, some w2488, none, none, none, none, none, some w11087, none, none,
  none, some w9176, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w14764
]
private def group10_pathWords47 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 591147787585, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 434886056050, 0, 591146538610,
  0, 728121033010, 0, 0, 0, 0, 0, 434884807075, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 435815068180,
  0, 581525189140, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591147386230, 0, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004609, 15729124673, 18648507169, 23211909921, 27238441761, 0, 36345324321,
  41391973697, 43796436289, 0, 0, 15729120274, 18648507154, 23211909906, 27238441746, 0,
  36345324306, 40926265650, 45507564562, 0, 0, 0, 17489615267, 22567946659, 27792851235,
  0, 36273674659, 40926265635, 45507564563, 0, 0, 0, 0, 23498207764,
  27742843412, 31769375252, 36332778004, 41390601812, 45456237332, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36946650981, 0, 45507293509, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 40921928790, 45507286102, 0, 0,
  0, 0, 0, 0, 0, 36946711639, 41391572327, 43789867399, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572344, 45453750904,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866889, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 826644594, 0, 0, 1733927698,
  0, 0, 0, 2844218386, 0, 0, 0, 0, 0,
  1704489491, 0, 0, 0, 2841014803, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2737277270
]⟩

private def group10_seed47 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17905854530063, group10_pathWords47, 3, [1, 2, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group10_pathWords47.checked 17905854530063 = true from checked_of_cells (cells := group10_pathCells47) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells48 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w182, none, some w107, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, some w172, none, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w14, some w302, none, some w350,
  some w418, some w41, none, none, some w17, some w273, some w15, some w303, none, some w360, none, none,
  none, none, none, none, none, some w368, none, none, some w16, some w333, none, none,
  none, none, some w432, some w3392, some w622, some w2812, some w343, some w2901, none, none, none, none,
  none, some w87, some w21, some w284, none, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w523, none, none, none, none, none, none, none, some w286,
  some w35, some w1161, none, none, none, none, none, none, none, none, some w355, some w2681,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w3507,
  none, some w6047, none, some w4543, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1684, none, some w14653, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1372
]
private def group10_pathWords48 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434906896945, 0, 591152960545, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 581525188900, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23211909921, 27238441761, 0, 36345324321,
  41397146657, 45507564577, 0, 0, 15729124674, 18648507154, 23211909906, 27238441746, 0,
  36345324306, 0, 0, 0, 0, 0, 0, 0, 27792851475,
  0, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27271835940, 31769375012, 36866306340, 41390601812, 45456240932, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650981, 0, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 43774138759, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 45453808504,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1167618849, 0, 1704489761, 0,
  2304144161, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1704603940, 0, 2304192804, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2268144726
]⟩

private def group10_seed48 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17905854661143, group10_pathWords48, 3, [0, 3, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group10_pathWords48.checked 17905854661143 = true from checked_of_cells (cells := group10_pathCells48) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells49 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w4193, some w627, some w1392, some w485, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w4192,
  none, some w172, some w62, some w15758, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w15757,
  none, none, none, none, none, none, none, some w6, none, some w325, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w4981, some w4983, some w139, some w14, some w1025, some w3398, some w350,
  some w80, some w41, none, none, some w17, some w51, some w15, some w1043, some w1619, some w360, some w85, some w204,
  none, none, none, some w6094, none, some w368, some w248, none, some w16, some w5049, none, none,
  none, none, some w73, some w22, some w622, some w1284, some w15274, some w15464, none, none, none, none,
  none, some w87, some w21, none, some w282, none, none, none, none, none, none, none,
  some w96, some w23, some w15273, some w1356, none, none, none, none, none, none, none, some w115,
  some w35, some w2028, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w5041, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1281,
  none, none, none, none, some w193, some w8453, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w17623, some w9177,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w12663
]
private def group10_pathWords49 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 444567231025, 508219267105, 581525189665, 662303045665,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444563958100,
  0, 581525188900, 662249698900, 727300186420, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 727261980790, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728031774055, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10861517361, 15725918241, 18630613553, 23211909921, 27792851745, 31769375777, 36345324321,
  40926266145, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27792851730, 31763704194,
  36345324306, 40926266130, 45507564594, 0, 0, 0, 17858714019, 0, 27792851475,
  31763630499, 0, 40926265875, 45456261651, 0, 0, 0, 0, 23211909924,
  27793174820, 31769375012, 36345324324, 40105419060, 45456261684, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 41390606181, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40067213430, 45501985878, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 45502121319, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774408281, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411441, 0, 0, 0,
  0, 2557891617, 2841016353, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2506588724, 2841016356, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737337945
]⟩

private def group10_seed49 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17905858134583, group10_pathWords49, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 39
  validPaths := (show group10_pathWords49.checked 17905858134583 = true from checked_of_cells (cells := group10_pathCells49) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells50 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w2223, none, some w1125, some w38, some w11, none, none,
  none, some w2, none, none, none, some w745, none, some w4213, none, none, none, none,
  none, some w859, none, none, none, some w0, none, none, none, none, some w7, some w30631,
  none, some w172, none, some w2056, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w31257, some w3442, some w789,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w25782, none, some w139, some w14, some w1233, some w5257, some w350,
  some w79, some w2302, none, none, some w17, some w26209, some w15, some w26784, none, some w360, some w5840, some w2397,
  none, none, none, some w26124, some w1741, some w368, none, some w18575, some w16, some w92, none, none,
  none, none, some w26574, some w22, some w3532, some w11434, some w3285, some w10352, none, none, none, none,
  none, some w87, some w21, some w958, some w5572, some w1241, none, none, none, none, none, none,
  some w96, some w23, some w1200, some w192, none, none, none, none, none, none, none, some w27555,
  some w170, some w29370, none, none, none, none, none, none, none, none, some w140, some w29838,
  none, none, none, none, none, none, none, none, none, some w29364, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, none, none, none, some w5506, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1308
]
private def group10_pathWords50 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444590543905, 0, 591147587185, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 591146739010,
  0, 728048821570, 0, 0, 0, 0, 0, 434900535715, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 436379087140,
  0, 581525188900, 0, 727300190500, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 565481578870, 662371902550, 728115651670, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9757669489, 0, 18630613553, 23211909921, 27792851505, 32273683489, 36345324321,
  40926265905, 45456261921, 0, 0, 15729124674, 18683758354, 23211909906, 27273692946, 0,
  36345324306, 40854054210, 45456261906, 0, 0, 0, 17741273475, 22583675299, 27792851475,
  0, 36257946019, 40926265875, 45507564579, 0, 0, 0, 0, 24062226724,
  27793174820, 31769243940, 36866298660, 40105423140, 45456233252, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946712421, 41398243909, 45507228229, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40920884310, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 35342598679, 40853718375, 43898978839, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 45456233016,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43896611929, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 0,
  0, 0, 2743686177, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2843944022
]⟩

private def group10_seed50 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17905862361623, group10_pathWords50, 3, [0, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group10_pathWords50.checked 17905862361623 = true from checked_of_cells (cells := group10_pathCells50) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells51 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, some w2223, none, some w107, some w38, some w750, none, none,
  some w26, some w2, some w285, some w7450, none, some w473, some w354, some w3451, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w27, none,
  none, some w689, none, some w7510, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, none, some w457,
  none, none, none, none, none, none, none, some w39, none, some w408, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w14, some w26807, some w5257, some w350,
  some w1482, some w2302, none, none, some w17, some w51, some w15, some w26806, some w9263, some w360, some w4601, some w2397,
  none, none, none, none, none, some w368, none, none, some w16, some w93, none, none,
  none, none, some w201, some w9230, some w8510, some w8544, some w8567, some w9397, none, none, none, none,
  none, some w239, some w86, none, none, some w739, none, none, none, none, none, none,
  some w232, some w90, some w761, some w679, none, none, none, none, none, none, none, some w268,
  some w657, some w1357, none, none, none, none, none, none, none, none, some w337, some w2681,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w14544,
  none, none, none, some w10087, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3966
]
private def group10_pathWords51 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 444590543905, 0, 591152960545, 662372242465,
  728055043105, 0, 0, 251665994770, 298089816850, 371390558530, 444590543890, 0, 591152960530,
  662372242450, 728055043090, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 581525189140, 0, 727300190740, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211909921, 27708183585, 32273683489, 36345324321,
  40860275745, 45456261921, 0, 0, 15729124674, 18630613554, 23211909906, 27708183570, 32273683474,
  36345324306, 40860275730, 45456261906, 0, 0, 0, 0, 0, 27792851475,
  0, 0, 40926265875, 45507564563, 0, 0, 0, 0, 23211909908,
  27271836180, 31769244180, 36866306580, 40105423380, 45456241172, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 0, 0, 45507354949, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 40922911830, 45503091798, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 40854701415, 45503038823, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 45453808504,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1704489746,
  0, 0, 0, 2841015058, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2843939926
]⟩

private def group10_seed51 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17905862459935, group10_pathWords51, 3, [1, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group10_pathWords51.checked 17905862459935 = true from checked_of_cells (cells := group10_pathCells51) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells52 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, some w499, none, some w3097, none, none,
  some w26, some w2, none, some w7450, none, some w549, some w354, some w50, none, none, none, none,
  none, some w458, none, none, none, some w56, none, none, none, none, some w27, some w19480,
  none, some w689, none, some w7510, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w19618, some w2185, some w506,
  none, none, none, none, none, none, none, some w39, none, some w408, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w17994, some w130, some w18112, some w14, some w18304, none, some w350,
  some w5024, some w2302, none, none, none, some w51, some w15, some w1689, some w9263, some w360, some w124, some w2397,
  none, none, none, some w18074, some w767, some w1583, none, some w9282, some w123, some w93, none, none,
  none, none, some w18237, some w82, some w8510, some w6137, some w8567, some w6183, none, none, none, none,
  none, some w239, some w86, some w284, some w3289, some w929, none, none, none, none, none, none,
  some w232, some w90, some w774, some w679, none, none, none, none, none, none, none, some w18549,
  some w657, some w19125, none, none, none, none, none, none, none, none, some w337, some w13227,
  none, none, none, none, none, none, none, none, none, some w19123, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w312,
  none, none, none, some w8443, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3966
]
private def group10_pathWords52 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 591147787585, 0,
  728049870145, 0, 0, 251665994770, 298089816850, 0, 444590543890, 0, 591146538610,
  662372242450, 728121033010, 0, 0, 0, 0, 0, 434884807075, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 436379087380,
  0, 581525189140, 0, 727300190740, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 565481575030, 662371963990, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10607039809, 15729124673, 18683758369, 23211909921, 27273692961, 0, 36345324321,
  40855102785, 45456261921, 0, 0, 0, 18630613554, 23211909906, 27792851250, 32273683474,
  36345324306, 40926265650, 45456261906, 0, 0, 0, 17489615235, 22567946659, 27792851235,
  0, 36273674659, 40926265635, 45507564563, 0, 0, 0, 0, 24062226964,
  27793175060, 31769244180, 36866302740, 40105423380, 45456237332, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36946650981, 41398247749, 45507293509, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 40921928790, 45503091798, 0, 0,
  0, 0, 0, 0, 0, 35342598439, 40854701415, 43898978599, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 45456236856,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43896673369, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1737073426,
  0, 0, 0, 2743686162, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2843939926
]⟩

private def group10_seed52 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17905862394383, group10_pathWords52, 3, [1, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group10_pathWords52.checked 17905862394383 = true from checked_of_cells (cells := group10_pathCells52) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells53 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w84, none, some w19619, some w38, some w19886, none, none,
  none, some w2, none, some w83, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w172, none, some w2056, none, none, none, none, none, some w4, none, some w127,
  none, some w568, none, none, none, none, none, none, some w5, some w4409, none, some w3729,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w19948, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w17980, some w18054, some w18141, some w202, some w18324, some w5257, some w4589,
  some w79, some w19252, none, none, some w17, some w18140, some w203, some w18323, none, some w4588, some w267, some w19251,
  none, none, none, none, none, some w368, none, some w5832, some w16, some w5592, none, none,
  none, none, some w73, some w22, some w3532, some w1284, some w3285, some w4624, none, none, none, none,
  none, some w87, some w21, some w1066, some w2392, some w5874, none, none, none, none, none, none,
  some w96, some w23, some w4172, some w192, none, none, none, none, none, none, none, some w115,
  some w170, some w619, none, none, none, none, none, none, none, none, some w18825, some w19256,
  none, none, none, none, none, none, none, none, none, some w5285, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w17498, none, some w5506, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w7825
]
private def group10_pathWords53 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434991899425, 0, 565481731105, 662372242465,
  702383813665, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 581525188900, 0, 727300190500, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 728048486245, 0, 0, 0, 0,
  0, 0, 517982987350, 580929169750, 0, 700386347350, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 727299924280, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9787775025, 15189046305, 19165446945, 22675039009, 27721827105, 32273683489, 36311769889,
  40926265905, 45454164769, 0, 0, 15729124674, 19165446930, 22675038994, 27721827090, 0,
  36311769874, 41398265154, 45454164754, 0, 0, 0, 0, 0, 27792851475,
  0, 36866310675, 40926265875, 45456245267, 0, 0, 0, 0, 23211909924,
  27793174820, 31769243940, 36345324324, 40105423140, 45456261924, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946724709, 40853718885, 45503104869, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40066168950, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 40105156920, 45456245304,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774146137, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2208912417, 0, 2743686177, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2840863032
]⟩

private def group10_seed53 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17905862590999, group10_pathWords53, 3, [0, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group10_pathWords53.checked 17905862590999 = true from checked_of_cells (cells := group10_pathCells53) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells54 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w529, none, none, none, none, none, none,
  some w26, some w2, none, some w600, none, none, none, some w50, none, none, none, some w476,
  none, none, none, none, none, some w56, none, none, none, none, some w27, some w10400,
  some w699, some w689, none, some w580, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, some w813, some w1170,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w139, some w14, some w4575, some w275, some w350,
  none, some w1037, none, none, none, some w51, some w15, some w4574, some w289, some w360, some w124, some w88,
  none, none, none, none, none, some w1583, none, none, some w123, some w176, none, none,
  none, none, some w201, some w986, some w1332, some w3988, some w1116, some w920, none, none, none, none,
  none, some w146, some w86, none, none, none, none, none, none, none, none, none,
  some w159, some w90, some w2151, some w2081, none, none, none, none, none, none, none, some w200,
  some w113, some w2172, none, none, none, none, none, none, none, none, some w234, some w114,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w2064, none, some w3052,
  none, none, none, some w3816, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3646, none, none, none, some w9187,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w12647
]
private def group10_pathWords54 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 444690801985, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 444690797650, 0, 0,
  0, 728121033010, 0, 0, 0, 279800416675, 0, 0, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444623106580,
  508292641300, 581525189140, 0, 728121025300, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662265157750, 700637878390, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630613553, 23211909921, 27788944161, 31768290081, 36345324321,
  0, 45507564081, 0, 0, 0, 18630613554, 23211909906, 27788944146, 31768290066,
  36345324306, 40926265650, 45507564562, 0, 0, 0, 0, 0, 27792851235,
  0, 0, 40926265635, 45507564051, 0, 0, 0, 0, 23211909908,
  27256304148, 31769375252, 36345324308, 40926257940, 45507564052, 0, 0, 0, 0,
  0, 27793174821, 32373940549, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36946711638, 41390594166, 43789867126, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41391572327, 43789867399, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1166648082, 0, 1703518994,
  0, 0, 0, 2844082482, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1704604180, 0, 0, 0, 2844074772, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2735888502
]⟩

private def group10_seed54 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17905887494799, group10_pathWords54, 3, [1, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 45
  validPaths := (show group10_pathWords54.checked 17905887494799 = true from checked_of_cells (cells := group10_pathCells54) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells55 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w11677, some w440, some w1392, none, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w2400,
  some w112, some w172, none, some w1113, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w129, some w301,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w139, some w14, some w1025, some w275, some w350,
  some w80, some w41, none, none, some w17, some w51, some w15, some w1043, some w289, some w360, some w85, some w204,
  none, none, none, some w522, none, some w368, none, none, some w16, some w176, none, none,
  none, none, some w73, some w406, some w622, some w1284, some w1554, some w2175, none, none, none, none,
  none, some w146, some w21, none, none, none, none, none, none, none, none, none,
  some w159, some w23, some w2151, some w1069, none, none, none, none, none, none, none, some w200,
  some w35, some w1161, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1008,
  none, some w1895, none, none, none, some w1538, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1684, none, none, none, some w1198,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w12647
]
private def group10_pathWords55 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 444623107105, 508292641825, 581525189665, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444623106340,
  508292641060, 581525188900, 0, 728121024820, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630613553, 23211909921, 27792851745, 31768290081, 36345324321,
  40926266145, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27792851730, 31768290066,
  36345324306, 40926266130, 45507564594, 0, 0, 0, 17807411619, 0, 27792851475,
  0, 0, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27256303908, 31769375012, 36345324324, 40926257460, 45507564084, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 41390594166, 43774138486, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 43774138759, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1166648097, 0, 1736786721, 0,
  0, 0, 2844082977, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1704603940, 0, 0, 0, 2844222756, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2735888502
]⟩

private def group10_seed55 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17905887494839, group10_pathWords55, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 45
  validPaths := (show group10_pathWords55.checked 17905887494839 = true from checked_of_cells (cells := group10_pathCells55) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells56 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w884, none, none, none, some w11, none, none,
  none, some w2, none, some w661, none, none, none, none, none, none, none, some w1026,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w2400,
  some w112, some w172, none, some w667, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w129, some w301,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w971, none, some w139, some w14, some w4575, some w275, some w350,
  some w79, some w41, none, none, some w436, some w51, some w15, some w4574, some w289, some w360, none, some w1132,
  none, none, none, none, none, some w368, none, none, some w16, some w1251, none, none,
  none, none, some w73, some w406, some w622, some w1284, some w1225, some w1131, none, none, none, none,
  none, some w400, some w21, none, none, none, none, none, none, none, none, none,
  some w479, some w23, some w4371, some w1069, none, none, none, none, none, none, none, some w662,
  some w35, some w1161, none, none, none, none, none, none, none, none, some w711, some w37,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1008,
  none, some w1411, none, none, none, some w3267, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1684, none, none, none, some w12728,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w25098
]
private def group10_pathWords56 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690801745, 0, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 444690797890, 0, 0,
  0, 0, 0, 0, 0, 283826948515, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444623106340,
  508292641060, 581525188900, 0, 728121021220, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004881, 0, 18630613553, 23211909921, 27788944161, 31768290081, 36345324321,
  40926265905, 45507564577, 0, 0, 15729124626, 18630613554, 23211909906, 27788944146, 31768290066,
  36345324306, 0, 45507563826, 0, 0, 0, 0, 0, 27792851475,
  0, 0, 40926265875, 45507563811, 0, 0, 0, 0, 23211909924,
  27256303908, 31769375012, 36345324324, 40926253860, 45507563812, 0, 0, 0, 0,
  0, 27793175061, 32373936709, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373940566, 36946650198, 41391577206, 43774138486, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 41390589287, 43774138759, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1166648097, 0, 1703519009, 0,
  0, 0, 2844082737, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1704603940, 0, 0, 0, 2844070692, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2736871542
]⟩

private def group10_seed56 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17905887494743, group10_pathWords56, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 45
  validPaths := (show group10_pathWords56.checked 17905887494743 = true from checked_of_cells (cells := group10_pathCells56) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells57 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w11677, some w440, some w1392, none, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w2400,
  some w112, some w172, none, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, some w129, some w301,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w274, none, some w1025, some w275, some w350,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w3975, some w622, some w4591, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w96, some w23, none, none, none, none, none, none, none, none, none, some w286,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1008,
  none, some w1895, some w9125, some w250, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1684, some w14573, some w17502, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w4750, some w1140, none, none, none, none, none, none,
  none, none, none, some w5216
]
private def group10_pathWords57 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 444623107105, 508292641825, 581525189665, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444623106340,
  508292641060, 581525188900, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 662249429110, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18648507169, 0, 27792851745, 31768290081, 36345324321,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  27742843172, 31769375012, 36332777764, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1166648097, 0, 1736786721, 2023047969,
  2271560481, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1704603940, 1973039396, 2241474852, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023371862, 2309170262, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309170263
]⟩

private def group10_seed57 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17905888018999, group10_pathWords57, 2, [0, 3, 5, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group10_pathWords57.checked 17905888018999 = true from checked_of_cells (cells := group10_pathCells57) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells58 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, none, none, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w2400,
  some w112, some w172, none, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, some w129, some w301,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w14, some w4575, some w275, some w350,
  some w79, some w41, none, none, some w17, some w273, some w15, some w4574, some w289, some w360, none, none,
  none, none, none, some w522, none, some w368, none, none, some w16, some w333, none, none,
  none, none, some w432, some w3975, some w622, some w4591, none, none, none, none, none, none,
  none, some w146, some w21, none, none, none, none, none, none, none, none, none,
  some w159, some w23, some w1250, some w1069, none, none, none, none, none, none, none, some w286,
  some w35, some w1161, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1684, some w14573, some w17502, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1865, some w2143, none, none, none, none, none, none,
  none, none, none, some w14664
]
private def group10_pathWords58 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 0, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444623106340,
  508292641060, 581525188900, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 662249429110, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23211909921, 27788944161, 31768290081, 36345324321,
  40926265905, 45507564577, 0, 0, 15729124674, 18648507154, 23211909906, 27788944146, 31768290066,
  36345324306, 0, 0, 0, 0, 0, 17807411619, 0, 27792851475,
  0, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27742843172, 31769375012, 36332777764, 0, 0, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 41390589302, 43774138486, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 43774138759, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1704603940, 1973039396, 2241474852, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023371350, 2309165654, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309165655
]⟩

private def group10_seed58 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17905888019095, group10_pathWords58, 3, [3, 5, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group10_pathWords58.checked 17905888019095 = true from checked_of_cells (cells := group10_pathCells58) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells59 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w4193, some w143, none, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w2400,
  some w112, some w172, some w62, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w129, some w301,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w4981, some w4983, some w139, some w14, some w4575, some w275, some w350,
  some w79, some w41, none, none, some w17, some w51, some w15, some w4574, some w289, some w360, none, none,
  none, none, none, some w6094, none, some w368, some w248, none, some w16, some w5049, none, none,
  none, none, some w73, some w406, some w622, some w1284, some w584, some w326, none, none, none, none,
  none, some w87, some w21, none, some w282, none, none, none, none, none, none, none,
  some w96, some w23, some w1710, some w1069, none, none, none, none, none, none, none, some w115,
  some w35, some w7971, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w5041, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1008,
  none, some w1411, some w3954, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1684, some w515, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w14589
]
private def group10_pathWords59 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444567231025, 508218087985, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444623106340,
  508292641060, 581525188900, 662249698900, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10861517361, 15725918241, 18630613553, 23211909921, 27788944161, 31768290081, 36345324321,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27788944146, 31768290066,
  36345324306, 0, 0, 0, 0, 0, 17858714019, 0, 27792851475,
  31763630499, 0, 40926265875, 45456261651, 0, 0, 0, 0, 23211909924,
  27256303908, 31769375012, 36345324324, 41392043604, 43774408276, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 41390606181, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41391773814, 43774138486, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774416231, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774408281, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1166648097, 0, 1703519009, 1985585953,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1704603940, 2023371044, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2015603030
]⟩

private def group10_seed59 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17905891688983, group10_pathWords59, 3, [0, 3, 5, 6]⟩
  ears := ⟨#[

]⟩
  edges := 41
  validPaths := (show group10_pathWords59.checked 17905891688983 = true from checked_of_cells (cells := group10_pathCells59) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells60 : List (Option (WordWitness 10)) := [
  none, some w2508, some w1, some w2131, none, none, none, none, none, some w11, none, none,
  none, some w2130, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w2688, some w19513,
  some w3430, some w172, none, none, none, none, none, none, none, some w4, some w198, none,
  none, none, none, none, none, none, none, none, some w5, some w185, some w3320, some w301,
  none, none, none, none, none, none, none, some w6, some w247, some w3728, none, none,
  none, none, none, none, none, none, some w2616, none, none, none, none, none,
  none, none, none, none, none, some w2702, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w3973, some w26954, some w5006, some w350,
  some w79, some w41, none, none, some w17, some w349, some w4143, some w26953, some w5545, some w360, none, none,
  none, none, none, some w12778, none, some w368, some w5254, none, some w16, some w392, none, none,
  none, none, some w510, some w3975, some w622, some w6129, none, none, none, none, none, none,
  none, some w146, some w1945, none, none, none, none, none, none, none, none, none,
  some w159, some w23, some w1250, some w3170, none, none, none, none, none, none, none, some w286,
  some w35, some w19065, none, none, none, none, none, none, none, none, some w348, some w5577,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1684, some w14573, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1865
]
private def group10_pathWords60 : PathTable 10 := ⟨#[
  0, 156085295665, 251665994785, 298341475105, 0, 0, 0, 0, 0,
  728121033265, 0, 0, 0, 298341475090, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 375417090340, 448649638180,
  517100679460, 581525188900, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 662249428870, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 700386220135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428840, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386211465,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23463568161, 28040602401, 32318792481, 36345324321,
  40926265905, 45507564577, 0, 0, 15729124674, 18631729938, 23463568146, 28040602386, 32318792466,
  36345324306, 0, 0, 0, 0, 0, 17808394659, 0, 27792851475,
  31819383315, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27742843172, 31769375012, 36064342308, 0, 0, 0, 0, 0, 0,
  0, 27793174821, 31819706661, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 41390589302, 43774220406, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 43774220391, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774138216,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1704603940, 1973039396, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023371350
]⟩

private def group10_seed60 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17905921573527, group10_pathWords60, 3, [3, 5, 6]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group10_pathWords60.checked 17905921573527 = true from checked_of_cells (cells := group10_pathCells60) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells61 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, none, none, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w2400,
  some w3430, some w172, none, none, none, none, none, none, none, some w4, some w198, none,
  none, none, none, none, none, none, none, none, some w5, none, some w129, some w301,
  none, none, none, none, none, none, none, some w6, some w2267, some w3728, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w14, some w4575, some w5006, some w350,
  some w79, some w41, none, none, some w17, some w349, some w15, some w4574, some w5545, some w360, none, none,
  none, none, none, some w522, none, some w368, some w5254, none, some w16, some w392, none, none,
  none, none, some w510, some w26950, some w622, some w6129, none, none, none, none, none, none,
  none, some w146, some w1945, none, none, none, none, none, none, none, none, none,
  some w159, some w23, some w2151, some w1069, none, none, none, none, none, none, none, some w200,
  some w35, some w5578, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1865, none, some w612, some w12647, none, none, none, none,
  none, none, none, none, some w3263, some w351, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1107
]
private def group10_pathWords61 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 0, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444623106340,
  517100679460, 581525188900, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249429095, 700386220135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23211909921, 27788944161, 32318792481, 36345324321,
  40926265905, 45507564577, 0, 0, 15729124674, 18631729938, 23211909906, 27788944146, 32318792466,
  36345324306, 0, 0, 0, 0, 0, 17807411619, 0, 27792851475,
  31819383315, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  28011278628, 31769375012, 36064342308, 0, 0, 0, 0, 0, 0,
  0, 27793174821, 31819706661, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 41390594166, 43774138486, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 43774138471, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023371350, 0, 2586911830, 2735888502, 0,
  0, 0, 0, 0, 0, 0, 0, 2586912103, 2735883623,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735883657
]⟩

private def group10_seed61 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17905954603671, group10_pathWords61, 3, [5, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group10_pathWords61.checked 17905954603671 = true from checked_of_cells (cells := group10_pathCells61) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells62 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w529, none, none, none, some w464, none, none,
  some w26, some w2, none, some w477, none, some w453, none, some w50, none, none, none, some w476,
  none, none, none, some w279, none, some w56, none, none, none, none, some w27, some w3079,
  none, some w689, none, some w397, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, none, some w3886,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w291, some w14, some w1972, some w1572, some w350,
  none, some w141, none, none, some w950, some w51, some w15, some w1689, some w851, some w360, some w124, some w142,
  none, none, none, some w134, none, some w3976, some w1166, none, some w123, some w176, none, none,
  none, none, some w787, some w12877, some w1332, some w5827, some w684, some w920, none, none, none, none,
  none, some w146, some w86, none, none, some w588, none, none, none, none, none, none,
  some w159, some w90, none, some w3170, none, none, none, none, none, none, none, some w200,
  some w113, some w838, none, none, none, none, none, none, none, none, some w234, some w1485,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, some w9089, none, none,
  none, some w4749, none, none, none, some w1119, none, none, none, none, none, some w12525,
  none, none, none, some w2207, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1738
]
private def group10_pathWords62 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 444690801985, 0, 0, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 0, 444690813970, 0, 581519358610,
  0, 728121033010, 0, 0, 0, 279800416675, 0, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690813460,
  0, 581525189140, 0, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 701490174070, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630611505, 23211909921, 27793175841, 32373941569, 36345324321,
  0, 45507564321, 0, 0, 13226113170, 18630613554, 23211909906, 27792851250, 32373953554,
  36345324306, 40926265650, 45507564306, 0, 0, 0, 18630611475, 0, 27792659475,
  31763540387, 0, 40926265635, 45507564051, 0, 0, 0, 0, 23211877140,
  27792847380, 31769375252, 36345291540, 40926261780, 45507564052, 0, 0, 0, 0,
  0, 27793174821, 32373940549, 0, 0, 43774478181, 0, 0, 0,
  0, 0, 0, 32373936726, 36946711638, 0, 43774220406, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41391572327, 45402375527, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 45400413816,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 696739121, 0, 0, 0, 1737052961, 0,
  0, 0, 2844222753, 0, 0, 0, 0, 0, 1737052946,
  0, 0, 0, 2844222770, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2837648470
]⟩

private def group10_seed62 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17906390811535, group10_pathWords62, 3, [0, 1, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group10_pathWords62.checked 17906390811535 = true from checked_of_cells (cells := group10_pathCells62) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells63 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, none, some w148, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  none, some w172, none, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w301,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w291, some w14, some w1972, some w281, some w350,
  some w79, some w141, none, none, some w17, some w51, some w15, some w373, none, some w360, none, some w142,
  none, none, none, some w134, none, some w368, none, some w324, some w16, some w176, none, none,
  none, none, some w73, some w3272, some w622, some w1284, some w162, some w365, none, none, none, none,
  none, some w146, some w21, none, none, some w588, none, none, none, none, none, none,
  some w159, some w23, none, some w3414, none, none, none, none, none, none, none, some w200,
  some w35, some w1161, none, none, none, none, none, none, none, none, some w234, some w1485,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w786,
  none, some w4749, none, none, none, some w1119, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1684, none, none, none, some w1198,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w10061
]
private def group10_pathWords63 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 0, 581519448625, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 581525188900, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630611505, 23211909921, 27793175841, 32373953569, 36345324321,
  40926265905, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27793175874, 0,
  36345324306, 0, 45507564306, 0, 0, 0, 18630611475, 0, 27792851475,
  0, 36344965539, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27792847140, 31769375012, 36345324324, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 0, 43774478181, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 0, 43843229814, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 43774138759, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 45400413816,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164413217, 0, 1737052961, 0,
  0, 0, 2844222753, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1704603940, 0, 0, 0, 2844222756, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2735904886
]⟩

private def group10_seed63 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17906390811543, group10_pathWords63, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group10_pathWords63.checked 17906390811543 = true from checked_of_cells (cells := group10_pathCells63) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

def batch58 : Array (CliqueBoxSeed 10 3 7 8 (by decide)) :=
  #[group10_seed0, group10_seed1, group10_seed2, group10_seed3, group10_seed4, group10_seed5, group10_seed6, group10_seed7, group10_seed8, group10_seed9, group10_seed10, group10_seed11, group10_seed12, group10_seed13, group10_seed14, group10_seed15, group10_seed16, group10_seed17, group10_seed18, group10_seed19, group10_seed20, group10_seed21, group10_seed22, group10_seed23, group10_seed24, group10_seed25, group10_seed26, group10_seed27, group10_seed28, group10_seed29, group10_seed30, group10_seed31, group10_seed32, group10_seed33, group10_seed34, group10_seed35, group10_seed36, group10_seed37, group10_seed38, group10_seed39, group10_seed40, group10_seed41, group10_seed42, group10_seed43, group10_seed44, group10_seed45, group10_seed46, group10_seed47, group10_seed48, group10_seed49, group10_seed50, group10_seed51, group10_seed52, group10_seed53, group10_seed54, group10_seed55, group10_seed56, group10_seed57, group10_seed58, group10_seed59, group10_seed60, group10_seed61, group10_seed62, group10_seed63]

end RamseyC11.CliqueProfiles.Ear3Length8
end
