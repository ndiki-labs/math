module
import all RamseyC11.EightEdgeEars.Part01
import all RamseyC11.CliqueEarChecking

import all RamseyC11.EightEdgeEars.Part02Segment009


section
namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 8192
set_option maxHeartbeats 0

open ExactPathReplay TrianglePathBank

private def group19_pathCells0 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w390, none, some w1561, some w11, none, none,
  none, some w2, none, none, none, none, some w1396, none, none, none, none, none,
  none, none, some w205, none, none, some w0, none, none, none, none, some w7, none,
  none, none, some w598, none, none, none, none, none, none, some w4, some w30993, none,
  some w263, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w32257, some w1610, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, some w25918, some w139, some w14, some w4570, some w749, some w1523,
  some w79, some w41, none, none, some w17, some w12792, some w15, none, some w27285, none, some w28451, some w2026,
  none, none, none, some w11274, some w26368, some w2167, some w1271, some w512, some w16, some w92, none, none,
  none, none, some w26520, some w22, some w27272, none, some w639, some w1009, none, none, none, none,
  none, some w27009, some w21, some w618, some w28907, some w29560, none, none, none, none, none, none,
  some w96, some w23, none, some w2219, none, none, none, none, none, none, none, some w115,
  some w35, some w2398, none, none, none, none, none, none, none, none, some w28894, some w37,
  none, none, none, none, none, none, none, none, none, some w29544, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w5217, some w351, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w25341
]
private def group19_pathWords0 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 517986402865, 0, 662268372865,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  662255920450, 0, 0, 0, 0, 0, 0, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 662265427540, 0, 0, 0, 0, 0, 0,
  444690797125, 509649957445, 0, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 663123800455, 728017028455, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13494561153, 18630613553, 23211909921, 27181427073, 32374150177, 36950065713,
  40926265905, 45507564577, 0, 0, 15729124674, 18633818418, 23211909906, 0, 32232858946,
  0, 40822793538, 43780629826, 0, 0, 0, 18633818403, 22583735971, 27181287843,
  32374150179, 36950065683, 40926265875, 45507564579, 0, 0, 0, 0, 23263187748,
  27793174820, 31853122340, 0, 40926589220, 43790136916, 0, 0, 0, 0,
  0, 28613620293, 32373936709, 36350136901, 41447592517, 44686193221, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 45501064278, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 45501007207, 0,
  0, 0, 0, 0, 0, 0, 0, 41445237528, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44648509833, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2551334247, 2735883623,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2790531465
]⟩

private def group19_seed0 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20100584325655, group19_pathWords0, 3, [6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group19_pathWords0.checked 20100584325655 = true from checked_of_cells (cells := group19_pathCells0) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group19_pathCells1 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, none, some w390, none, some w38, some w11, none, none,
  some w26, some w2, some w285, none, some w977, none, some w354, some w50, none, none, none, none,
  none, none, some w205, none, none, some w0, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, some w15590, none,
  some w15702, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w3570, some w408, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w4132, none, none, none, none, some w4787, none,
  some w5841, some w283, none, none, none, none, none, none, some w15097, none, some w15286, some w771,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w657, some w1357, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w4180, none, none,
  none, none, none, none, none, none, none, none, none, some w1812, none, none,
  none, none, some w5213, none, some w6418, some w25357, none, none, none, none, none, none,
  some w14588, none, some w17724, some w25355, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w9147, some w936, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w17845
]
private def group19_pathWords1 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 0, 517986402865, 0, 662372242465,
  728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 0, 517986402610, 0,
  662372242450, 728121033010, 0, 0, 0, 0, 0, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 509650084165, 0, 663161610565, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 663123792775, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754548273, 0, 0, 0, 0, 32273486881, 0,
  40863421473, 43896951841, 0, 0, 0, 0, 0, 0, 32273486866,
  0, 40863421458, 43896951826, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 40854701415, 45503038823, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44648502153, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609646641, 0, 0, 0, 0, 1990820641,
  0, 2590475041, 2792895041, 0, 0, 0, 0, 0, 0,
  1990820626, 0, 2590475026, 2792894786, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2553365863, 2736866663,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2790527881
]⟩

private def group19_seed1 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20100590617119, group19_pathWords1, 2, [0, 1, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 16
  validPaths := (show group19_pathWords1.checked 20100590617119 = true from checked_of_cells (cells := group19_pathCells1) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group19_pathCells2 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, none, some w713, none, some w38, some w13, none, none,
  none, some w2, none, none, some w712, none, none, some w12, none, none, none, none,
  none, none, some w205, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w3709, none,
  some w3443, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w3570, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w4132, some w4765, some w2969, some w14, some w448, some w18458, some w1287,
  some w80, some w283, none, none, some w17, some w2968, some w15, none, some w2335, some w1314, some w85, some w204,
  none, none, none, none, none, none, some w1271, some w512, some w16, some w92, none, none,
  none, none, some w4332, some w22, some w4786, none, some w4616, none, none, none, none, none,
  none, some w4578, some w21, some w618, some w5573, some w4384, none, none, none, none, none, none,
  some w96, some w23, none, some w192, none, none, none, none, none, none, none, some w115,
  some w170, some w619, none, none, none, none, none, none, none, none, some w4378, some w37,
  none, none, none, none, none, none, none, none, none, some w4180, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2113, some w351, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w6874
]
private def group19_pathWords2 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 0, 517986403105, 0, 662372242465,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 517986403090, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 509650080325, 0, 663161606725, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 663123792775, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754548273, 15194280993, 18633818913, 23211909921, 27793175585, 31853130785, 36950065953,
  40926266145, 43896951841, 0, 0, 15729124674, 18633818898, 23211909906, 0, 32374150194,
  36950065938, 40926266130, 45507564594, 0, 0, 0, 0, 0, 0,
  32374150179, 36950065683, 40926265875, 45507564579, 0, 0, 0, 0, 23263195428,
  27793174820, 31853130020, 0, 41447600420, 0, 0, 0, 0, 0,
  0, 28613743173, 32373936709, 36350136901, 41447600709, 44686316101, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 41445237048, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44648502153, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2553431399, 2735883623,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2790531977
]⟩

private def group19_seed2 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20100590617143, group19_pathWords2, 3, [6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 16
  validPaths := (show group19_pathWords2.checked 20100590617143 = true from checked_of_cells (cells := group19_pathCells2) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group19_pathCells3 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w529, some w30996, none, some w32268, none, none, none,
  some w26, some w2, none, some w600, some w977, none, some w354, some w50, none, none, none, some w476,
  none, none, some w1038, none, none, some w56, none, none, none, none, some w27, some w109,
  some w7464, none, some w2842, some w580, none, none, none, none, none, some w31, some w15590, none,
  some w15702, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w19829, some w408, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2968, none, none, some w15097, none, some w15286, some w771,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w18457, none, some w19014, some w3294, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w657, some w1184, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w19165, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1498, none, none,
  some w14588, none, some w17724, some w7298, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w1685, none, some w3132, some w25356,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w7801, some w7832, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w17844
]
private def group19_pathWords3 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 444690801985, 509650085185, 0, 663161611585,
  0, 0, 0, 251665994770, 298089816850, 0, 444690797650, 517986402610, 0,
  662372242450, 728121033010, 0, 0, 0, 279800416675, 0, 0, 517986402595,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690797140,
  517986394900, 0, 662372241940, 728121025300, 0, 0, 0, 0, 0,
  444690800965, 509650084165, 0, 663161610565, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 663123731335, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 18633818898, 0, 0, 32273486866,
  0, 40863421458, 43896951826, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 31853130260, 0, 41447600660, 43896951316, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 40854701415, 45503030631, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44648440713, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1164411666, 0, 0,
  1990820626, 0, 2590475026, 2843939922, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2023371284, 0, 2557891092, 2792894996, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2553357671, 2843944295,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2790396809
]⟩

private def group19_seed3 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20100590617231, group19_pathWords3, 2, [1, 3, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 16
  validPaths := (show group19_pathWords3.checked 20100590617231 = true from checked_of_cells (cells := group19_pathCells3) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group19_pathCells4 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w390, none, some w38, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, some w205, none, none, some w0, none, none, none, none, some w7, some w109,
  some w30995, none, some w32267, none, none, none, none, none, none, some w4, some w3709, none,
  some w3443, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w3570, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w4132, some w4765, some w2969, some w14, none, some w4787, some w1523,
  some w5841, some w283, none, none, some w17, some w2968, some w15, none, none, none, some w267, none,
  none, none, none, some w522, none, none, some w3280, some w512, some w16, some w176, none, none,
  none, none, some w4332, some w22, some w4786, some w6132, some w4616, some w29564, none, none, none, none,
  none, some w146, some w27275, some w618, some w28910, some w4384, none, none, none, none, none, none,
  some w159, some w23, none, some w192, none, none, none, none, none, none, none, some w200,
  some w170, some w1184, none, none, none, none, none, none, none, none, some w4378, some w37,
  none, none, none, none, none, none, none, none, none, some w4180, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w5213, none, some w6418, some w3964, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w7801, some w7832, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w17844
]
private def group19_pathWords4 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 517986402865, 0, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  509650080340, 0, 663161606740, 0, 0, 0, 0, 0, 0,
  444690797125, 509650080325, 0, 663161606725, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 663123792775, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754548273, 15194280993, 18633818913, 23211909921, 0, 32273486881, 36950065713,
  40863421473, 43896951841, 0, 0, 15729124674, 18633818898, 23211909906, 0, 0,
  0, 41398265154, 0, 0, 0, 0, 17807411619, 0, 0,
  32374149651, 36950065683, 40926265875, 45507564051, 0, 0, 0, 0, 23263195428,
  27793174820, 31853130020, 36350136916, 41447600420, 44686316116, 0, 0, 0, 0,
  0, 27793174821, 31853130021, 36350136901, 41447600421, 44686316101, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 0, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 40853718375, 45503030631, 0,
  0, 0, 0, 0, 0, 0, 0, 41445237048, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44648502153, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1990820641,
  0, 2590475041, 2743559457, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2553357671, 2843944295,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2790396809
]⟩

private def group19_seed4 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20100590617239, group19_pathWords4, 3, [0, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group19_pathWords4.checked 20100590617239 = true from checked_of_cells (cells := group19_pathCells4) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group19_pathCells5 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, some w30997, none, some w32269, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, some w205, none, none, some w0, none, none, none, none, some w7, none,
  some w1985, none, none, some w67, none, none, none, none, none, some w4, some w3709, none,
  some w3443, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w3570, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w4132, some w4765, some w2969, some w14, some w27013, some w2293, some w4356,
  some w5841, some w141, none, none, some w17, some w2968, some w15, some w373, some w2292, none, some w28911, some w142,
  none, none, none, none, none, none, some w1271, some w512, some w16, some w92, none, none,
  none, none, some w4332, some w22, some w4786, some w3407, some w162, some w365, none, none, none, none,
  none, some w4578, some w21, some w618, some w5573, some w4384, none, none, none, none, none, none,
  some w96, some w23, none, some w192, none, none, none, none, none, none, none, some w115,
  some w170, some w619, none, none, none, none, none, none, none, none, some w4378, some w37,
  none, none, none, none, none, none, none, none, none, some w4180, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2113, some w351, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w6874
]
private def group19_pathWords5 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 509650097185, 0, 663161623585,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517986398500, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 509650080325, 0, 663161606725, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 663123792775, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754548273, 15194280993, 18633818913, 23211909921, 28613760033, 32374149921, 36350153761,
  40863421473, 45507564321, 0, 0, 15729124674, 18633818898, 23211909906, 27793175874, 32374149906,
  0, 41447601474, 45507564306, 0, 0, 0, 0, 0, 0,
  32374150179, 36950065683, 40926265875, 45507564579, 0, 0, 0, 0, 23263195428,
  27793174820, 31853130020, 36950061348, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 28613743173, 32373936709, 36350136901, 41447600709, 44686316101, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 41445237048, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44648502153, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2553431399, 2735883623,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2790531977
]⟩

private def group19_seed5 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20100590617367, group19_pathWords5, 3, [6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group19_pathWords5.checked 20100590617367 = true from checked_of_cells (cells := group19_pathCells5) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group19_pathCells6 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, some w634, none, none, none, none, none,
  some w26, some w2, some w698, none, some w977, none, some w354, some w50, none, none, none, none,
  some w609, none, some w1038, none, none, some w56, none, none, none, none, some w27, none,
  some w72, none, none, none, none, none, none, none, none, some w31, some w15590, none,
  some w15702, some w800, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w19829, some w408, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w25756, some w130, some w2969, some w14, none, none, some w1067,
  some w2344, some w5875, none, none, some w26023, some w2968, some w15, none, some w15097, some w2341, some w15286, some w771,
  none, none, none, some w1173, some w26354, none, some w1446, some w1946, some w123, some w93, none, none,
  none, none, some w26522, some w82, some w18457, some w266, some w19014, some w1451, none, none, none, none,
  none, some w27012, some w86, some w1422, some w28487, some w29565, none, none, none, none, none, none,
  some w232, some w90, none, some w679, none, none, none, none, none, none, none, some w268,
  some w657, some w1357, none, none, none, none, none, none, none, none, some w28888, some w114,
  none, none, none, none, none, none, none, none, none, some w19165, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w9147, some w2285, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w17845
]
private def group19_pathWords6 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 517983069505, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 361107130210, 0, 517986402610, 0,
  662372242450, 728121033010, 0, 0, 0, 0, 361086028195, 0, 517986402595,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517982987860, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 509650084165, 0, 663161610565, 728120832325, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 663123731335, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9539577153, 15729124673, 18633818913, 23211909921, 0, 0, 36946732353,
  41398265153, 45503112513, 0, 0, 15194280978, 18633818898, 23211909906, 0, 32273486866,
  36950065458, 40863421458, 43896951826, 0, 0, 0, 17488644515, 22567889283, 0,
  32374150163, 36950065443, 40926265635, 45507564563, 0, 0, 0, 0, 23263195668,
  27793175060, 31853130260, 36946650708, 41447600660, 45507552020, 0, 0, 0, 0,
  0, 28613747013, 32373940549, 36350140741, 40863408453, 44686319941, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 0, 45503091798, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 40854701415, 45503038823, 0,
  0, 0, 0, 0, 0, 0, 0, 41445233208, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44648440713, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2553365863, 2843939431,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2790527881
]⟩

private def group19_seed6 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20100590619151, group19_pathWords6, 3, [6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group19_pathWords6.checked 20100590619151 = true from checked_of_cells (cells := group19_pathCells6) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group19_pathCells7 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, some w390, none, some w38, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, some w205, none, none, some w0, none, none, none, none, some w7, none,
  some w72, none, none, none, none, none, none, none, none, some w4, some w3709, none,
  some w3443, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w3570, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w4132, some w4765, some w2969, some w14, none, some w4787, some w1523,
  some w5841, some w283, none, none, some w17, some w2968, some w15, none, none, none, some w267, none,
  none, none, none, none, some w319, none, some w1271, some w512, some w16, some w92, none, none,
  none, none, some w4332, some w22, some w4786, some w266, some w4616, some w2220, none, none, none, none,
  none, some w4578, some w21, some w618, some w5573, some w4384, none, none, none, none, none, none,
  some w96, some w23, none, some w192, none, none, none, none, none, none, none, some w115,
  some w170, some w619, none, none, none, none, none, none, none, none, some w4378, some w37,
  none, none, none, none, none, none, none, none, none, some w4180, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w5213, none, some w6418, some w1815, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2113, some w2285, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w6874
]
private def group19_pathWords7 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 517986402865, 0, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 509650080325, 0, 663161606725, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 663123792775, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754548273, 15194280993, 18633818913, 23211909921, 0, 32273486881, 36950065713,
  40863421473, 43896951841, 0, 0, 15729124674, 18633818898, 23211909906, 0, 0,
  0, 41398265154, 0, 0, 0, 0, 0, 22588918179, 0,
  32374150179, 36950065683, 40926265875, 45507564579, 0, 0, 0, 0, 23263195428,
  27793174820, 31853130020, 36946650708, 41447600420, 45503030868, 0, 0, 0, 0,
  0, 28613743173, 32373936709, 36350136901, 41447600709, 44686316101, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 41445237048, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44648502153, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1990820641,
  0, 2590475041, 2844222001, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2553431399, 2843939431,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2790531977
]⟩

private def group19_seed7 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20100590619159, group19_pathWords7, 3, [0, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group19_pathWords7.checked 20100590619159 = true from checked_of_cells (cells := group19_pathCells7) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group19_pathCells8 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w59, none, some w38, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, some w205, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w1456, none,
  some w3443, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w3570, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w4132, some w4765, some w2969, some w14, none, some w4787, some w188,
  some w5841, some w1404, none, none, some w17, some w2968, some w15, none, some w254, none, some w267, none,
  none, none, none, none, none, none, some w1271, some w512, some w16, some w92, none, none,
  none, none, some w4332, some w22, some w2022, none, some w4616, some w165, none, none, none, none,
  none, some w4578, some w21, some w2447, some w160, some w4384, none, none, none, none, none, none,
  some w96, some w23, none, some w192, none, none, none, none, none, none, none, some w115,
  some w170, some w619, none, none, none, none, none, none, none, none, some w4378, some w37,
  none, none, none, none, none, none, none, none, none, some w4180, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w2066, none, none, some w1194, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w351
]
private def group19_pathWords8 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 517983327265, 0, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517986259525, 0, 663161606725, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 663123792775, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754548273, 15194280993, 18633818913, 23211909921, 0, 32273486881, 36946990113,
  40863421473, 45503370273, 0, 0, 15729124674, 18633818898, 23211909906, 0, 32373957954,
  0, 41398265154, 0, 0, 0, 0, 0, 0, 0,
  32374150179, 36950065683, 40926265875, 45507564579, 0, 0, 0, 0, 23263195428,
  27793174820, 32374141220, 0, 41447600420, 45507555620, 0, 0, 0, 0,
  0, 28613743173, 32373936709, 36949922373, 40926122565, 44686316101, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 41445237048, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44648502153, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 1990398533, 0, 0, 2843939397, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2735883623
]⟩

private def group19_seed8 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20100590621207, group19_pathWords8, 3, [4, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 16
  validPaths := (show group19_pathWords8.checked 20100590621207 = true from checked_of_cells (cells := group19_pathCells8) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group19_pathCells9 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, some w390, none, some w38, some w11, none, none,
  none, some w2, some w136, none, none, none, none, none, none, none, none, none,
  none, none, some w205, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w3709, none,
  some w3443, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w3570, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w4132, some w4765, some w2969, some w26395, none, some w4787, some w1523,
  some w5841, some w283, none, none, some w17, some w2968, some w26394, none, none, none, some w267, none,
  none, none, none, none, none, none, some w4155, some w512, some w16, some w445, none, none,
  none, none, some w4332, some w22, some w4786, none, some w4616, none, none, none, none, none,
  none, some w4578, some w21, some w618, some w5573, some w4384, none, none, none, none, none, none,
  some w321, some w23, none, some w192, none, none, none, none, none, none, none, some w376,
  some w170, some w2000, none, none, none, none, none, none, none, none, some w4378, some w37,
  none, none, none, none, none, none, none, none, none, some w4180, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w5213, none, some w6418, some w4552, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w9146, some w6432, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w25332
]
private def group19_pathWords9 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 517986402865, 0, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 509650080325, 0, 663161606725, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 663123792775, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754548273, 15194280993, 18633818913, 22660350753, 0, 32273486881, 36950065713,
  40863421473, 43896951841, 0, 0, 15729124674, 18633818898, 22660350738, 0, 0,
  0, 41398265154, 0, 0, 0, 0, 0, 0, 0,
  32374145555, 36950065683, 40926265875, 45507559955, 0, 0, 0, 0, 23263195428,
  27793174820, 31853130020, 0, 41447600420, 0, 0, 0, 0, 0,
  0, 28613743173, 32373936709, 36350136901, 41447600709, 44686316101, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 0, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 40853718375, 45503030375, 0,
  0, 0, 0, 0, 0, 0, 0, 41445237048, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44648502153, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1990820641,
  0, 2590475041, 2743559201, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2553357415, 2843944039,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2789348233
]⟩

private def group19_seed9 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20100590625303, group19_pathWords9, 3, [0, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group19_pathWords9.checked 20100590625303 = true from checked_of_cells (cells := group19_pathCells9) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group19_pathCells10 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w30296, some w182, some w390, none, some w38, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w2155,
  none, none, some w205, none, none, some w0, none, none, none, none, some w7, none,
  some w30813, some w97, some w3438, some w814, none, none, none, none, none, some w4, some w3709, none,
  some w3443, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w3570, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2969, some w14, none, some w4787, none,
  some w5841, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w4332, none, some w4786, none, some w4616, none, none, none, none, none,
  none, none, some w21, none, some w5573, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w28488, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  some w7777, none, some w5213, none, some w6418, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1990, none, some w515, none, some w24920, none,
  none, none, none, none, none, none, some w2066, none, some w11168, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2113
]
private def group19_pathWords10 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361438550065, 434906896945, 517986402865, 0, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298141118995, 0, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  489954059860, 591146415700, 654748919380, 728048498260, 0, 0, 0, 0, 0,
  444690797125, 509650080325, 0, 663161606725, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 663123792775, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18633818913, 23211909921, 0, 32273486881, 0,
  40863421473, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23263195428,
  0, 31853130020, 0, 41447600420, 0, 0, 0, 0, 0,
  0, 0, 32373936709, 0, 41447600709, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 40863421479, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 1453949729, 0, 1990820641,
  0, 2590475041, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450717476, 0, 2023371044, 0, 2590475044, 0, 0, 0, 0,
  0, 0, 0, 1990398533, 0, 2587390533, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2553431399
]⟩

private def group19_seed10 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20100590682647, group19_pathWords10, 2, [0, 3, 4, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 16
  validPaths := (show group19_pathWords10.checked 20100590682647 = true from checked_of_cells (cells := group19_pathCells10) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group19_pathCells11 : List (Option (WordWitness 10)) := [
  none, some w2904, some w1, some w1776, none, none, some w30832, some w107, some w38, some w750, none, none,
  none, some w1775, none, none, none, none, none, none, none, none, none, none,
  none, none, some w205, none, none, some w0, none, none, none, none, some w2995, none,
  none, none, none, none, none, none, none, none, none, some w2998, some w3709, some w3088,
  some w3443, none, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w2916, some w3570, some w53, none, none,
  none, none, none, none, none, none, some w2923, none, none, none, none, none,
  none, none, none, none, none, some w2927, none, none, none, none, none, none,
  none, none, none, none, none, some w4132, some w4765, some w2969, some w2441, none, some w4787, some w6926,
  some w1482, some w283, none, none, some w17, some w2968, some w2594, none, some w27079, some w246, some w267, some w2221,
  none, none, none, none, none, none, some w1271, some w512, some w16, some w92, none, none,
  none, none, some w4332, some w4579, some w4786, some w4798, some w4616, none, none, none, none, none,
  none, some w4578, some w21, some w618, some w5039, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w192, none, none, none, none, none, none, none, some w5560,
  some w4377, some w619, none, none, none, none, none, none, none, none, some w4378, some w4179,
  none, none, none, none, none, none, none, none, none, some w4180, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w14726, some w17846, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w6874
]
private def group19_pathWords11 : PathTable 10 := ⟨#[
  0, 156072773425, 251665994785, 298141119265, 0, 0, 496230618145, 591152960545, 662372242465,
  728055043105, 0, 0, 0, 298141119250, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 372211396900, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  457824211525, 509650080325, 591203078725, 663161606725, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591201050935, 663123792775, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 663123792760, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 714376034185,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754548273, 15194280993, 18633818913, 23263212321, 0, 32273486881, 36300018721,
  40860275745, 43896951841, 0, 0, 15729124674, 18633818898, 23263212306, 0, 31014413634,
  36947060034, 41398265154, 45503440194, 0, 0, 0, 0, 0, 0,
  32374150179, 36950065683, 40926265875, 45507564579, 0, 0, 0, 0, 23263195428,
  28614013220, 31853130020, 36950192420, 41447600420, 0, 0, 0, 0, 0,
  0, 28613743173, 32373936709, 36350136901, 41447264837, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36950065719, 41445237047, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 41445237048, 44648502136,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44648502153, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2590327351, 2790531383,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2790531977
]⟩

private def group19_seed11 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20100590748183, group19_pathWords11, 3, [6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group19_pathWords11.checked 20100590748183 = true from checked_of_cells (cells := group19_pathCells11) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group19_pathCells12 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w30338, some w84, some w30845, none, some w32260, some w11, none, none,
  none, some w2, some w30337, some w83, some w30844, none, some w32259, none, none, none, none, none,
  some w3423, none, some w205, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w3709, some w127,
  some w3443, some w568, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w3570, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w4132, none, none, some w202, none, some w4787, none,
  none, none, none, none, none, none, some w203, none, some w27105, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w21, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1812, none, none,
  some w7777, none, some w5213, none, none, none, none, none, none, none, some w23757, none,
  some w14588, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w2066
]
private def group19_pathWords12 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362768073505, 434991899425, 499670156065, 0, 663124149025,
  728121033265, 0, 0, 0, 298089816850, 362768073490, 434991899410, 499670156050, 0,
  663124149010, 0, 0, 0, 0, 0, 372211401235, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 509650080325, 591146403685, 663161606725, 728048486245, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 663123792775, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754548273, 0, 0, 22675039009, 0, 32273486881, 0,
  0, 0, 0, 0, 0, 0, 22675038994, 0, 31229384754,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 32373936709, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609646641, 0, 0, 1453949729, 0, 1990820641,
  0, 0, 0, 0, 0, 0, 0, 1453949714, 0,
  1990820626, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 1990398533
]⟩

private def group19_seed12 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20100590879255, group19_pathWords12, 2, [0, 1, 4, 6]⟩
  ears := ⟨#[

]⟩
  edges := 16
  validPaths := (show group19_pathWords12.checked 20100590879255 = true from checked_of_cells (cells := group19_pathCells12) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group19_pathCells13 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w390, none, some w38, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, some w205, none, none, some w0, none, none, none, none, some w7, none,
  none, none, some w62, none, none, none, none, none, none, some w4, some w3709, none,
  some w3443, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w3570, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w4132, some w4765, some w2969, some w14, some w483, some w4787, some w1523,
  some w5841, some w283, none, none, some w17, some w2968, some w15, none, none, none, some w267, none,
  none, none, none, some w3144, none, none, some w1271, some w512, some w16, some w92, none, none,
  none, none, some w4332, some w22, some w4786, none, some w4616, some w326, none, none, none, none,
  none, some w4578, some w21, some w618, some w5573, some w4384, none, none, none, none, none, none,
  some w96, some w23, none, some w192, none, none, none, none, none, none, none, some w115,
  some w170, some w619, none, none, none, none, none, none, none, none, some w4378, some w37,
  none, none, none, none, none, none, none, none, none, some w4180, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w5213, none, some w6418, some w25344, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2113, some w351, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w6874
]
private def group19_pathWords13 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 517986402865, 0, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690797125, 509650080325, 0, 663161606725, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 663123792775, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754548273, 15194280993, 18633818913, 23211909921, 27181750833, 32273486881, 36950065713,
  40863421473, 43896951841, 0, 0, 15729124674, 18633818898, 23211909906, 0, 0,
  0, 41398265154, 0, 0, 0, 0, 18633818643, 0, 0,
  32374150179, 36950065683, 40926265875, 45507564579, 0, 0, 0, 0, 23263195428,
  27793174820, 31853130020, 0, 41447600420, 43774408276, 0, 0, 0, 0,
  0, 28613743173, 32373936709, 36350136901, 41447600709, 44686316101, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 41445237048, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44648502153, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1990820641,
  0, 2590475041, 2790533169, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2553431399, 2735883623,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2790531977
]⟩

private def group19_seed13 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20100594811415, group19_pathWords13, 3, [0, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group19_pathWords13.checked 20100594811415 = true from checked_of_cells (cells := group19_pathCells13) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group19_pathCells14 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w132, none, some w32272, some w11, none, none,
  none, some w2, none, none, some w131, none, none, none, none, none, none, none,
  none, none, some w205, none, some w32271, some w0, none, none, none, none, some w7, some w109,
  some w3186, none, some w1801, none, none, none, none, none, none, some w4, none, none,
  some w263, none, none, none, none, none, none, none, some w5, none, some w3198, none,
  none, none, none, none, none, none, none, some w6, some w31855, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w25820, some w26062, some w26281, some w4330, some w245, some w3982, some w1523,
  some w4000, some w41, none, none, some w17, some w51, some w4565, some w258, some w3981, none, some w4173, none,
  none, none, none, some w26280, some w4333, some w27015, some w5005, some w512, some w16, some w29569, none, none,
  none, none, some w73, some w22, some w352, some w6132, some w639, some w7415, none, none, none, none,
  none, some w146, some w21, some w618, some w2215, some w734, none, none, none, none, none, none,
  some w159, some w23, some w882, some w8596, none, none, none, none, none, none, none, some w200,
  some w35, none, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w2872, some w17849, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w7813
]
private def group19_pathWords14 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 508224447265, 0, 663161688625,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 517986402835,
  0, 663161688595, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  508183161220, 0, 654825427540, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249490550, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 653994834535, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10008095281, 15677801761, 19489247793, 22690571041, 27188110113, 32285041441, 36950065713,
  40874976033, 45507564577, 0, 0, 15729124674, 18630613554, 22690571026, 27188110098, 32285041426,
  0, 40874976018, 0, 0, 0, 0, 19489247763, 23263199763, 28613825043,
  31853134355, 36950065683, 40926265875, 44686397971, 0, 0, 0, 0, 23211909924,
  27793174820, 32373936724, 36350136916, 40926589220, 43774207876, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36350136901, 40926589221, 43774150501, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 41390590070, 43774199926, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2590327315, 2792899091, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735887497
]⟩

private def group19_seed14 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20100599005847, group19_pathWords14, 3, [2, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group19_pathWords14.checked 20100599005847 = true from checked_of_cells (cells := group19_pathCells14) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group19_pathCells15 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, some w31000, none, some w32274, some w11, none, none,
  none, some w2, none, none, some w30999, none, some w32273, none, none, none, none, none,
  none, none, some w205, none, none, some w0, none, none, none, none, some w7, none,
  some w1985, none, none, some w67, none, none, none, none, none, some w4, some w30998, none,
  some w32270, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w32253, some w1833, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w25807, some w25970, some w26283, some w4330, some w27017, some w2293, some w4356,
  some w4000, some w29571, none, none, some w17, some w26282, some w4565, some w27016, some w2292, none, some w4173, some w29570,
  none, none, none, none, some w4333, none, some w5005, some w512, some w16, some w92, none, none,
  none, none, some w73, some w22, some w5009, some w3407, some w162, some w365, none, none, none, none,
  none, some w27014, some w27277, some w618, some w28912, some w29567, none, none, none, none, none, none,
  some w96, some w23, some w882, some w3297, none, none, none, none, none, none, none, some w115,
  some w2984, some w4626, none, none, none, none, none, none, none, none, some w28886, some w37,
  none, none, none, none, none, none, none, none, none, some w29537, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w11148, some w351, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w25337
]
private def group19_pathWords15 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 509650162465, 0, 663161688865,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 509650162450, 0,
  663161688850, 0, 0, 0, 0, 0, 0, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517986398500, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 509650149685, 0, 663161676085, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 663122683015, 728066241895, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9808012593, 14338851873, 19489248033, 22690571041, 28613825313, 32374149921, 36350153761,
  40874976033, 44686398241, 0, 0, 15729124674, 19489248018, 22690571026, 28613825298, 32374149906,
  0, 40874976018, 44686398226, 0, 0, 0, 0, 23263199763, 0,
  31853134355, 36950065683, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32374149924, 36950061348, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 28613812533, 31853134389, 36350136901, 41447604789, 44686385461, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390590070, 45504140118, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40871474535, 45504148839, 0,
  0, 0, 0, 0, 0, 0, 0, 41445167688, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44647392393, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2554475879, 2735883623,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2790466697
]⟩

private def group19_seed15 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20100599005975, group19_pathWords15, 3, [6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group19_pathWords15.checked 20100599005975 = true from checked_of_cells (cells := group19_pathCells15) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group19_pathCells16 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, some w132, none, none, some w11, none, none,
  none, some w2, none, none, some w131, none, none, none, none, none, none, none,
  none, none, some w205, none, none, some w0, none, none, none, none, some w7, none,
  some w72, none, none, none, none, none, none, none, none, some w4, some w2455, none,
  some w263, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w2464, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w2966, some w3386, some w1310, some w4330, some w245, some w3982, some w1523,
  some w4000, some w41, none, none, some w17, some w51, some w4565, some w258, some w3981, none, some w4173, none,
  none, none, none, none, some w4333, none, some w5005, some w512, some w16, some w3298, none, none,
  none, none, some w73, some w22, some w582, some w266, some w639, none, none, none, none, none,
  none, some w87, some w21, some w618, some w1240, some w4820, none, none, none, none, none, none,
  some w96, some w23, some w882, none, none, none, none, none, none, none, none, some w115,
  some w35, some w7970, none, none, none, none, none, none, none, none, some w3165, some w37,
  none, none, none, none, none, none, none, none, none, some w3171, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1230, some w1307, none, none, none, none, none, none, none,
  none, none, some w14712
]
private def group19_pathWords16 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 508224447265, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 507363629125, 0, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249559175, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10289191473, 15728924193, 17825307185, 22690571041, 27188110113, 32285041441, 36950065713,
  40874976033, 45507564577, 0, 0, 15729124674, 18630613554, 22690571026, 27188110098, 32285041426,
  0, 40874976018, 0, 0, 0, 0, 0, 23263199763, 0,
  31853134355, 36950065683, 40926265875, 45504356883, 0, 0, 0, 0, 23211909924,
  27793174820, 32373941844, 36946650708, 40926589220, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36350136901, 40926589509, 43774277701, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390590070, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774268551, 0,
  0, 0, 0, 0, 0, 0, 0, 41390597448, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774268553, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309165671, 2586985831, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586993992
]⟩

private def group19_seed16 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20100599007767, group19_pathWords16, 3, [6, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group19_pathWords16.checked 20100599007767 = true from checked_of_cells (cells := group19_pathCells16) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group19_pathCells17 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w132, none, none, some w11, none, none,
  none, some w2, none, none, some w131, none, none, none, none, none, none, none,
  none, none, some w205, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w1456, none,
  some w263, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w139, some w14966, some w245, some w3982, some w188,
  some w4000, some w1750, none, none, some w17, some w51, some w14965, some w258, some w3981, none, some w4173, some w1749,
  none, none, none, none, some w4333, none, some w5005, some w512, some w16, some w92, none, none,
  none, none, some w73, some w22, some w2022, none, some w639, some w165, none, none, none, none,
  none, some w87, some w21, some w2447, some w160, some w475, none, none, none, none, none, none,
  some w96, some w23, some w882, none, none, none, none, none, none, none, none, some w115,
  some w35, some w1796, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w4975, some w12726, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w25329
]
private def group19_pathWords17 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 508224447265, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517986259525, 0, 654825427525, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 22692913953, 27188110113, 32285041441, 36946990113,
  40874976033, 45504357153, 0, 0, 15729124674, 18630613554, 22692913938, 27188110098, 32285041426,
  0, 40874976018, 45504357138, 0, 0, 0, 0, 23263199763, 0,
  31853134355, 36950065683, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32374141220, 0, 40926589220, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36949922373, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390590070, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 45504140135, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2590184005, 2844009317, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2788238473
]⟩

private def group19_seed17 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20100599009815, group19_pathWords17, 3, [4, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 14
  validPaths := (show group19_pathWords17.checked 20100599009815 = true from checked_of_cells (cells := group19_pathCells17) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group19_pathCells18 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, some w132, none, none, some w11, none, none,
  none, some w2, some w136, none, some w131, none, none, none, none, none, none, none,
  none, none, some w205, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w211, none,
  some w263, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w617, some w599, some w340, some w4330, some w245, some w3982, some w1523,
  some w4000, some w41, none, none, some w17, some w359, some w4565, some w258, some w3981, none, some w4173, none,
  none, none, none, none, some w4333, none, some w4155, some w512, some w16, some w445, none, none,
  none, none, some w73, some w22, none, none, some w639, none, none, none, none, none,
  none, some w87, some w21, some w618, some w1240, some w734, none, none, none, none, none, none,
  some w321, some w23, some w882, none, none, none, none, none, none, none, none, some w376,
  some w35, none, none, none, none, none, none, none, none, none, some w509, some w37,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, some w14448, none, none,
  some w1702, none, none, none, none, none, none, none, none, none, some w2065
]
private def group19_pathWords18 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 508224447265, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 508224447250, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 0, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 15729124385, 18916942625, 22690571041, 27188110113, 32285041441, 36950065713,
  40874976033, 45507564577, 0, 0, 15729124674, 18916942610, 22690571026, 27188110098, 32285041426,
  0, 40874976018, 0, 0, 0, 0, 0, 23263199763, 0,
  32374145555, 36950065683, 40926265875, 45507559955, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 40926589220, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36350136901, 40926589509, 43774150501, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 41390590070, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 612854321, 0, 0, 1418306337, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1418306322
]⟩

private def group19_seed18 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20100599013911, group19_pathWords18, 3, [0, 1, 4]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group19_pathWords18.checked 20100599013911 = true from checked_of_cells (cells := group19_pathCells18) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group19_pathCells19 : List (Option (WordWitness 10)) := [
  none, some w1489, some w1, some w3, some w30355, some w182, some w132, none, some w32262, some w11, none, none,
  none, some w2, none, none, some w131, none, none, none, none, none, none, some w2155,
  some w30354, none, some w205, none, some w32261, some w0, none, none, none, none, some w7, none,
  none, some w97, some w3438, none, none, none, none, none, none, some w4, none, none,
  some w263, none, none, none, none, none, none, none, some w5, none, some w1513, none,
  none, none, none, none, none, none, none, some w6, some w31856, none, none, none,
  none, none, none, none, none, none, some w1494, none, none, none, none, none,
  none, none, none, none, none, some w1562, none, none, none, none, none, none,
  none, none, none, none, none, none, some w26056, some w3968, some w4330, none, none, none,
  some w4000, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w26284, some w4333, none, none, none, some w16, none, none, none,
  none, none, some w73, none, none, none, some w639, none, none, none, none, none,
  none, none, none, none, some w1240, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w17228, some w23587,
  some w1702, none, none, none, some w1759, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w23591, some w9982, none, none, none,
  some w2872, none, none, none, none, none, some w6841, none, none, none, some w4123, none,
  none, none, none, none, none, none, none, none, some w11165
]
private def group19_pathWords19 : PathTable 10 := ⟨#[
  0, 169202981425, 251665994785, 298089816865, 363086639665, 434906896945, 508224447265, 0, 663124210225,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  0, 0, 0, 0, 0, 298141118995, 363086639635, 0, 517986402835,
  0, 663124210195, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 654748919380, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249636950, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 653999616295, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249629000, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700389414025,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15675459361, 18633819937, 22690571041, 0, 0, 0,
  40874976033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 19489255955, 23263199763, 0,
  0, 0, 40926265875, 0, 0, 0, 0, 0, 23211909924,
  0, 0, 0, 40926589220, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 40926589509, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 979862561, 1215734561, 1418306337, 0, 0,
  0, 2557911841, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1218078499, 1450721811,
  0, 0, 0, 2590327315, 0, 0, 0, 0, 0,
  1453950756, 0, 0, 0, 2557911844, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2586998853
]⟩

private def group19_seed19 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20100599071255, group19_pathWords19, 2, [0, 2, 3, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 16
  validPaths := (show group19_pathWords19.checked 20100599071255 = true from checked_of_cells (cells := group19_pathCells19) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group19_pathCells20 : List (Option (WordWitness 10)) := [
  none, some w2904, some w1, some w1776, some w30357, none, some w132, some w107, some w32264, some w1516, none, none,
  none, some w1775, some w30356, none, some w131, none, some w32263, some w1515, none, none, none, none,
  none, none, some w205, none, none, some w0, none, none, none, none, some w2995, none,
  none, none, none, none, none, none, none, none, none, some w2998, some w30826, some w3088,
  some w263, some w1937, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w2916, none, none, none, none,
  none, none, none, none, none, none, some w2923, none, none, none, none, none,
  none, none, none, none, none, some w2927, none, none, none, none, none, none,
  none, none, none, none, none, some w25808, none, none, some w2441, none, none, none,
  some w2023, some w29551, none, none, none, none, some w2594, none, none, none, some w2298, some w29550,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w5039, some w189, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w29559, none, none,
  none, none, none, none, none, none, none, none, none, some w14448, none, none,
  some w1702, none, none, none, some w1759, some w545, none, none, none, none, some w2065, none,
  none, none, some w2870, some w25346, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w2068, some w14791, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w25350
]
private def group19_pathWords20 : PathTable 10 := ⟨#[
  0, 156072773425, 251665994785, 298141119265, 363086639905, 0, 508224447265, 591152960545, 663124210465,
  728069731105, 0, 0, 0, 298141119250, 363086639890, 0, 508224447250, 0,
  663124210450, 728069731090, 0, 0, 0, 0, 0, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 372211396900, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  457824211525, 494227987045, 591203078725, 654825427525, 728066242405, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591201050935, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 663123792760, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 714376034185,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9808013105, 0, 0, 23263212321, 0, 0, 0,
  40874963745, 44648919841, 0, 0, 0, 0, 23263212306, 0, 0,
  0, 40874963730, 44648919826, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 41447264837, 45507351109, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44680946825, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 612854321, 0, 0, 1418306337, 0, 0,
  0, 2557911841, 2742440993, 0, 0, 0, 0, 1418306322, 0,
  0, 0, 2557911826, 2790557490, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2557678149, 2792559173, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2792563849
]⟩

private def group19_seed20 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20100599136791, group19_pathWords20, 2, [0, 1, 4, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 16
  validPaths := (show group19_pathWords20.checked 20100599136791 = true from checked_of_cells (cells := group19_pathCells20) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group19_pathCells21 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1301, some w84, some w132, none, some w3317, some w11, none, none,
  none, some w2, some w1300, some w83, some w131, none, some w3316, none, none, none, none, none,
  some w3423, none, some w205, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, some w127,
  some w263, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w139, some w4330, some w245, some w3982, some w4353,
  some w4000, some w41, none, none, some w17, some w51, some w4565, some w258, some w3981, some w5012, some w4173, none,
  none, none, none, none, some w4333, some w5814, some w5005, some w512, some w16, some w92, none, none,
  none, none, some w73, some w22, none, none, some w639, none, none, none, none, none,
  none, some w87, some w21, some w618, some w1240, some w734, none, none, none, none, none, none,
  some w96, some w23, some w882, none, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w631, some w8436, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1867
]
private def group19_pathWords21 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371322364705, 434991899425, 508224447265, 0, 654786863905,
  728121033265, 0, 0, 0, 298089816850, 371322364690, 434991899410, 508224447250, 0,
  654786863890, 0, 0, 0, 0, 0, 372211401235, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 22690571041, 27188110113, 32285041441, 36311573281,
  40874976033, 45507564577, 0, 0, 15729124674, 18630613554, 22690571026, 27188110098, 32285041426,
  36311573266, 40874976018, 0, 0, 0, 0, 0, 23263199763, 28614017555,
  31853134355, 36950065683, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 40926589220, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36350136901, 40926589509, 43774150501, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390590070, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309165637, 2586986341, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586911864
]⟩

private def group19_seed21 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20100599267863, group19_pathWords21, 3, [4, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group19_pathWords21.checked 20100599267863 = true from checked_of_cells (cells := group19_pathCells21) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group19_pathCells22 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w132, none, none, some w11, none, none,
  none, some w2, none, none, some w131, none, none, none, none, none, none, none,
  none, none, some w205, none, none, some w0, none, none, none, none, some w7, none,
  none, none, some w62, none, none, none, none, none, none, some w4, none, none,
  some w263, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w1163, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w7849, some w4330, some w245, some w3982, some w1523,
  some w4000, some w41, none, none, some w17, some w51, some w4565, some w258, some w3981, none, some w4173, none,
  none, none, none, some w3144, some w4333, none, some w5005, some w512, some w16, some w92, none, none,
  none, none, some w73, some w22, some w6466, none, some w639, some w326, none, none, none, none,
  none, some w87, some w21, some w618, some w1240, some w734, none, none, none, none, none, none,
  some w96, some w23, some w1623, none, none, none, none, none, none, none, none, some w115,
  some w35, some w4379, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w23751, none, none, none, some w4123, none,
  none, none, none, none, none, none, none, none, some w12634
]
private def group19_pathWords22 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 508224447265, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249686375, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18633818673, 22690571041, 27188110113, 32285041441, 36950065713,
  40874976033, 45507564577, 0, 0, 15729124674, 18630613554, 22690571026, 27188110098, 32285041426,
  0, 40874976018, 0, 0, 0, 0, 18633818643, 23263199763, 0,
  31853134355, 36950065683, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32247096916, 0, 40926589220, 43774408276, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36350136901, 40926589509, 43774150501, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390605398, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774395751, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1453527684, 0, 0, 0, 2557911844, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2590474821
]⟩

private def group19_seed22 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20100603200023, group19_pathWords22, 3, [3, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 14
  validPaths := (show group19_pathWords22.checked 20100603200023 = true from checked_of_cells (cells := group19_pathCells22) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group19_pathCells23 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w132, none, some w38, some w11, none, none,
  none, some w2, none, none, some w131, none, none, none, none, none, none, none,
  none, none, some w205, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w3709, none,
  some w3443, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w3570, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w4132, some w4765, some w2969, some w4330, some w245, some w3982, some w1523,
  some w28899, some w283, none, none, some w17, some w2968, some w4565, some w258, some w3981, none, some w28898, none,
  none, none, none, none, some w4333, none, some w5005, some w512, some w16, some w92, none, none,
  none, none, some w4332, some w22, some w4786, none, some w4616, none, none, none, none, none,
  none, some w4578, some w21, some w618, some w5573, some w4384, none, none, none, none, none, none,
  some w96, some w23, some w882, some w192, none, none, none, none, none, none, none, some w115,
  some w170, some w619, none, none, none, none, none, none, none, none, some w4378, some w37,
  none, none, none, none, none, none, none, none, none, some w4180, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2113, some w351, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w6874
]
private def group19_pathWords23 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 508224447265, 0, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 509650080325, 0, 663161606725, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 663123792775, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754548273, 15194280993, 18633818913, 22690571041, 27188110113, 32285041441, 36950065713,
  41445262113, 43896951841, 0, 0, 15729124674, 18633818898, 22690571026, 27188110098, 32285041426,
  0, 41445262098, 0, 0, 0, 0, 0, 23263199763, 0,
  31853134355, 36950065683, 40926265875, 45507564579, 0, 0, 0, 0, 23263195428,
  27793174820, 31853130020, 0, 41447600420, 0, 0, 0, 0, 0,
  0, 28613743173, 32373936709, 36350136901, 41447600709, 44686316101, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390590070, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 41445237048, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44648502153, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2553431399, 2735883623,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2790531977
]⟩

private def group19_seed23 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20100607394327, group19_pathWords23, 3, [6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group19_pathWords23.checked 20100607394327 = true from checked_of_cells (cells := group19_pathCells23) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group19_pathCells24 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w390, none, some w13435, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, some w205, none, some w13434, some w0, none, none, none, none, some w7, none,
  some w112, none, none, none, none, none, none, none, none, some w4, none, none,
  some w263, none, none, none, none, none, none, none, some w5, none, some w129, none,
  none, none, none, none, none, none, none, some w6, some w13404, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w14862, some w14887, some w12795, some w14, some w15062, some w275, some w1523,
  some w15355, some w41, none, none, some w17, some w12794, some w15, none, some w289, none, none, none,
  none, none, none, none, none, some w15061, some w1271, some w512, some w16, some w15426, none, none,
  none, none, some w14986, some w406, some w15100, none, some w15289, none, none, none, none, none,
  none, some w87, some w21, some w618, some w1240, none, none, none, none, none, none, none,
  some w96, some w23, some w1710, some w1069, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, some w4746, none,
  none, none, none, none, some w12609, some w25364, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w2872, some w5792, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1107
]
private def group19_pathWords24 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 517986402865, 0, 663161750065,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 517986402835,
  0, 663161750035, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  508292641060, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 654246492775, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9756437041, 15677805601, 18664039201, 23211909921, 28613886513, 31768290081, 36950065713,
  41447609377, 45507564577, 0, 0, 15729124674, 18664039186, 23211909906, 0, 31768290066,
  0, 0, 0, 0, 0, 0, 0, 0, 28613886483,
  32374150179, 36950065683, 40926265875, 44686459411, 0, 0, 0, 0, 23746720036,
  27256303908, 32303100196, 0, 40893034788, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36350136901, 40926589509, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41391773814, 43774138486, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 983061537, 0, 0, 0, 0,
  0, 2555814689, 2792903713, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2590327315, 2844082707, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735883657
]⟩

private def group19_seed24 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20100615782935, group19_pathWords24, 3, [0, 2, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 18
  validPaths := (show group19_pathWords24.checked 20100615782935 = true from checked_of_cells (cells := group19_pathCells24) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group19_pathCells25 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, none, none, some w977, none, some w32276, some w50, none, none, none, none,
  none, none, some w1038, none, some w32275, some w56, none, none, none, none, some w27, none,
  some w699, none, none, none, none, none, none, none, none, some w31, none, none,
  some w834, none, none, none, none, none, none, none, some w34, none, some w813, none,
  none, none, none, none, none, none, none, some w39, some w31862, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w25760, some w130, some w12795, some w14, none, some w275, none,
  none, none, none, none, some w26063, some w12794, some w15, some w27019, some w289, some w2341, some w28913, some w88,
  none, none, none, none, none, some w27018, some w1446, some w1946, some w28914, some w93, none, none,
  none, none, some w26545, some w986, some w27322, none, some w28521, none, none, none, none, none,
  none, some w239, some w86, some w1422, some w3546, none, none, none, none, none, none, none,
  some w232, some w90, some w4612, some w2081, none, none, none, none, none, none, none, some w268,
  some w113, none, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w3644, none, none, none,
  none, none, some w24692, some w25362, none, none, none, none, none, none, none, none,
  some w611, some w25363, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1992
]
private def group19_pathWords25 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 0, 517986402610, 0,
  663161749810, 728121033010, 0, 0, 0, 0, 0, 0, 517986402595,
  0, 663161749795, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  508292641300, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 654825431365, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662265157750, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 654245509735, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9569797441, 15729124673, 18664039201, 23211909921, 0, 31768290081, 0,
  0, 0, 0, 0, 15677805586, 18664039186, 23211909906, 28613886258, 31768290066,
  36950065458, 41447609362, 45507564562, 0, 0, 0, 0, 0, 28613886243,
  32374150163, 36950065443, 41447609363, 45507564563, 0, 0, 0, 0, 23746720276,
  27256304148, 32303100436, 0, 40893035028, 0, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36350140741, 40926589253, 0, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 41390725238, 43789867126, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 983061522, 0, 0, 0,
  0, 0, 2555814674, 2792903698, 0, 0, 0, 0, 0,
  0, 0, 0, 2557891603, 2792903699, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736866697
]⟩

private def group19_seed25 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20100615782927, group19_pathWords25, 3, [1, 2, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 18
  validPaths := (show group19_pathWords25.checked 20100615782927 = true from checked_of_cells (cells := group19_pathCells25) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group19_pathCells26 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, none, some w390, none, none, some w11, none, none,
  some w26, some w2, some w285, none, some w977, none, none, some w50, none, none, none, none,
  none, none, some w205, none, none, some w0, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, some w944, none,
  some w834, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w1102, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w14, some w1249, some w749, some w1523,
  some w79, some w41, none, none, some w1570, some w349, some w15, some w1035, some w1445, some w2341, some w124, some w88,
  none, none, none, none, none, none, some w1446, some w512, some w16, some w392, none, none,
  none, none, some w1687, some w82, some w1672, none, some w1315, none, none, none, none, none,
  none, some w1816, some w11373, some w1422, some w11478, none, none, none, none, none, none, none,
  some w232, some w90, none, none, none, none, none, none, none, none, none, some w268,
  some w113, some w2452, none, none, none, none, none, none, none, none, some w1576, some w114,
  none, none, none, none, none, none, none, none, none, some w1525, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w4310, none,
  some w2427, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w6397
]
private def group19_pathWords26 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 0, 517986402865, 0, 0,
  728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 0, 517986402610, 0,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 509115310405, 0, 654825431365, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662265157255, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23211909921, 27793175105, 32374150177, 36950065713,
  40926265905, 45507564577, 0, 0, 15729054738, 18631729938, 23211909906, 27793174850, 32374150162,
  36950065458, 40926265650, 45507564562, 0, 0, 0, 0, 0, 0,
  32374150163, 36950065683, 40926265875, 45506445843, 0, 0, 0, 0, 23229772308,
  27793175060, 31819706900, 0, 40926589460, 0, 0, 0, 0, 0,
  0, 28078973253, 32323608901, 36350140741, 40913543493, 0, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 43789866631, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572328, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866633, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1451860754, 0,
  1988731666, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 1990402373
]⟩

private def group19_seed26 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20100649337375, group19_pathWords26, 3, [1, 4, 6]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group19_pathWords26.checked 20100649337375 = true from checked_of_cells (cells := group19_pathCells26) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group19_pathCells27 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, none, some w713, none, none, some w13, none, none,
  none, some w2, none, none, some w712, none, none, some w12, none, none, none, none,
  none, none, some w205, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w198, none,
  some w263, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w14, some w448, some w5817, some w1287,
  some w80, some w1334, none, none, some w17, some w349, some w15, none, some w2335, some w1314, some w85, some w1358,
  none, none, none, none, none, none, some w1271, some w512, some w16, some w392, none, none,
  none, none, some w510, some w22, some w484, none, some w639, none, none, none, none, none,
  none, some w671, some w5258, some w618, some w5842, none, none, none, none, none, none, none,
  some w96, some w23, none, none, none, none, none, none, none, none, none, some w115,
  some w35, some w1054, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w1640, none, some w1499, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w2066
]
private def group19_pathWords27 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 0, 517986403105, 0, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 517986403090, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23211909921, 27793175585, 31819707425, 36950065953,
  40926266145, 45506446113, 0, 0, 15729124674, 18631729938, 23211909906, 0, 32374150194,
  36950065938, 40926266130, 45506446098, 0, 0, 0, 0, 0, 0,
  32374150179, 36950065683, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27793174820, 31819706660, 0, 40926589220, 0, 0, 0, 0, 0,
  0, 28078969413, 32323605061, 36350136901, 40913539653, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774137991, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1451860769, 0, 2019902241,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 1990398533
]⟩

private def group19_seed27 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20100649337399, group19_pathWords27, 3, [0, 4, 6]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group19_pathWords27.checked 20100649337399 = true from checked_of_cells (cells := group19_pathCells27) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group19_pathCells28 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, some w1656, none, some w2224, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, some w205, none, none, some w0, none, none, none, none, some w7, none,
  some w1985, none, none, some w67, none, none, none, none, none, some w4, some w198, none,
  some w263, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w14, some w3155, some w2293, some w4356,
  some w28541, some w141, none, none, some w17, some w349, some w15, some w373, some w2292, none, some w5844, some w142,
  none, none, none, none, none, none, some w1271, some w512, some w16, some w392, none, none,
  none, none, some w510, some w22, some w484, some w3407, some w162, some w2174, none, none, none, none,
  none, some w671, some w5258, some w618, some w5842, none, none, none, none, none, none, none,
  some w96, some w23, none, none, none, none, none, none, none, none, none, some w115,
  some w35, some w1054, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w850, none, some w772, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1307
]
private def group19_pathWords28 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 509115323425, 0, 654825444385,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517986398500, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23211909921, 28078986273, 32374149921, 36350153761,
  40913556513, 45507564321, 0, 0, 15729124674, 18631729938, 23211909906, 27793175874, 32374149906,
  0, 40926590274, 45507564306, 0, 0, 0, 0, 0, 0,
  32374150179, 36950065683, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27793174820, 31819706660, 36950061348, 40926261540, 45506441508, 0, 0, 0, 0,
  0, 28078969413, 32323605061, 36350136901, 40913539653, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774137991, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1988731681,
  0, 2557891361, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586985831
]⟩

private def group19_seed28 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20100649337623, group19_pathWords28, 3, [0, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group19_pathWords28.checked 20100649337623 = true from checked_of_cells (cells := group19_pathCells28) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group19_pathCells29 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, some w634, none, none, none, none, none,
  some w26, some w2, some w698, none, some w977, none, none, some w50, none, none, none, none,
  some w609, none, some w1038, none, none, some w56, none, none, none, none, some w27, none,
  some w72, none, none, none, none, none, none, none, none, some w31, some w944, none,
  some w834, some w800, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w1102, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w2965, some w130, some w342, some w14, none, none, some w1067,
  none, none, none, none, some w1570, some w349, some w15, none, some w1445, some w2341, some w124, some w88,
  none, none, none, some w1173, some w8476, none, some w1446, some w1946, some w123, some w93, none, none,
  none, none, some w1687, some w82, some w1672, some w266, some w1315, some w1451, none, none, none, none,
  none, some w1816, some w11373, some w1422, some w11478, some w1359, none, none, none, none, none, none,
  some w232, some w90, none, none, none, none, none, none, none, none, none, some w268,
  some w113, some w2452, none, none, none, none, none, none, none, none, some w1576, some w114,
  none, none, none, none, none, none, none, none, none, some w1525, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w9107, none, some w14596, none, none, none,
  none, none, none, none, none, none, some w6397
]
private def group19_pathWords29 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 517983069505, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 361107130210, 0, 517986402610, 0,
  0, 728121033010, 0, 0, 0, 0, 361086028195, 0, 517986402595,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517982987860, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 509115310405, 0, 654825431365, 728120832325, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662265157255, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573000513, 15729124673, 18631729953, 23211909921, 0, 0, 36946732353,
  0, 0, 0, 0, 15729054738, 18631729938, 23211909906, 0, 32374150162,
  36950065458, 40926265650, 45507564562, 0, 0, 0, 17488644515, 22567881123, 0,
  32374150163, 36950065443, 40926265635, 45507564563, 0, 0, 0, 0, 23229772308,
  27793175060, 31819706900, 36946650708, 40926589460, 45507552020, 0, 0, 0, 0,
  0, 28078973253, 32323608901, 36350140741, 40913543493, 45507551557, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 43789866631, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572328, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866633, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1451860756, 0, 2020225556, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 1990402373
]⟩

private def group19_seed29 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20100649339407, group19_pathWords29, 3, [3, 4, 6]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group19_pathWords29.checked 20100649339407 = true from checked_of_cells (cells := group19_pathCells29) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group19_pathCells30 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, some w390, none, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, some w205, none, none, some w0, none, none, none, none, some w7, none,
  some w72, none, none, none, none, none, none, none, none, some w4, some w198, none,
  some w263, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w14, none, some w749, some w1523,
  some w79, some w41, none, none, some w17, some w349, some w15, none, none, none, none, none,
  none, none, none, none, some w319, none, some w1271, some w512, some w16, some w392, none, none,
  none, none, some w510, some w22, some w484, some w266, some w639, none, none, none, none, none,
  none, some w671, some w5258, some w618, some w5842, none, none, none, none, none, none, none,
  some w96, some w23, none, none, none, none, none, none, none, none, none, some w115,
  some w35, some w1054, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w9964,
  some w1640, none, some w850, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w2281, none, some w10001, none, none, none,
  none, none, none, none, none, none, some w2066
]
private def group19_pathWords30 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 517986402865, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23211909921, 0, 32374150177, 36950065713,
  40926265905, 45507564577, 0, 0, 15729124674, 18631729938, 23211909906, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 22588918179, 0,
  32374150179, 36950065683, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27793174820, 31819706660, 36946650708, 40926589220, 0, 0, 0, 0, 0,
  0, 28078969413, 32323605061, 36350136901, 40913539653, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774137991, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1114151473, 1451860769, 0, 1988731681,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1451860772, 0, 2020225316, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 1990398533
]⟩

private def group19_seed30 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20100649339415, group19_pathWords30, 3, [0, 3, 4, 6]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group19_pathWords30.checked 20100649339415 = true from checked_of_cells (cells := group19_pathCells30) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group19_pathCells31 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w4187, some w182, some w390, none, some w3880, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w2155,
  none, none, some w205, none, none, some w0, none, none, none, none, some w7, none,
  some w3869, some w97, some w3568, none, none, none, none, none, none, some w4, some w198, none,
  some w263, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w342, some w14, none, some w749, none,
  some w79, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w510, none, some w484, none, some w639, none, none, none, none, none,
  none, none, some w5258, none, some w5842, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w35, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w12471,
  some w1640, none, some w850, none, some w1759, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w2281, none, some w10001, none, some w17662, none,
  none, none, none, none, none, none, some w2066, none, some w17663, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w24704
]
private def group19_pathWords31 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361438419505, 434906896945, 517986402865, 0, 654752180785,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298141118995, 0, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  489956148820, 591146415700, 662249637460, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18631729953, 23211909921, 0, 32374150177, 0,
  40926265905, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23229772068,
  0, 31819706660, 0, 40926589220, 0, 0, 0, 0, 0,
  0, 0, 32323605061, 0, 40913539653, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164472881, 1451860769, 0, 1988731681,
  0, 2557911841, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1451860772, 0, 2020225316, 0, 2557096228, 0, 0, 0, 0,
  0, 0, 0, 1990398533, 0, 2557096517, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2557096231
]⟩

private def group19_seed31 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20100649402903, group19_pathWords31, 2, [0, 3, 4, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 16
  validPaths := (show group19_pathWords31.checked 20100649402903 = true from checked_of_cells (cells := group19_pathCells31) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group19_pathCells32 : List (Option (WordWitness 10)) := [
  none, some w2904, some w1, some w1776, none, none, some w4196, some w107, some w4037, some w11, none, none,
  none, some w1775, none, none, none, none, none, none, none, none, none, none,
  none, none, some w205, none, none, some w0, none, none, none, none, some w2995, none,
  none, none, none, none, none, none, none, none, none, some w2998, some w198, some w3088,
  some w32279, some w3739, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w2916, some w247, some w3331, none, none,
  none, none, none, none, none, none, some w2923, none, none, none, none, none,
  none, none, none, none, none, some w2927, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w2441, none, some w749, some w6926,
  some w418, some w41, none, none, some w17, some w349, some w2594, none, some w7335, some w246, some w6503, none,
  none, none, none, none, none, none, some w1271, some w512, some w16, some w392, none, none,
  none, none, some w510, some w4579, some w484, some w4798, some w28916, some w5595, none, none, none, none,
  none, some w671, some w5258, some w618, some w5026, some w29584, none, none, none, none, none, none,
  some w96, some w23, some w181, some w523, none, none, none, none, none, none, none, some w5560,
  some w3675, some w5050, none, none, none, none, none, none, none, none, some w348, some w4179,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w8427, some w17846, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2164
]
private def group19_pathWords32 : PathTable 10 := ⟨#[
  0, 156072773425, 251665994785, 298141119265, 0, 0, 496765391905, 591152960545, 662356513825,
  728121033265, 0, 0, 0, 298141119250, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 372211396900, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  457824211525, 509115306565, 591203078725, 663177335365, 728105161285, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591201050935, 662249428615, 728103133495, 0, 0,
  0, 0, 0, 0, 0, 0, 663123792760, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 714376034185,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23263212321, 0, 32374150177, 36300018721,
  41397146657, 45507564577, 0, 0, 15729124674, 18631729938, 23263212306, 0, 31047836994,
  36947060034, 41397282114, 0, 0, 0, 0, 0, 0, 0,
  32374150179, 36950065683, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  28614013220, 31819706660, 36950192420, 41448583460, 45506572580, 0, 0, 0, 0,
  0, 28078969413, 32323605061, 36350136901, 40910393925, 44702044741, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36950065719, 40908366135, 45506445879, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 44648502136,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2556772919, 2790531383,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737067657
]⟩

private def group19_seed32 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20100649468439, group19_pathWords32, 3, [6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group19_pathWords32.checked 20100649468439 = true from checked_of_cells (cells := group19_pathCells32) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group19_pathCells33 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w390, none, some w38, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, some w205, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w3709, none,
  some w3443, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w3570, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w4132, some w489, some w2969, some w14, none, some w4787, some w1523,
  some w2604, some w283, none, none, some w17, some w2968, some w15, none, none, none, some w267, none,
  none, none, none, none, none, none, some w1271, some w512, some w16, some w392, none, none,
  none, none, some w4332, some w22, some w4786, none, some w4616, none, none, none, none, none,
  none, some w4578, some w5258, some w618, some w28915, some w4384, none, none, none, none, none, none,
  some w96, some w23, none, some w192, none, none, none, none, none, none, none, some w115,
  some w170, some w619, none, none, none, none, none, none, none, none, some w4378, some w37,
  none, none, none, none, none, none, none, none, none, some w4180, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w5213, none, some w6418, some w4320, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2113, some w351, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w6874
]
private def group19_pathWords33 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 517986402865, 0, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 509650080325, 0, 663161606725, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 663123792775, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754548273, 15729054753, 18633818913, 23211909921, 0, 32273486881, 36950065713,
  41398195233, 43896951841, 0, 0, 15729124674, 18633818898, 23211909906, 0, 0,
  0, 41398265154, 0, 0, 0, 0, 0, 0, 0,
  32374150179, 36950065683, 40926265875, 45506445843, 0, 0, 0, 0, 23263195428,
  27793174820, 31853130020, 0, 41447600420, 0, 0, 0, 0, 0,
  0, 28613743173, 32323605061, 36350136901, 41448313413, 44686316101, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 41445237048, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44648502153, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1990820641,
  0, 2590475041, 2743489569, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2553431399, 2735883623,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2790531977
]⟩

private def group19_seed33 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20100657725975, group19_pathWords33, 3, [0, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group19_pathWords33.checked 20100657725975 = true from checked_of_cells (cells := group19_pathCells33) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group19_pathCells34 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w132, none, none, some w11, none, none,
  none, some w2, none, none, some w131, none, none, none, none, none, none, none,
  none, none, some w205, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w198, none,
  some w263, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w4330, some w245, some w3982, some w1523,
  some w4000, some w41, none, none, some w17, some w349, some w4565, some w258, some w3981, none, some w4173, none,
  none, none, none, none, some w4333, none, some w5005, some w512, some w16, some w392, none, none,
  none, none, some w510, some w22, some w484, none, some w639, none, none, none, none, none,
  none, some w671, some w5258, some w618, some w5842, some w734, none, none, none, none, none, none,
  some w96, some w23, some w882, none, none, none, none, none, none, none, none, some w115,
  some w35, some w1054, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w17499, some w1307, none, none, none, none, none, none, none,
  none, none, some w5222
]
private def group19_pathWords34 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 508224447265, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 22690571041, 27188110113, 32285041441, 36950065713,
  40874976033, 45507564577, 0, 0, 15729124674, 18631729938, 22690571026, 27188110098, 32285041426,
  0, 40874976018, 0, 0, 0, 0, 0, 23263199763, 0,
  31853134355, 36950065683, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27793174820, 31819706660, 0, 40926589220, 0, 0, 0, 0, 0,
  0, 28078969413, 32323605061, 36350136901, 40913539653, 43774150501, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390590070, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774137991, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2216770151, 2586985831, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586985832
]⟩

private def group19_seed34 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20100666114583, group19_pathWords34, 3, [6, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group19_pathWords34.checked 20100666114583 = true from checked_of_cells (cells := group19_pathCells34) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group19_pathCells35 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, none, some w713, some w1472, none, some w13, none, none,
  none, some w2, none, none, some w712, none, none, some w12, none, none, none, none,
  none, none, some w205, none, none, some w0, none, none, none, none, some w7, none,
  some w3189, none, none, some w135, none, none, none, none, none, some w4, none, some w31451,
  some w263, some w32714, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w32702, none, none,
  none, none, none, none, none, none, some w8, some w1804, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w1596, none, some w26152, none, none, some w749, none,
  none, some w41, none, none, none, some w51, none, none, some w2335, none, none, some w204,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w6470, none, none, some w29578, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2549, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w23379, none, some w786,
  none, none, some w3513, none, none, some w17851, none, none, none, some w23512, none, none,
  some w24159, none, none, some w1760, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w515, none, none, some w25367,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w351
]
private def group19_pathWords35 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 0, 517986403105, 581519517985, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 517986403090, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517846836820, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 581608543045, 654825427525, 714987410245, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 714377079175, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726406551160, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11147826225, 0, 18159733025, 0, 0, 32374150177, 0,
  0, 45507564577, 0, 0, 0, 18630613554, 0, 0, 32374150194,
  0, 0, 45507564594, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 32365586004, 0, 0, 44686713140, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 45400409447, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 698766385, 0, 1164413217, 0, 0, 2023371809,
  0, 0, 2792919601, 0, 0, 0, 1134983314, 0, 0,
  2023384386, 0, 0, 2844222786, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2023371044, 0, 0, 2792919604, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2735883623
]⟩

private def group19_seed35 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20101119099447, group19_pathWords35, 2, [0, 1, 3, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 16
  validPaths := (show group19_pathWords35.checked 20101119099447 = true from checked_of_cells (cells := group19_pathCells35) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group19_pathCells36 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w3302, some w884, some w390, some w148, some w9475, some w11, none, none,
  none, some w2, none, some w661, none, none, some w7486, none, none, none, none, some w30208,
  none, none, some w205, some w31453, none, some w0, none, none, none, none, some w7, some w344,
  some w9444, some w3433, some w4035, some w667, none, none, none, none, none, some w4, none, none,
  some w263, none, none, none, none, none, none, none, some w5, none, none, some w3444,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w971, none, some w291, some w14, none, some w749, some w1523,
  some w79, some w41, none, none, some w436, some w51, some w15, none, some w12954, some w12996, none, some w1132,
  none, none, none, some w134, some w26336, some w3528, some w27268, some w512, some w16, some w1251, none, none,
  none, none, some w73, some w22, some w12953, some w18760, some w639, some w1131, none, none, none, none,
  none, some w400, some w21, some w27814, some w4808, some w29581, none, none, none, none, none, none,
  some w479, some w23, none, none, none, none, none, none, none, none, none, some w662,
  some w35, some w29535, none, none, none, none, none, none, none, none, some w711, some w2506,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w3809, some w2431, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w12595
]
private def group19_pathWords36 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361473993265, 444690801745, 517986402865, 581519448625, 654825432145,
  728121033265, 0, 0, 0, 298089816850, 0, 444690797890, 0, 0,
  654825428290, 0, 0, 0, 0, 296664725155, 0, 0, 517986402835,
  581608555795, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690800980,
  517986390820, 581516372260, 654825431380, 728121021220, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 700436355190, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004881, 0, 18630611505, 23211909921, 0, 32374150177, 36950065713,
  40926265905, 45507564577, 0, 0, 15729124626, 18630613554, 23211909906, 0, 32374149426,
  36350137666, 0, 45507563826, 0, 0, 0, 18630611475, 21786818211, 27792655635,
  31852741907, 36950065683, 40926265875, 45507563811, 0, 0, 0, 0, 23211909924,
  27793174820, 32374149412, 36950053668, 40926589220, 45507563812, 0, 0, 0, 0,
  0, 27793175061, 32373936709, 36350534421, 40926589461, 44686713621, 0, 0, 0,
  0, 0, 0, 32373940566, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 41390589287, 44645427591, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 45402379896,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271883556, 2557890852, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2452706936
]⟩

private def group19_seed36 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20101119099479, group19_pathWords36, 3, [3, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group19_pathWords36.checked 20101119099479 = true from checked_of_cells (cells := group19_pathCells36) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group19_pathCells37 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w3302, some w100, some w390, some w19650, some w2224, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, some w205, none, none, some w0, none, none, none, none, some w7, none,
  some w1985, some w19649, none, some w67, none, none, none, none, none, some w4, none, none,
  some w263, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w291, some w14, some w4777, some w2293, some w4356,
  some w79, some w141, none, none, some w17, some w51, some w15, some w373, some w2292, none, some w5844, some w142,
  none, none, none, some w134, some w6894, none, some w1271, some w512, some w16, some w92, none, none,
  none, none, some w73, some w22, some w5009, some w3407, some w162, some w365, none, none, none, none,
  none, some w87, some w21, some w18639, some w1240, some w19169, none, none, none, none, none, none,
  some w96, some w23, none, some w3414, none, none, none, none, none, none, none, some w115,
  some w35, some w19164, none, none, none, none, none, none, none, none, some w140, some w1485,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w786,
  none, none, some w17437, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w515
]
private def group19_pathWords37 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361473993265, 444690813985, 517986402865, 581608555825, 654825444385,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517986398500, 581608543060, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611505, 23211909921, 27792655665, 32374149921, 36350153761,
  40926265905, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27793175874, 32374149906,
  0, 40926590274, 45507564306, 0, 0, 0, 18630611475, 22592124579, 0,
  32374150179, 36950065683, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32374149924, 36950061348, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36350533941, 40926589509, 44686713141, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 43843229814, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 44647393671, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 45400413816,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164413217, 0, 0, 1990415393,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2023371044
]⟩

private def group19_seed37 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20101119099671, group19_pathWords37, 3, [0, 3, 6]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group19_pathWords37.checked 20101119099671 = true from checked_of_cells (cells := group19_pathCells37) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group19_pathCells38 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w3302, none, some w390, some w148, none, some w11, none, none,
  none, some w2, none, none, some w1117, none, none, none, none, none, none, none,
  some w1252, none, some w205, none, none, some w0, none, none, none, none, some w7, none,
  some w401, none, none, some w135, none, none, none, none, none, some w4, some w11701, some w4410,
  some w263, some w1177, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w4655, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w291, some w14, none, some w749, some w1523,
  some w79, some w41, none, none, some w17, some w51, some w15, none, none, some w1693, none, none,
  none, none, none, some w134, some w6893, none, some w7352, some w512, some w16, some w92, none, none,
  none, none, some w73, some w22, some w12952, some w8530, some w639, some w1506, none, none, none, none,
  none, some w87, some w21, some w618, some w1709, some w1676, none, none, none, none, none, none,
  some w96, some w23, none, none, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w2066, some w631, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2527
]
private def group19_pathWords38 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361473993265, 0, 517986402865, 581519448625, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 517983003970, 0,
  0, 0, 0, 0, 0, 0, 361337686435, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517983049300, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 517986136645, 581451813445, 654825427525, 728120767045, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700454283655, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611505, 23211909921, 0, 32374150177, 36950065713,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  36946666818, 0, 0, 0, 0, 0, 18630611475, 22592124435, 0,
  32365630995, 36950065683, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32374133540, 36340738340, 40926589220, 45507547940, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36350136901, 40925999685, 45507547717, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 1990398533, 2309165637, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309169511
]⟩

private def group19_seed38 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20101119100439, group19_pathWords38, 3, [4, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group19_pathWords38.checked 20101119100439 = true from checked_of_cells (cells := group19_pathCells38) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group19_pathCells39 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w3302, some w182, some w390, some w148, some w3880, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w2155,
  none, none, some w205, none, none, some w0, none, none, none, none, some w7, none,
  some w3189, some w97, some w3438, some w135, none, none, none, none, none, some w4, none, none,
  some w263, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3968, some w14, none, some w749, some w1523,
  some w79, some w41, none, none, some w17, some w51, some w15, none, none, none, none, none,
  none, none, none, some w134, some w3653, some w277, some w1271, some w512, some w16, some w92, none, none,
  none, none, some w73, some w22, some w6470, some w407, some w639, some w474, none, none, none, none,
  none, some w87, some w21, some w618, some w1240, some w588, none, none, none, none, none, none,
  some w96, some w23, none, none, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w786,
  some w8389, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w6841
]
private def group19_pathWords39 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361473993265, 434906896945, 517986402865, 581519448625, 654752180785,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298141118995, 0, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517846836820, 591146415700, 654748919380, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18633819937, 23211909921, 0, 32374150177, 36950065713,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  0, 0, 0, 0, 0, 0, 18630611475, 23263212051, 27181681059,
  32374150179, 36950065683, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32365586004, 36946736724, 40926589220, 43798525524, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36350136901, 40926589509, 43774478181, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164413217, 1453950753, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1453950756
]⟩

private def group19_seed39 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20101119164951, group19_pathWords39, 3, [0, 3, 4]⟩
  ears := ⟨#[

]⟩
  edges := 16
  validPaths := (show group19_pathWords39.checked 20101119164951 = true from checked_of_cells (cells := group19_pathCells39) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group19_pathCells40 : List (Option (WordWitness 10)) := [
  none, some w2904, some w1, some w1776, some w3302, none, some w390, some w107, some w4859, some w11, none, none,
  none, some w1775, none, none, none, none, none, none, none, none, none, none,
  none, none, some w205, none, none, some w0, none, none, none, none, some w2995, none,
  some w3189, some w31325, none, some w135, none, none, none, none, none, some w2998, none, some w3088,
  some w263, none, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w2916, none, none, none, none,
  none, none, none, none, none, none, some w2923, none, none, none, none, none,
  none, none, none, none, none, some w2927, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2117, some w2441, some w2145, some w749, some w6926,
  some w418, some w41, none, none, some w17, some w5238, some w2594, none, none, some w246, some w6939, none,
  none, none, none, some w134, some w6894, none, some w1271, some w512, some w16, some w92, none, none,
  none, none, some w7317, some w4579, some w6470, some w4798, some w639, some w2083, none, none, none, none,
  none, some w6911, some w21, some w618, some w5039, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w523, none, none, none, none, none, none, none, some w5560,
  some w4377, none, none, none, none, none, none, none, none, none, some w6161, some w4179,
  none, none, none, none, none, none, none, none, none, some w6963, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w631, some w2068, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w24527
]
private def group19_pathWords40 : PathTable 10 := ⟨#[
  0, 156072773425, 251665994785, 298141119265, 361473993265, 0, 517986402865, 591152960545, 654775309345,
  728121033265, 0, 0, 0, 298141119250, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 372211396900, 0,
  517846836820, 580645398100, 0, 700391650900, 0, 0, 0, 0, 0,
  457824211525, 0, 591203078725, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591201050935, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 663123792760, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 714376034185,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630289697, 23263212321, 27181811505, 32374150177, 36300018721,
  41397146657, 45507564577, 0, 0, 15729124674, 18633819954, 23263212306, 0, 0,
  36947060034, 40923456834, 0, 0, 0, 0, 18630611475, 22592124579, 0,
  32374150179, 36950065683, 40926265875, 45507564579, 0, 0, 0, 0, 23263212324,
  28614013220, 32365586004, 36950192420, 40926589220, 45400421972, 0, 0, 0, 0,
  0, 28614013509, 32373936709, 36350136901, 41447264837, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36950065719, 41445237047, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41445237624, 44648502136,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44648511369, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309165637, 2557678149, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2450761336
]⟩

private def group19_seed40 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20101119230487, group19_pathWords40, 3, [4, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 18
  validPaths := (show group19_pathWords40.checked 20101119230487 = true from checked_of_cells (cells := group19_pathCells40) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group19_pathCells41 : List (Option (WordWitness 10)) := [
  none, some w30104, some w1, some w3, some w4838, some w84, some w390, some w31344, some w3317, some w11, none, none,
  none, some w2, none, some w83, none, none, some w3316, none, none, none, none, none,
  some w3423, none, some w205, some w31343, none, some w0, none, none, none, none, some w7, none,
  some w3189, none, none, some w135, none, none, none, none, none, some w4, none, some w31508,
  some w263, none, none, none, none, none, none, none, some w5, none, none, some w1254,
  none, none, none, none, none, none, none, some w31507, none, none, none, none,
  none, none, none, none, none, none, some w31769, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w291, some w202, some w9244, some w749, some w4353,
  some w79, some w41, none, none, some w17, some w51, some w203, some w692, none, some w5012, some w7941, none,
  none, none, none, some w134, some w26398, some w5814, some w27102, some w512, some w16, some w92, none, none,
  none, none, some w73, some w22, some w6470, some w9300, some w639, some w474, none, none, none, none,
  none, some w87, some w21, some w618, some w1240, some w2217, none, none, none, none, none, none,
  some w96, some w23, some w10273, some w2082, none, none, none, none, none, none, none, some w27902,
  some w28270, none, none, none, none, none, none, none, none, none, some w28285, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w631, some w24536, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1867
]
private def group19_pathWords41 : PathTable 10 := ⟨#[
  0, 178363132465, 251665994785, 298089816865, 372211401265, 434991899425, 517986402865, 580985197105, 654786863905,
  728121033265, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  654786863890, 0, 0, 0, 0, 0, 372211401235, 0, 517986402835,
  580985197075, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517846836820, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 588967995205, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 700391650390, 0, 0, 0,
  0, 0, 0, 0, 588967994695, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 627394892920, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611505, 22675039009, 28614017585, 32374150177, 36311573281,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 22675038994, 27186993714, 0,
  36311573266, 40924178994, 0, 0, 0, 0, 18630611475, 22673003027, 28614017555,
  31229383187, 36950065683, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32365586004, 36810499668, 40926589220, 43798525524, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36350136901, 40926589509, 43774478149, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40923960230, 43798525014, 0, 0,
  0, 0, 0, 0, 0, 36813038919, 39212180807, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 39252808824, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309165637, 2453301061, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586911864
]⟩

private def group19_seed41 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20101119361559, group19_pathWords41, 3, [4, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group19_pathWords41.checked 20101119361559 = true from checked_of_cells (cells := group19_pathCells41) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group19_pathCells42 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w30308, none, some w390, some w148, some w38, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, some w205, none, none, some w0, none, none, none, none, some w7, none,
  some w3189, none, none, some w907, none, none, none, none, none, some w4, some w3709, none,
  some w3443, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w3570, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w4132, some w4765, some w2969, some w14, none, some w4787, some w1523,
  some w5841, some w283, none, none, some w17, some w2968, some w15, none, none, none, some w267, none,
  none, none, none, some w134, some w26382, none, some w1271, some w512, some w16, some w92, none, none,
  none, none, some w4332, some w22, some w4786, some w9300, some w4616, some w2900, none, none, none, none,
  none, some w4578, some w21, some w618, some w5573, some w4384, none, none, none, none, none, none,
  some w96, some w23, none, some w192, none, none, none, none, none, none, none, some w115,
  some w170, some w619, none, none, none, none, none, none, none, none, some w4378, some w37,
  none, none, none, none, none, none, none, none, none, some w1183, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w5213, none, some w6418, some w17851, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2113, some w351, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w25354
]
private def group19_pathWords42 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361476028465, 0, 517986402865, 581519448625, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517846836820, 0, 0, 726406821460, 0, 0, 0, 0, 0,
  444690797125, 509650080325, 0, 663161606725, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 663123792775, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754548273, 15194280993, 18633818913, 23211909921, 0, 32273486881, 36950065713,
  40863421473, 43896951841, 0, 0, 15729124674, 18633818898, 23211909906, 0, 0,
  0, 41398265154, 0, 0, 0, 0, 18630611475, 22592251779, 0,
  32374150179, 36950065683, 40926265875, 45507564579, 0, 0, 0, 0, 23263195428,
  27793174820, 31853130020, 36810499668, 41447600420, 45402846804, 0, 0, 0, 0,
  0, 28613743173, 32373936709, 36350136901, 41447600709, 44686316101, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 41445237048, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43896951849, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1990820641,
  0, 2590475041, 2792919601, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2553431399, 2735883623,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2792894761
]⟩

private def group19_seed42 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20101127488023, group19_pathWords42, 3, [0, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group19_pathWords42.checked 20101127488023 = true from checked_of_cells (cells := group19_pathCells42) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group19_pathCells43 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w30350, none, some w132, some w148, none, some w11, none, none,
  none, some w2, none, none, some w131, none, none, none, none, none, none, none,
  some w30349, none, some w205, none, none, some w0, none, none, none, none, some w7, none,
  some w3189, none, none, some w135, none, none, none, none, none, some w4, some w30990, none,
  some w263, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w31770, some w1679, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w25870, some w26058, some w291, some w4330, some w245, some w3982, some w1523,
  some w4000, some w41, none, none, some w17, some w51, some w4565, some w258, some w3981, none, some w4173, none,
  none, none, none, some w134, some w4333, none, some w5005, some w512, some w16, some w29552, none, none,
  none, none, some w73, some w22, some w6470, some w9300, some w639, some w474, none, none, none, none,
  none, some w87, some w21, some w618, some w1240, some w734, none, none, none, none, none, none,
  some w96, some w23, some w882, some w3412, none, none, none, none, none, none, none, some w115,
  some w35, some w4823, none, none, none, none, none, none, none, none, some w28271, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w24077, none,
  none, some w17849, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w351
]
private def group19_pathWords43 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 363049161265, 0, 508224447265, 581519448625, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  0, 0, 0, 0, 0, 0, 363049161235, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517846836820, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 509542045765, 0, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 627394892935, 700391638375, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11144620593, 15675459873, 18630611505, 22690571041, 27188110113, 32285041441, 36950065713,
  40874976033, 45507564577, 0, 0, 15729124674, 18630613554, 22690571026, 27188110098, 32285041426,
  0, 40874976018, 0, 0, 0, 0, 18630611475, 23263199763, 0,
  31853134355, 36950065683, 40926265875, 44648927763, 0, 0, 0, 0, 23211909924,
  27793174820, 32365586004, 36810499668, 40926589220, 43798525524, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36350136901, 40926589509, 43774150501, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390590070, 43774477398, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43798512999, 0,
  0, 0, 0, 0, 0, 0, 0, 39212180808, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1990820899, 0, 0, 2792899091, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2735883623
]⟩

private def group19_seed43 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20101135876631, group19_pathWords43, 3, [2, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group19_pathWords43.checked 20101135876631 = true from checked_of_cells (cells := group19_pathCells43) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group19_pathCells44 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w3302, none, some w390, some w148, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, some w205, none, none, some w0, none, none, none, none, some w7, none,
  some w3189, none, none, some w135, none, none, none, none, none, some w4, some w198, none,
  some w263, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w14, none, some w749, some w1523,
  some w79, some w41, none, none, some w17, some w349, some w15, none, none, none, none, none,
  none, none, none, some w134, some w6894, none, some w1271, some w512, some w16, some w392, none, none,
  none, none, some w510, some w22, some w484, some w9300, some w639, some w474, none, none, none, none,
  none, some w671, some w5258, some w618, some w5842, some w588, none, none, none, none, none, none,
  some w96, some w23, none, none, none, none, none, none, none, none, none, some w115,
  some w35, some w1054, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w786,
  some w1640, none, some w850, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w2281, none, some w10001, none, none, none,
  none, none, none, none, none, none, some w2066
]
private def group19_pathWords44 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361473993265, 0, 517986402865, 581519448625, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517846836820, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23211909921, 0, 32374150177, 36950065713,
  40926265905, 45507564577, 0, 0, 15729124674, 18631729938, 23211909906, 0, 0,
  0, 0, 0, 0, 0, 0, 18630611475, 22592124579, 0,
  32374150179, 36950065683, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27793174820, 31819706660, 36810499668, 40926589220, 43798525524, 0, 0, 0, 0,
  0, 28078969413, 32323605061, 36350136901, 40913539653, 43774478181, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774137991, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164413217, 1451860769, 0, 1988731681,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1451860772, 0, 2020225316, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 1990398533
]⟩

private def group19_seed44 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20101186208279, group19_pathWords44, 3, [0, 3, 4, 6]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group19_pathWords44.checked 20101186208279 = true from checked_of_cells (cells := group19_pathCells44) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group19_pathCells45 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w30291, none, some w390, some w1328, none, some w11, none, none,
  none, some w2, none, none, some w31068, none, none, some w1103, none, none, none, none,
  some w30290, none, some w205, some w874, none, some w0, none, none, none, none, some w7, none,
  some w8690, none, none, some w461, none, none, none, none, none, some w4, none, some w31450,
  some w263, some w32713, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w32701, none, none,
  none, none, none, none, none, none, some w8, some w794, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1739, some w139, some w14, none, some w749, some w1523,
  some w79, some w41, none, none, some w1268, some w683, some w15, none, none, some w27889, none, none,
  none, none, none, some w678, none, none, some w1271, some w512, some w16, some w92, none, none,
  none, none, some w1320, some w22, some w10184, some w27812, some w639, some w29576, none, none, none, none,
  none, some w1479, some w21, some w618, some w1240, some w29575, none, none, none, none, none, none,
  some w1502, some w23, none, none, none, none, none, none, none, none, none, some w1467,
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
private def group19_pathWords45 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361375365265, 0, 517986402865, 581519424145, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 517832598850, 0,
  0, 700507972930, 0, 0, 0, 0, 361340892835, 0, 517986402835,
  581519415715, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517831108180, 0, 0, 700643309140, 0, 0, 0, 0, 0,
  444690797125, 0, 581608485445, 654825427525, 714987352645, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 714376157575, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726170621560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13494548625, 18630613553, 23211909921, 0, 32374150177, 36950065713,
  40926265905, 45507564577, 0, 0, 13313205570, 18630611250, 23211909906, 0, 0,
  36796261698, 0, 0, 0, 0, 0, 18630611235, 0, 0,
  32374150179, 36950065683, 40926265875, 45507564579, 0, 0, 0, 0, 23211873060,
  27793174820, 32364537428, 36350530340, 40926589220, 44686709540, 0, 0, 0, 0,
  0, 27792585285, 32373936709, 36350136901, 40926589509, 44686709317, 0, 0, 0,
  0, 0, 0, 32364504150, 36946650198, 0, 0, 0, 0,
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

private def group19_seed45 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20100850663959, group19_pathWords45, 3, [6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group19_pathWords45.checked 20100850663959 = true from checked_of_cells (cells := group19_pathCells45) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group19_pathCells46 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, none, some w4851, none, none, some w117, none, none,
  some w26, some w2, some w285, none, some w15601, none, none, some w579, none, none, none, none,
  none, none, some w205, none, none, some w0, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, none, some w13374,
  some w834, some w13471, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w4211, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w1249, some w749, some w7372,
  some w79, some w41, none, none, some w613, some w121, some w15, some w1035, some w1445, some w18673, some w124, some w88,
  none, none, none, none, none, none, some w1446, some w512, some w16, some w93, none, none,
  none, none, some w656, some w82, none, some w15189, some w1315, some w13202, none, none, none, none,
  none, some w773, some w15085, some w1422, some w3546, some w19170, none, none, none, none, none, none,
  some w832, some w90, none, none, none, none, none, none, none, none, none, some w870,
  some w113, some w795, none, none, none, none, none, none, none, none, some w972, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, some w14446, none, none,
  none, none, none, none, none, some w6079, none, none, none, none, none, none,
  none, none, none, some w12687
]
private def group19_pathWords46 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 0, 517873226785, 0, 0,
  702637560865, 0, 0, 251665994770, 298089816850, 371390558530, 0, 517873226770, 0,
  0, 702637560850, 0, 0, 0, 0, 0, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 581608612165, 654825431365, 714987479365, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 714376034695, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27793175105, 32374150177, 36836889633,
  40926265905, 45507564577, 0, 0, 15442793490, 18630611730, 23211909906, 27793174850, 32374150162,
  36836889618, 40926265650, 45507564562, 0, 0, 0, 0, 0, 0,
  32374150163, 36950065683, 40926265875, 45507564563, 0, 0, 0, 0, 23211880980,
  27793175060, 0, 36350538260, 40926589460, 44686717460, 0, 0, 0, 0,
  0, 27792712005, 31852798277, 36350140741, 40926589253, 44686717253, 0, 0, 0,
  0, 0, 0, 32366531670, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36828169575, 41391572327, 45418104167, 0,
  0, 0, 0, 0, 0, 0, 0, 39494899320, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609659185, 0, 0, 0, 0, 0,
  0, 0, 2792919841, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2792919826
]⟩

private def group19_seed46 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20101655970335, group19_pathWords46, 3, [0, 1, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group19_pathWords46.checked 20101655970335 = true from checked_of_cells (cells := group19_pathCells46) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group19_pathCells47 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, none, some w713, none, none, some w13, none, none,
  none, some w2, none, none, some w712, none, none, some w12, none, none, none, none,
  none, none, some w205, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, some w4031,
  some w263, some w4040, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w4211, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w448, some w749, some w1287,
  some w80, some w29583, none, none, some w17, some w121, some w15, none, some w2335, some w1314, some w85, some w204,
  none, none, none, none, none, none, some w1271, some w512, some w16, some w92, none, none,
  none, none, some w156, some w22, none, some w6479, some w639, some w5864, none, none, none, none,
  none, some w191, some w5544, some w618, some w1240, some w6178, none, none, none, none, none, none,
  some w222, some w23, none, none, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w631, some w10044, some w17852, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1991, some w427, none, none, none, none, none, none, none, none,
  none, some w6078
]
private def group19_pathWords47 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 0, 517986403105, 0, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 517986403090, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 581608608325, 654825427525, 714987475525, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 714376034695, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27793175585, 32374150177, 36950065953,
  40926266145, 44686717985, 0, 0, 15729124674, 18630611730, 23211909906, 0, 32374150194,
  36950065938, 40926266130, 45507564594, 0, 0, 0, 0, 0, 0,
  32374150179, 36950065683, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 36350538020, 40926589220, 44686717220, 0, 0, 0, 0,
  0, 27792708165, 31852794437, 36350136901, 40926589509, 44686717509, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309165637, 2557911877, 2792919877, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2468632184,
  2737067640, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2790531385
]⟩

private def group19_seed47 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20101655970359, group19_pathWords47, 3, [4, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group19_pathWords47.checked 20101655970359 = true from checked_of_cells (cells := group19_pathCells47) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group19_pathCells48 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w529, none, some w31455, some w6571, some w32717, none, none,
  some w26, some w2, none, some w600, some w15601, some w31454, some w8062, some w579, none, none, none, some w476,
  none, none, some w1038, none, none, some w56, none, none, none, none, some w27, some w109,
  some w31083, some w19651, some w1801, some w3888, none, none, none, none, none, some w31, none, some w13374,
  some w834, some w13471, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w15733, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w121, none, none, none, none, some w124, some w88,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1315, some w13202, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w17262, none, none,
  none, none, some w2870, some w12687, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w3132, some w25369,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w25339
]
private def group19_pathWords48 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 444690801985, 0, 581608613185, 654825432385,
  714987480385, 0, 0, 251665994770, 298089816850, 0, 444690797650, 517873226770, 581608608850,
  654825428050, 702637560850, 0, 0, 0, 279800416675, 0, 0, 517986402595,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690797140,
  517873226260, 581608608340, 654825427540, 702637560340, 0, 0, 0, 0, 0,
  444690800965, 0, 581608612165, 654825431365, 714987479365, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 714375051655, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 18630611730, 0, 0, 0,
  0, 40926265650, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 40926589460, 44686717460, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1164612370, 0, 0,
  0, 0, 2557911826, 2792919826, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2557891092, 2792919828, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2790527545
]⟩

private def group19_seed48 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20101655970447, group19_pathWords48, 2, [1, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 16
  validPaths := (show group19_pathWords48.checked 20101655970447 = true from checked_of_cells (cells := group19_pathCells48) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group19_pathCells49 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w4851, none, none, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, some w205, none, none, some w0, none, none, none, none, some w7, some w109,
  none, some w19651, some w1801, some w32716, none, none, none, none, none, some w4, none, some w4031,
  some w263, some w4040, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w4211, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w156, none, none, some w6479, some w639, some w5864, none, none, none, none,
  none, none, none, some w27815, some w2215, some w29582, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w234, some w1368,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w23753, none, none, some w3809, some w4123, some w14792,
  none, none, none, none, none, none, none, some w17523, some w8433, some w25370, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w6066, some w1581, none, none, none, none, none, none, none, none,
  none, some w6078
]
private def group19_pathWords49 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 517873226785, 0, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 581608608340, 654825427540, 714987475540, 0, 0, 0, 0, 0,
  444690797125, 0, 581608608325, 654825427525, 714987475525, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 714376034695, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211880740,
  0, 0, 36350538020, 40926589220, 44686717220, 0, 0, 0, 0,
  0, 0, 0, 36350538021, 40926589221, 44686717221, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 45417125496,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1453928740, 0, 0, 2271883556, 2557911844, 2792919844, 0, 0, 0,
  0, 0, 0, 0, 2271883557, 2557911845, 2792919845, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2467452536,
  2735887992, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2790531385
]⟩

private def group19_seed49 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20101655970455, group19_pathWords49, 2, [3, 4, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 16
  validPaths := (show group19_pathWords49.checked 20101655970455 = true from checked_of_cells (cells := group19_pathCells49) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group19_pathCells50 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, some w4851, some w31456, some w2224, some w32718, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, some w205, none, none, some w0, none, none, none, none, some w7, none,
  some w1985, none, none, some w67, none, none, none, none, none, some w4, none, some w4031,
  some w263, some w4040, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w4211, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w1464, some w2293, some w4356,
  some w79, some w141, none, none, some w17, some w121, some w15, some w373, some w2292, some w27817, some w5844, some w142,
  none, none, none, none, none, none, some w1271, some w512, some w16, some w92, none, none,
  none, none, some w156, some w22, some w5009, some w3407, some w162, some w5864, none, none, none, none,
  none, some w191, some w5544, some w618, some w1240, some w6178, none, none, none, none, none, none,
  some w222, some w23, none, none, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w772, some w6079, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w6078
]
private def group19_pathWords50 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 517873226785, 581608625185, 654825444385,
  714987492385, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517986398500, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 581608608325, 654825427525, 714987475525, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 714376034695, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27792725025, 32374149921, 36350153761,
  40926265905, 45507564321, 0, 0, 15729124674, 18630611730, 23211909906, 27793175874, 32374149906,
  36350539074, 40926590274, 45507564306, 0, 0, 0, 0, 0, 0,
  32374150179, 36950065683, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 32374149924, 36950061348, 40926261540, 44686717220, 0, 0, 0, 0,
  0, 27792708165, 31852794437, 36350136901, 40926589509, 44686717509, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2557891361, 2792919841, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2790531385
]⟩

private def group19_seed50 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20101655970583, group19_pathWords50, 3, [0, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group19_pathWords50.checked 20101655970583 = true from checked_of_cells (cells := group19_pathCells50) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group19_pathCells51 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, some w634, none, none, none, none, none,
  some w26, some w2, some w698, none, some w15601, none, none, some w579, none, none, none, none,
  some w609, none, some w1038, none, none, some w56, none, none, none, none, some w27, none,
  some w72, none, none, none, none, none, none, none, none, some w31, some w31082, some w13374,
  some w834, some w13471, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w15733, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w1309, some w130, some w116, some w14, none, some w5546, some w1067,
  none, some w2765, none, none, some w613, some w121, some w15, none, some w1445, some w18673, some w124, some w88,
  none, none, none, some w1173, some w3824, none, some w1446, some w1946, some w123, some w93, none, none,
  none, none, some w656, some w82, some w27350, some w15189, some w1315, some w13202, none, none, none, none,
  none, some w773, some w15085, some w1422, some w1288, some w1359, none, none, none, none, none, none,
  some w832, some w90, none, none, none, none, none, none, none, none, none, some w870,
  some w113, some w795, none, none, none, none, none, none, none, none, some w972, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1230, none, some w936, none, none, none, none, none, none,
  none, none, none, some w2739
]
private def group19_pathWords51 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 517983069505, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 361107130210, 0, 517873226770, 0,
  0, 702637560850, 0, 0, 0, 0, 361086028195, 0, 517986402595,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517982987860, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 517873213765, 581608612165, 654825431365, 714987479365, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 714375051655, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9555109185, 15729124673, 18630611745, 23211909921, 0, 32366552385, 36946732353,
  0, 43914847553, 0, 0, 15442793490, 18630611730, 23211909906, 0, 32374150162,
  36836889618, 40926265650, 45507564562, 0, 0, 0, 17488644515, 22567876755, 0,
  32374150163, 36950065443, 40926265635, 45507564563, 0, 0, 0, 0, 23211880980,
  27793175060, 32367075860, 36350538260, 40926589460, 44686717460, 0, 0, 0, 0,
  0, 27792712005, 31852798277, 36350140741, 40926064965, 45507551557, 0, 0, 0,
  0, 0, 0, 32366531670, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36828169575, 41391572327, 45418104167, 0,
  0, 0, 0, 0, 0, 0, 0, 39494899320, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309165671, 0, 2736866663,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2838570616
]⟩

private def group19_seed51 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20101655972367, group19_pathWords51, 3, [6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group19_pathWords51.checked 20101655972367 = true from checked_of_cells (cells := group19_pathCells51) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group19_pathCells52 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, some w4851, none, none, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, some w205, none, none, some w0, none, none, none, none, some w7, none,
  some w72, none, none, none, none, none, none, none, none, some w4, none, some w4031,
  some w263, some w4040, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w4211, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, none, some w749, some w7372,
  some w79, some w41, none, none, some w17, some w121, some w15, none, some w8514, none, none, some w456,
  none, none, none, none, some w319, none, some w1271, some w512, some w16, some w92, none, none,
  none, none, some w156, some w22, some w1481, some w6479, some w639, some w5864, none, none, none, none,
  none, some w191, some w5544, some w618, some w1240, some w6178, none, none, none, none, none, none,
  some w222, some w23, none, none, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, some w17226, none,
  none, none, some w24127, none, none, some w6079, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w12557, none,
  none, some w2115, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w351
]
private def group19_pathWords52 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 517873226785, 0, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 581608608325, 654825427525, 714987475525, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 714376034695, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 0, 32374150177, 36836889633,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 0, 32367076674,
  0, 0, 43914847554, 0, 0, 0, 0, 22588918179, 0,
  32374150179, 36950065683, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 32366470740, 36350538020, 40926589220, 44686717220, 0, 0, 0, 0,
  0, 27792708165, 31852794437, 36350136901, 40926589509, 44686717509, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 967201825, 0, 0, 0, 2022942241,
  0, 0, 2792919841, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2023383571, 0, 0, 2844221971, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2735883623
]⟩

private def group19_seed52 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20101655972375, group19_pathWords52, 3, [0, 2, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group19_pathWords52.checked 20101655972375 = true from checked_of_cells (cells := group19_pathCells52) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group19_pathCells53 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w59, none, none, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, some w205, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w1456, some w4031,
  some w263, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w4211, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, none, some w1313, some w188,
  some w79, some w41, none, none, some w17, some w121, some w15, none, some w254, none, none, some w456,
  none, none, none, none, none, none, some w1271, some w512, some w16, some w92, none, none,
  none, none, some w156, some w22, some w2022, some w6479, some w639, some w165, none, none, none, none,
  none, some w191, some w5544, some w2447, some w160, some w475, none, none, none, none, none, none,
  some w222, some w23, none, none, none, none, none, none, none, none, none, some w272,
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
private def group19_pathWords53 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 517983327265, 0, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517986259525, 581608608325, 654825427525, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 714376034695, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 0, 32366810145, 36946990113,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 0, 32373957954,
  0, 0, 43914847554, 0, 0, 0, 0, 0, 0,
  32374150179, 36950065683, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 32374141220, 36350538020, 40926589220, 45507555620, 0, 0, 0, 0,
  0, 27792708165, 31852794437, 36949922373, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 0, 0, 0, 0,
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

private def group19_seed53 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20101655974423, group19_pathWords53, 3, [6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group19_pathWords53.checked 20101655974423 = true from checked_of_cells (cells := group19_pathCells53) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group19_pathCells54 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, some w4851, none, none, some w117, none, none,
  none, some w2, some w136, none, none, none, none, none, none, none, none, none,
  none, none, some w205, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w211, some w4031,
  some w263, some w4040, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w4211, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w1319, none, some w749, some w7372,
  some w79, some w41, none, none, some w17, some w121, some w1412, none, some w8514, none, none, some w456,
  none, none, none, none, none, none, some w4155, some w512, some w16, some w445, none, none,
  none, none, some w156, some w22, none, some w6479, some w639, some w5864, none, none, none, none,
  none, some w191, some w5544, some w618, some w1240, some w6178, none, none, none, none, none, none,
  some w321, some w23, none, none, none, none, none, none, none, none, none, some w376,
  some w35, some w187, none, none, none, none, none, none, none, none, some w509, some w1795,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w3378, some w631, none, some w3264, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w10017, none, some w3965, none, none, none, none, none, none,
  none, none, none, some w2589
]
private def group19_pathWords54 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 517873226785, 0, 0,
  702637560865, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 581608608325, 654825427525, 714987475525, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 714376034695, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 22657143585, 0, 32374150177, 36836889633,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 22657143570, 0, 32367076674,
  0, 0, 43914847554, 0, 0, 0, 0, 0, 0,
  32374145555, 36950065683, 40926265875, 45507559955, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 36350538020, 40926589220, 44686717220, 0, 0, 0, 0,
  0, 27792708165, 31852794437, 36350136901, 40926589509, 44686717509, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 45417121400,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2022904389, 2309165637, 0, 2744677957, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2301699175, 0, 2838570087,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2735883896
]⟩

private def group19_seed54 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20101655978519, group19_pathWords54, 3, [4, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group19_pathWords54.checked 20101655978519 = true from checked_of_cells (cells := group19_pathCells54) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group19_pathCells55 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w182, some w4851, some w31317, some w3880, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w2155,
  none, none, some w205, none, none, some w0, none, none, none, none, some w7, none,
  none, some w97, some w3438, none, none, none, none, none, none, some w4, none, some w4031,
  some w263, some w4040, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w4211, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w1969, some w749, some w7372,
  some w79, some w41, none, none, some w17, some w121, some w15, none, some w8514, none, none, some w456,
  none, none, none, some w6890, some w3653, some w277, some w1271, some w512, some w16, some w92, none, none,
  none, none, some w156, some w22, some w27052, some w6479, some w639, some w5864, none, none, none, none,
  none, some w191, some w5544, some w618, some w1240, some w6178, none, none, none, none, none, none,
  some w222, some w23, none, some w1949, none, none, none, none, none, none, none, some w27939,
  some w35, some w187, none, none, none, none, none, none, none, none, some w28330, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1759, some w6079, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w6078
]
private def group19_pathWords55 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434906896945, 517873226785, 580430244145, 654752180785,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298141118995, 0, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 654748919380, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 581608608325, 654825427525, 714987475525, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 714376034695, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27181680945, 32374150177, 36836889633,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 0, 32367076674,
  0, 0, 43914847554, 0, 0, 0, 18633819939, 23263212051, 27181681059,
  32374150179, 36950065683, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 30622197332, 36350538020, 40926589220, 44686717220, 0, 0, 0, 0,
  0, 27792708165, 31852794437, 36350136901, 40926589509, 44686717509, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 0, 43914830934, 0, 0,
  0, 0, 0, 0, 0, 36836889639, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39634420344, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2557911841, 2792919841, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2790531385
]⟩

private def group19_seed55 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20101656035863, group19_pathWords55, 3, [0, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group19_pathWords55.checked 20101656035863 = true from checked_of_cells (cells := group19_pathCells55) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group19_pathCells56 : List (Option (WordWitness 10)) := [
  none, some w2904, some w1, some w1776, none, none, some w4851, some w107, some w4859, some w117, none, none,
  none, some w1775, none, none, none, none, none, none, none, none, none, none,
  none, none, some w205, none, none, some w0, none, none, none, none, some w2995, none,
  none, none, none, none, none, none, none, none, none, some w2998, none, some w3088,
  some w263, some w4040, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w2916, none, some w4211, none, none,
  none, none, none, none, none, none, some w2923, some w89, none, none, none, none,
  none, none, none, none, none, some w2927, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w2441, none, some w27081, some w1324,
  some w418, some w1469, none, none, some w17, some w121, some w2594, none, some w8514, some w246, some w6939, some w456,
  none, none, none, none, none, none, some w1271, some w512, some w16, some w92, none, none,
  none, none, some w156, some w4579, none, some w4798, some w639, some w5864, none, none, none, none,
  none, some w191, some w5544, some w618, some w5039, some w189, none, none, none, none, none, none,
  some w222, some w23, some w181, some w523, none, none, none, none, none, none, none, some w5560,
  some w4377, some w187, none, none, none, none, none, none, none, none, some w6161, some w4179,
  none, none, none, none, none, none, none, none, none, some w6963, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1991, some w14790, none, none, none, none, none, none, none, none,
  none, some w6078
]
private def group19_pathWords56 : PathTable 10 := ⟨#[
  0, 156072773425, 251665994785, 298141119265, 0, 0, 517873226785, 591152960545, 654775309345,
  702637560865, 0, 0, 0, 298141119250, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 372211396900, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  457824211525, 0, 591203078725, 654825427525, 714987475525, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591201050935, 0, 714376034695, 0, 0,
  0, 0, 0, 0, 0, 0, 663123792760, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 714376034185,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23263212321, 0, 31031972897, 36833743905,
  41397146657, 45423678497, 0, 0, 15729124674, 18630611730, 23263212306, 0, 32367076674,
  36947060034, 40923456834, 43914847554, 0, 0, 0, 0, 0, 0,
  32374150179, 36950065683, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  28614013220, 0, 36950192420, 40926589220, 44686717220, 0, 0, 0, 0,
  0, 27792708165, 31852794437, 36350136901, 41447264837, 45507351109, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36950065719, 41445237047, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41445237624, 44648502136,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44648511369, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2468632184,
  2790531960, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2790531385
]⟩

private def group19_seed56 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20101656101399, group19_pathWords56, 3, [7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group19_pathWords56.checked 20101656101399 = true from checked_of_cells (cells := group19_pathCells56) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group19_pathCells57 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w30455, some w84, some w4851, some w31346, some w3317, some w32706, none, none,
  none, some w2, none, some w83, none, some w31345, some w3316, some w32705, none, none, none, none,
  some w3423, none, some w205, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, some w4031,
  some w263, some w4040, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w4211, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w26399, none, none, some w4353,
  some w79, some w41, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w618, some w1240, some w6178, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w3951, none, none, some w11123, some w1759, some w6079, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w631, some w14674, some w4758, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1867, some w2435, none, none, none, none, none, none, none, none,
  none, some w6078
]
private def group19_pathWords57 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 372111864865, 434991899425, 517873226785, 580985197345, 654786863905,
  714381759265, 0, 0, 0, 298089816850, 0, 434991899410, 0, 580985197330,
  654786863890, 714381759250, 0, 0, 0, 0, 372211401235, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 581608608325, 654825427525, 714987475525, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 714376034695, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 22673003297, 0, 0, 36311573281,
  40926265905, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 36350136901, 40926589509, 44686717509, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1417188129, 0, 0,
  2271908641, 2557911841, 2792919841, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309165637, 2467448677, 2735884133, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586911864,
  2838570104, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2790531385
]⟩

private def group19_seed57 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20101656232471, group19_pathWords57, 2, [0, 4, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 16
  validPaths := (show group19_pathWords57.checked 20101656232471 = true from checked_of_cells (cells := group19_pathCells57) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group19_pathCells58 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w30302, none, some w4851, none, none, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, some w205, none, none, some w0, none, none, none, none, some w7, none,
  some w31007, none, some w62, some w659, none, none, none, none, none, some w4, none, some w4031,
  some w263, some w4040, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w4211, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w483, some w749, some w7372,
  some w79, some w41, none, none, some w17, some w121, some w15, none, some w8514, none, none, some w456,
  none, none, none, some w3144, some w26378, none, some w1271, some w512, some w16, some w92, none, none,
  none, none, some w156, some w22, some w6466, some w6479, some w639, some w5864, none, none, none, none,
  none, some w191, some w5544, some w618, some w1240, some w6178, none, none, none, none, none, none,
  some w222, some w23, none, none, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w17439, none, none, some w14792,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w351
]
private def group19_pathWords58 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361456118065, 0, 517873226785, 0, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  515953501780, 0, 662249698900, 726674208340, 0, 0, 0, 0, 0,
  444690797125, 0, 581608608325, 654825427525, 714987475525, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 714376034695, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27181750833, 32374150177, 36836889633,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 0, 32367076674,
  0, 0, 43914847554, 0, 0, 0, 18633818643, 22591007379, 0,
  32374150179, 36950065683, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 32247096916, 36350538020, 40926589220, 44686717220, 0, 0, 0, 0,
  0, 27792708165, 31852794437, 36350136901, 40926589509, 44686717509, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1990799652, 0, 0, 2792919844, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2735883623
]⟩

private def group19_seed58 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20101660164631, group19_pathWords58, 3, [3, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group19_pathWords58.checked 20101660164631 = true from checked_of_cells (cells := group19_pathCells58) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group19_pathCells59 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w4851, none, some w38, some w847, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, some w205, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w3709, some w4031,
  some w3443, some w4040, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w3570, some w53, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w4132, some w150, some w2969, some w14, none, some w4787, some w7372,
  some w1298, some w283, none, none, some w17, some w2968, some w15, none, some w8514, none, some w267, some w1852,
  none, none, none, none, none, none, some w1271, some w512, some w16, some w92, none, none,
  none, none, some w4332, some w22, some w4786, some w6479, some w4616, some w5864, none, none, none, none,
  none, some w4578, some w5544, some w618, some w5573, some w4384, none, none, none, none, none, none,
  some w222, some w23, none, some w192, none, none, none, none, none, none, none, some w272,
  some w170, some w187, none, none, none, none, none, none, none, none, some w4378, some w37,
  none, none, none, none, none, none, none, none, none, some w4180, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2205, some w351, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w6078
]
private def group19_pathWords59 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 517873226785, 0, 662372242465,
  726796751905, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 509650080325, 581608608325, 663161606725, 714987475525, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 663123792775, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754548273, 15442793505, 18633818913, 23211909921, 0, 32273486881, 36836889633,
  39601984545, 43896951841, 0, 0, 15729124674, 18633818898, 23211909906, 0, 32367076674,
  0, 41398265154, 45424796994, 0, 0, 0, 0, 0, 0,
  32374150179, 36950065683, 40926265875, 45507564579, 0, 0, 0, 0, 23263195428,
  27793174820, 31853130020, 36350538020, 41447600420, 44686717220, 0, 0, 0, 0,
  0, 28613743173, 31852794437, 36350136901, 41447600709, 44686316101, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 0, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 40853718375, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41445237048, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44648502153, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2467448167, 2735883623,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2790531385
]⟩

private def group19_seed59 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20101664358935, group19_pathWords59, 3, [6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group19_pathWords59.checked 20101664358935 = true from checked_of_cells (cells := group19_pathCells59) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group19_pathCells60 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w19393, none, some w19571, none, none, some w117, none, none,
  none, some w2, some w19392, none, some w19570, none, none, none, none, none, none, none,
  none, none, some w205, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w31028, some w4031,
  some w263, some w4040, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w4211, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w4330, some w245, some w1108, some w18554,
  some w4000, some w15424, none, none, some w17, some w121, some w4565, some w258, some w1157, some w18553, some w4173, some w15423,
  none, none, none, none, some w4333, none, some w5005, some w512, some w16, some w92, none, none,
  none, none, some w156, some w22, none, some w6479, some w639, some w5864, none, none, none, none,
  none, some w191, some w5544, some w618, some w1240, some w6178, none, none, none, none, none, none,
  some w222, some w23, some w882, some w4181, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w29568, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1991, some w427, none, none, none, none, none, none, none, none,
  none, some w6078
]
private def group19_pathWords60 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 363049161505, 0, 516560687905, 0, 0,
  702637560865, 0, 0, 0, 298089816850, 363049161490, 0, 516560687890, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 516504656485, 581608608325, 654825427525, 714987475525, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 714376034695, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 22690571041, 27188110113, 31764026145, 35524350753,
  40874976033, 44648928033, 0, 0, 15729124674, 18630611730, 22690571026, 27188110098, 31764026130,
  35524350738, 40874976018, 44648928018, 0, 0, 0, 0, 23263199763, 0,
  31853134355, 36950065683, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 36350538020, 40926589220, 44686717220, 0, 0, 0, 0,
  0, 27792708165, 31852794437, 36350136901, 40926589509, 44686717509, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 41390590070, 45417121910, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44686385465, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2468632184,
  2737067640, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2790531385
]⟩

private def group19_seed60 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20101672747543, group19_pathWords60, 3, [7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group19_pathWords60.checked 20101672747543 = true from checked_of_cells (cells := group19_pathCells60) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group19_pathCells61 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w4851, none, none, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, some w205, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w31064, some w4031,
  some w263, some w4040, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, some w1594, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1974, some w27637, some w5842, some w29585, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w348, some w1648,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w3378, some w24247, some w17663, some w25374, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2244, some w2205, some w351, none, none, none, none, none, none,
  none, none, some w6065, some w2245, none, none, none, none, none, none, none, none,
  none, some w6078
]
private def group19_pathWords61 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 517873226785, 0, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517184098885, 581608608325, 654825427525, 714987475525, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 726673938055, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 31819240005, 36147761733, 40913539653, 44704141893, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 45417121128,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2022904389, 2258833989, 2557096517, 2794009157, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2301773159, 2467448167, 2735883623,
  0, 0, 0, 0, 0, 0, 0, 0, 2467448168,
  2735883624, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2790531385
]⟩

private def group19_seed61 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20101723079191, group19_pathWords61, 2, [4, 6, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 16
  validPaths := (show group19_pathWords61.checked 20101723079191 = true from checked_of_cells (cells := group19_pathCells61) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group19_pathCells62 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w3302, none, some w4851, some w148, none, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, some w205, none, none, some w0, none, none, none, none, some w7, none,
  some w3189, none, none, some w135, none, none, none, none, none, some w4, none, some w4031,
  some w263, some w4040, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w4211, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, none, some w749, some w7372,
  some w79, some w41, none, none, some w17, some w121, some w15, none, some w8514, none, none, some w456,
  none, none, none, some w134, some w6894, none, some w1271, some w512, some w16, some w92, none, none,
  none, none, some w156, some w22, some w6470, some w6479, some w639, some w5864, none, none, none, none,
  none, some w191, some w5544, some w618, some w1240, some w6178, none, none, none, none, none, none,
  some w222, some w23, none, none, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w17439, none, none, some w14792,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w351
]
private def group19_pathWords62 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361473993265, 0, 517873226785, 581519448625, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517846836820, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 581608608325, 654825427525, 714987475525, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 714376034695, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 0, 32374150177, 36836889633,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 0, 32367076674,
  0, 0, 43914847554, 0, 0, 0, 18630611475, 22592124579, 0,
  32374150179, 36950065683, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 32365586004, 36350538020, 40926589220, 44686717220, 0, 0, 0, 0,
  0, 27792708165, 31852794437, 36350136901, 40926589509, 44686717509, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1990799652, 0, 0, 2792919844, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2735883623
]⟩

private def group19_seed62 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20102192841239, group19_pathWords62, 3, [3, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group19_pathWords62.checked 20102192841239 = true from checked_of_cells (cells := group19_pathCells62) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group19_pathCells63 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w3553, none, some w3432, some w70, none, some w11, none, none,
  some w26, some w2, some w3552, none, some w3431, some w69, none, some w50, none, none, none, none,
  none, none, some w205, none, none, some w0, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, some w4639, none,
  some w834, some w825, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w4980, some w6884, some w6099, some w14, some w1249, some w320, some w5274,
  some w79, some w41, none, none, some w18063, some w6098, some w15, some w1035, some w328, some w5273, some w124, some w88,
  none, none, none, none, some w280, none, some w1446, some w512, some w16, some w7424, none, none,
  none, none, some w201, some w82, none, none, some w1315, none, none, none, none, none,
  none, some w239, some w86, some w1422, some w3546, some w3172, none, none, none, none, none, none,
  some w232, some w90, none, some w1770, none, none, none, none, none, none, none, some w268,
  some w113, none, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w4536, none,
  some w24072, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w6397
]
private def group19_pathWords63 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 363335164705, 0, 517884781345, 581519909665, 0,
  728121033265, 0, 0, 251665994770, 298089816850, 363335164690, 0, 517884781330, 581519909650,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 517881281125, 0, 654825431365, 700638136165, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9823545905, 15677821985, 19737781025, 23211909921, 27793175105, 31764095777, 36848444193,
  40926265905, 45507564577, 0, 0, 15677821970, 19737781010, 23211909906, 27793174850, 31764095762,
  36848444178, 40926265650, 45507564562, 0, 0, 0, 0, 23211885075, 0,
  32374150163, 36950065683, 40926265875, 44686721555, 0, 0, 0, 0, 23211909908,
  27793175060, 0, 0, 40926589460, 0, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36350140741, 40926589253, 43776575333, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 0, 43789883510, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1450742802, 0,
  1990803762, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 1990402373
]⟩

private def group19_seed63 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20102729712159, group19_pathWords63, 3, [1, 4, 6]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group19_pathWords63.checked 20102729712159 = true from checked_of_cells (cells := group19_pathCells63) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

def batch34 : Array (CliqueBoxSeed 10 3 7 8 (by decide)) :=
  #[group19_seed0, group19_seed1, group19_seed2, group19_seed3, group19_seed4, group19_seed5, group19_seed6, group19_seed7, group19_seed8, group19_seed9, group19_seed10, group19_seed11, group19_seed12, group19_seed13, group19_seed14, group19_seed15, group19_seed16, group19_seed17, group19_seed18, group19_seed19, group19_seed20, group19_seed21, group19_seed22, group19_seed23, group19_seed24, group19_seed25, group19_seed26, group19_seed27, group19_seed28, group19_seed29, group19_seed30, group19_seed31, group19_seed32, group19_seed33, group19_seed34, group19_seed35, group19_seed36, group19_seed37, group19_seed38, group19_seed39, group19_seed40, group19_seed41, group19_seed42, group19_seed43, group19_seed44, group19_seed45, group19_seed46, group19_seed47, group19_seed48, group19_seed49, group19_seed50, group19_seed51, group19_seed52, group19_seed53, group19_seed54, group19_seed55, group19_seed56, group19_seed57, group19_seed58, group19_seed59, group19_seed60, group19_seed61, group19_seed62, group19_seed63]

end RamseyC11.CliqueProfiles.Ear3Length8
end

section
namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 8192
set_option maxHeartbeats 0

open ExactPathReplay TrianglePathBank

private def group20_pathCells0 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w3553, none, some w713, some w70, none, some w13, none, none,
  none, some w2, some w3552, none, some w712, some w69, none, some w12, none, none, none, none,
  none, none, some w205, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w4639, none,
  some w263, some w178, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w4980, some w6884, some w6099, some w1156, some w448, some w320, some w1287,
  some w80, some w19172, none, none, some w17, some w6098, some w1174, none, some w328, some w1314, some w85, some w19171,
  none, none, none, none, some w280, none, some w1271, some w512, some w16, some w7424, none, none,
  none, none, some w73, some w22, none, none, some w639, none, none, none, none, none,
  none, some w87, some w21, some w618, some w1240, some w1168, none, none, none, none, none, none,
  some w96, some w23, none, some w918, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w17331, none, none, none, none, some w11203, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w5504
]
private def group20_pathWords0 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 363335164705, 0, 517986403105, 581519909665, 0,
  728121033505, 0, 0, 0, 298089816850, 363335164690, 0, 517986403090, 581519909650,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517881281125, 0, 654825427525, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9823545905, 15677821985, 19737781025, 23211885345, 27793175585, 31764095777, 36950065953,
  40926266145, 44686721825, 0, 0, 15729124674, 19737781010, 23211885330, 0, 31764095762,
  36950065938, 40926266130, 44686721810, 0, 0, 0, 0, 23211885075, 0,
  32374150179, 36950065683, 40926265875, 44686721555, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 40926589220, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36350136901, 40926589509, 43793352549, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 43774154870, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1453933345, 0, 0,
  0, 0, 2792920097, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2739504997
]⟩

private def group20_seed0 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20102729712183, group20_pathWords0, 3, [0, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group20_pathWords0.checked 20102729712183 = true from checked_of_cells (cells := group20_pathCells0) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group20_pathCells1 : List (Option (WordWitness 10)) := [
  none, some w19331, some w30167, some w3, some w3553, some w529, some w3432, some w70, some w6571, some w32722, none, none,
  some w26, some w2, some w3552, some w600, some w3431, some w69, some w8062, some w50, none, none, none, some w476,
  some w30267, none, some w1038, some w19652, none, some w32721, none, none, none, none, some w27, some w109,
  some w7464, some w2558, some w1801, some w580, none, none, none, none, none, some w31, some w31084, some w31457,
  some w834, some w32719, none, none, none, none, none, none, some w34, none, none, some w2848,
  none, none, none, none, none, none, none, some w39, none, some w32695, none, none,
  none, none, none, none, none, none, some w47, some w4212, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w5273, some w124, some w88,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w234, some w7427,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w14669, some w17619, some w25371, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w24571, some w1581, none, none, none, none, none, none, none, none,
  none, some w25335
]
private def group20_pathWords1 : PathTable 10 := ⟨#[
  0, 160147401265, 250845152545, 298089816865, 363335164705, 444690801985, 517884781345, 581519909665, 654825432385,
  714987557425, 0, 0, 251665994770, 298089816850, 363335164690, 444690797650, 517884781330, 581519909650,
  654825428050, 728121033010, 0, 0, 0, 279800416675, 352532854435, 0, 517986402595,
  581608690195, 0, 714987557395, 0, 0, 0, 0, 371390558740, 444690797140,
  517986394900, 581517261460, 654825427540, 728121025300, 0, 0, 0, 0, 0,
  444690800965, 517880298085, 581608674085, 654825431365, 714987541285, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 700387203190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 714343532935, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726943291000, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  36848444178, 40926265650, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 45433902712,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2309379090, 2488705810, 2792920082, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2484229752,
  2735887992, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2790404425
]⟩

private def group20_seed1 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20102729712271, group20_pathWords1, 2, [1, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 16
  validPaths := (show group20_pathWords1.checked 20102729712271 = true from checked_of_cells (cells := group20_pathCells1) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group20_pathCells2 : List (Option (WordWitness 10)) := [
  none, some w19331, some w1, some w3, some w3553, none, some w3432, some w70, none, some w11, none, none,
  none, some w2, some w3552, none, some w3431, some w69, none, none, none, none, none, none,
  none, none, some w205, some w19652, none, some w0, none, none, none, none, some w7, some w109,
  none, some w2558, some w1801, some w4432, none, none, none, none, none, some w4, some w4639, none,
  some w263, some w178, none, none, none, none, none, none, some w5, none, none, some w2848,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w4980, some w6884, some w6099, some w14, some w5536, some w320, some w5274,
  some w79, some w41, none, none, some w17, some w6098, some w15, none, some w328, some w5273, none, none,
  none, none, none, some w3651, some w280, some w4778, some w27269, some w512, some w16, some w7424, none, none,
  none, none, some w73, some w22, some w352, some w6132, some w639, some w7421, none, none, none, none,
  none, some w146, some w21, some w618, some w2215, some w1168, none, none, none, none, none, none,
  some w159, some w23, none, some w918, none, none, none, none, none, none, none, some w200,
  some w35, some w7969, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w3645, none, none, none, none, some w11203, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w25372
]
private def group20_pathWords2 : PathTable 10 := ⟨#[
  0, 160147401265, 251665994785, 298089816865, 363335164705, 0, 517884781345, 581519909665, 0,
  728121033265, 0, 0, 0, 298089816850, 363335164690, 0, 517884781330, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 517986402835,
  581608690195, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 581517261460, 654825427540, 700387326100, 0, 0, 0, 0, 0,
  444690797125, 517881281125, 0, 654825427525, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 700387203190, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9823545905, 15677821985, 19737781025, 23211909921, 27792790065, 31764095777, 36848444193,
  40926265905, 45507564577, 0, 0, 15729124674, 19737781010, 23211909906, 0, 31764095762,
  36848444178, 0, 0, 0, 0, 0, 19737760275, 23211885075, 27792790035,
  31852876307, 36950065683, 40926265875, 44686721555, 0, 0, 0, 0, 23211909924,
  27793174820, 32373936724, 36350136916, 40926589220, 43794200724, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36350136901, 40926589221, 43793352549, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 0, 43774154870, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 43774200199, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450742817, 0, 0,
  0, 0, 2792920097, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2792920101
]⟩

private def group20_seed2 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20102729712279, group20_pathWords2, 3, [0, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group20_pathWords2.checked 20102729712279 = true from checked_of_cells (cells := group20_pathCells2) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group20_pathCells3 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w3553, some w100, some w3432, some w31460, some w2224, some w32724, none, none,
  none, some w2, some w3552, none, some w3431, some w31459, none, some w32723, none, none, none, none,
  none, none, some w205, none, none, some w0, none, none, none, none, some w7, none,
  some w1985, none, none, some w67, none, none, none, none, none, some w4, some w4639, some w31458,
  some w263, some w32720, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w32697, none, none,
  none, none, none, none, none, none, some w8, some w1665, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w2877, none, none, none, none, some w27271, some w5274,
  none, some w141, none, none, none, none, none, none, some w27270, some w5273, none, some w142,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w3667,
  none, some w3415, none, none, none, none, none, none, none, none, none, some w6528,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w23338, none, none,
  none, none, some w10005, some w17584, none, some w11203, none, none, none, none, none, none,
  some w14600, some w24482, none, some w2207, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w17549, none, some w14815, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group20_pathWords3 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 363335164705, 444690813985, 517884781345, 581608690465, 654825444385,
  714987557665, 0, 0, 0, 298089816850, 363335164690, 0, 517884781330, 581608690450,
  0, 714987557650, 0, 0, 0, 0, 0, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517986398500, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 517881281125, 581608677685, 654825427525, 714987544885, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 714358278535, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726958036600, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9823544625, 0, 0, 0, 0, 31852876577, 36848444193,
  0, 45507564321, 0, 0, 0, 0, 0, 0, 31852876562,
  36848444178, 0, 45507564306, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36844942695, 0, 45434877287, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 45435016824,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 614098225, 0, 0, 0, 0, 2022986529,
  2309378849, 0, 2792920097, 0, 0, 0, 0, 0, 0,
  2022986514, 2309378834, 0, 2844222770, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2302817639, 0, 2839688551,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group20_seed3 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20102729712407, group20_pathWords3, 2, [0, 1, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 16
  validPaths := (show group20_pathWords3.checked 20102729712407 = true from checked_of_cells (cells := group20_pathCells3) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group20_pathCells4 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w3553, none, some w3432, some w70, none, some w11, none, none,
  none, some w2, some w3552, none, some w3431, some w69, none, none, none, none, none, none,
  none, none, some w205, none, none, some w0, none, none, none, none, some w7, none,
  some w72, none, none, none, none, none, none, none, none, some w4, some w4639, some w931,
  some w263, some w1458, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w1278, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w4980, none, none, some w14, none, some w320, some w5274,
  none, none, none, none, none, none, some w15, none, some w328, some w5273, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w21, some w618, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w115,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w9957, none, none,
  some w3645, none, some w11110, some w7798, none, none, none, none, none, none, some w829, none,
  some w9118, some w17551, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w2066, some w631, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1230
]
private def group20_pathWords4 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 363335164705, 0, 517884781345, 581519909665, 0,
  728121033265, 0, 0, 0, 298089816850, 363335164690, 0, 517884781330, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517881281125, 581466040645, 654825427525, 700388444485, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700388297095, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9823545905, 0, 0, 23211909921, 0, 31764095777, 36848444193,
  0, 0, 0, 0, 0, 0, 23211909906, 0, 31764095762,
  36848444178, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 32373936709, 36350136901, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 643078705, 0, 0, 1450742817, 0, 2022987297,
  2309379105, 0, 0, 0, 0, 0, 0, 1450744370, 0,
  1985255986, 2303027762, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 1990398533, 2309165637, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309165671
]⟩

private def group20_seed4 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20102729714199, group20_pathWords4, 2, [0, 1, 4, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 16
  validPaths := (show group20_pathWords4.checked 20102729714199 = true from checked_of_cells (cells := group20_pathCells4) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group20_pathCells5 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w3553, none, some w3432, some w70, none, some w11, none, none,
  none, some w2, some w3552, none, some w3431, some w69, none, none, none, none, none, none,
  none, none, some w205, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w1456, none,
  some w263, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w4980, some w6884, some w6099, some w1597, none, some w1444, some w5274,
  some w79, some w41, none, none, some w17, some w6098, some w1616, none, some w1465, some w5273, none, none,
  none, none, none, none, some w280, none, some w1271, some w512, some w16, some w7424, none, none,
  none, none, some w73, some w22, some w2022, none, some w639, some w165, none, none, none, none,
  none, some w87, some w21, some w2447, some w160, some w475, none, none, none, none, none, none,
  some w96, some w23, none, some w918, none, none, none, none, none, none, none, some w115,
  some w35, some w29533, none, none, none, none, none, none, none, none, some w140, some w1999,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w23692, none, some w6057, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w2066
]
private def group20_pathWords5 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 363335164705, 0, 517884781345, 581519909665, 0,
  728121033265, 0, 0, 0, 298089816850, 363335164690, 0, 517884781330, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517986259525, 0, 654825427525, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9823545905, 15677821985, 19737781025, 22708445985, 0, 32367797025, 36848444193,
  40926265905, 45507564577, 0, 0, 15729124674, 19737781010, 22708445970, 0, 32367797010,
  36848444178, 0, 0, 0, 0, 0, 0, 23211885075, 0,
  32374150179, 36950065683, 40926265875, 44686721555, 0, 0, 0, 0, 23211909924,
  27793174820, 32374141220, 0, 40926589220, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36949922373, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 43774154870, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 44611815815, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 45434877560,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1419404065, 0, 2023383841,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 1990398533
]⟩

private def group20_seed5 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20102729716247, group20_pathWords5, 3, [0, 4, 6]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group20_pathWords5.checked 20102729716247 = true from checked_of_cells (cells := group20_pathCells5) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group20_pathCells6 : List (Option (WordWitness 10)) := [
  none, some w30098, some w1, some w3, some w3553, some w182, some w3432, some w70, some w3880, some w11, none, none,
  none, some w2, some w3552, none, some w3431, some w69, none, none, none, none, none, some w2155,
  none, none, some w205, none, none, some w0, none, none, none, none, some w7, none,
  none, some w97, some w3438, none, none, none, none, none, none, some w4, some w4639, none,
  some w263, some w178, none, none, none, none, none, none, some w5, some w2309, none, some w3731,
  none, none, none, none, none, none, none, some w31531, none, none, none, none,
  none, none, none, none, none, none, some w31794, some w3094, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w4980, some w6884, some w6099, some w14, some w4994, some w320, some w5274,
  some w79, some w41, none, none, some w17, some w6098, some w15, none, some w328, some w5273, none, none,
  none, none, none, some w6890, some w280, some w3656, some w1271, some w512, some w16, some w7424, none, none,
  none, none, some w73, some w22, none, some w407, some w639, none, none, none, none, none,
  none, some w87, some w21, some w618, some w1240, some w5580, none, none, none, none, none, none,
  some w96, some w23, none, some w5582, none, none, none, none, none, none, none, some w27951,
  some w28355, none, none, none, none, none, none, none, none, none, some w28357, some w37,
  none, none, none, none, none, none, none, none, none, some w3684, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w7798, none, some w11203, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group20_pathWords6 : PathTable 10 := ⟨#[
  0, 169806752305, 251665994785, 298089816865, 363335164705, 434906896945, 517884781345, 581519909665, 654752180785,
  728121033265, 0, 0, 0, 298089816850, 363335164690, 0, 517884781330, 581519909650,
  0, 0, 0, 0, 0, 298141118995, 0, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 654748919380, 0, 0, 0, 0, 0, 0,
  444690797125, 517881281125, 0, 654825427525, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 580378072150, 0, 700389561430, 0, 0, 0,
  0, 0, 0, 0, 589575106855, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 637108687480, 700389414040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9823545905, 15677821985, 19737781025, 23211909921, 27189080625, 31764095777, 36848444193,
  40926265905, 45507564577, 0, 0, 15729124674, 19737781010, 23211909906, 0, 31764095762,
  36848444178, 0, 0, 0, 0, 0, 18633819939, 23211885075, 27189080595,
  32374150179, 36950065683, 40926265875, 44686721555, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36946736724, 40926589220, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36350136901, 40926589509, 43774347589, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 43796436054, 0, 0,
  0, 0, 0, 0, 0, 36848444199, 39819292967, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 39819293304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774338377, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2309379105, 0, 2792920097, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group20_seed6 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20102729777687, group20_pathWords6, 3, [0, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group20_pathWords6.checked 20102729777687 = true from checked_of_cells (cells := group20_pathCells6) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group20_pathCells7 : List (Option (WordWitness 10)) := [
  none, some w2904, some w1, some w1776, some w3553, none, some w3432, some w70, some w4859, some w32708, none, none,
  none, some w1775, some w3552, none, some w3431, some w69, none, some w32707, none, none, none, none,
  none, none, some w205, none, none, some w0, none, none, none, none, some w2995, none,
  none, none, none, none, none, none, none, none, none, some w2998, some w4639, some w3088,
  some w263, some w178, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w2916, none, none, none, none,
  none, none, none, none, none, none, some w2923, none, none, none, none, none,
  none, none, none, none, none, some w2927, none, none, none, none, none, none,
  none, none, none, none, none, some w4980, none, none, some w26420, none, some w320, some w1765,
  none, none, none, none, none, none, some w26419, none, some w328, some w1743, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w21, some w618, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w5560,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w23339, none, none,
  some w5482, none, some w17396, some w24488, none, none, none, none, none, none, some w7774, none,
  some w9118, some w24487, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w2066, some w631, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w24385
]
private def group20_pathWords7 : PathTable 10 := ⟨#[
  0, 156072773425, 251665994785, 298141119265, 363335164705, 0, 517884781345, 581519909665, 654775309345,
  714383848225, 0, 0, 0, 298141119250, 363335164690, 0, 517884781330, 581519909650,
  0, 714383848210, 0, 0, 0, 0, 0, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 372211396900, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  457824211525, 517881281125, 591203078725, 654825427525, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591201050935, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 663123792760, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 714376034185,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9823545905, 0, 0, 22710481697, 0, 31764095777, 36848431905,
  0, 0, 0, 0, 0, 0, 22710481682, 0, 31764095762,
  36848431890, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 32373936709, 36350136901, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36950065719, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 614098737, 0, 0, 1419277089, 0, 1940280353,
  2309387041, 0, 0, 0, 0, 0, 0, 1419277074, 0,
  1985255986, 2309387026, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 1990398533, 2309165637, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2303027767
]⟩

private def group20_seed7 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20102729843223, group20_pathWords7, 2, [0, 1, 4, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 16
  validPaths := (show group20_pathWords7.checked 20102729843223 = true from checked_of_cells (cells := group20_pathCells7) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group20_pathCells8 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w3553, some w84, some w3432, some w70, some w3317, some w11, none, none,
  none, some w2, some w3552, some w83, some w3431, some w69, some w3316, none, none, none, none, none,
  some w3423, none, some w205, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w4639, some w127,
  some w263, some w178, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w4980, none, none, some w2745, none, none, none,
  some w79, none, none, none, none, none, some w2744, none, none, none, some w7941, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1240, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1813, none, none,
  some w11064, none, none, none, some w11144, none, none, none, none, none, some w9978, none,
  none, none, some w17619, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w8436
]
private def group20_pathWords8 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 363335164705, 434991899425, 517884781345, 581519909665, 654786863905,
  728121033265, 0, 0, 0, 298089816850, 363335164690, 434991899410, 517884781330, 581519909650,
  654786863890, 0, 0, 0, 0, 0, 372211401235, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517881281125, 591146403685, 654825427525, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9823545905, 0, 0, 23207715617, 0, 0, 0,
  40926265905, 0, 0, 0, 0, 0, 23207715602, 0, 0,
  0, 40924178994, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 40926589509, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 611883569, 0, 0, 1417061153, 0, 0,
  0, 2488705825, 0, 0, 0, 0, 0, 1417061138, 0,
  0, 0, 2488705810, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2586986341
]⟩

private def group20_seed8 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20102729974295, group20_pathWords8, 2, [0, 1, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 16
  validPaths := (show group20_pathWords8.checked 20102729974295 = true from checked_of_cells (cells := group20_pathCells8) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group20_pathCells9 : List (Option (WordWitness 10)) := [
  none, some w597, some w1, some w3, some w3553, none, some w3432, some w70, none, some w11, none, none,
  none, some w2, some w3552, none, some w3431, some w69, none, none, none, none, none, none,
  some w30363, none, some w205, none, none, some w0, none, none, none, none, some w7, none,
  none, none, some w62, none, none, none, none, none, none, some w4, some w30989, none,
  some w263, some w178, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w31795, some w1279, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w306, none, none, none, none, none, none,
  none, none, none, none, none, some w25858, some w6884, some w6099, some w14, some w7328, some w320, some w5274,
  some w79, some w41, none, none, some w17, some w6098, some w15, none, some w328, some w5273, none, none,
  none, none, none, some w26309, some w280, none, some w2289, some w512, some w16, some w7424, none, none,
  none, none, some w73, some w22, some w6466, none, some w639, some w326, none, none, none, none,
  none, some w87, some w21, some w618, some w1240, some w1168, none, none, none, none, none, none,
  some w96, some w23, none, some w4009, none, none, none, none, none, none, none, some w115,
  some w35, some w8607, none, none, none, none, none, none, none, none, some w28356, some w37,
  none, none, none, none, none, none, none, none, none, some w2301, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w2066, none, none, some w17767, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w351
]
private def group20_pathWords9 : PathTable 10 := ⟨#[
  0, 173783947825, 251665994785, 298089816865, 363335164705, 0, 517884781345, 581519909665, 0,
  728121033265, 0, 0, 0, 298089816850, 363335164690, 0, 517884781330, 581519909650,
  0, 0, 0, 0, 0, 0, 363367727635, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690797125, 509542041925, 0, 654825427525, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 637108687495, 700390655335, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700390532425,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10892962353, 15677821985, 19737781025, 23211909921, 27785468465, 31764095777, 36848444193,
  40926265905, 45507564577, 0, 0, 15729124674, 19737781010, 23211909906, 0, 31764095762,
  36848444178, 0, 0, 0, 0, 0, 19770343955, 23211885075, 0,
  31764087315, 36950065683, 40926265875, 44686721555, 0, 0, 0, 0, 23211909924,
  27793174820, 32247096916, 0, 40926589220, 43774408276, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36350136901, 40926589509, 43793352549, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 43774415958, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43797529959, 0,
  0, 0, 0, 0, 0, 0, 0, 39819292968, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43797407049, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 1990398533, 0, 0, 2735900997, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2735883623
]⟩

private def group20_seed9 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20102733906455, group20_pathWords9, 3, [4, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group20_pathWords9.checked 20102733906455 = true from checked_of_cells (cells := group20_pathCells9) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group20_pathCells10 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w30365, none, some w3432, some w70, some w38, some w616, none, none,
  none, some w2, some w30364, none, some w3431, some w69, none, some w615, none, none, none, none,
  none, none, some w205, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w3709, none,
  some w3443, some w1331, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w3570, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w14, none, some w1995, none,
  some w1980, some w29553, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w21, none, some w5573, some w4384, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w170, some w619, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w29563, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w7777, none, some w5213, none, some w6418, some w11203, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w2066, none, some w17615, some w1194, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2113, some w351, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w25358
]
private def group20_pathWords10 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 363367727905, 0, 517884781345, 581519909665, 662372242465,
  727013884705, 0, 0, 0, 298089816850, 363367727890, 0, 517884781330, 581519909650,
  0, 727013884690, 0, 0, 0, 0, 0, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 509650080325, 0, 663161606725, 726958049125, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 663123792775, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 23211909921, 0, 31764087585, 0,
  39819117345, 44648989473, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 32373936709, 0, 41447600709, 44686316101, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44686316105, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1453949729, 0, 1990820641,
  0, 2590475041, 2792920097, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 1990398533, 0, 2485356389, 2843939397, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2553431399, 2735883623,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2792895049
]⟩

private def group20_seed10 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20102738100759, group20_pathWords10, 2, [0, 4, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 16
  validPaths := (show group20_pathWords10.checked 20102738100759 = true from checked_of_cells (cells := group20_pathCells10) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group20_pathCells11 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w3553, none, some w3432, some w70, none, some w11, none, none,
  none, some w2, some w3552, none, some w3431, some w69, none, none, none, none, none, none,
  none, none, some w205, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w4639, none,
  some w263, some w178, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w4980, some w6884, some w6099, some w4330, some w2147, some w3982, some w5274,
  some w4000, some w41, none, none, some w17, some w6098, some w4565, some w2146, some w3981, some w5273, some w4173, none,
  none, none, none, none, some w4333, none, some w5005, some w512, some w16, some w7424, none, none,
  none, none, some w73, some w22, none, none, some w639, none, none, none, none, none,
  none, some w87, some w21, some w618, some w1240, some w734, none, none, none, none, none, none,
  some w96, some w23, some w882, some w918, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, some w14448, none, none,
  some w1702, none, none, none, none, none, none, none, none, none, some w2065
]
private def group20_pathWords11 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 363335164705, 0, 517884781345, 581519909665, 0,
  728121033265, 0, 0, 0, 298089816850, 363335164690, 0, 517884781330, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517881281125, 0, 654825427525, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9823545905, 15677821985, 19737781025, 22690571041, 27787895585, 32285041441, 36848444193,
  40874976033, 45507564577, 0, 0, 15729124674, 19737781010, 22690571026, 27787895570, 32285041426,
  36848444178, 40874976018, 0, 0, 0, 0, 0, 23263199763, 0,
  31853134355, 36950065683, 40926265875, 44686721555, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 40926589220, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36350136901, 40926589509, 43774150501, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390590070, 43774154870, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 612854321, 0, 0, 1418306337, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1418306322
]⟩

private def group20_seed11 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20102746489367, group20_pathWords11, 3, [0, 1, 4]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group20_pathWords11.checked 20102746489367 = true from checked_of_cells (cells := group20_pathCells11) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group20_pathCells12 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w3553, none, some w3432, some w70, none, some w11, none, none,
  none, some w2, some w3552, none, some w3431, some w69, none, none, none, none, none, none,
  none, none, some w205, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w198, none,
  some w263, some w178, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w4980, some w489, some w6099, some w26418, none, some w320, some w5274,
  some w79, some w41, none, none, some w17, some w6098, some w26417, none, some w328, some w5273, none, none,
  none, none, none, none, some w280, none, some w27330, some w512, some w16, some w392, none, none,
  none, none, some w510, some w22, some w484, none, some w639, none, none, none, none, none,
  none, some w671, some w5258, some w618, some w5842, some w1168, none, none, none, none, none, none,
  some w96, some w23, none, some w918, none, none, none, none, none, none, none, some w115,
  some w35, some w5286, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w1640, none, some w850, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w2066
]
private def group20_pathWords12 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 363335164705, 0, 517884781345, 581519909665, 0,
  728121033265, 0, 0, 0, 298089816850, 363335164690, 0, 517884781330, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 654825427525, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9823545905, 15729054753, 19737781025, 22708396833, 0, 31764095777, 36848444193,
  40926265905, 45507564577, 0, 0, 15729124674, 19737781010, 22708396818, 0, 31764095762,
  36848444178, 0, 0, 0, 0, 0, 0, 23211885075, 0,
  32324010515, 36950065683, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27793174820, 31819706660, 0, 40926589220, 0, 0, 0, 0, 0,
  0, 28078969413, 32323605061, 36350136901, 40913539653, 43793352549, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 43774154870, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774154855, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1451860769, 0, 1988731681,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 1990398533
]⟩

private def group20_seed12 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20102796821015, group20_pathWords12, 3, [0, 4, 6]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group20_pathWords12.checked 20102796821015 = true from checked_of_cells (cells := group20_pathCells12) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group20_pathCells13 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w3553, none, some w3432, some w70, none, some w11, none, none,
  none, some w2, some w3552, none, some w3431, some w69, none, none, none, none, none, none,
  none, none, some w205, none, none, some w0, none, none, none, none, some w7, none,
  some w3189, none, none, some w135, none, none, none, none, none, some w4, some w4639, some w31447,
  some w263, some w178, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w1381, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w4980, none, none, some w14, none, some w320, some w5274,
  none, none, none, none, none, none, some w15, none, some w328, some w5273, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w21, some w618, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w115,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w23371, none, none,
  some w3645, none, some w24074, some w7798, none, none, none, none, none, none, some w829, none,
  some w9118, some w17551, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w2066, some w631, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w17539
]
private def group20_pathWords13 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 363335164705, 0, 517884781345, 581519909665, 0,
  728121033265, 0, 0, 0, 298089816850, 363335164690, 0, 517884781330, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517846836820, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 517881281125, 581602191685, 654825427525, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700391380600, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9823545905, 0, 0, 23211909921, 0, 31764095777, 36848444193,
  0, 0, 0, 0, 0, 0, 23211909906, 0, 31764095762,
  36848444178, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 32373936709, 36350136901, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 692415025, 0, 0, 1450742817, 0, 1990804017,
  2309379105, 0, 0, 0, 0, 0, 0, 1450744370, 0,
  1985255986, 2303027762, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 1990398533, 2309165637, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2300656231
]⟩

private def group20_seed13 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20103266583063, group20_pathWords13, 2, [0, 1, 4, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 16
  validPaths := (show group20_pathWords13.checked 20103266583063 = true from checked_of_cells (cells := group20_pathCells13) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group20_pathCells14 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w3553, none, some w3432, some w70, none, some w117, none, none,
  none, some w2, some w3552, none, some w3431, some w69, none, none, none, none, none, none,
  none, none, some w205, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w4639, some w4031,
  some w263, some w4040, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w4211, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, none, none, some w14, none, some w320, some w1323,
  none, none, none, none, none, none, some w15, none, some w328, some w1333, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w5544, some w618, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w272,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w14446, none, none,
  some w1106, none, some w4539, some w11123, none, none, none, none, none, none, some w1840, none,
  some w9995, some w17524, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w3378, some w631, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2244
]
private def group20_pathWords14 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 363335164705, 0, 517884781345, 581519909665, 0,
  702637560865, 0, 0, 0, 298089816850, 363335164690, 0, 517884781330, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517881281125, 581608608325, 654825427525, 714987475525, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 714376034695, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 0, 0, 23211909921, 0, 31764095777, 36344992545,
  0, 0, 0, 0, 0, 0, 23211909906, 0, 31764095762,
  36344992530, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 31852794437, 36350136901, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609659185, 0, 0, 1450742561, 0, 1985254177,
  2271908641, 0, 0, 0, 0, 0, 0, 1450742546, 0,
  1985254162, 2271908626, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2022904389, 2309165637, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2301773159
]⟩

private def group20_seed14 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20103803453975, group20_pathWords14, 2, [0, 1, 4, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 16
  validPaths := (show group20_pathWords14.checked 20103803453975 = true from checked_of_cells (cells := group20_pathCells14) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group20_pathCells15 : List (Option (WordWitness 10)) := [
  none, some w3694, some w1, some w3179, some w30480, none, some w713, some w15637, none, some w13, none, none,
  none, some w3178, none, none, some w712, some w15636, none, some w12, none, none, none, none,
  none, none, some w205, some w3194, none, some w0, none, none, none, none, some w3866, none,
  some w4640, some w172, none, none, none, none, none, none, none, some w4, none, none,
  some w263, none, none, none, none, none, none, none, some w5, none, none, some w301,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w11281, some w5246, some w1025, some w15087, some w1287,
  some w80, some w41, none, none, some w17, some w7309, some w5245, some w1043, some w15086, some w1314, some w85, some w204,
  none, none, none, none, none, some w368, some w6122, some w512, some w16, some w92, none, none,
  none, none, some w9224, some w22, some w622, some w6481, some w639, none, none, none, none, none,
  none, some w87, some w21, some w618, some w1240, none, none, none, none, none, none, none,
  some w96, some w23, none, some w1377, none, none, none, none, none, none, none, some w115,
  some w35, some w1161, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w515, some w3809, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w3958
]
private def group20_pathWords15 : PathTable 10 := ⟨#[
  0, 156120869425, 251665994785, 298910655265, 384523973665, 0, 517986403105, 581608751905, 0,
  728121033505, 0, 0, 0, 298910655250, 0, 0, 517986403090, 581608751890,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 517986402835,
  581608751635, 0, 728121033235, 0, 0, 0, 0, 384523972900, 0,
  517902840100, 581525188900, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18681915953, 24032748321, 27792851745, 31852938017, 36950065953,
  40926266145, 45507564577, 0, 0, 15729124674, 18681915954, 24032748306, 27792851730, 31852938002,
  36950065938, 40926266130, 45507564594, 0, 0, 0, 0, 0, 27792851475,
  31852937747, 36950065683, 40926265875, 45507564579, 0, 0, 0, 0, 24032748324,
  27793174820, 31769375012, 36866502948, 40926589220, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36350136901, 40926589509, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 43793094774, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774138759, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2023371044, 2271883556, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309178727
]⟩

private def group20_seed15 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20104877195831, group20_pathWords15, 3, [3, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group20_pathWords15.checked 20104877195831 = true from checked_of_cells (cells := group20_pathCells15) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group20_pathCells16 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3179, none, some w529, none, none, some w6571, none, none, none,
  some w26, some w3178, none, some w600, some w977, some w9452, some w8062, some w50, none, none, none, some w30178,
  none, none, some w1038, some w19654, none, some w56, none, none, none, none, some w9424, some w109,
  some w11696, some w689, some w1801, some w580, none, none, none, none, none, some w31, none, none,
  some w834, none, none, none, none, none, none, none, some w34, none, none, some w1170,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w17984, some w213, some w11281, some w5246, none, some w5547, some w350,
  none, some w1037, none, none, none, some w7309, some w5245, some w1689, some w6125, some w360, some w124, some w88,
  none, none, none, none, none, some w1583, some w3280, some w27818, some w123, some w176, none, none,
  none, none, some w18235, some w82, some w1332, some w18692, some w1315, some w920, none, none, none, none,
  none, some w146, some w86, some w1422, some w2215, none, none, none, none, none, none, none,
  some w159, some w90, none, some w3170, none, none, none, none, none, none, none, some w200,
  some w113, some w2172, none, none, none, none, none, none, none, none, some w234, some w114,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w8416, some w24602, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w5500
]
private def group20_pathWords16 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298910655265, 0, 444690801985, 0, 0, 654825432385,
  0, 0, 0, 251665994770, 298910655250, 0, 444690797650, 517986402610, 581608751410,
  654825428050, 728121033010, 0, 0, 0, 279803623075, 0, 0, 517986402595,
  581608751395, 0, 728121032995, 0, 0, 0, 0, 384523973140, 444690797140,
  517902840340, 581525189140, 654825427540, 728121025300, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 654825431365, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 700637878390, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10091981361, 15729124641, 18681915953, 24032748321, 0, 32368927521, 36345324321,
  0, 45507564081, 0, 0, 0, 18681915954, 24032748306, 27792851250, 32368927506,
  36345324306, 40926265650, 45507564562, 0, 0, 0, 0, 0, 27792851235,
  32374149651, 36350546451, 40926265635, 45507564051, 0, 0, 0, 0, 24032748308,
  27793175060, 31769375252, 36866503188, 40926589460, 45507564052, 0, 0, 0, 0,
  0, 27793174821, 32373940549, 36350140741, 40926589221, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36946711638, 0, 43774220406, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41391572327, 43789867399, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271883796, 2506764820, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586990200
]⟩

private def group20_seed16 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20104877195919, group20_pathWords16, 3, [3, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group20_pathWords16.checked 20104877195919 = true from checked_of_cells (cells := group20_pathCells16) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group20_pathCells17 : List (Option (WordWitness 10)) := [
  none, some w3694, some w1, some w3179, none, none, some w390, some w3875, none, some w11, none, none,
  none, some w3178, none, none, none, none, none, none, none, none, none, none,
  none, none, some w205, some w3194, none, some w0, none, none, none, none, some w3866, some w109,
  some w4640, some w172, some w1801, none, none, none, none, none, none, some w4, none, none,
  some w263, none, none, none, none, none, none, none, some w5, none, none, some w301,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w17984, some w213, some w11281, some w5246, some w1233, some w5547, some w350,
  some w79, some w41, none, none, some w17, some w7309, some w5245, none, some w6125, some w360, none, none,
  none, none, none, some w26129, none, some w368, some w6122, some w512, some w16, some w176, none, none,
  none, none, some w9224, some w22, some w622, some w6481, some w639, none, none, none, none, none,
  none, some w146, some w21, some w618, some w2215, none, none, none, none, none, none, none,
  some w159, some w23, none, some w3170, none, none, none, none, none, none, none, some w200,
  some w35, some w1161, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w3954, some w9134, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w7271
]
private def group20_pathWords17 : PathTable 10 := ⟨#[
  0, 156120869425, 251665994785, 298910655265, 0, 0, 517986402865, 581608751665, 0,
  728121033265, 0, 0, 0, 298910655250, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 517986402835,
  581608751635, 0, 728121033235, 0, 0, 0, 0, 384523972900, 444690797140,
  517902840100, 581525188900, 654825427540, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10091981361, 15729124641, 18681915953, 24032748321, 27792851505, 32368927521, 36345324321,
  40926265905, 45507564577, 0, 0, 15729124674, 18681915954, 24032748306, 0, 32368927506,
  36345324306, 0, 0, 0, 0, 0, 17810618019, 0, 27792851475,
  31852937747, 36950065683, 40926265875, 45507564051, 0, 0, 0, 0, 24032748324,
  27793174820, 31769375012, 36866502948, 40926589220, 0, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36350136901, 40926589221, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 0, 43774220406, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 43774138759, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1985585953,
  2304156449, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309170535
]⟩

private def group20_seed17 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20104877195927, group20_pathWords17, 3, [0, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group20_pathWords17.checked 20104877195927 = true from checked_of_cells (cells := group20_pathCells17) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group20_pathCells18 : List (Option (WordWitness 10)) := [
  none, some w3694, some w1, some w3179, some w133, none, some w390, some w3875, none, some w11, none, none,
  none, some w3178, none, none, none, none, none, none, none, none, none, none,
  none, none, some w205, some w3194, none, some w0, none, none, none, none, some w3866, none,
  some w4640, some w172, none, some w3730, none, none, none, none, none, some w4, none, none,
  some w263, none, none, none, none, none, none, none, some w5, none, none, some w301,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w5520, some w5246, some w1233, some w5547, some w350,
  some w79, some w41, none, none, some w17, some w7309, some w5245, none, some w6125, some w360, none, none,
  none, none, none, some w3387, some w319, some w368, some w6122, some w512, some w16, some w92, none, none,
  none, none, some w9224, some w22, some w622, some w6481, some w639, some w6961, none, none, none, none,
  none, some w87, some w21, some w618, some w1240, some w6512, none, none, none, none, none, none,
  some w96, some w23, none, some w1377, none, none, none, none, none, none, none, some w115,
  some w35, some w1161, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w515, some w3809, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1230
]
private def group20_pathWords18 : PathTable 10 := ⟨#[
  0, 156120869425, 251665994785, 298910655265, 361422690865, 0, 517986402865, 581608751665, 0,
  728121033265, 0, 0, 0, 298910655250, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 517986402835,
  581608751635, 0, 728121033235, 0, 0, 0, 0, 384523972900, 0,
  517902840100, 581525188900, 0, 700388444500, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18681913905, 24032748321, 27792851505, 32368927521, 36345324321,
  40926265905, 45507564577, 0, 0, 15729124674, 18681915954, 24032748306, 0, 32368927506,
  36345324306, 0, 0, 0, 0, 0, 18681913875, 22588918179, 27792851475,
  31852937747, 36950065683, 40926265875, 45507564579, 0, 0, 0, 0, 24032748324,
  27793174820, 31769375012, 36866502948, 40926589220, 43795319124, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36350136901, 40926589509, 43774277781, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 43793094774, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774138759, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2023371044, 2271883556, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309165671
]⟩

private def group20_seed18 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20104877197847, group20_pathWords18, 3, [3, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 18
  validPaths := (show group20_pathWords18.checked 20104877197847 = true from checked_of_cells (cells := group20_pathCells18) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group20_pathCells19 : List (Option (WordWitness 10)) := [
  none, some w3694, some w1, some w3179, none, none, some w59, some w4029, none, some w4435, none, none,
  none, some w3178, none, none, none, none, none, none, none, none, none, none,
  none, none, some w205, some w3194, none, some w0, none, none, none, none, some w3866, none,
  some w4640, some w172, none, none, none, none, none, none, none, some w4, some w1456, none,
  some w263, some w18, none, none, none, none, none, none, some w5, none, none, some w301,
  none, none, none, none, none, none, none, some w6, none, some w32694, none, none,
  none, none, none, none, none, none, some w8, some w2928, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w4559, some w5517, some w2665, some w5246, some w1233, some w5547, some w350,
  some w79, some w41, none, none, some w17, some w2878, some w5245, none, some w6125, some w360, none, some w6521,
  none, none, none, none, none, some w368, some w6122, some w512, some w16, some w92, none, none,
  none, none, some w5527, some w22, some w5259, some w6481, some w639, some w165, none, none, none, none,
  none, some w87, some w21, some w2447, some w160, some w475, none, none, none, none, none, none,
  some w4584, some w23, none, some w1377, none, none, none, none, none, none, none, some w5019,
  some w35, some w4386, none, none, none, none, none, none, none, none, some w5279, some w6182,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w17622, some w427, none, none, none, none, none, none, none, none,
  none, some w25328
]
private def group20_pathWords19 : PathTable 10 := ⟨#[
  0, 156120869425, 251665994785, 298910655265, 0, 0, 517983327265, 581492626465, 0,
  701816722465, 0, 0, 0, 298910655250, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 517986402835,
  581608751635, 0, 728121033235, 0, 0, 0, 0, 384523972900, 0,
  517902840100, 581525188900, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517986259525, 0, 654825427525, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 713789036935, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 727260935800, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9757554225, 14621955105, 18681914145, 24032748321, 27792851505, 32368927521, 36345324321,
  40926265905, 45507564577, 0, 0, 15729124674, 18681914130, 24032748306, 0, 32368927506,
  36345324306, 0, 43863545154, 0, 0, 0, 0, 0, 27792851475,
  31852937747, 36950065683, 40926265875, 45507564579, 0, 0, 0, 0, 24032719140,
  27793174820, 32368898340, 36866502948, 40926589220, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36949922373, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32368763190, 36946650198, 0, 43793094774, 0, 0,
  0, 0, 0, 0, 0, 36863873895, 41390589287, 45453808487, 0,
  0, 0, 0, 0, 0, 0, 0, 40066168440, 45453817464,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2504144504,
  2737067640, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2788238425
]⟩

private def group20_seed19 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20104877199895, group20_pathWords19, 3, [7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group20_pathWords19.checked 20104877199895 = true from checked_of_cells (cells := group20_pathCells19) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group20_pathCells20 : List (Option (WordWitness 10)) := [
  none, some w3694, some w1, some w3179, none, some w182, some w390, some w3875, some w3880, some w11, none, none,
  none, some w3178, none, none, none, none, none, none, none, none, none, some w2155,
  none, none, some w205, some w3194, none, some w0, none, none, none, none, some w3866, some w30790,
  some w4640, some w172, some w3438, none, none, none, none, none, none, some w4, none, none,
  some w263, none, none, none, none, none, none, none, some w5, none, none, some w301,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, some w26060, some w3968, none, none, some w5547, some w350,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w26210, none, none, some w6122, some w512, none, none, none, none,
  none, none, none, none, some w622, some w6481, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w27977,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w12458, some w23555,
  none, none, some w3954, some w9134, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w23551, none, none, some w10006, some w1223,
  none, none, none, none, none, none, none, none, some w515, some w3809, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w24407
]
private def group20_pathWords20 : PathTable 10 := ⟨#[
  0, 156120869425, 251665994785, 298910655265, 0, 434906896945, 517986402865, 581608751665, 654752180785,
  728121033265, 0, 0, 0, 298910655250, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298141118995, 0, 0, 517986402835,
  581608751635, 0, 728121033235, 0, 0, 0, 0, 384523972900, 456091208020,
  517902840100, 581525188900, 654748919380, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15675787041, 18633819937, 0, 0, 32368927521, 36345324321,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 18683949587, 0, 0,
  31852937747, 36950065683, 0, 0, 0, 0, 0, 0, 0,
  0, 31769375012, 36866502948, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36866502951, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 982869793, 1167746849, 0, 0, 1985585953,
  2304156449, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1167618579, 0,
  0, 2023047699, 2271560211, 0, 0, 0, 0, 0, 0,
  0, 0, 2023371044, 2271883556, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2304156455
]⟩

private def group20_seed20 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20104877261335, group20_pathWords20, 2, [0, 2, 3, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 16
  validPaths := (show group20_pathWords20.checked 20104877261335 = true from checked_of_cells (cells := group20_pathCells20) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group20_pathCells21 : List (Option (WordWitness 10)) := [
  none, some w2904, some w19353, some w1776, none, none, some w390, some w3875, none, some w11, none, none,
  none, some w1775, none, none, none, none, none, none, none, none, none, none,
  none, none, some w205, some w3194, none, some w0, none, none, none, none, some w2995, none,
  none, none, none, some w32709, none, none, none, none, none, some w2998, none, some w3088,
  none, none, none, none, none, none, none, none, none, some w31322, none, some w91,
  none, none, none, none, none, none, none, some w2916, none, none, none, none,
  none, none, none, none, none, none, some w2923, some w32710, none, none, none, none,
  none, none, none, none, none, some w2927, none, none, none, none, none, none,
  none, none, none, none, none, some w25783, some w25999, some w26212, some w2441, some w1233, some w749, some w18640,
  some w79, some w29557, none, none, some w18051, some w26211, some w2594, none, none, none, none, some w29556,
  none, none, none, none, none, some w368, some w6122, some w512, some w16, some w92, none, none,
  none, none, some w26575, some w3392, none, some w2812, none, some w2901, none, none, none, none,
  none, some w6911, none, some w18766, some w5039, some w189, none, none, none, none, none, none,
  some w27068, some w27962, some w181, some w523, none, none, none, none, none, none, none, some w5560,
  some w4377, none, none, none, none, none, none, none, none, none, some w6161, some w4179,
  none, none, none, none, none, none, none, none, none, some w29558, none, none,
  none, none, none, none, none, none, none, none, none, none, some w23422, none,
  none, none, some w24075, some w4543, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w10006, some w1223,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w24392
]
private def group20_pathWords21 : PathTable 10 := ⟨#[
  0, 156072773425, 238532580385, 298141119265, 0, 0, 517986402865, 581608751665, 0,
  728121033265, 0, 0, 0, 298141119250, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 517986402835,
  581608751635, 0, 728121033235, 0, 0, 0, 0, 372211396900, 0,
  0, 0, 0, 714466603300, 0, 0, 0, 0, 0,
  457824211525, 0, 591203078725, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 580645050790, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591201050935, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 663123792760, 714895148440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 714376034185,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9757681457, 14875710497, 18683949857, 23263212321, 27792851505, 32374150177, 36350546977,
  40926265905, 44654162721, 0, 0, 14908286274, 18683949842, 23263212306, 0, 0,
  0, 0, 44654162706, 0, 0, 0, 0, 0, 27792851475,
  31852937747, 36950065683, 40926265875, 45507564579, 0, 0, 0, 0, 24065290532,
  27271835940, 0, 36866306340, 0, 45456240932, 0, 0, 0, 0,
  0, 28614013509, 0, 36950192709, 41447264837, 45507351109, 0, 0, 0,
  0, 0, 0, 30889236902, 36863873910, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36950065719, 41445237047, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41445237624, 44648502136,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44680946777, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 931746849, 0, 0, 0, 1990808609,
  2304144161, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2023047699, 2271560211, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2303992119
]⟩

private def group20_seed21 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19829999419927, group20_pathWords21, 3, [0, 2, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 18
  validPaths := (show group20_pathWords21.checked 19829999419927 = true from checked_of_cells (cells := group20_pathCells21) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group20_pathCells22 : List (Option (WordWitness 10)) := [
  none, some w30076, some w1, some w30246, some w4838, some w84, some w390, some w31541, some w3317, some w11, none, none,
  none, some w30245, none, some w83, none, some w31540, some w3316, none, none, none, none, none,
  some w3423, none, some w205, some w3194, none, some w0, none, none, none, none, some w3866, none,
  some w4640, some w172, none, none, none, none, none, none, none, some w4, none, some w127,
  some w263, none, none, none, none, none, none, none, some w5, some w4409, none, some w3729,
  none, none, none, none, none, none, none, some w31551, none, none, none, none,
  none, none, none, none, none, none, some w31810, some w4864, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w6088, some w6091, some w4771, some w5246, some w4573, some w5547, some w4353,
  some w28377, some w41, none, none, some w17, some w4770, some w5245, some w4997, some w6125, some w5012, some w28376, none,
  none, none, none, none, some w26576, some w368, some w6122, some w512, some w16, some w5592, none, none,
  none, none, some w9224, some w22, some w622, some w6481, some w639, none, none, none, none, none,
  none, some w87, some w21, some w618, some w1240, some w7967, none, none, none, none, none, none,
  some w96, some w23, some w10273, some w7420, none, none, none, none, none, none, none, some w27978,
  some w28393, some w1161, none, none, none, none, none, none, none, none, some w28395, some w37,
  none, none, none, none, none, none, none, none, none, some w5285, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1867, some w427, none, none, none, none, none, none, none, none,
  none, some w17786
]
private def group20_pathWords22 : PathTable 10 := ⟨#[
  0, 156641880625, 251665994785, 307246834465, 372211401265, 434991899425, 517986402865, 589827580705, 654786863905,
  728121033265, 0, 0, 0, 307246834450, 0, 434991899410, 0, 589827580690,
  654786863890, 0, 0, 0, 0, 0, 372211401235, 0, 517986402835,
  581608751635, 0, 728121033235, 0, 0, 0, 0, 384523972900, 0,
  517902840100, 581525188900, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 580929169750, 0, 700386347350, 0, 0, 0,
  0, 0, 0, 0, 589864047175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 641731732600, 700386338200, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9787775537, 15725917217, 19165455137, 24032748321, 27721835297, 32368927521, 36311573281,
  40071766817, 45507564577, 0, 0, 15729124674, 19165455122, 24032748306, 27721835282, 32368927506,
  36311573266, 40071766802, 0, 0, 0, 0, 0, 24065294867, 27792851475,
  31852937747, 36950065683, 40926265875, 45456245267, 0, 0, 0, 0, 24032748324,
  27793174820, 31769375012, 36866502948, 40926589220, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36350136901, 40926589509, 43774146709, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40923960230, 43793221974, 0, 0,
  0, 0, 0, 0, 0, 36866503239, 40108233287, 43774138759, 0,
  0, 0, 0, 0, 0, 0, 0, 40108237944, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774146137, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586911864,
  2737067640, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737075801
]⟩

private def group20_seed22 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20104877457943, group20_pathWords22, 3, [7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group20_pathWords22.checked 20104877457943 = true from checked_of_cells (cells := group20_pathCells22) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group20_pathCells23 : List (Option (WordWitness 10)) := [
  none, some w3694, some w1, some w3179, none, some w4193, some w390, some w3875, some w31801, some w11, none, none,
  none, some w3178, none, none, none, none, none, none, none, none, none, some w30226,
  none, none, some w205, some w3194, none, some w0, none, none, none, none, some w3866, some w4192,
  some w4640, some w172, some w62, none, none, none, none, none, none, some w4, none, none,
  some w263, none, none, none, none, none, none, none, some w5, none, none, some w301,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, some w4983, some w26213, none, none, some w5547, some w350,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w3144, none, none, some w6122, some w512, none, none, none, none,
  none, none, none, none, some w622, some w6481, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w115,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w23445, some w7251,
  none, none, some w3954, some w9134, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w5764, none, none, some w10006, some w1223,
  none, none, none, none, none, none, none, none, some w515, some w3809, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w14617
]
private def group20_pathWords23 : PathTable 10 := ⟨#[
  0, 156120869425, 251665994785, 298910655265, 0, 444567231025, 517986402865, 581608751665, 641066297905,
  728121033265, 0, 0, 0, 298910655250, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298943218195, 0, 0, 517986402835,
  581608751635, 0, 728121033235, 0, 0, 0, 0, 384523972900, 444563958100,
  517902840100, 581525188900, 662249698900, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15725918241, 18683951137, 0, 0, 32368927521, 36345324321,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 18633818643, 0, 0,
  31852937747, 36950065683, 0, 0, 0, 0, 0, 0, 0,
  0, 31769375012, 36866502948, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 979736609, 1164613665, 0, 0, 1985585953,
  2304156449, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1164411411, 0,
  0, 2023047699, 2271560211, 0, 0, 0, 0, 0, 0,
  0, 0, 2023371044, 2271883556, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2184877415
]⟩

private def group20_seed23 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20104881390103, group20_pathWords23, 2, [0, 2, 3, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 16
  validPaths := (show group20_pathWords23.checked 20104881390103 = true from checked_of_cells (cells := group20_pathCells23) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group20_pathCells24 : List (Option (WordWitness 10)) := [
  none, some w30072, some w30157, some w30228, none, none, some w390, some w3875, none, some w11, none, none,
  none, some w30227, none, none, none, none, none, none, none, none, none, none,
  none, none, some w205, some w3194, none, some w0, none, none, none, none, some w30484, none,
  none, none, none, some w2056, none, none, none, none, none, none, some w3709, none,
  some w3443, none, none, none, none, none, none, none, some w31018, none, none, some w2231,
  none, none, none, none, none, none, none, some w31247, some w3570, some w53, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w32711, none, none, none, none, none, none,
  none, none, none, none, none, some w4132, some w4765, some w2969, some w26578, some w1233, some w749, some w18640,
  some w79, some w2302, none, none, some w26015, some w2968, some w26577, none, none, none, none, some w2397,
  none, none, none, none, none, some w368, some w6122, some w512, some w16, some w92, none, none,
  none, none, some w4332, none, some w3532, none, some w3285, some w29554, none, none, none, none,
  none, some w4578, some w27276, none, some w5573, some w4384, none, none, none, none, none, none,
  some w27304, some w27537, some w4172, some w192, none, none, none, none, none, none, none, some w27545,
  some w170, some w619, none, none, none, none, none, none, none, none, some w4378, none,
  none, none, none, none, none, none, none, none, none, some w29566, none, none,
  none, none, none, none, none, none, none, none, none, none, some w8378, none,
  none, none, some w14584, some w7798, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w10006, some w1223,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w7265
]
private def group20_pathWords24 : PathTable 10 := ⟨#[
  0, 156122904625, 242508977185, 298943218465, 0, 0, 517986402865, 581608751665, 0,
  728121033265, 0, 0, 0, 298943218450, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 517986402835,
  581608751635, 0, 728121033235, 0, 0, 0, 0, 385044984100, 0,
  0, 0, 0, 727300190500, 0, 0, 0, 0, 0,
  0, 509650080325, 0, 663161606725, 0, 0, 0, 0, 0,
  0, 0, 516220541350, 0, 0, 727260936310, 0, 0, 0,
  0, 0, 0, 0, 562947267175, 663123792775, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 714981057625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754548273, 15194280993, 18633818913, 24065311521, 27792851505, 32374150177, 36350546977,
  40926265905, 45456261921, 0, 0, 15156811074, 18633818898, 24065311506, 0, 0,
  0, 0, 45456261906, 0, 0, 0, 0, 0, 27792851475,
  31852937747, 36950065683, 40926265875, 45507564579, 0, 0, 0, 0, 23263195428,
  0, 31769243940, 0, 40105423140, 44654145828, 0, 0, 0, 0,
  0, 28613743173, 31853130309, 0, 41447600709, 44686316101, 0, 0, 0,
  0, 0, 0, 32264968614, 35184204198, 40066168950, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 35203160679, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 41445237048, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44686320729, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 947278881, 0, 0, 0, 1985577761,
  2309379105, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2023047699, 2271560211, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2199012711
]⟩

private def group20_seed24 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19830007677463, group20_pathWords24, 3, [0, 2, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 18
  validPaths := (show group20_pathWords24.checked 19830007677463 = true from checked_of_cells (cells := group20_pathCells24) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group20_pathCells25 : List (Option (WordWitness 10)) := [
  none, some w3694, some w1, some w3179, some w30486, some w2554, some w132, some w3875, some w31805, some w11, none, none,
  none, some w3178, none, some w2553, some w131, none, some w31804, none, none, none, none, none,
  some w30485, none, some w205, some w3194, none, some w0, none, none, none, none, some w3866, none,
  some w4640, some w172, none, none, none, none, none, none, none, some w4, some w30988, none,
  some w263, none, none, none, none, none, none, none, some w5, none, none, some w301,
  none, none, none, none, none, none, none, some w6, some w31811, some w4207, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w3325, none, none, none, none, none, none,
  none, none, none, none, none, some w25805, some w26059, some w26274, some w4330, some w245, some w3982, some w350,
  some w4000, some w41, none, none, some w17, some w26273, some w4565, some w258, some w3981, some w360, some w4173, none,
  none, none, none, none, some w4333, some w368, some w6122, some w512, some w16, some w29555, none, none,
  none, none, some w9224, some w22, some w622, some w6481, some w639, none, none, none, none, none,
  none, some w87, some w21, some w618, some w1240, some w734, none, none, none, none, none, none,
  some w96, some w23, some w882, some w6170, none, none, none, none, none, none, none, some w115,
  some w35, some w6517, none, none, none, none, none, none, none, none, some w28394, some w37,
  none, none, none, none, none, none, none, none, none, some w6959, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w24097, none, none, some w7285, none, none, none, none,
  none, none, none, none, none, some w351
]
private def group20_pathWords25 : PathTable 10 := ⟨#[
  0, 156120869425, 251665994785, 298910655265, 385044988465, 444602098465, 508224447265, 581608751665, 641165861665,
  728121033265, 0, 0, 0, 298910655250, 0, 444602098450, 508224447250, 0,
  641165861650, 0, 0, 0, 0, 0, 385044988435, 0, 517986402835,
  581608751635, 0, 728121033235, 0, 0, 0, 0, 384523972900, 0,
  517902840100, 581525188900, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 509542025365, 0, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 641731732615, 700386415975, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386408025,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9807686193, 15675786273, 19484025633, 22690571041, 27188110113, 32285041441, 36345324321,
  40874976033, 45507564577, 0, 0, 15729124674, 19484025618, 22690571026, 27188110098, 32285041426,
  36345324306, 40874976018, 0, 0, 0, 0, 0, 23263199763, 27792851475,
  31852937747, 36950065683, 40926265875, 44654150163, 0, 0, 0, 0, 24032748324,
  27793174820, 31769375012, 36866502948, 40926589220, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36350136901, 40926589509, 43774150501, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390590070, 43774150998, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43793290599, 0,
  0, 0, 0, 0, 0, 0, 0, 40108233288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793282649, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2017596326, 0, 0, 2737080662, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2735883623
]⟩

private def group20_seed25 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20104893973015, group20_pathWords25, 3, [5, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group20_pathWords25.checked 20104893973015 = true from checked_of_cells (cells := group20_pathCells25) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group20_pathCells26 : List (Option (WordWitness 10)) := [
  none, some w3694, some w1, some w3179, none, none, some w390, some w3875, none, some w11, none, none,
  none, some w3178, none, none, none, none, none, none, none, none, none, none,
  none, none, some w205, some w3194, none, some w0, none, none, none, none, some w3866, none,
  some w4640, some w172, none, none, none, none, none, none, none, some w4, some w198, none,
  some w263, none, none, none, none, none, none, none, some w5, none, none, some w301,
  none, none, none, none, none, none, none, some w6, some w247, some w3728, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w25781, some w489, some w26206, some w5246, some w1233, some w5547, some w350,
  some w79, some w41, none, none, some w17, some w26205, some w5245, none, some w6125, some w360, none, none,
  none, none, none, none, none, some w368, some w5254, some w512, some w16, some w392, none, none,
  none, none, some w26561, some w22, some w622, some w6481, some w639, none, none, none, none, none,
  none, some w671, some w5258, some w618, some w5842, none, none, none, none, none, none, none,
  some w96, some w23, none, some w1377, none, none, none, none, none, none, none, some w115,
  some w35, some w8605, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w3954, none, none, some w1918, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w351
]
private def group20_pathWords26 : PathTable 10 := ⟨#[
  0, 156120869425, 251665994785, 298910655265, 0, 0, 517986402865, 581608751665, 0,
  728121033265, 0, 0, 0, 298910655250, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 517986402835,
  581608751635, 0, 728121033235, 0, 0, 0, 0, 384523972900, 0,
  517902840100, 581525188900, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 700386220135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9757551153, 15729054753, 18681864993, 24032748321, 27792851505, 32368927521, 36345324321,
  40926265905, 45507564577, 0, 0, 15729124674, 18681864978, 24032748306, 0, 32368927506,
  36345324306, 0, 0, 0, 0, 0, 0, 0, 27792851475,
  31819383315, 36950065683, 40926265875, 45506445843, 0, 0, 0, 0, 24031932708,
  27793174820, 31769375012, 36866502948, 40926589220, 0, 0, 0, 0, 0,
  0, 28078969413, 32323605061, 36350136901, 40913539653, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 43793094774, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43793094759, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1985585953,
  0, 0, 2844152865, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2735883623
]⟩

private def group20_seed26 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20104944304663, group20_pathWords26, 3, [0, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group20_pathWords26.checked 20104944304663 = true from checked_of_cells (cells := group20_pathCells26) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group20_pathCells27 : List (Option (WordWitness 10)) := [
  none, some w3694, some w1, some w3179, some w3302, none, some w390, some w3875, none, some w11, none, none,
  none, some w3178, none, none, none, none, none, none, none, none, none, none,
  none, none, some w205, some w3194, none, some w0, none, none, none, none, some w3866, none,
  some w4640, some w172, none, some w135, none, none, none, none, none, some w4, none, none,
  some w263, none, none, none, none, none, none, none, some w5, none, none, some w301,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w291, some w5246, some w1233, some w5547, some w350,
  some w79, some w41, none, none, some w17, some w7309, some w5245, none, some w6125, some w360, none, none,
  none, none, none, some w134, some w6894, some w368, some w6122, some w512, some w16, some w92, none, none,
  none, none, some w9224, some w22, some w622, some w6481, some w639, some w474, none, none, none, none,
  none, some w87, some w21, some w618, some w1240, some w588, none, none, none, none, none, none,
  some w96, some w23, none, some w1377, none, none, none, none, none, none, none, some w115,
  some w35, some w1161, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w515, some w3809, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w17539
]
private def group20_pathWords27 : PathTable 10 := ⟨#[
  0, 156120869425, 251665994785, 298910655265, 361473993265, 0, 517986402865, 581608751665, 0,
  728121033265, 0, 0, 0, 298910655250, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 517986402835,
  581608751635, 0, 728121033235, 0, 0, 0, 0, 384523972900, 0,
  517902840100, 581525188900, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611505, 24032748321, 27792851505, 32368927521, 36345324321,
  40926265905, 45507564577, 0, 0, 15729124674, 18681915954, 24032748306, 0, 32368927506,
  36345324306, 0, 0, 0, 0, 0, 18630611475, 22592124579, 27792851475,
  31852937747, 36950065683, 40926265875, 45507564579, 0, 0, 0, 0, 24032748324,
  27793174820, 31769375012, 36866502948, 40926589220, 43798525524, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36350136901, 40926589509, 43774478181, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 43793094774, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774138759, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2023371044, 2271883556, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2300656231
]⟩

private def group20_seed27 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20105414066711, group20_pathWords27, 3, [3, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 18
  validPaths := (show group20_pathWords27.checked 20105414066711 = true from checked_of_cells (cells := group20_pathCells27) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group20_pathCells28 : List (Option (WordWitness 10)) := [
  none, some w3694, some w1, some w3179, none, none, some w4851, some w31448, none, some w117, none, none,
  none, some w3178, none, none, none, none, none, none, none, none, none, none,
  none, none, some w205, some w3194, none, some w0, none, none, none, none, some w3866, none,
  some w4640, some w172, none, none, none, none, none, none, none, some w4, none, some w4031,
  some w263, some w4040, none, none, none, none, none, none, some w5, none, none, some w301,
  none, none, none, none, none, none, none, some w6, none, some w4211, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w5246, some w1233, some w5547, some w350,
  some w79, some w41, none, none, some w17, some w121, some w5245, none, some w6125, some w360, none, some w456,
  none, none, none, none, none, some w368, some w6122, some w512, some w16, some w92, none, none,
  none, none, some w156, some w22, some w622, some w2336, some w639, some w5864, none, none, none, none,
  none, some w191, some w5544, some w618, some w1240, some w6178, none, none, none, none, none, none,
  some w222, some w23, none, some w1377, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1991, some w427, none, none, none, none, none, none, none, none,
  none, some w6078
]
private def group20_pathWords28 : PathTable 10 := ⟨#[
  0, 156120869425, 251665994785, 298910655265, 0, 0, 517873226785, 581602726945, 0,
  702637560865, 0, 0, 0, 298910655250, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 517986402835,
  581608751635, 0, 728121033235, 0, 0, 0, 0, 384523972900, 0,
  517902840100, 581525188900, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 581608608325, 654825427525, 714987475525, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 714376034695, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 24032748321, 27792851505, 32368927521, 36345324321,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 24032748306, 0, 32368927506,
  36345324306, 0, 43914847554, 0, 0, 0, 0, 0, 27792851475,
  31852937747, 36950065683, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 31769375012, 36345295140, 40926589220, 44686717220, 0, 0, 0, 0,
  0, 27792708165, 31852794437, 36350136901, 40926589509, 44686717509, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 0, 43793094774, 0, 0,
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
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2468632184,
  2737067640, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2790531385
]⟩

private def group20_seed28 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20105950937623, group20_pathWords28, 3, [7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group20_pathWords28.checked 20105950937623 = true from checked_of_cells (cells := group20_pathCells28) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group20_pathCells29 : List (Option (WordWitness 10)) := [
  none, some w3694, some w1, some w3179, some w3553, none, some w3432, some w70, none, some w11, none, none,
  none, some w3178, some w3552, none, some w3431, some w69, none, none, none, none, none, none,
  none, none, some w205, some w3194, none, some w0, none, none, none, none, some w3866, none,
  some w4640, some w172, none, none, none, none, none, none, none, some w4, some w4639, some w31446,
  some w263, some w178, none, none, none, none, none, none, some w5, none, none, some w301,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w2404, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w4980, none, none, some w5246, none, some w5547, some w5274,
  none, none, none, none, none, none, some w5245, none, some w6125, some w5273, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w21, some w618, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w115,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w23335, none, none,
  some w3645, none, some w3954, some w9134, none, none, none, none, none, none, some w23782, none,
  some w9121, some w24406, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w2066, some w631, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w14649
]
private def group20_pathWords29 : PathTable 10 := ⟨#[
  0, 156120869425, 251665994785, 298910655265, 363335164705, 0, 517884781345, 581519909665, 0,
  728121033265, 0, 0, 0, 298910655250, 363335164690, 0, 517884781330, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 517986402835,
  581608751635, 0, 728121033235, 0, 0, 0, 0, 384523972900, 0,
  517902840100, 581525188900, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517881281125, 581602190485, 654825427525, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386465400, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9823545905, 0, 0, 24032748321, 0, 32368927521, 36848444193,
  0, 0, 0, 0, 0, 0, 24032748306, 0, 32368927506,
  36848444178, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 32373936709, 36350136901, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 613771825, 0, 0, 1450742817, 0, 1985585953,
  2304156449, 0, 0, 0, 0, 0, 0, 1502046770, 0,
  1985585938, 2304156434, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 1990398533, 2309165637, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2302818919
]⟩

private def group20_seed29 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20107024679447, group20_pathWords29, 2, [0, 1, 4, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 16
  validPaths := (show group20_pathWords29.checked 20107024679447 = true from checked_of_cells (cells := group20_pathCells29) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group20_pathCells30 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, none, some w390, none, none, some w11, none, none,
  some w26, some w2, some w285, none, some w977, none, none, some w50, none, none, none, none,
  none, none, some w205, none, none, some w0, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, some w7462, some w846,
  some w834, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w1017, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w14, some w1249, some w749, some w1523,
  some w79, some w41, none, none, some w17, some w51, some w15, some w1035, some w1445, some w2341, some w124, some w88,
  none, none, none, none, none, none, some w297, some w512, some w16, some w93, none, none,
  none, none, some w201, some w82, some w9271, some w1272, some w1315, none, none, none, none, none,
  none, some w239, some w1402, some w1422, some w3546, none, none, none, none, none, none, none,
  some w232, some w90, none, none, none, none, none, none, none, none, none, some w268,
  some w113, some w3548, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w14604, none, none, some w3649, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w936
]
private def group20_pathWords30 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 0, 517986402865, 0, 0,
  728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 0, 517986402610, 0,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 517923348805, 581592883525, 654825431365, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700637866375, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211909921, 27793175105, 32374150177, 36950065713,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27793174850, 32374150162,
  36950065458, 40926265650, 45507564562, 0, 0, 0, 0, 0, 0,
  32369885715, 36950065683, 40926265875, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 32370209300, 36349555220, 40926589460, 0, 0, 0, 0, 0,
  0, 27793174853, 31837069637, 36350140741, 40926589253, 0, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 43776305543, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2023138066, 0, 0, 2841985330, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2736866663
]⟩

private def group20_seed30 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20109172163103, group20_pathWords30, 3, [1, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group20_pathWords30.checked 20109172163103 = true from checked_of_cells (cells := group20_pathCells30) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group20_pathCells31 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, none, some w713, none, none, some w13, none, none,
  none, some w2, none, none, some w712, none, none, some w12, none, none, none, none,
  none, none, some w205, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w3871, some w68,
  some w263, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w139, some w14, some w448, some w902, some w1287,
  some w80, some w41, none, none, some w17, some w51, some w15, none, some w917, some w1314, some w85, some w204,
  none, none, none, none, none, none, some w297, some w512, some w16, some w92, none, none,
  none, none, some w73, some w22, some w6471, some w503, some w639, none, none, none, none, none,
  none, some w87, some w532, some w618, some w1240, none, none, none, none, none, none, none,
  some w96, some w23, none, none, none, none, none, none, none, none, none, some w115,
  some w35, some w1747, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w2066, some w631, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w3958
]
private def group20_pathWords31 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 0, 517986403105, 0, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 517986403090, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517923344965, 581592879685, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 23211909921, 27793175585, 32369885985, 36950065953,
  40926266145, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 32369885970,
  36950065938, 40926266130, 45507564594, 0, 0, 0, 0, 0, 0,
  32369885715, 36950065683, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32370209060, 36349554980, 40926589220, 0, 0, 0, 0, 0,
  0, 27793175109, 31837065797, 36350136901, 40926589509, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43793082759, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 1990398533, 2309165637, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309178727
]⟩

private def group20_seed31 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20109172163127, group20_pathWords31, 3, [4, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group20_pathWords31.checked 20109172163127 = true from checked_of_cells (cells := group20_pathCells31) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group20_pathCells32 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w529, some w31117, some w5338, some w6571, none, none, none,
  some w26, some w2, none, some w600, some w977, some w6205, some w8062, some w50, none, none, none, some w476,
  none, none, some w1038, none, none, some w56, none, none, none, none, some w27, some w109,
  some w7464, some w1039, some w1801, some w580, none, none, none, none, none, some w31, some w7462, some w846,
  some w834, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w1017, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w51, none, none, some w1445, none, none, some w88,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w9271, none, none, some w920, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w3855, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w2109, none, none,
  some w14604, none, none, some w3649, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w5488, none, none, some w7827,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w936
]
private def group20_pathWords32 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 444690801985, 517923349825, 581592884545, 654825432385,
  0, 0, 0, 251665994770, 298089816850, 0, 444690797650, 517986402610, 581592880210,
  654825428050, 728121033010, 0, 0, 0, 279800416675, 0, 0, 517986402595,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690797140,
  517986394900, 581592879700, 654825427540, 728121025300, 0, 0, 0, 0, 0,
  444690800965, 517923348805, 581592883525, 654825431365, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700637866375, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 18630613554, 0, 0, 32374150162,
  0, 0, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 32370209300, 0, 0, 45507564052, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 43774208391, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1164550930, 0, 0,
  2023138066, 0, 0, 2841985330, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1989816852, 0, 0, 2841977620, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2736866663
]⟩

private def group20_seed32 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20109172163215, group20_pathWords32, 2, [1, 3, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 16
  validPaths := (show group20_pathWords32.checked 20109172163215 = true from checked_of_cells (cells := group20_pathCells32) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group20_pathCells33 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w390, none, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, some w205, none, none, some w0, none, none, none, none, some w7, some w109,
  some w31114, some w1039, some w1801, none, none, none, none, none, none, some w4, some w3871, some w68,
  some w263, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w139, some w14, none, some w749, some w1523,
  some w79, some w41, none, none, some w17, some w51, some w15, none, none, none, none, none,
  none, none, none, some w522, none, none, some w297, some w512, some w16, some w176, none, none,
  none, none, some w73, some w22, some w6471, some w503, some w639, none, none, none, none, none,
  none, some w146, some w27375, some w1819, some w2215, none, none, none, none, none, none, none,
  some w159, some w23, none, none, none, none, none, none, none, none, none, some w200,
  some w35, some w3855, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w2586, none, some w2428, some w3809, none, none,
  none, none, none, none, none, none, some w11106, some w17523, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w7271
]
private def group20_pathWords33 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 517986402865, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  517923344980, 581592879700, 654825427540, 0, 0, 0, 0, 0, 0,
  444690797125, 517923344965, 581592879685, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630613553, 23211909921, 0, 32374150177, 36950065713,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  0, 0, 0, 0, 0, 0, 17807411619, 0, 0,
  32369885715, 36950065683, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32370209060, 36349554980, 40926589220, 0, 0, 0, 0, 0,
  0, 27793174821, 32370209061, 36349554981, 40926589221, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 43774208391, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1452945700, 0, 1989816612, 2271883556, 0, 0, 0, 0, 0,
  0, 0, 0, 1989816613, 2271883557, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309170535
]⟩

private def group20_seed33 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20109172163223, group20_pathWords33, 3, [3, 4, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group20_pathWords33.checked 20109172163223 = true from checked_of_cells (cells := group20_pathCells33) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group20_pathCells34 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, some w31118, some w990, some w2224, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, some w205, none, none, some w0, none, none, none, none, some w7, none,
  some w1985, none, none, some w67, none, none, none, none, none, some w4, some w3871, some w68,
  some w263, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w139, some w14, none, some w2293, some w4356,
  some w79, some w141, none, none, some w17, some w51, some w15, some w373, some w2292, some w2756, some w5844, some w142,
  none, none, none, none, none, none, some w297, some w512, some w16, some w92, none, none,
  none, none, some w73, some w22, some w1792, some w3407, some w162, some w365, none, none, none, none,
  none, some w87, some w532, some w618, some w1240, none, none, none, none, none, none, none,
  some w96, some w23, none, none, none, none, none, none, none, none, none, some w115,
  some w35, some w1747, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w955,
  none, none, some w4313, none, none, some w4129, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w2428, none, none, some w2590,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w351
]
private def group20_pathWords34 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 517923361825, 581592896545, 654825444385,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517986398500, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 517923344965, 581592879685, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 23211909921, 0, 32374149921, 36350153761,
  40926265905, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27793175874, 32374149906,
  36349556034, 40926590274, 45507564306, 0, 0, 0, 0, 0, 0,
  32369885715, 36950065683, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32369881380, 36950061348, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793175109, 31837065797, 36350136901, 40926589509, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43793082759, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164550945, 0, 0, 2023117601,
  0, 0, 2841985585, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1989816612, 0, 0, 2841981220, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2735883623
]⟩

private def group20_seed34 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20109172163351, group20_pathWords34, 3, [0, 3, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group20_pathWords34.checked 20109172163351 = true from checked_of_cells (cells := group20_pathCells34) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group20_pathCells35 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, some w634, none, none, none, none, none,
  some w26, some w2, some w698, none, some w977, none, none, some w50, none, none, none, none,
  some w609, none, some w1038, none, none, some w56, none, none, none, none, some w27, none,
  some w72, none, none, none, none, none, none, none, none, some w31, some w7462, some w846,
  some w834, some w800, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w1017, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w14, none, none, some w1067,
  none, none, none, none, none, some w51, some w15, none, some w1445, some w2341, some w124, some w88,
  none, none, none, some w1173, none, none, some w1446, some w1946, some w123, some w93, none, none,
  none, none, some w201, some w82, some w9271, some w1272, some w1315, some w1451, none, none, none, none,
  none, some w239, some w1402, some w1422, some w1288, some w1359, none, none, none, none, none, none,
  some w232, some w90, none, none, none, none, none, none, none, none, none, some w268,
  some w113, some w3548, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w6397, some w1686, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1230
]
private def group20_pathWords35 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 517983069505, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 361107130210, 0, 517986402610, 0,
  0, 728121033010, 0, 0, 0, 0, 361086028195, 0, 517986402595,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517982987860, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 517923348805, 581592883525, 654825431365, 728120832325, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700637866375, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211909921, 0, 0, 36946732353,
  0, 0, 0, 0, 0, 18630613554, 23211909906, 0, 32374150162,
  36950065458, 40926265650, 45507564562, 0, 0, 0, 17488644515, 0, 0,
  32374150163, 36950065443, 40926265635, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 32370209300, 36349555220, 40926589460, 45507552020, 0, 0, 0, 0,
  0, 27793174853, 31837069637, 36350140741, 40926064965, 45507551557, 0, 0, 0,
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
  0, 0, 0, 1990402373, 2309169477, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309165671
]⟩

private def group20_seed35 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20109172165135, group20_pathWords35, 3, [4, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group20_pathWords35.checked 20109172165135 = true from checked_of_cells (cells := group20_pathCells35) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group20_pathCells36 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, some w390, none, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, some w205, none, none, some w0, none, none, none, none, some w7, none,
  some w72, none, none, none, none, none, none, none, none, some w4, some w3871, some w68,
  some w263, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1310, some w14, none, some w749, some w1523,
  some w79, some w41, none, none, some w17, some w51, some w15, none, none, none, none, none,
  none, none, none, none, some w319, none, some w297, some w512, some w16, some w92, none, none,
  none, none, some w73, some w22, some w6471, some w503, some w639, none, none, none, none, none,
  none, some w87, some w532, some w618, some w1240, none, none, none, none, none, none, none,
  some w96, some w23, none, none, none, none, none, none, none, none, none, some w115,
  some w35, some w1747, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w955,
  some w17295, none, some w9127, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w2586, none, some w2428, none, none, none,
  none, none, none, none, none, none, some w2066
]
private def group20_pathWords36 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 517986402865, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517923344965, 581592879685, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 17825307185, 23211909921, 0, 32374150177, 36950065713,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 22588918179, 0,
  32369885715, 36950065683, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32370209060, 36349554980, 40926589220, 0, 0, 0, 0, 0,
  0, 27793175109, 31837065797, 36350136901, 40926589509, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43793082759, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164550945, 1411815985, 0, 2023138081,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1452945700, 0, 1989816612, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 1990398533
]⟩

private def group20_seed36 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20109172165143, group20_pathWords36, 3, [0, 3, 4, 6]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group20_pathWords36.checked 20109172165143 = true from checked_of_cells (cells := group20_pathCells36) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group20_pathCells37 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w30298, some w182, some w390, some w2911, some w3880, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w2155,
  none, none, some w205, none, none, some w0, none, none, none, none, some w7, none,
  none, some w97, some w3438, some w2007, none, none, none, none, none, some w4, some w3871, some w68,
  some w263, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3968, some w14, none, none, some w1523,
  some w79, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w73, none, none, some w503, some w639, none, none, none, none, none,
  none, none, none, some w618, some w1240, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w140, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w955,
  some w8389, none, none, some w1296, some w1759, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w2586, none, none, some w3809, some w4123, none,
  none, none, none, none, none, none, none, some w631, some w14679, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w24620
]
private def group20_pathWords37 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361440569905, 434906896945, 517986402865, 580430240305, 654752180785,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298141118995, 0, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 654748919380, 700389561940, 0, 0, 0, 0, 0,
  444690797125, 517923344965, 581592879685, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18633819937, 23211909921, 0, 0, 36950065713,
  40926265905, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211909924,
  0, 0, 36349554980, 40926589220, 0, 0, 0, 0, 0,
  0, 0, 0, 36350136901, 40926589509, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164550945, 1453950753, 0, 0,
  2271847201, 2557911841, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1452945700, 0, 0, 2271883556, 2557911844, 0, 0, 0, 0,
  0, 0, 0, 0, 2309165637, 2527269445, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2527269496
]⟩

private def group20_seed37 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20109172228631, group20_pathWords37, 2, [0, 3, 4, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 16
  validPaths := (show group20_pathWords37.checked 20109172228631 = true from checked_of_cells (cells := group20_pathCells37) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group20_pathCells38 : List (Option (WordWitness 10)) := [
  none, some w2904, some w1, some w1776, none, none, some w390, some w107, some w4859, some w1802, none, none,
  none, some w1775, none, none, none, none, none, none, none, none, none, none,
  none, none, some w205, none, none, some w0, none, none, none, none, some w2995, none,
  none, none, none, none, none, none, none, none, none, some w2998, some w3871, some w3088,
  some w263, some w32725, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w2916, none, some w157, none, none,
  none, none, none, none, none, none, some w2923, some w1533, none, none, none, none,
  none, none, none, none, none, some w2927, none, none, none, none, none, none,
  none, none, none, none, none, some w3268, some w3385, some w2208, some w2441, none, some w5001, some w6926,
  some w418, some w41, none, none, some w17, some w2246, some w2594, none, none, some w246, some w6939, some w6176,
  none, none, none, none, none, none, some w297, some w512, some w16, some w92, none, none,
  none, none, some w3527, some w4579, some w6471, some w4798, some w639, some w29586, none, none, none, none,
  none, some w3832, some w532, some w3668, some w5039, some w3174, none, none, none, none, none, none,
  some w96, some w23, some w181, some w523, none, none, none, none, none, none, none, some w2981,
  some w4377, some w2992, none, none, none, none, none, none, none, none, some w3542, some w4179,
  none, none, none, none, none, none, none, none, none, some w6963, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w17626, some w14790, none, none, none, none, none, none, none, none,
  none, some w2530
]
private def group20_pathWords38 : PathTable 10 := ⟨#[
  0, 156072773425, 251665994785, 298141119265, 0, 0, 517986402865, 591152960545, 654775309345,
  702102787105, 0, 0, 0, 298141119250, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 372211396900, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  457824211525, 517923344965, 591203078725, 654825427525, 715522249285, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591201050935, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 663123792760, 727548302200, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 714376034185,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754478385, 14908019745, 18632700705, 23263212321, 0, 31047701537, 36300018721,
  41397146657, 45507564577, 0, 0, 15729124674, 18632700690, 23263212306, 0, 0,
  36947060034, 40923456834, 43881424194, 0, 0, 0, 0, 0, 0,
  32369885715, 36950065683, 40926265875, 45507564579, 0, 0, 0, 0, 23245304100,
  28614013220, 32370209060, 36950192420, 40926589220, 44720140580, 0, 0, 0, 0,
  0, 28327481925, 31837065797, 36883862085, 41447264837, 45473796677, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36881834295, 41445237047, 45471768887, 0,
  0, 0, 0, 0, 0, 0, 0, 40353534840, 44648502136,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44648511369, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2522096504,
  2790531960, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735883625
]⟩

private def group20_seed38 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20109172294167, group20_pathWords38, 3, [7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group20_pathWords38.checked 20109172294167 = true from checked_of_cells (cells := group20_pathCells38) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group20_pathCells39 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w30340, some w84, some w390, some w666, some w3317, some w11, none, none,
  none, some w2, some w30339, some w83, none, some w665, some w3316, none, none, none, none, none,
  some w3423, none, some w205, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w3871, some w68,
  some w263, some w1544, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w25796, none, none, some w3526, none, none, none,
  some w79, none, none, none, none, none, some w3525, none, none, none, some w7941, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1240, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w2798, none, none,
  some w11064, none, none, none, some w1759, none, none, none, none, none, some w9978, none,
  none, none, some w2870, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w14679
]
private def group20_pathWords39 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362800390945, 434991899425, 517986402865, 580985135905, 654786863905,
  728121033265, 0, 0, 0, 298089816850, 362800390930, 434991899410, 0, 580985135890,
  654786863890, 0, 0, 0, 0, 0, 372211401235, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517923344965, 581592879685, 654825427525, 700386347365, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9790122545, 0, 0, 22672941857, 0, 0, 0,
  40926265905, 0, 0, 0, 0, 0, 22672941842, 0, 0,
  0, 40924178994, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 40926589509, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609655345, 0, 0, 1417061153, 0, 0,
  0, 2557911841, 0, 0, 0, 0, 0, 1417061138, 0,
  0, 0, 2557911826, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2527269445
]⟩

private def group20_seed39 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20109172425239, group20_pathWords39, 2, [0, 1, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 16
  validPaths := (show group20_pathWords39.checked 20109172425239 = true from checked_of_cells (cells := group20_pathCells39) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group20_pathCells40 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1604, none, some w390, none, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, some w205, none, none, some w0, none, none, none, none, some w7, none,
  some w1607, none, some w62, none, none, none, none, none, none, some w4, some w3871, some w68,
  some w263, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w7849, some w14, some w483, some w749, some w1523,
  some w79, some w41, none, none, some w17, some w51, some w15, none, none, none, none, none,
  none, none, none, some w3144, some w3970, none, some w297, some w512, some w16, some w92, none, none,
  none, none, some w73, some w22, some w6471, some w503, some w639, some w326, none, none, none, none,
  none, some w87, some w532, some w618, some w1240, none, none, none, none, none, none, none,
  some w96, some w23, none, none, none, none, none, none, none, none, none, some w115,
  some w35, some w1747, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w955,
  some w23756, none, some w9127, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w2586, none, some w2428, none, none, none,
  none, none, none, none, none, none, some w2066
]
private def group20_pathWords40 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361456114225, 0, 517986402865, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  515953563220, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690797125, 517923344965, 581592879685, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18633818673, 23211909921, 27181750833, 32374150177, 36950065713,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  0, 0, 0, 0, 0, 0, 18633818643, 22591007139, 0,
  32369885715, 36950065683, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32370209060, 36349554980, 40926589220, 43774408276, 0, 0, 0, 0,
  0, 27793175109, 31837065797, 36350136901, 40926589509, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43793082759, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164550945, 1453949489, 0, 2023138081,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1452945700, 0, 1989816612, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 1990398533
]⟩

private def group20_seed40 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20109176357399, group20_pathWords40, 3, [0, 3, 4, 6]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group20_pathWords40.checked 20109176357399 = true from checked_of_cells (cells := group20_pathCells40) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group20_pathCells41 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w646, none, some w38, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, some w205, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w3709, some w68,
  some w3443, some w194, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w3570, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w4132, some w4765, some w2969, some w14, none, some w4787, some w2809,
  some w5841, some w283, none, none, some w17, some w2968, some w15, none, some w4152, none, some w267, none,
  none, none, none, none, none, none, some w297, some w512, some w16, some w92, none, none,
  none, none, some w4332, some w22, some w4786, some w503, some w4616, some w2902, none, none, none, none,
  none, some w4578, some w2497, some w618, some w2503, some w4384, none, none, none, none, none, none,
  some w96, some w23, none, some w192, none, none, none, none, none, none, none, some w115,
  some w170, some w619, none, none, none, none, none, none, none, none, some w4378, some w2257,
  none, none, none, none, none, none, none, none, none, some w4180, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w2066, none, none, some w1194, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w351
]
private def group20_pathWords41 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 516379005985, 0, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 509650080325, 581592879685, 663161606725, 727586116165, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 663123792775, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754548273, 15194280993, 18633818913, 23211909921, 0, 32273486881, 35342668833,
  40863421473, 43896951841, 0, 0, 15729124674, 18633818898, 23211909906, 0, 32273687874,
  0, 41398265154, 0, 0, 0, 0, 0, 0, 0,
  32369885715, 36950065683, 40926265875, 45507564579, 0, 0, 0, 0, 23263195428,
  27793174820, 31853130020, 36349554980, 41447600420, 45474132260, 0, 0, 0, 0,
  0, 28613743173, 31834968645, 36350136901, 40391348805, 44686316101, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 41445237048, 45471768888,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44648502153, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 1990398533, 0, 0, 2843939397, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2735883623
]⟩

private def group20_seed41 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20109180551703, group20_pathWords41, 3, [4, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 16
  validPaths := (show group20_pathWords41.checked 20109180551703 = true from checked_of_cells (cells := group20_pathCells41) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group20_pathCells42 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w3302, none, some w390, some w148, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, some w205, none, none, some w0, none, none, none, none, some w7, none,
  some w3189, none, none, some w135, none, none, none, none, none, some w4, some w3871, some w68,
  some w263, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w291, some w14, none, some w749, some w1523,
  some w79, some w41, none, none, some w17, some w51, some w15, none, none, none, none, none,
  none, none, none, some w134, some w6894, none, some w297, some w512, some w16, some w92, none, none,
  none, none, some w73, some w22, some w6471, some w503, some w639, some w474, none, none, none, none,
  none, some w87, some w532, some w618, some w1240, some w588, none, none, none, none, none, none,
  some w96, some w23, none, none, none, none, none, none, none, none, none, some w115,
  some w35, some w1747, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w2586, none, some w2428, none, none, none,
  none, none, none, none, none, none, some w2066
]
private def group20_pathWords42 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361473993265, 0, 517986402865, 581519448625, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517846836820, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 517923344965, 581592879685, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611505, 23211909921, 0, 32374150177, 36950065713,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  0, 0, 0, 0, 0, 0, 18630611475, 22592124579, 0,
  32369885715, 36950065683, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32370209060, 36349554980, 40926589220, 43798525524, 0, 0, 0, 0,
  0, 27793175109, 31837065797, 36350136901, 40926589509, 43774478181, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43793082759, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1452945700, 0, 1989816612, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 1990398533
]⟩

private def group20_seed42 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20109709034007, group20_pathWords42, 3, [3, 4, 6]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group20_pathWords42.checked 20109709034007 = true from checked_of_cells (cells := group20_pathCells42) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group20_pathCells43 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w4851, none, none, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, some w205, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w3871, some w4031,
  some w263, some w4040, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w4211, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, none, some w749, some w7372,
  some w79, some w41, none, none, some w17, some w121, some w15, none, some w8514, none, none, some w456,
  none, none, none, none, none, none, some w297, some w512, some w16, some w92, none, none,
  none, none, some w156, some w22, some w6471, some w6479, some w639, some w5864, none, none, none, none,
  none, some w191, some w5544, some w2337, some w1240, some w6178, none, none, none, none, none, none,
  some w222, some w23, none, none, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w12542, some w631, none, some w25375, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2244, none, some w351, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group20_pathWords43 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 517873226785, 0, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517923344965, 581608608325, 654825427525, 714987475525, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 714376034695, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 0, 32374150177, 36836889633,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 0, 32367076674,
  0, 0, 43914847554, 0, 0, 0, 0, 0, 0,
  32369885715, 36950065683, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 32370209060, 36350538020, 40926589220, 44686717220, 0, 0, 0, 0,
  0, 27792708165, 31852794437, 36349088325, 40926589509, 44686717509, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 1989349957, 2309165637, 0, 2794656325, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2301773159, 0, 2735883623,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group20_seed43 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20110245904919, group20_pathWords43, 3, [4, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group20_pathWords43.checked 20110245904919 = true from checked_of_cells (cells := group20_pathCells43) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group20_pathCells44 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w3553, none, some w3432, some w70, none, some w11, none, none,
  none, some w2, some w3552, none, some w3431, some w69, none, none, none, none, none, none,
  none, none, some w205, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w3871, some w68,
  some w263, some w178, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w4980, none, none, some w14, none, some w320, some w5274,
  none, none, none, none, none, none, some w15, none, some w328, some w5273, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w532, some w618, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w115,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w2798, none, none,
  some w23685, none, some w9127, some w1296, none, none, none, none, none, none, some w23684, none,
  some w14604, some w2243, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w2066, some w631, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w14649
]
private def group20_pathWords44 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 363335164705, 0, 517884781345, 581519909665, 0,
  728121033265, 0, 0, 0, 298089816850, 363335164690, 0, 517884781330, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517923344965, 581592879685, 654825427525, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9823545905, 0, 0, 23211909921, 0, 31764095777, 36848444193,
  0, 0, 0, 0, 0, 0, 23211909906, 0, 31764095762,
  36848444178, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 31837065797, 36350136901, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609655345, 0, 0, 1419158305, 0, 2023138081,
  2271847201, 0, 0, 0, 0, 0, 0, 1419158290, 0,
  2023138066, 2271847186, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 1990398533, 2309165637, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2302818919
]⟩

private def group20_seed44 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20111319646743, group20_pathWords44, 2, [0, 1, 4, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 16
  validPaths := (show group20_pathWords44.checked 20111319646743 = true from checked_of_cells (cells := group20_pathCells44) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group20_pathCells45 : List (Option (WordWitness 10)) := [
  none, some w3694, some w1, some w3179, none, none, some w390, some w3875, none, some w11, none, none,
  none, some w3178, none, none, none, none, none, none, none, none, none, none,
  none, none, some w205, some w3194, none, some w0, none, none, none, none, some w3866, none,
  some w4640, some w172, none, none, none, none, none, none, none, some w4, some w3871, some w68,
  some w263, none, none, none, none, none, none, none, some w5, none, none, some w301,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, some w3571, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w11281, some w5246, some w1233, some w5547, some w350,
  some w79, some w41, none, none, some w17, some w7309, some w5245, none, some w6125, some w360, none, none,
  none, none, none, none, none, some w368, some w297, some w512, some w16, some w92, none, none,
  none, none, some w9224, some w22, some w6471, some w6481, some w639, none, none, none, none, none,
  none, some w87, some w532, some w618, some w1240, none, none, none, none, none, none, none,
  some w96, some w23, none, some w1377, none, none, none, none, none, none, none, some w115,
  some w35, some w6168, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w23548,
  none, none, none, some w9134, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w3809
]
private def group20_pathWords45 : PathTable 10 := ⟨#[
  0, 156120869425, 251665994785, 298910655265, 0, 0, 517986402865, 581608751665, 0,
  728121033265, 0, 0, 0, 298910655250, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 517986402835,
  581608751635, 0, 728121033235, 0, 0, 0, 0, 384523972900, 0,
  517902840100, 581525188900, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517923344965, 581592879685, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386219640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18681915953, 24032748321, 27792851505, 32368927521, 36345324321,
  40926265905, 45507564577, 0, 0, 15729124674, 18681915954, 24032748306, 0, 32368927506,
  36345324306, 0, 0, 0, 0, 0, 0, 0, 27792851475,
  32369885715, 36950065683, 40926265875, 45507564579, 0, 0, 0, 0, 24032748324,
  27793174820, 32370209060, 36866502948, 40926589220, 0, 0, 0, 0, 0,
  0, 27793175109, 31837065797, 36350136901, 40926589509, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 43793094774, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774138727, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1167500065, 0, 0, 0,
  2304156449, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271883556
]⟩

private def group20_seed45 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20113467130391, group20_pathWords45, 3, [0, 3, 7]⟩
  ears := ⟨#[

]⟩
  edges := 18
  validPaths := (show group20_pathWords45.checked 20113467130391 = true from checked_of_cells (cells := group20_pathCells45) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group20_pathCells46 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, none, some w390, some w5339, none, some w11, none, none,
  some w26, some w2, some w285, none, some w977, some w9458, none, some w50, none, none, none, none,
  none, none, some w205, some w3000, none, some w0, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, none, some w6998,
  some w834, none, none, none, none, none, none, none, some w34, some w1058, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w1291, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w14, some w1249, some w749, some w8542,
  some w79, some w41, none, none, some w1740, some w377, some w15, some w1035, some w1445, some w15196, some w124, some w88,
  none, none, none, none, none, none, some w5010, some w362, some w16, some w381, none, none,
  none, none, some w1900, some w82, none, some w13025, some w1315, none, none, none, none, none,
  none, some w2019, some w86, some w1422, some w11471, none, none, none, none, none, none, none,
  some w2121, some w90, none, none, none, none, none, none, none, none, none, some w268,
  some w113, none, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w1647, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w10021, none, some w2436, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1141
]
private def group20_pathWords46 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 0, 517986402865, 582410912305, 0,
  728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 0, 517986402610, 582410912050,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 517986402835,
  582410912275, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 590400921925, 654825431365, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 582407558230, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 700637865880, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23211909921, 27793175105, 32374150177, 36400682017,
  40926265905, 45507564577, 0, 0, 15728006162, 18630681362, 23211909906, 27793174850, 32374150162,
  36400682002, 40926265650, 45507564562, 0, 0, 0, 0, 0, 0,
  32655098387, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212995092,
  27793175060, 0, 36900057620, 40926589460, 0, 0, 0, 0, 0,
  0, 27810537797, 32373940549, 36350140741, 40645108037, 0, 0, 0, 0,
  0, 0, 0, 32651744342, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866617, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2306253586, 0, 2843104274, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2736019064
]⟩

private def group20_seed46 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20117762097695, group20_pathWords46, 3, [1, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group20_pathWords46.checked 20117762097695 = true from checked_of_cells (cells := group20_pathCells46) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group20_pathCells47 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, none, some w713, some w8051, none, some w13, none, none,
  none, some w2, none, none, some w712, some w8050, none, some w12, none, none, none, none,
  none, none, some w205, some w3000, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, some w3715,
  some w263, none, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w14, some w448, some w9281, some w914,
  some w80, some w982, none, none, some w17, some w377, some w15, none, some w9280, some w988, some w85, some w1015,
  none, none, none, none, none, none, some w5010, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, none, some w8548, some w639, none, none, none, none, none,
  none, some w638, some w21, some w618, some w6938, none, none, none, none, none, none, none,
  some w693, some w23, none, none, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w250, none, some w1181, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group20_pathWords47 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 0, 517986403105, 582410912545, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 517986403090, 582410912530,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 517986402835,
  582410912275, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 590400918085, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23211909921, 27793175585, 32655098657, 36899734305,
  40926266145, 45489668897, 0, 0, 15729124674, 18630681362, 23211909906, 0, 32655098642,
  36899734290, 40926266130, 45489668882, 0, 0, 0, 0, 0, 0,
  32655098387, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 0, 36900057380, 40926589220, 0, 0, 0, 0, 0,
  0, 27810533957, 32373936709, 36350136901, 40645104197, 0, 0, 0, 0,
  0, 0, 0, 32651682902, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2271560481, 0, 2843104289, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group20_seed47 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20117762097719, group20_pathWords47, 3, [0, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group20_pathWords47.checked 20117762097719 = true from checked_of_cells (cells := group20_pathCells47) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group20_pathCells48 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, some w390, some w31577, some w2224, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, some w205, some w3000, none, some w0, none, none, none, none, some w7, none,
  some w1985, some w31487, none, some w67, none, none, none, none, none, some w4, none, some w3715,
  some w263, none, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w14, some w4336, some w2293, some w27845,
  some w28433, some w141, none, none, some w17, some w377, some w15, some w373, some w2292, some w27844, some w5844, some w142,
  none, none, none, none, none, none, some w5010, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, some w27469, some w2500, some w162, some w2507, none, none, none, none,
  none, some w638, some w21, some w618, some w6938, none, none, none, none, none, none, none,
  some w693, some w23, none, none, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w4315, none, some w3134, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group20_pathWords48 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 517986402865, 590400934945, 654825444385,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 517986402835,
  582410912275, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517986398500, 582410907940, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 590400918085, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23211909921, 27810550817, 32374149921, 36400681761,
  40645121057, 45507564321, 0, 0, 15729124674, 18630681362, 23211909906, 27793175874, 32374149906,
  36400681746, 40926590274, 45507564306, 0, 0, 0, 0, 0, 0,
  32655098387, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 32655094052, 36899729700, 40926261540, 45489664292, 0, 0, 0, 0,
  0, 27810533957, 32373936709, 36350136901, 40645104197, 0, 0, 0, 0,
  0, 0, 0, 32651682902, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2306233121, 0, 2843104033, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group20_seed48 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20117762097943, group20_pathWords48, 3, [0, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group20_pathWords48.checked 20117762097943 = true from checked_of_cells (cells := group20_pathCells48) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group20_pathCells49 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, some w390, some w5339, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, some w205, some w3000, none, some w0, none, none, none, none, some w7, none,
  some w72, some w1510, none, none, none, none, none, none, none, some w4, none, some w3715,
  some w263, none, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w14, none, some w749, some w8542,
  some w79, some w41, none, none, some w17, some w377, some w15, none, none, none, none, none,
  none, none, none, none, some w319, none, some w5010, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, some w2675, some w8548, some w639, none, none, none, none, none,
  none, some w638, some w21, some w618, some w6938, none, none, none, none, none, none, none,
  some w693, some w23, none, none, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w6836,
  some w2280, none, none, some w7270, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w4964, none, none, some w3809, none, none,
  none, none, none, none, none, none, none, some w631
]
private def group20_pathWords49 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 517986402865, 582410912305, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 517986402835,
  582410912275, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 582407497300, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 590400918085, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23211909921, 0, 32374150177, 36400682017,
  40926265905, 45507564577, 0, 0, 15729124674, 18630681362, 23211909906, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 22588918179, 0,
  32655098387, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 32651683412, 36900057380, 40926589220, 0, 0, 0, 0, 0,
  0, 27810533957, 32373936709, 36350136901, 40645104197, 0, 0, 0, 0,
  0, 0, 0, 32651682902, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1114085937, 1450812193, 0, 0,
  2306253601, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450812196, 0, 0, 2271883556, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309165637
]⟩

private def group20_seed49 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20117762099735, group20_pathWords49, 3, [0, 3, 4, 7]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group20_pathWords49.checked 20117762099735 = true from checked_of_cells (cells := group20_pathCells49) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group20_pathCells50 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w182, some w390, some w5339, some w3880, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w2155,
  none, none, some w205, some w3000, none, some w0, none, none, none, none, some w7, none,
  none, some w97, some w3438, none, none, none, none, none, none, some w4, none, some w3715,
  some w263, none, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w14, some w4146, some w749, some w8542,
  some w79, some w41, none, none, some w17, some w377, some w15, none, none, none, none, none,
  none, none, none, some w18100, some w3653, some w277, some w5010, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, none, some w8548, some w639, none, none, none, none, none,
  none, some w638, some w21, some w618, some w6938, none, none, none, none, none, none, none,
  some w693, some w23, none, none, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w17263,
  none, none, none, some w7270, some w1759, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w3809, some w17637, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w6863
]
private def group20_pathWords50 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434906896945, 517986402865, 582410912305, 654752180785,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298141118995, 0, 0, 517986402835,
  582410912275, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 654748919380, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 590400918085, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23211909921, 27181685297, 32374150177, 36400682017,
  40926265905, 45507564577, 0, 0, 15729124674, 18630681362, 23211909906, 0, 0,
  0, 0, 0, 0, 0, 0, 18633814547, 23263212051, 27181681059,
  32655098387, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 0, 36900057380, 40926589220, 0, 0, 0, 0, 0,
  0, 27810533957, 32373936709, 36350136901, 40645104197, 0, 0, 0, 0,
  0, 0, 0, 32651682902, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164613409, 0, 0, 0,
  2306253601, 2557911841, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271883556, 2540319012, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2590327416
]⟩

private def group20_seed50 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20117762163223, group20_pathWords50, 3, [0, 3, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group20_pathWords50.checked 20117762163223 = true from checked_of_cells (cells := group20_pathCells50) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group20_pathCells51 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w4838, some w84, some w390, some w31562, some w3317, some w11, none, none,
  none, some w2, none, some w83, none, some w31561, some w3316, none, none, none, none, none,
  some w3423, none, some w205, some w3000, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, some w3715,
  some w263, none, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w202, some w2442, some w749, some w4353,
  some w28424, some w41, none, none, some w17, some w377, some w203, some w2494, none, some w5012, some w28423, none,
  none, none, none, none, some w26519, some w5814, some w5010, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, none, some w8548, some w639, none, none, none, none, none,
  none, some w638, some w21, some w618, some w6938, none, none, none, none, none, none, none,
  some w693, some w23, some w10273, none, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w631, some w14682, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1867
]
private def group20_pathWords51 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 372211401265, 434991899425, 517986402865, 590362354465, 654786863905,
  728121033265, 0, 0, 0, 298089816850, 0, 434991899410, 0, 590362354450,
  654786863890, 0, 0, 0, 0, 0, 372211401235, 0, 517986402835,
  582410912275, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 590400918085, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 22675039009, 27187061537, 32374150177, 36311573281,
  40606540577, 45507564577, 0, 0, 15729124674, 18630681362, 22675038994, 27187061522, 0,
  36311573266, 40606540562, 0, 0, 0, 0, 0, 23263134227, 28614017555,
  32655098387, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 0, 36900057380, 40926589220, 0, 0, 0, 0, 0,
  0, 27810533957, 32373936709, 36350136901, 40645104197, 0, 0, 0, 0,
  0, 0, 0, 32651682902, 36946650198, 40923960230, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309165637, 2540319301, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586911864
]⟩

private def group20_seed51 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20117762359831, group20_pathWords51, 3, [4, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group20_pathWords51.checked 20117762359831 = true from checked_of_cells (cells := group20_pathCells51) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group20_pathCells52 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w3302, none, some w390, some w5339, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, some w205, some w3000, none, some w0, none, none, none, none, some w7, none,
  some w3189, some w31462, none, some w135, none, none, none, none, none, some w4, none, some w3715,
  some w263, none, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w14, none, some w749, some w8542,
  some w79, some w41, none, none, some w17, some w377, some w15, none, none, none, none, none,
  none, none, none, some w134, some w6894, none, some w5010, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, some w27441, some w8548, some w639, some w474, none, none, none, none,
  none, some w638, some w21, some w618, some w6938, some w588, none, none, none, none, none, none,
  some w693, some w23, none, none, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w786,
  none, none, none, some w7270, none, some w1181, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w3809, none, some w7818,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group20_pathWords52 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361473993265, 0, 517986402865, 582410912305, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 517986402835,
  582410912275, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517846836820, 582271346260, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 590400918085, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23211909921, 0, 32374150177, 36400682017,
  40926265905, 45507564577, 0, 0, 15729124674, 18630681362, 23211909906, 0, 0,
  0, 0, 0, 0, 0, 0, 18630611475, 22592124579, 0,
  32655098387, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 32515532372, 36900057380, 40926589220, 43798525524, 0, 0, 0, 0,
  0, 27810533957, 32373936709, 36350136901, 40645104197, 43774478181, 0, 0, 0,
  0, 0, 0, 32651682902, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164413217, 0, 0, 0,
  2306253601, 0, 2843104289, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271883556, 0, 2737403476, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group20_seed52 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20118298968599, group20_pathWords52, 3, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group20_pathWords52.checked 20118298968599 = true from checked_of_cells (cells := group20_pathCells52) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group20_pathCells53 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w4851, some w31464, none, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, some w205, some w3000, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, some w4031,
  some w263, some w4040, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, none, some w4211, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, some w150, none, none, none, some w27443, some w7372,
  none, some w41, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w5010, some w362, none, some w381, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w272,
  none, some w187, none, none, none, none, none, none, none, none, none, some w37,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w14461, none,
  none, none, some w14612, some w11123, none, some w6079, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w24193, some w1223,
  none, some w7830, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2244, none, some w351, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group20_pathWords53 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 517873226785, 582297736225, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 517986402835,
  582410912275, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 581608608325, 654825427525, 714987475525, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 714376034695, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15442793505, 0, 0, 0, 32541922337, 36836889633,
  0, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  32655098387, 36899734035, 0, 45489668627, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 0, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 964056097, 0, 0, 0, 2040943649,
  2271908641, 0, 2792919841, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2040943651, 2271560211, 0, 2843104291, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2301773159, 0, 2735883623,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group20_seed53 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20118835839511, group20_pathWords53, 2, [0, 2, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 16
  validPaths := (show group20_pathWords53.checked 20118835839511 = true from checked_of_cells (cells := group20_pathCells53) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group20_pathCells54 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w3553, none, some w3432, some w31466, none, some w11, none, none,
  none, some w2, some w3552, none, some w3431, some w31465, none, none, none, none, none, none,
  none, none, some w205, some w3000, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w4639, some w3715,
  some w263, some w178, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w4980, none, none, some w26413, none, some w27445, some w5274,
  none, none, none, none, none, none, some w26412, none, some w27444, some w5273, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w21, some w618, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w115,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w23337, none, none,
  some w2280, none, some w14612, some w7270, none, none, none, none, none, none, some w4309, none,
  some w24176, some w10021, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w2066, some w631, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w14649
]
private def group20_pathWords54 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 363335164705, 0, 517884781345, 582309290785, 0,
  728121033265, 0, 0, 0, 298089816850, 363335164690, 0, 517884781330, 582309290770,
  0, 0, 0, 0, 0, 0, 0, 0, 517986402835,
  582410912275, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517881281125, 590400918085, 654825427525, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9823545905, 0, 0, 22707348257, 0, 32553476897, 36848444193,
  0, 0, 0, 0, 0, 0, 22707348242, 0, 32553476882,
  36848444178, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 32373936709, 36350136901, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 613902897, 0, 0, 1450812193, 0, 2040943649,
  2306253601, 0, 0, 0, 0, 0, 0, 1450812178, 0,
  2034592306, 2306253586, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 1990398533, 2309165637, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2302818919
]⟩

private def group20_seed54 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20119909581335, group20_pathWords54, 2, [0, 1, 4, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 16
  validPaths := (show group20_pathWords54.checked 20119909581335 = true from checked_of_cells (cells := group20_pathCells54) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group20_pathCells55 : List (Option (WordWitness 10)) := [
  none, some w3694, some w1, some w3179, none, none, some w390, some w5339, none, some w11, none, none,
  none, some w3178, none, none, none, none, none, none, none, none, none, none,
  none, none, some w205, some w3000, none, some w0, none, none, none, none, some w3866, none,
  some w4640, some w31467, none, none, none, none, none, none, none, some w4, none, some w3715,
  some w263, none, none, none, none, none, none, none, some w5, some w173, none, some w301,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w25780, some w488, some w26204, some w5246, some w1233, some w5547, some w27828,
  some w79, some w41, none, none, some w17, some w26203, some w5245, none, some w6125, some w27827, none, none,
  none, none, none, none, none, some w368, some w5010, some w362, some w16, some w381, none, none,
  none, none, some w26560, some w22, some w27446, some w6481, some w639, none, none, none, none, none,
  none, some w638, some w21, some w618, some w6938, none, none, none, none, none, none, none,
  some w693, some w23, none, some w1377, none, none, none, none, none, none, none, some w115,
  some w35, some w1161, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w9134, none, some w1181, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group20_pathWords55 : PathTable 10 := ⟨#[
  0, 156120869425, 251665994785, 298910655265, 0, 0, 517986402865, 582410912305, 0,
  728121033265, 0, 0, 0, 298910655250, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 517986402835,
  582410912275, 0, 728121033235, 0, 0, 0, 0, 384523972900, 0,
  517902840100, 582327349540, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 590400918085, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9757485617, 15728006177, 18680816417, 24032748321, 27792851505, 32368927521, 36395459361,
  40926265905, 45507564577, 0, 0, 15729124674, 18680816402, 24032748306, 0, 32368927506,
  36395459346, 0, 0, 0, 0, 0, 0, 0, 27792851475,
  32655098387, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 24015155492,
  27793174820, 32571535652, 36866502948, 40926589220, 0, 0, 0, 0, 0,
  0, 27810533957, 32373936709, 36350136901, 40645104197, 0, 0, 0, 0,
  0, 0, 0, 32651682902, 36946650198, 0, 43793094774, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774138759, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2304156449, 0, 2843104289, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group20_seed55 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20122057064983, group20_pathWords55, 3, [0, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group20_pathWords55.checked 20122057064983 = true from checked_of_cells (cells := group20_pathCells55) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group20_pathCells56 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w3865, none, some w713, none, some w110, some w13, none, none,
  some w26, some w2, some w824, none, some w712, none, some w228, some w12, none, none, none, some w25,
  some w3557, none, some w1038, none, some w227, some w56, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, none, none,
  some w834, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w209, some w14, some w15043, some w5822, some w1287,
  some w80, some w449, none, none, some w183, some w51, some w15, some w1845, some w1445, some w1314, some w85, some w88,
  none, none, none, some w158, some w111, some w15041, some w1446, some w1946, some w123, some w93, none, none,
  none, none, some w563, some w82, none, none, some w1315, none, none, none, none, none,
  none, some w675, some w86, some w1422, some w5280, none, none, none, none, none, none, none,
  some w725, some w90, none, none, none, none, none, none, none, none, none, some w781,
  some w113, none, none, none, none, none, none, none, none, none, some w768, some w114,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w2736, none, none, none,
  some w3516, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w10044
]
private def group20_pathWords56 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 371390554945, 0, 517986403105, 0, 654820260385,
  728121033505, 0, 0, 251665994770, 298089816850, 371390559250, 0, 517986403090, 0,
  654820250530, 728121033490, 0, 0, 0, 298089816595, 371390554435, 0, 517986402595,
  0, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 654825431365, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630613537, 23211909921, 27793171265, 32374150193, 36950065953,
  40926266145, 45507564593, 0, 0, 14049315234, 18630613554, 23211909906, 27793175570, 32374150162,
  36950065938, 40926266130, 45507564562, 0, 0, 0, 18630613539, 23211909651, 27793170755,
  32374150163, 36950065443, 40926265635, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 0, 0, 40926589460, 0, 0, 0, 0, 0,
  0, 27793170757, 32373940549, 36350140741, 40926585157, 0, 0, 0, 0,
  0, 0, 0, 32373871702, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945610087, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373947512, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507869577, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1450744355,
  0, 0, 0, 2557911571, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2557911877
]⟩

private def group20_seed56 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20238021181999, group20_pathWords56, 3, [2, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group20_pathWords56.checked 20238021181999 = true from checked_of_cells (cells := group20_pathCells56) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group20_pathCells57 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w2906, some w713, none, some w110, some w13, none, none,
  none, some w2, none, some w1491, some w712, none, some w15670, some w12, none, none, none, some w25,
  none, some w2005, none, none, some w19767, none, none, none, none, none, some w77, some w344,
  some w15610, none, some w2917, some w1781, none, none, none, none, none, some w66, none, none,
  some w1029, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w971, some w4764, some w209, some w14, some w6459, some w5822, some w1287,
  some w80, some w449, none, none, some w436, some w51, some w15, none, some w4351, some w1314, some w85, some w1132,
  none, none, none, some w158, some w111, none, some w11392, some w18635, some w7945, some w1251, none, none,
  none, none, some w264, some w168, some w18516, some w15244, some w1524, some w3550, none, none, none, none,
  none, some w400, some w169, some w1504, some w4808, none, none, none, none, none, none, none,
  some w479, some w174, none, none, none, none, none, none, none, none, none, some w662,
  some w167, none, none, none, none, none, none, none, none, none, some w711, some w161,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1724, none, none, none, some w5220, none,
  none, none, none, none, none, none, none, none, some w24735
]
private def group20_pathWords57 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 444690740305, 517986403105, 0, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 444690810130, 517986403090, 0,
  654825440530, 728121033490, 0, 0, 0, 298089816595, 0, 444690732355, 0,
  0, 654825362755, 0, 0, 0, 0, 0, 371390554420, 444690800980,
  517986390580, 0, 654820059700, 728121020980, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 654825362245, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004881, 13599536721, 18630613537, 23211909921, 27793175633, 32374150193, 36950065953,
  40926266145, 45507564593, 0, 0, 15729124626, 18630613554, 23211909906, 0, 32373949714,
  36950065938, 40926266130, 45507563826, 0, 0, 0, 18630613539, 23211909651, 0,
  32374149411, 36350072131, 40926253731, 45507563811, 0, 0, 0, 0, 23211909684,
  27793170740, 32374149428, 36950053428, 40926585140, 45507563828, 0, 0, 0, 0,
  0, 27793175061, 32373871429, 36350071621, 40926589461, 0, 0, 0, 0,
  0, 0, 0, 32373940566, 36945605718, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450744372, 0, 0, 0, 2557890868, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2557911573
]⟩

private def group20_seed57 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20238021182055, group20_pathWords57, 3, [3, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group20_pathWords57.checked 20238021182055 = true from checked_of_cells (cells := group20_pathCells57) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group20_pathCells58 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, some w390, none, some w2224, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w25,
  none, none, some w205, none, none, some w0, none, none, none, none, some w7, some w490,
  some w1985, none, some w5084, some w67, none, none, none, none, none, some w4, none, none,
  some w263, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w942, some w1090, some w209, some w14, none, some w2293, some w4356,
  some w2504, some w141, none, none, some w17, some w51, some w15, some w373, some w2292, none, some w5844, some w142,
  none, none, none, some w158, some w111, some w2597, some w1271, some w512, some w16, some w92, none, none,
  none, none, some w73, some w22, some w5009, some w3407, some w162, some w365, none, none, none, none,
  none, some w752, some w21, some w618, some w6493, none, none, none, none, none, none, none,
  some w862, some w23, none, none, none, none, none, none, none, none, none, some w1053,
  some w35, none, none, none, none, none, none, none, none, none, some w1129, some w37,
  none, none, none, none, none, none, none, none, none, some w1202, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w4308, none, none, none, some w10052, none,
  none, none, none, none, none, none, none, none, some w24736
]
private def group20_pathWords58 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 517986402865, 0, 654825444385,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690731860,
  517986398500, 0, 654825362260, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157361, 14335646241, 18630613537, 23211909921, 0, 32374149921, 36350153761,
  40926263841, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27793175874, 32374149906,
  0, 40926590274, 45507564306, 0, 0, 0, 18630613539, 23211909651, 27793171539,
  32374150179, 36950065683, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32374149924, 36950061348, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793170741, 32373936709, 36350136901, 40926585141, 0, 0, 0, 0,
  0, 0, 0, 32373871446, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945605991, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373881976, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506821001, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450744356, 0, 0, 0, 2590322980, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2557911605
]⟩

private def group20_seed58 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20238021182231, group20_pathWords58, 3, [3, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group20_pathWords58.checked 20238021182231 = true from checked_of_cells (cells := group20_pathCells58) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group20_pathCells59 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, some w2691, none, none, none, none, none,
  some w26, some w2, some w4016, none, some w422, none, some w228, some w50, none, none, none, some w25,
  some w3077, none, some w1038, none, some w227, some w56, none, none, none, none, some w27, none,
  some w265, none, none, none, none, none, none, none, none, some w31, some w8043, none,
  some w834, some w374, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w209, some w14, none, some w1503, some w4162,
  none, none, none, none, none, some w51, some w15, none, some w1445, some w607, some w124, some w88,
  none, none, none, some w158, some w111, none, some w1446, some w1946, some w123, some w93, none, none,
  none, none, some w563, some w82, some w8526, some w1143, some w1315, some w546, none, none, none, none,
  none, some w675, some w86, some w8560, some w564, some w1274, none, none, none, none, none, none,
  some w725, some w90, none, none, none, none, none, none, none, none, none, some w781,
  some w113, none, none, none, none, none, none, none, none, none, some w768, some w114,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w2736, none, some w5771, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w6397
]
private def group20_pathWords59 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 517982086465, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 361102805410, 0, 517983327250, 0,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 361090352995, 0, 517986402595,
  0, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517981943380, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 517986263365, 0, 654825431365, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630613537, 23211909921, 0, 32373957953, 36945749313,
  0, 0, 0, 0, 0, 18630613554, 23211909906, 0, 32374150162,
  36946990098, 40926265650, 45507564562, 0, 0, 0, 18630613539, 23211909651, 0,
  32374150163, 36950065443, 40926265635, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 32374141460, 36945606228, 40926589460, 45507555860, 0, 0, 0, 0,
  0, 27793170757, 32373940549, 36949926213, 40926126405, 45507555653, 0, 0, 0,
  0, 0, 0, 32373871702, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945610087, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373947512, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507869577, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1450744355,
  0, 1985221283, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 1990402373
]⟩

private def group20_seed59 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20238021186063, group20_pathWords59, 3, [2, 4, 6]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group20_pathWords59.checked 20238021186063 = true from checked_of_cells (cells := group20_pathCells59) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group20_pathCells60 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w974, none, some w59, none, some w614, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w25,
  none, none, some w205, none, none, some w0, none, none, none, none, some w7, none,
  some w265, none, none, none, none, none, none, none, none, some w4, some w1456, none,
  some w263, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w209, some w14, none, some w749, some w188,
  some w79, some w41, none, none, some w17, some w51, some w15, none, some w254, none, none, none,
  none, none, none, some w158, some w111, none, some w1271, some w512, some w16, some w92, none, none,
  none, none, some w73, some w22, some w2022, some w1143, some w639, some w165, none, none, none, none,
  none, some w87, some w21, some w2447, some w160, some w475, none, none, none, none, none, none,
  some w96, some w23, none, none, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w4308, none, some w515, none, none, none,
  none, none, none, none, none, none, some w2066
]
private def group20_pathWords60 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361491887665, 0, 517983327265, 0, 654820256305,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517981943380, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517986259525, 0, 654825427525, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613537, 23211909921, 0, 32374150177, 36946990113,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 32373957954,
  0, 0, 0, 0, 0, 0, 18630613539, 23211909651, 0,
  32374150179, 36950065683, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32374141220, 36945606228, 40926589220, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36949922373, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450744356, 0, 2023371044, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 1990398533
]⟩

private def group20_seed60 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20238021186071, group20_pathWords60, 3, [3, 4, 6]⟩
  ears := ⟨#[

]⟩
  edges := 14
  validPaths := (show group20_pathWords60.checked 20238021186071 = true from checked_of_cells (cells := group20_pathCells60) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group20_pathCells61 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w697, none, some w3182, some w713, some w2697, none, some w13, none, none,
  some w30136, some w30219, none, some w11665, some w712, none, some w31887, some w12, none, none, none, some w25,
  none, none, none, some w2512, some w31886, none, none, none, none, none, some w77, none,
  none, some w9460, some w11737, none, none, none, none, none, none, some w66, none, some w31727,
  some w1029, none, none, none, none, none, none, none, some w74, none, none, some w2406,
  none, none, none, none, none, none, none, some w31724, none, none, none, none,
  none, none, none, none, none, none, some w32258, none, none, none, none, none,
  none, none, none, none, none, some w32703, none, none, none, none, none, none,
  none, none, none, none, none, none, some w25938, some w209, some w1282, none, some w5822, some w1287,
  some w80, some w449, none, none, some w183, some w7308, some w26525, none, some w2335, some w1314, some w85, some w204,
  none, none, none, some w6096, some w111, none, none, some w27639, some w4812, none, none, none,
  none, none, some w26526, some w168, none, some w28187, some w1524, none, none, none, none, none,
  none, some w27025, some w169, some w1504, some w28900, some w3691, none, none, none, none, none, none,
  some w336, some w174, some w3164, some w3176, none, none, none, none, none, none, none, some w28185,
  some w28897, none, none, none, none, none, none, none, none, none, some w28896, some w29547,
  none, none, none, none, none, none, none, none, none, some w29546, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w23501, none, none,
  none, none, some w3812, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w24915
]
private def group20_pathWords61 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816625, 0, 434918561905, 517986403105, 591131858545, 0,
  728121033505, 0, 0, 224792250130, 298141118770, 0, 434917312930, 517986403090, 0,
  654734284450, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  591129961795, 654733632835, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 591131670100, 654734173780, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 591202952005, 654825362245, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 728115590230, 0, 0, 0,
  0, 0, 0, 0, 591201055255, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 663123861880, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 714377140105,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 14049515633, 18630613537, 23211909681, 0, 32374150193, 36950065953,
  40926266145, 45507564593, 0, 0, 14049315234, 18633819922, 23263211826, 0, 32374150194,
  36950065938, 40926266130, 45507564594, 0, 0, 0, 18633819923, 23211909651, 0,
  0, 36258342211, 41374147907, 0, 0, 0, 0, 0, 23263211828,
  27793170740, 0, 36950184500, 40926585140, 0, 0, 0, 0, 0,
  0, 28614005573, 32373871429, 36350071621, 41447138117, 45507224389, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 40920822870, 45507228758, 0, 0,
  0, 0, 0, 0, 0, 36950065943, 41445241367, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41445241208, 44648571256,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44648568713, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1125616034, 0, 0,
  0, 0, 2590327570, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2590446132
]⟩

private def group20_seed61 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19963143307815, group20_pathWords61, 3, [1, 3, 8]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group20_pathWords61.checked 19963143307815 = true from checked_of_cells (cells := group20_pathCells61) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group20_pathCells62 : List (Option (WordWitness 10)) := [
  none, some w30068, some w166, some w1776, none, none, none, some w2402, some w31909, none, none, none,
  some w30154, some w1775, none, some w3867, some w977, none, some w31908, some w50, none, none, none, some w25,
  none, some w2996, some w1038, some w2560, none, some w56, none, none, none, none, some w13307, none,
  none, some w426, some w6569, none, none, none, none, none, none, some w13333, none, some w13395,
  some w19768, none, none, none, none, none, none, none, some w4853, none, none, some w457,
  none, none, none, none, none, none, none, some w15656, none, none, none, none,
  none, none, none, none, none, none, some w15700, none, none, none, none, none,
  none, none, none, none, none, some w15732, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w26008, some w209, some w2441, none, none, some w27667,
  some w4813, none, none, none, none, some w5238, some w2594, none, some w1445, some w2341, some w124, some w88,
  none, none, none, some w158, some w111, none, some w1446, some w1946, some w123, some w93, none, none,
  none, none, some w563, some w12892, none, some w13055, some w18900, none, none, none, none, none,
  none, some w675, some w5548, some w18636, some w15354, some w739, none, none, none, none, none, none,
  some w725, some w5834, some w761, some w1434, none, none, none, none, none, none, none, some w15246,
  some w15351, none, none, none, none, none, none, none, none, none, some w15352, some w15421,
  none, none, none, none, none, none, none, none, none, some w15422, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w23485, none, none,
  none, none, some w398, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w17723
]
private def group20_pathWords62 : PathTable 10 := ⟨#[
  0, 152347239745, 217592587585, 298141119265, 0, 0, 0, 591132058945, 654767187265,
  0, 0, 0, 238532580370, 298141119250, 0, 434885855650, 517986402610, 0,
  654765741730, 728121033010, 0, 0, 0, 298089816595, 0, 434885007475, 517986402595,
  591129761395, 0, 728121032995, 0, 0, 0, 0, 372211397140, 0,
  0, 591129704020, 654765631060, 0, 0, 0, 0, 0, 0,
  457824215365, 0, 591203082565, 654825369925, 0, 0, 0, 0, 0,
  0, 0, 517982065750, 0, 0, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591201047095, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 663123731320, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 714375051145,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 14908286273, 18630613537, 23263212321, 0, 0, 36291896641,
  41376245057, 0, 0, 0, 0, 18633819954, 23263212306, 0, 32374150162,
  36950065458, 40926265650, 45507564562, 0, 0, 0, 18630613539, 23211909651, 0,
  32374150163, 36950065443, 40926265635, 45507564563, 0, 0, 0, 0, 23211909652,
  28614013460, 0, 36950192660, 40926585620, 0, 0, 0, 0, 0,
  0, 27793170757, 32373879109, 36350079301, 41447268677, 45507354949, 0, 0, 0,
  0, 0, 0, 32373871702, 36945728598, 40922911830, 45507351638, 0, 0,
  0, 0, 0, 0, 0, 36950065463, 41445233207, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41445233528, 44648440696,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44648445833, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1094158754, 0, 0,
  0, 0, 2557891602, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2590454292
]⟩

private def group20_seed62 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19963143406095, group20_pathWords62, 3, [1, 3, 8]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group20_pathWords62.checked 19963143406095 = true from checked_of_cells (cells := group20_pathCells62) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group20_pathCells63 : List (Option (WordWitness 10)) := [
  none, some w2904, some w1, some w1776, none, some w1981, some w390, some w107, some w4859, some w11, none, none,
  none, some w1775, none, none, none, none, none, none, none, none, none, some w25,
  none, none, some w205, none, none, some w0, none, none, none, none, some w2995, none,
  none, some w426, some w6569, none, none, none, none, none, none, some w2998, none, some w3088,
  some w263, none, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w2916, none, none, none, none,
  none, none, none, none, none, none, some w2923, none, none, none, none, none,
  none, none, none, none, none, some w2927, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w209, some w2441, none, some w749, some w6926,
  some w418, some w41, none, none, some w17, some w5238, some w2594, none, none, some w246, some w6939, none,
  none, none, none, some w158, some w111, some w2537, some w1271, some w512, some w16, some w92, none, none,
  none, none, some w7317, some w4579, none, some w4798, some w639, none, none, none, none, none,
  none, some w6911, some w21, some w618, some w5039, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w523, none, none, none, none, none, none, none, some w5560,
  some w4377, none, none, none, none, none, none, none, none, none, some w6161, some w4179,
  none, none, none, none, none, none, none, none, none, some w6963, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w631, some w2068, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w6413
]
private def group20_pathWords63 : PathTable 10 := ⟨#[
  0, 156072773425, 251665994785, 298141119265, 0, 434910103345, 517986402865, 591152960545, 654775309345,
  728121033265, 0, 0, 0, 298141119250, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 372211396900, 0,
  0, 591129704020, 654765631060, 0, 0, 0, 0, 0, 0,
  457824211525, 0, 591203078725, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591201050935, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 663123792760, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 714376034185,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613537, 23263212321, 0, 32374150177, 36300018721,
  41397146657, 45507564577, 0, 0, 15729124674, 18633819954, 23263212306, 0, 0,
  36947060034, 40923456834, 0, 0, 0, 0, 18630613539, 23211909651, 27181881459,
  32374150179, 36950065683, 40926265875, 45507564579, 0, 0, 0, 0, 23263212324,
  28614013220, 0, 36950192420, 40926589220, 0, 0, 0, 0, 0,
  0, 28614013509, 32373936709, 36350136901, 41447264837, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36950065719, 41445237047, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41445237624, 44648502136,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44648511369, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309165637, 2557678149, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586072696
]⟩

private def group20_seed63 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20238021313047, group20_pathWords63, 3, [4, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 18
  validPaths := (show group20_pathWords63.checked 20238021313047 = true from checked_of_cells (cells := group20_pathCells63) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

def batch35 : Array (CliqueBoxSeed 10 3 7 8 (by decide)) :=
  #[group20_seed0, group20_seed1, group20_seed2, group20_seed3, group20_seed4, group20_seed5, group20_seed6, group20_seed7, group20_seed8, group20_seed9, group20_seed10, group20_seed11, group20_seed12, group20_seed13, group20_seed14, group20_seed15, group20_seed16, group20_seed17, group20_seed18, group20_seed19, group20_seed20, group20_seed21, group20_seed22, group20_seed23, group20_seed24, group20_seed25, group20_seed26, group20_seed27, group20_seed28, group20_seed29, group20_seed30, group20_seed31, group20_seed32, group20_seed33, group20_seed34, group20_seed35, group20_seed36, group20_seed37, group20_seed38, group20_seed39, group20_seed40, group20_seed41, group20_seed42, group20_seed43, group20_seed44, group20_seed45, group20_seed46, group20_seed47, group20_seed48, group20_seed49, group20_seed50, group20_seed51, group20_seed52, group20_seed53, group20_seed54, group20_seed55, group20_seed56, group20_seed57, group20_seed58, group20_seed59, group20_seed60, group20_seed61, group20_seed62, group20_seed63]

end RamseyC11.CliqueProfiles.Ear3Length8
end
