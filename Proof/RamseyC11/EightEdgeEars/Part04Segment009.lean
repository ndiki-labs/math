module
import all RamseyC11.EightEdgeEars.Part01
import all RamseyC11.CliqueEarChecking
import all RamseyC11.FiveClique.Part02
import all RamseyC11.TriangleFree.Part01

import all RamseyC11.EightEdgeEars.Part04Segment008


section
namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 8192
set_option maxHeartbeats 0

open ExactPathReplay TrianglePathBank

private def group17_pathCells0 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w8682, some w390, some w5339, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, some w8681, some w205, some w3000, none, some w0, none, none, none, none, some w7, some w155,
  none, some w31563, some w9473, none, none, none, none, none, none, some w4, none, some w3715,
  some w263, none, none, none, none, none, none, none, some w5, some w173, some w9472, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w553, some w7868, none, some w15168, some w28425, none, none, none, none, none,
  none, some w638, none, some w618, some w6938, none, none, none, none, none, none, none,
  none, some w23, some w1250, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w355, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w23761, some w6050, none, some w3809, some w17637, none,
  none, none, none, none, none, some w5487, none, some w631, some w14682, none, none, none,
  none, none, none, none, none, some w1140, some w612, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w5499
]
private def group17_pathWords0 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 457824354865, 517986402865, 582410912305, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 457824354835, 517986402835,
  582410912275, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 590380413220, 654804922660, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 590400918085, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 654802293670, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23212994852,
  27239526692, 0, 36329632036, 40624599332, 0, 0, 0, 0, 0,
  0, 27810533957, 0, 36350136901, 40645104197, 0, 0, 0, 0,
  0, 0, 0, 0, 36946650198, 41390589302, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1466577188, 1738158372, 0, 2271883556, 2540319012, 0, 0, 0, 0,
  0, 0, 1738158661, 0, 2309165637, 2540319301, 0, 0, 0,
  0, 0, 0, 0, 0, 2309170262, 2586911830, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586985848
]⟩

private def group17_seed0 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20117762621975, group17_pathWords0, 2, [3, 4, 5, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 18
  validPaths := (show group17_pathWords0.checked 20117762621975 = true from checked_of_cells (cells := group17_pathCells0) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells1 : List (Option (WordWitness 10)) := [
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
  none, none, none, none, none, none, none, some w2063, none, none, none, none,
  some w3516, none, none, none, none, none, none, none, none, none, some w5220
]
private def group17_pathWords1 : PathTable 10 := ⟨#[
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
  0, 0, 0, 0, 0, 0, 0, 1164413347, 0,
  0, 0, 0, 2557911571, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2557890868
]⟩

private def group17_seed1 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20238021182055, group17_pathWords1, 3, [2, 3, 8]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group17_pathWords1.checked 20238021182055 = true from checked_of_cells (cells := group17_pathCells1) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells2 : List (Option (WordWitness 10)) := [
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
  none, none, none, none, none, none, none, some w2063, none, none, some w17470, none,
  none, none, none, none, none, none, none, none, some w515
]
private def group17_pathWords2 : PathTable 10 := ⟨#[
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
  0, 0, 0, 0, 0, 0, 0, 1164413347, 0,
  0, 2023367763, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2023371044
]⟩

private def group17_seed2 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20238021182231, group17_pathWords2, 3, [2, 3, 6]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group17_pathWords2.checked 20238021182231 = true from checked_of_cells (cells := group17_pathCells2) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells3 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w989, some w713, none, some w11739, some w13, none, none,
  none, some w2, none, none, some w712, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w109,
  some w13356, none, some w1801, some w1113, none, none, none, none, none, some w66, none, none,
  some w1029, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w209, some w14, none, some w1644, some w1287,
  some w80, some w1037, none, none, some w183, some w51, some w15, some w1763, some w2335, some w1314, some w85, some w204,
  none, none, none, some w158, some w111, some w3273, some w3280, none, some w18901, some w176, none, none,
  none, none, some w264, some w168, some w15130, some w13053, some w1554, some w2175, none, none, none, none,
  none, some w146, some w169, some w1504, some w2215, none, none, none, none, none, none, none,
  some w159, some w174, none, none, none, none, none, none, none, none, none, some w200,
  some w167, none, none, none, none, none, none, none, none, none, some w234, some w161,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w5205, none, none,
  some w24145, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w1788
]
private def group17_pathWords3 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 444690810145, 517986403105, 0, 654825440545,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 517986403090, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 444690797140,
  517986394420, 0, 654825427540, 728121024820, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 654825362245, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630613537, 23211909921, 0, 32373949729, 36950065953,
  40926266145, 45507564081, 0, 0, 14049315234, 18630613554, 23211909906, 27793175634, 32374150194,
  36950065938, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 27793171779,
  32374149651, 0, 40926586179, 45507564051, 0, 0, 0, 0, 23211909684,
  27793170740, 32374149684, 36950057268, 40926257460, 45507564084, 0, 0, 0, 0,
  0, 27793174821, 32373871429, 36350071621, 40926589221, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36945605718, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1164413346, 0, 0,
  2023371858, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2023366964
]⟩

private def group17_seed3 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20238021182119, group17_pathWords3, 3, [1, 3, 6]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group17_pathWords3.checked 20238021182119 = true from checked_of_cells (cells := group17_pathCells3) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells4 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, some w137, none, none, none, none, none, none, none,
  some w26, some w2, some w136, some w845, some w977, none, some w31890, some w50, none, none, none, some w8002,
  some w19384, none, some w1038, none, none, some w56, none, none, none, none, some w27, some w344,
  some w5072, some w311, some w4035, none, none, none, none, none, none, some w31, some w833, some w3310,
  some w834, none, none, none, none, none, none, none, some w4200, none, none, none,
  none, none, none, none, none, none, none, some w4648, none, none, none, none,
  none, none, none, none, none, none, some w4653, none, none, none, none, none,
  none, none, none, none, none, some w4657, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w359, some w15, some w11311, some w1445, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w201, some w82, some w895, none, none, none, none, none, none, none,
  none, some w400, some w86, none, none, none, none, none, none, none, none, none,
  some w1420, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w17277, some w17332, some w312,
  some w17478, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w14528, some w1569, some w1685, none, none, none,
  none, none, none, none, none, some w5212, some w6851, none, none, none, none, none,
  none, none, none, none, some w12554
]
private def group17_pathWords4 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 362514326305, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 362514326290, 434890119730, 517986402610, 0,
  654736386610, 728121033010, 0, 0, 0, 298141118755, 362565628195, 0, 517986402595,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690800980,
  517983049060, 591147398740, 654825431380, 0, 0, 0, 0, 0, 0,
  444690800965, 517983048805, 591147398725, 654825431365, 0, 0, 0, 0, 0,
  0, 0, 517983049030, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147390055, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265218680, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700638848905,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 18916942610, 23211909906, 26868226610, 32374150162,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211909908,
  27793175060, 32373940564, 0, 0, 0, 0, 0, 0, 0,
  0, 27793175061, 32373940549, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373940550, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1185515282, 1453950738, 1737073426,
  2023384082, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1453950740, 1737073428, 2023371284, 0, 0, 0, 0, 0, 0,
  0, 0, 1737073429, 2023371285, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023371078
]⟩

private def group17_seed4 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20100582269519, group17_pathWords4, 2, [1, 3, 4, 5, 6]⟩
  ears := ⟨#[

]⟩
  edges := 18
  validPaths := (show group17_pathWords4.checked 20100582269519 = true from checked_of_cells (cells := group17_pathCells4) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells5 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w1776, some w704, some w994, some w713, none, some w8058, some w13, none, none,
  none, some w1775, none, none, some w712, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w490,
  some w265, some w426, some w5084, none, none, none, none, none, none, some w66, none, none,
  some w1029, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w942, some w1090, some w5236, some w2441, some w5248, some w2293, some w1287,
  some w80, some w141, none, none, some w183, some w5238, some w2594, some w1725, some w2292, some w1314, some w85, some w142,
  none, none, none, some w158, some w111, none, none, none, none, none, none, none,
  none, none, some w264, some w168, some w1322, some w9293, some w1524, none, none, none, none, none,
  none, some w752, some w169, some w1504, some w6493, none, none, none, none, none, none, none,
  some w862, some w174, none, none, none, none, none, none, none, none, none, some w1053,
  some w167, none, none, none, none, none, none, none, none, none, some w1129, some w161,
  none, none, none, none, none, none, none, none, none, some w1202, none, none,
  none, none, none, none, none, none, none, none, none, some w5479, none, some w17253,
  none, none, none, none, none, none, none, none, none, some w23525
]
private def group17_pathWords5 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298141119265, 361691126305, 434923674145, 517986403105, 0, 654768957985,
  728121033505, 0, 0, 0, 298141119250, 0, 0, 517986403090, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 444690731860,
  517981943380, 591129704020, 654825362260, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 654825362245, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157361, 14335646241, 18580281889, 23263212321, 27170216481, 32374149921, 36950065953,
  40926266145, 45507564321, 0, 0, 14049315234, 18633819954, 23263212306, 27182729634, 32374149906,
  36950065938, 40926266130, 45507564306, 0, 0, 0, 18630613539, 23211909651, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 32373871444, 36350071636, 40926585140, 0, 0, 0, 0, 0,
  0, 27793170741, 32373871429, 36350071621, 40926585141, 0, 0, 0, 0,
  0, 0, 0, 32373871446, 36945605718, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945605991, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373881976, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506821001, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 714634801, 0, 1161259553, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1161267618
]⟩

private def group17_seed5 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19963143410471, group17_pathWords5, 3, [0, 1, 3]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group17_pathWords5.checked 19963143410471 = true from checked_of_cells (cells := group17_pathCells5) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells6 : List (Option (WordWitness 10)) := [
  none, some w24, some w5879, some w1776, some w15526, some w994, some w713, none, some w31910, some w13, none, none,
  none, some w1775, some w15525, none, some w712, none, none, some w12, none, none, none, some w25,
  some w744, none, none, none, none, none, none, none, none, none, some w77, some w490,
  some w5071, some w426, some w5084, none, none, none, none, none, none, some w66, some w1405, some w5343,
  some w1029, none, none, none, none, none, none, none, some w4852, none, none, none,
  none, none, none, none, none, none, none, some w5342, none, none, none, none,
  none, none, none, none, none, none, some w5351, none, none, none, none, none,
  none, none, none, none, none, some w5364, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w14939, some w2441, some w11312, some w10194, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w264, some w168, some w1322, none, none, none, none, none, none, none,
  none, some w752, some w169, none, none, none, none, none, none, none, none, none,
  some w1847, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w17253,
  some w14511, some w14565, some w23959, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w11078, some w1841, some w1788, none, none, none,
  none, none, none, none, none, some w5486, some w9128, none, none, none, none, none,
  none, none, none, none, some w12553
]
private def group17_pathWords6 : PathTable 10 := ⟨#[
  0, 182946518065, 228815575585, 298141119265, 362565628705, 434923674145, 517986403105, 0, 654769941025,
  728121033505, 0, 0, 0, 298141119250, 362565628690, 0, 517986403090, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 362514326035, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 444690731860,
  517981943140, 591129704020, 654825362260, 0, 0, 0, 0, 0, 0,
  444690731845, 517981942885, 591129704005, 654825362245, 0, 0, 0, 0, 0,
  0, 0, 517981943110, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129695335, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982103160, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696109000585,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18968245025, 23263212321, 26901781025, 32374145825, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 32373871444, 0, 0, 0, 0, 0, 0, 0,
  0, 27793170741, 32373871429, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373871430, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1161259553, 1412917793, 1788375841, 1934912033,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1453950772, 1737073204, 2023366964, 0, 0, 0, 0, 0, 0,
  0, 0, 1737073205, 2023366965, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023367494
]⟩

private def group17_seed6 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19963143414567, group17_pathWords6, 2, [0, 3, 4, 5, 6]⟩
  ears := ⟨#[

]⟩
  edges := 18
  validPaths := (show group17_pathWords6.checked 19963143414567 = true from checked_of_cells (cells := group17_pathCells6) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells7 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w19523, some w713, some w19716, some w110, some w13, none, none,
  none, some w2, none, some w19522, some w712, some w19715, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w1162,
  none, none, some w19759, none, none, none, none, none, none, some w66, none, none,
  some w1029, none, none, none, none, none, none, none, some w74, some w1245, some w19758, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1500, some w1899, some w274, some w14, some w302, some w5822, some w1287,
  some w80, some w973, none, none, some w183, some w273, some w15, some w303, some w2335, some w1314, some w85, some w993,
  none, none, none, some w1052, some w111, some w1121, none, none, some w15297, none, none, none,
  none, none, some w1599, some w168, none, some w18602, some w1524, none, none, none, none, none,
  none, some w308, some w169, some w1504, some w2394, none, none, none, none, none, none, none,
  some w336, some w174, some w2762, none, none, none, none, none, none, none, none, some w1521,
  some w167, none, none, none, none, none, none, none, none, none, some w1622, some w161,
  none, none, none, none, none, none, none, none, none, some w1822, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w250, some w2283, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w8435
]
private def group17_pathWords7 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 457824355105, 517986403105, 591203222305, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 457824355090, 517986403090, 591203222290,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 435815063860,
  0, 0, 654804918580, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 654825362245, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 591129691510, 654802358950, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434153009, 14050433569, 18648507169, 23211909921, 27238441761, 32374150193, 36950065953,
  40926266145, 45507494689, 0, 0, 14049315234, 18648507154, 23211909906, 27238441746, 32374150194,
  36950065938, 40926266130, 45507494674, 0, 0, 0, 18648506899, 23211909651, 27238441491,
  0, 0, 40925307411, 0, 0, 0, 0, 0, 23498203444,
  27793170740, 0, 36329627956, 40926585140, 0, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36350071621, 40926585669, 0, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 41373877622, 0, 0, 0,
  0, 0, 0, 0, 0, 36945605719, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373877624, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751369, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2271560481, 2590327585, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586002808
]⟩

private def group17_seed7 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20238021706279, group17_pathWords7, 3, [0, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group17_pathWords7.checked 20238021706279 = true from checked_of_cells (cells := group17_pathCells7) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells8 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, none, some w19521, some w977, some w19714, some w228, some w50, none, none, none, some w25,
  none, some w19520, some w1038, some w19713, some w227, some w56, none, none, none, none, some w27, some w782,
  none, none, some w19760, none, none, none, none, none, none, some w31, none, none,
  some w834, none, none, none, none, none, none, none, some w34, some w906, some w31922, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1477, none, none, some w303, none, some w18767, some w13105, none,
  none, none, none, none, none, some w1121, none, some w18768, some w15297, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w90, some w3166, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w1745, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w23446, none, none, some w312,
  none, some w17512, some w2870, none, none, none, none, none, none, some w1385, none, some w24280,
  some w3516, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w9136, some w1165, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w12625
]
private def group17_pathWords8 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 457824354610, 517986402610, 591203221810,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 0, 457824354595, 517986402595,
  591203221795, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 435815068180,
  0, 0, 654804922900, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 654825431365, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591147386230, 654802236070, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 15729120274, 0, 0, 27238441746, 0,
  36950201362, 40925307666, 0, 0, 0, 0, 0, 0, 27238441491,
  0, 36950201363, 40925307411, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 36946711638, 41391572342, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572344, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 979850258, 0, 0, 1737073426,
  0, 2270602002, 2557911826, 0, 0, 0, 0, 0, 0,
  1737073171, 0, 2270601747, 2557911571, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309100630, 2586973270, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2585871736
]⟩

private def group17_seed8 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20238021706255, group17_pathWords8, 2, [1, 2, 5, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 18
  validPaths := (show group17_pathWords8.checked 20238021706255 = true from checked_of_cells (cells := group17_pathCells8) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells9 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w704, none, some w713, none, some w110, some w13, none, none,
  none, some w2, none, none, some w712, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w490,
  some w265, none, some w5084, none, none, none, none, none, none, some w66, none, none,
  some w1029, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w942, some w1090, some w2969, some w14, some w1761, some w2293, some w1287,
  some w80, some w141, none, none, some w183, some w2968, some w15, none, some w2292, some w1314, some w85, some w142,
  none, none, none, some w158, some w111, none, none, none, none, none, none, none,
  none, none, some w264, some w168, some w1322, some w9293, some w1524, some w1130, none, none, none, none,
  none, some w752, some w169, some w1504, some w6493, none, none, none, none, none, none, none,
  some w862, some w174, none, none, none, none, none, none, none, none, none, some w1053,
  some w167, none, none, none, none, none, none, none, none, none, some w1129, some w161,
  none, none, none, none, none, none, none, none, none, some w1202, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  some w7777, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1724
]
private def group17_pathWords9 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 361691126305, 0, 517986403105, 0, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 517986403090, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 444690731860,
  517981943380, 0, 654825362260, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 654825362245, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157361, 14335646241, 18633818913, 23211909921, 27182799393, 32374149921, 36950065953,
  40926266145, 45507564321, 0, 0, 14049315234, 18633818898, 23211909906, 0, 32374149906,
  36950065938, 40926266130, 45507564306, 0, 0, 0, 18630613539, 23211909651, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 32373871444, 36350071636, 40926585140, 43507021396, 0, 0, 0, 0,
  0, 27793170741, 32373871429, 36350071621, 40926585141, 0, 0, 0, 0,
  0, 0, 0, 32373871446, 36945605718, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945605991, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373881976, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506821001, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 1453949729, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450744372
]⟩

private def group17_seed9 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20238029574951, group17_pathWords9, 3, [0, 3, 4]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group17_pathWords9.checked 20238029574951 = true from checked_of_cells (cells := group17_pathCells9) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells10 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w1776, some w704, some w994, some w713, none, some w8058, some w13, none, none,
  none, some w1775, none, none, some w712, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, none,
  some w265, some w426, some w215, none, none, none, none, none, none, some w66, none, none,
  some w1029, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2969, some w2441, some w1761, some w9261, some w1287,
  some w80, some w449, none, none, some w183, some w2968, some w2594, some w1725, some w2335, some w1314, some w85, some w204,
  none, none, none, some w158, some w111, none, none, none, none, none, none, none,
  none, none, some w264, some w168, some w1374, some w1143, some w1524, some w1130, none, none, none, none,
  none, some w308, some w169, some w1504, some w2394, none, none, none, none, none, none, none,
  some w336, some w174, none, none, none, none, none, none, none, none, none, some w385,
  some w167, none, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  some w7777, none, none, none, some w2283, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w11078, none, none, none, some w5782, none,
  none, none, none, none, none, none, none, none, some w14727
]
private def group17_pathWords10 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298141119265, 361691126305, 434923674145, 517986403105, 0, 654768957985,
  728121033505, 0, 0, 0, 298141119250, 0, 0, 517986403090, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  517981943380, 591129704020, 661982312020, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 654825362245, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18633818913, 23263212321, 27182799393, 32267135521, 36950065953,
  40926266145, 45507564593, 0, 0, 14049315234, 18633818898, 23263212306, 27182729634, 32374150194,
  36950065938, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 32373880404, 36945606228, 40926585140, 43507021396, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36350071621, 40926585669, 0, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 1453949729, 0, 0,
  0, 2590327585, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1453950772, 0, 0, 0, 2557911604, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2590475077
]⟩

private def group17_seed10 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19963151798823, group17_pathWords10, 3, [0, 3, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group17_pathWords10.checked 19963151798823 = true from checked_of_cells (cells := group17_pathCells10) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells11 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w415, some w8682, some w390, some w10438, some w152, some w11, none, none,
  none, some w2, none, none, none, none, some w151, none, none, none, none, none,
  some w195, some w8681, some w205, some w9467, some w31923, some w0, none, none, none, none, some w7, some w155,
  none, none, some w9473, none, none, none, none, none, none, some w4, none, none,
  some w263, none, none, none, none, none, none, none, some w5, some w185, some w9472, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, some w414, none, none, some w302, none, none,
  some w4602, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w554, none, none, some w16, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1250, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w14466, none,
  none, some w4312, none, none, some w1759, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w9115, none, none,
  some w2872, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w612
]
private def group17_pathWords11 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390562865, 457824354865, 517986402865, 591203222065, 654820287265,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  654820287250, 0, 0, 0, 0, 0, 371390562835, 457824354835, 517986402835,
  591203222035, 654804926995, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 654804922660, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 654802293670, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729120289, 0, 0, 27238441761, 0, 0,
  40925176609, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 27793179155,
  0, 0, 40926265875, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 41390589302, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 979850273, 0, 0, 1733600033, 0,
  0, 2557911841, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1737073699, 0, 0, 2590327315, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2586911830
]⟩

private def group17_seed11 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20650338566679, group17_pathWords11, 2, [0, 2, 5, 8]⟩
  ears := ⟨#[

]⟩
  edges := 18
  validPaths := (show group17_pathWords11.checked 20650338566679 = true from checked_of_cells (cells := group17_pathCells11) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells12 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1713, none, some w3432, some w70, some w152, some w11, none, none,
  none, some w2, some w1712, none, some w3431, some w69, some w151, none, none, none, none, none,
  some w195, none, some w205, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w4639, none,
  some w263, some w178, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w4980, some w6884, some w6099, some w14, some w3396, some w320, some w290,
  some w79, some w41, none, none, some w17, some w6098, some w15, some w3395, some w328, some w292, some w1201, none,
  none, none, none, none, some w280, some w554, some w1271, some w512, some w16, some w7424, none, none,
  none, none, some w73, some w22, none, none, some w639, none, none, none, none, none,
  none, some w87, some w21, some w618, some w1240, some w1168, none, none, none, none, none, none,
  some w96, some w23, none, some w918, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w3645, none, none, none, some w11144, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w24577
]
private def group17_pathWords12 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390194465, 0, 517884781345, 581519909665, 654820287265,
  728121033265, 0, 0, 0, 298089816850, 371390194450, 0, 517884781330, 581519909650,
  654820287250, 0, 0, 0, 0, 0, 371390562835, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517881281125, 0, 654825427525, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9823545905, 15677821985, 19737781025, 23211909921, 27792810785, 31764095777, 36344996641,
  40926265905, 45507564577, 0, 0, 15729124674, 19737781010, 23211909906, 27792810770, 31764095762,
  36344996626, 40926267954, 0, 0, 0, 0, 0, 23211885075, 27793179155,
  32374150179, 36950065683, 40926265875, 44686721555, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 40926589220, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36350136901, 40926589509, 43793352549, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 43774154870, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450742817, 0, 0,
  0, 2488705825, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2485205605
]⟩

private def group17_seed12 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20652485526039, group17_pathWords12, 3, [0, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group17_pathWords12.checked 20652485526039 = true from checked_of_cells (cells := group17_pathCells12) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells13 : List (Option (WordWitness 10)) := [
  none, some w10370, some w4834, some w697, some w19399, none, some w19571, some w2091, some w2615, some w2620, none, none,
  none, none, some w19398, none, some w19570, some w2090, none, some w2619, none, none, none, some w25,
  none, none, some w921, none, some w541, none, none, none, none, none, some w13303, none,
  some w5333, none, none, some w419, none, none, none, none, none, some w13331, some w19564, none,
  some w31783, none, none, none, none, none, none, none, some w13348, none, none, none,
  none, none, none, none, none, none, none, some w13380, some w19728, some w5366, none, none,
  none, none, none, none, none, none, some w13400, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w18016, some w18058, some w116, some w26513, some w15033, some w1108, some w18554,
  some w3850, some w15424, none, none, some w6090, some w121, some w26512, some w15032, some w1157, some w18553, none, some w15423,
  none, none, none, some w158, some w11300, some w1373, some w9264, some w957, some w9339, none, none, none,
  none, none, some w26510, some w18350, some w9269, some w10225, some w28305, some w1036, none, none, none, none,
  none, some w27007, some w27267, none, some w28320, some w1110, none, none, none, none, none, none,
  some w18483, some w13011, some w28304, some w7410, none, none, none, none, none, none, none, some w18670,
  some w15260, some w13164, none, none, none, none, none, none, none, none, some w18805, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w24108, none, some w24676, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w17610
]
private def group17_pathWords13 : PathTable 10 := ⟨#[
  0, 181553039665, 247084698145, 298089816625, 363570172705, 0, 516560687905, 581519971105, 654820287025,
  705825379105, 0, 0, 0, 0, 363570172690, 0, 516560687890, 581519971090,
  0, 705825379090, 0, 0, 0, 298089816595, 0, 0, 508224446995,
  0, 654820286995, 0, 0, 0, 0, 0, 371390091940, 0,
  517863548500, 0, 0, 696113460820, 0, 0, 0, 0, 0,
  444683332165, 509525334085, 0, 631673092165, 0, 0, 0, 0, 0,
  0, 0, 517863547990, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 589235373415, 631673083015, 696113448295, 0, 0,
  0, 0, 0, 0, 0, 0, 631672952440, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11380492593, 15439587873, 18630611745, 23257977633, 27787957025, 31764026145, 35524350753,
  40926267937, 44648928033, 0, 0, 15442793634, 18630611730, 23257977618, 27787957010, 31764026130,
  35524350738, 0, 44648928018, 0, 0, 0, 18630613539, 23211581971, 27188109843,
  32285041171, 36344996371, 40874975763, 0, 0, 0, 0, 0, 23255398788,
  27792708260, 32366569044, 36827211348, 39479568260, 43546867284, 0, 0, 0, 0,
  0, 28488996933, 31845488709, 0, 39504476229, 43507091301, 0, 0, 0,
  0, 0, 0, 32366568534, 36827210838, 39479560310, 43507090518, 0, 0,
  0, 0, 0, 0, 0, 36828759399, 39479559527, 43546854759, 0,
  0, 0, 0, 0, 0, 0, 0, 39479567688, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2018153249,
  0, 2554685985, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2469021031
]⟩

private def group17_seed13 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20513989607943, group17_pathWords13, 3, [0, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group17_pathWords13.checked 20513989607943 = true from checked_of_cells (cells := group17_pathCells13) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells14 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w231, some w390, none, some w3318, some w11, none, none,
  none, some w2, none, some w661, none, none, some w7486, none, none, none, none, some w1026,
  none, some w63, some w205, none, some w1909, some w0, none, none, none, none, some w7, some w3303,
  some w9444, none, some w122, some w667, none, none, none, none, none, some w4, none, none,
  some w263, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w139, some w14, some w987, some w749, some w1523,
  some w353, some w41, none, none, some w436, some w51, some w15, some w11336, some w12954, some w12996, some w363, some w1132,
  none, none, none, some w522, none, some w2749, some w424, some w512, some w16, some w176, none, none,
  none, none, some w73, some w22, some w12953, some w502, some w639, some w1131, none, none, none, none,
  none, some w400, some w21, some w618, some w4808, none, none, none, none, none, none, none,
  some w479, some w23, none, none, none, none, none, none, none, none, none, some w662,
  some w35, none, none, none, none, none, none, none, none, none, some w711, some w37,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2063, none, none, none, none,
  some w2872, some w2166, none, none, none, none, none, none, none, none, some w2431, some w1198,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w3961
]
private def group17_pathWords14 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690940465, 517986402865, 0, 654825570865,
  728121033265, 0, 0, 0, 298089816850, 0, 444690797890, 0, 0,
  654825428290, 0, 0, 0, 0, 283826948515, 0, 444690940435, 517986402835,
  0, 654825570835, 728121033235, 0, 0, 0, 0, 371390558500, 444690928420,
  517986390820, 0, 654820651300, 728121021220, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630613553, 23211909921, 27793183777, 32374150177, 36950065713,
  40926290721, 45507564577, 0, 0, 15729124626, 18630613554, 23211909906, 27793183026, 32374149426,
  36350137666, 40926290706, 45507563826, 0, 0, 0, 17807411619, 0, 27793183251,
  32374080019, 36950065683, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32374149412, 36345360676, 40926589220, 45507563812, 0, 0, 0, 0,
  0, 27793175061, 32373936709, 36350136901, 40926589461, 0, 0, 0, 0,
  0, 0, 0, 32373940566, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1164413347, 0,
  0, 0, 0, 2590327315, 2844222739, 0, 0, 0, 0,
  0, 0, 0, 0, 2557890852, 2844222756, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736088969
]⟩

private def group17_seed14 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨21200093856471, group17_pathWords14, 3, [2, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group17_pathWords14.checked 21200093856471 = true from checked_of_cells (cells := group17_pathCells14) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells15 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w100, some w390, none, some w2224, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w310,
  none, some w63, some w205, none, some w1909, some w0, none, none, none, none, some w7, some w852,
  some w1985, none, some w8722, some w67, none, none, none, none, none, some w4, none, none,
  some w263, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w8468, some w8469, some w3822, some w14, some w1601, some w2293, some w4356,
  some w13115, some w141, none, none, some w17, some w51, some w15, some w1600, some w2292, none, some w13114, some w142,
  none, none, none, some w4564, some w2667, some w1321, some w424, some w512, some w16, some w92, none, none,
  none, none, some w73, some w22, some w2021, some w3407, some w162, some w365, none, none, none, none,
  none, some w87, some w9279, some w618, some w1240, some w919, none, none, none, none, none, none,
  some w8525, some w23, none, none, none, none, none, none, none, none, none, some w8557,
  some w35, none, none, none, none, none, none, none, none, none, some w8589, some w37,
  none, none, none, none, none, none, none, none, none, some w8613, none, none,
  none, none, none, none, none, none, none, none, none, none, some w2655, none,
  none, none, none, none, none, some w1815, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2115
]
private def group17_pathWords15 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 444690813985, 517986402865, 0, 654825444385,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 299196965395, 0, 444690940435, 517986402835,
  0, 654825570835, 728121033235, 0, 0, 0, 0, 371390558500, 444690936100,
  517986398500, 0, 654825566500, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10327008561, 14404843041, 18699810337, 23211909921, 27793183521, 32374149921, 36350153761,
  40926597921, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27793183506, 32374149906,
  0, 40926597906, 45507564306, 0, 0, 0, 18699810339, 24319058451, 27793183779,
  32374080019, 36950065683, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32374075684, 36950061348, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793175109, 32374137141, 36350136901, 40926589509, 45507551541, 0, 0, 0,
  0, 0, 0, 32374075686, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36948873831, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41426167416, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44343388041, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 983070241, 0, 0, 0, 0,
  0, 0, 2844222001, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2844221971
]⟩

private def group17_seed15 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨21200093858583, group17_pathWords15, 3, [0, 2, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group17_pathWords15.checked 21200093858583 = true from checked_of_cells (cells := group17_pathCells15) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells16 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w241, none, some w120, some w713, none, some w4204, some w13, none, none,
  some w26, some w240, some w15547, some w119, some w712, none, some w4203, some w12, none, none, none, none,
  none, some w731, some w1038, none, some w7487, some w56, none, none, none, none, some w5884, none,
  some w5894, none, some w550, none, none, none, none, none, none, some w31, some w8043, none,
  some w834, some w374, none, none, none, none, none, none, some w8041, none, none, none,
  none, none, none, none, none, none, none, some w8706, none, none, none, none,
  none, none, none, none, none, none, some w8731, none, none, none, none, none,
  none, none, none, none, none, some w8750, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w6444, some w2492, some w7331, some w1260, some w1287,
  some w80, some w449, none, none, none, some w3823, some w2491, some w1845, some w1259, some w1314, some w85, some w8643,
  none, none, none, none, none, some w1354, some w1446, some w1946, some w13116, some w93, none, none,
  none, none, some w12846, some w82, some w8526, some w10247, some w1315, some w546, none, none, none, none,
  none, some w239, some w86, some w8560, some w564, some w1274, none, none, none, none, none, none,
  some w12949, some w18750, none, none, none, none, none, none, none, none, none, some w13047,
  some w15349, none, none, none, none, none, none, none, none, none, some w13149, some w15415,
  none, none, none, none, none, none, none, none, none, some w13200, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w14535, none,
  none, none, some w3812, some w806, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w11170, some w4131, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w17830
]
private def group17_pathWords16 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 299196965665, 0, 444690940705, 517986403105, 0, 654825571105,
  728121033505, 0, 0, 251665994770, 299196965650, 389104940050, 444690940690, 517986403090, 0,
  654825571090, 728121033490, 0, 0, 0, 0, 0, 444690940195, 517986402595,
  0, 654825570595, 728121032995, 0, 0, 0, 0, 389104939540, 0,
  517985415700, 0, 654820651540, 0, 0, 0, 0, 0, 0,
  444690800965, 517986263365, 0, 654825431365, 728120893765, 0, 0, 0, 0,
  0, 0, 517985276470, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591183029095, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662835443320, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 709762443145,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18699810353, 24319058721, 27793183793, 32374080289, 36950065953,
  40926266145, 45507564593, 0, 0, 0, 18699810354, 24319058706, 27793175570, 32374080274,
  36950065938, 40926266130, 45507556370, 0, 0, 0, 0, 0, 27793183763,
  32374150163, 36950065443, 40926598163, 45507564563, 0, 0, 0, 0, 24319058708,
  27793175060, 32374141460, 36949078548, 40926589460, 45507555860, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36949926213, 40926126405, 45507555653, 0, 0, 0,
  0, 0, 0, 32374079798, 36948939318, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36948939623, 41427215207, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41427220088, 44360152696,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44360230793, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1519941170, 0,
  0, 0, 2590327570, 2844222226, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2590187845, 2844222277, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2772658057
]⟩

private def group17_seed16 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨21200093860399, group17_pathWords16, 3, [1, 4, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group17_pathWords16.checked 21200093860399 = true from checked_of_cells (cells := group17_pathCells16) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells17 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w8682, some w390, some w10438, some w3318, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, some w8681, some w205, some w9467, some w1909, some w0, none, none, none, none, some w7, some w155,
  none, none, some w122, none, none, none, none, none, none, some w4, none, none,
  some w263, none, none, none, none, none, none, none, some w5, some w185, some w9472, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w14, some w302, some w749, some w11455,
  some w353, some w41, none, none, some w17, some w273, some w15, some w303, none, none, some w363, none,
  none, none, none, none, none, some w12893, some w424, some w512, some w16, some w333, none, none,
  none, none, some w432, some w22, none, some w502, some w4367, none, none, none, none, none,
  none, some w87, some w21, some w618, some w1240, none, none, none, none, none, none, none,
  some w96, some w23, some w1250, none, none, none, none, none, none, none, none, some w286,
  some w35, none, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2659, some w10038, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w5499
]
private def group17_pathWords17 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 457824354865, 517986402865, 591203222065, 654825570865,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 457824354835, 517986402835,
  591203222035, 654825570835, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 654820651300, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 654802293670, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23211909921, 27238441761, 32374150177, 36950201377,
  40926290721, 45507564577, 0, 0, 15729124674, 18648507154, 23211909906, 27238441746, 0,
  0, 40926290706, 0, 0, 0, 0, 0, 0, 28614022179,
  32374080019, 36950065683, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 0, 36345360676, 40925540644, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36350136901, 40926589509, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390589302, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2271585057, 2557846305, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586985848
]⟩

private def group17_seed17 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨21200094380567, group17_pathWords17, 3, [0, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group17_pathWords17.checked 21200094380567 = true from checked_of_cells (cells := group17_pathCells17) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells18 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, none, some w788, some w977, none, some w7488, some w50, none, none, none, some w8002,
  none, some w731, some w1038, none, some w7487, some w56, none, none, none, none, some w27, some w344,
  none, some w311, some w550, none, none, none, none, none, none, some w31, none, none,
  some w834, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w971, some w130, some w139, some w14, none, none, none,
  some w353, none, none, none, some w436, some w7308, some w15, some w1343, some w1445, some w2341, some w363, some w88,
  none, none, none, some w6096, some w11304, some w1354, some w1446, some w1946, some w13116, some w93, none, none,
  none, none, some w201, some w82, some w895, some w997, some w1315, none, none, none, none, none,
  none, some w400, some w86, some w1422, some w4808, none, none, none, none, none, none, none,
  some w479, some w90, some w28543, none, none, none, none, none, none, none, none, some w662,
  some w113, none, none, none, none, none, none, none, none, none, some w711, some w114,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w9097, none, none, none, none,
  some w611, none, none, none, none, none, none, none, none, none, some w10043
]
private def group17_pathWords18 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 444690940210, 517986402610, 0,
  654825570610, 728121033010, 0, 0, 0, 298141118755, 0, 444690940195, 517986402595,
  0, 654825570595, 728121032995, 0, 0, 0, 0, 371390558740, 444690800980,
  0, 591147398740, 654820651540, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 654825431365, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004881, 15729124673, 18630613553, 23211909921, 0, 0, 0,
  40926290721, 0, 0, 0, 15729124626, 18633819922, 23211909906, 27793183762, 32374150162,
  36950065458, 40926290706, 45507564562, 0, 0, 0, 18633819923, 23263211811, 27793183763,
  32374150163, 36950065443, 40926598163, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 32373940564, 36345360916, 40926589460, 0, 0, 0, 0, 0,
  0, 27793175061, 32373940549, 36350140741, 40926589461, 0, 0, 0, 0,
  0, 0, 0, 32373940566, 36946711638, 40920824406, 0, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1168738067, 0,
  0, 0, 0, 2557891603, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2557911828
]⟩

private def group17_seed18 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨21200093889103, group17_pathWords18, 3, [2, 3, 8]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group17_pathWords18.checked 21200093889103 = true from checked_of_cells (cells := group17_pathCells18) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells19 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w1776, none, some w120, some w713, none, some w4204, some w13, none, none,
  none, some w1775, none, some w119, some w712, none, some w4203, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w490,
  none, some w426, some w428, none, none, none, none, none, none, some w66, none, none,
  some w1029, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w942, some w1090, some w2248, some w2441, some w1601, some w1260, some w1287,
  some w80, some w141, none, none, some w183, some w2247, some w2594, some w1600, some w1259, some w1314, some w85, some w142,
  none, none, none, some w158, some w111, none, none, none, some w1167, none, none, none,
  none, none, some w264, some w168, some w1322, some w1584, some w1524, none, none, none, none, none,
  none, some w752, some w169, some w1504, some w6493, none, none, none, none, none, none, none,
  some w862, some w174, some w9342, none, none, none, none, none, none, none, none, some w1053,
  some w167, none, none, none, none, none, none, none, none, none, some w1129, some w161,
  none, none, none, none, none, none, none, none, none, some w1202, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w17269, none, none,
  none, none, some w3812, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w5782
]
private def group17_pathWords19 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298141119265, 0, 444690940705, 517986403105, 0, 654825571105,
  728121033505, 0, 0, 0, 298141119250, 0, 444690940690, 517986403090, 0,
  654825571090, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 444690731860,
  0, 591129704020, 654820647220, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 654825362245, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157361, 14335646241, 18699809569, 23263212321, 27793183521, 32374080289, 36950065953,
  40926266145, 45507564321, 0, 0, 14049315234, 18699809554, 23263212306, 27793183506, 32374080274,
  36950065938, 40926266130, 45507564306, 0, 0, 0, 18630613539, 23211909651, 0,
  0, 0, 40926290451, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 32373871444, 36345356596, 40926585140, 0, 0, 0, 0, 0,
  0, 27793170741, 32373871429, 36350071621, 40926585141, 0, 0, 0, 0,
  0, 0, 0, 32373871446, 36945605718, 40922851926, 0, 0, 0,
  0, 0, 0, 0, 0, 36945605991, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373881976, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506821001, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1168536338, 0, 0,
  0, 0, 2590327570, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2557911604
]⟩

private def group17_seed19 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨21062655034151, group17_pathWords19, 3, [1, 3, 8]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group17_pathWords19.checked 21062655034151 = true from checked_of_cells (cells := group17_pathCells19) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells20 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w241, some w704, some w120, some w713, none, some w4204, some w13, none, none,
  none, some w240, none, some w119, some w712, none, some w4203, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, none,
  some w265, some w426, some w428, none, none, none, none, none, none, some w66, none, none,
  some w1029, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2248, some w2492, some w2388, some w1260, some w1287,
  some w80, some w449, none, none, some w183, some w2247, some w2491, some w2495, some w1259, some w1314, some w85, some w204,
  none, none, none, some w158, some w111, none, none, none, some w1167, none, none, none,
  none, none, some w264, some w168, some w1374, some w1584, some w1524, none, none, none, none, none,
  none, some w308, some w169, some w1504, some w2394, none, none, none, none, none, none, none,
  some w336, some w174, some w9342, none, none, none, none, none, none, none, none, some w385,
  some w167, none, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w17269, none, none,
  none, none, some w3812, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w5782
]
private def group17_pathWords20 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 299196965665, 361691126305, 444690940705, 517986403105, 0, 654825571105,
  728121033505, 0, 0, 0, 299196965650, 0, 444690940690, 517986403090, 0,
  654825571090, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  517981943380, 591129704020, 654820647220, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 654825362245, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18699809569, 24319058721, 27289744161, 32374080289, 36950065953,
  40926266145, 45507564593, 0, 0, 14049315234, 18699809554, 24319058706, 27289744146, 32374080274,
  36950065938, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 0,
  0, 0, 40926290451, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 32373880404, 36345356596, 40926585140, 0, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36350071621, 40926585669, 0, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 40922851926, 0, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1168536338, 0, 0,
  0, 0, 2590327570, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2557911604
]⟩

private def group17_seed20 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨21062655037991, group17_pathWords20, 3, [1, 3, 8]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group17_pathWords20.checked 21062655037991 = true from checked_of_cells (cells := group17_pathCells20) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells21 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w241, some w704, some w120, some w713, none, some w4204, some w13, none, none,
  none, some w240, none, some w119, some w712, none, some w4203, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, none,
  some w265, none, some w428, none, none, none, none, none, none, some w66, none, none,
  some w1029, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w18116, some w2492, some w18338, some w1260, some w1287,
  some w80, some w449, none, none, some w183, some w18115, some w2491, some w4779, some w1259, some w1314, some w85, some w204,
  none, none, none, some w158, some w111, none, none, none, some w1167, none, none, none,
  none, none, some w264, some w168, some w1374, some w1584, some w1524, some w1130, none, none, none, none,
  none, some w308, some w169, some w1504, some w2394, none, none, none, none, none, none, none,
  some w336, some w174, none, none, none, none, none, none, none, none, none, some w385,
  some w167, none, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  some w23786, none, none, none, some w2283, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w14536, none, none, none, some w5782, none,
  none, none, none, none, none, none, none, none, some w14727
]
private def group17_pathWords21 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 299196965665, 361691126305, 444690940705, 517986403105, 0, 654825571105,
  728121033505, 0, 0, 0, 299196965650, 0, 444690940690, 517986403090, 0,
  654825571090, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  517981943380, 0, 654820647220, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 654825362245, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18696602401, 24319058721, 27786500641, 32374080289, 36950065953,
  40926266145, 45507564593, 0, 0, 14049315234, 18696602386, 24319058706, 27793183794, 32374080274,
  36950065938, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 0,
  0, 0, 40926290451, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 32373880404, 36345356596, 40926585140, 43507021396, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36350071621, 40926585669, 0, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 1516733217, 0, 0,
  0, 2590327585, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1519941172, 0, 0, 0, 2557911604, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2590475077
]⟩

private def group17_seed21 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨21062663295527, group17_pathWords21, 3, [0, 3, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group17_pathWords21.checked 21062663295527 = true from checked_of_cells (cells := group17_pathCells21) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells22 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w1776, none, some w120, some w713, none, some w4204, some w13, none, none,
  none, some w1775, none, some w119, some w712, none, some w4203, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, none,
  none, some w426, some w428, none, none, none, none, none, none, some w66, none, none,
  some w1029, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2248, some w2441, some w2388, some w1260, some w1287,
  some w80, some w449, none, none, some w183, some w2247, some w2594, some w2495, some w1259, some w1314, some w85, some w204,
  none, none, none, some w158, some w111, none, none, none, some w1167, none, none, none,
  none, none, some w264, some w168, some w11369, some w1584, some w1524, some w1130, none, none, none, none,
  none, some w308, some w169, some w1504, some w2394, none, none, none, none, none, none, none,
  some w336, some w174, some w9342, none, none, none, none, none, none, none, none, some w385,
  some w167, none, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w6854, some w5782, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w9153
]
private def group17_pathWords22 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298141119265, 0, 444690940705, 517986403105, 0, 654825571105,
  728121033505, 0, 0, 0, 298141119250, 0, 444690940690, 517986403090, 0,
  654825571090, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 591129704020, 654820647220, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 654825362245, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18699809569, 23263212321, 27289744161, 32374080289, 36950065953,
  40926266145, 45507564593, 0, 0, 14049315234, 18699809554, 23263212306, 27289744146, 32374080274,
  36950065938, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 0,
  0, 0, 40926290451, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 32263808596, 36345356596, 40926585140, 43507021396, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36350071621, 40926585669, 0, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 40922851926, 0, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271879476, 2557911604, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2590327672
]⟩

private def group17_seed22 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨21062663422503, group17_pathWords22, 3, [3, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group17_pathWords22.checked 21062663422503 = true from checked_of_cells (cells := group17_pathCells22) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells23 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, none, some w152, none, none, none,
  some w26, some w2, some w769, some w5610, some w977, none, some w151, some w50, none, none, none, some w25,
  some w1010, some w5889, some w1038, none, some w541, some w56, none, none, none, none, some w27, some w344,
  none, none, some w4035, none, none, none, none, none, none, some w31, none, none,
  some w834, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w209, some w14, none, none, some w290,
  some w3850, none, none, none, some w436, some w6892, some w15, some w6460, some w1445, some w292, some w18902, some w88,
  none, none, none, some w5801, some w111, some w6461, some w1446, some w957, some w18903, some w93, none, none,
  none, none, some w563, some w82, some w895, some w11421, some w1315, none, none, none, none, none,
  none, some w400, some w86, some w1422, some w4808, none, none, none, none, none, none, none,
  some w479, some w90, none, none, none, none, none, none, none, none, none, some w662,
  some w113, none, none, none, none, none, none, none, none, none, some w711, some w114,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, some w5480, some w17287,
  none, none, none, none, some w1759, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2063, none, none, none, none,
  some w3516, none, none, none, none, none, none, none, none, none, some w7277
]
private def group17_pathWords23 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 0, 654820287265,
  0, 0, 0, 251665994770, 298089816850, 371390562610, 444690878770, 517986402610, 0,
  654820287250, 728121033010, 0, 0, 0, 298089816595, 371390562595, 444690878755, 517986402595,
  0, 654820286995, 728121032995, 0, 0, 0, 0, 371390558740, 444690800980,
  0, 0, 654825431380, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 654825431365, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630613537, 23211909921, 0, 0, 36344996641,
  40926267937, 0, 0, 0, 15729124626, 20024091922, 23211909906, 27793179922, 32374150162,
  36344996626, 40926594322, 45507564562, 0, 0, 0, 20024091923, 23211909651, 27793179923,
  32374150163, 36344996371, 40926594323, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 32373940564, 36350140756, 40926589460, 0, 0, 0, 0, 0,
  0, 27793175061, 32373940549, 36350140741, 40926589461, 0, 0, 0, 0,
  0, 0, 0, 32373940566, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 983070289, 1251505745, 0, 0, 0,
  0, 2557911841, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1164413347, 0,
  0, 0, 0, 2557911571, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2557911572
]⟩

private def group17_seed23 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20787776995919, group17_pathWords23, 3, [0, 2, 3, 8]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group17_pathWords23.checked 20787776995919 = true from checked_of_cells (cells := group17_pathCells23) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells24 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, some w59, some w2460, some w388, some w542, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w7, none,
  none, some w630, none, some w67, none, none, none, none, none, some w4, none, some w118,
  none, some w18, none, none, none, none, none, none, some w5, some w1112, some w126, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1443, some w14, some w1688, some w281, some w1707,
  some w1448, some w141, none, none, some w17, some w51, some w15, some w373, some w254, some w1706, some w3067, some w142,
  none, none, none, none, none, some w277, none, some w1159, some w16, some w92, none, none,
  none, none, some w73, some w22, none, some w2544, some w162, some w165, none, none, none, none,
  none, some w87, some w21, some w2448, some w160, some w189, none, none, none, none, none, none,
  some w96, some w28195, some w181, some w5878, none, none, none, none, none, none, none, some w1355,
  some w35, none, none, none, none, none, none, none, none, none, some w1449, some w37,
  none, none, none, none, none, none, none, none, none, some w1625, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, none, some w5495, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w24491
]
private def group17_pathWords24 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 517983327265, 591218824225, 654885409825,
  728120906785, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591218946340, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 591218807365, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 591215535190, 654885069910, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18583488289, 23211909921, 27173422881, 32373953569, 36951184161,
  40926139425, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27793175874, 32373957954,
  36951184146, 40930338114, 45507564306, 0, 0, 0, 0, 0, 27181681059,
  0, 36951184419, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36951175460, 40926261540, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36950970949, 40926122565, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36950918454, 40922850390, 45507298614, 0, 0,
  0, 0, 0, 0, 0, 36946990119, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41396028024, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43861157769, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 0,
  2309448481, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309431606
]⟩

private def group17_seed24 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22299605685015, group17_pathWords24, 3, [0, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group17_pathWords24.checked 22299605685015 = true from checked_of_cells (cells := group17_pathCells24) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells25 : List (Option (WordWitness 10)) := [
  none, some w658, some w740, some w3, some w1362, some w84, some w11684, some w31740, some w11730, some w4867, none, none,
  none, some w2, some w1361, some w83, none, none, none, none, none, none, none, some w664,
  some w30385, some w1953, none, some w1635, none, some w741, none, none, none, none, some w4189, none,
  some w72, none, some w746, none, none, none, none, none, none, some w3705, some w1244, some w252,
  some w8066, none, none, none, none, none, none, none, none, none, some w260, none,
  none, none, none, none, none, none, none, some w186, none, none, none, none,
  none, none, none, none, none, none, some w429, none, none, none, none, none,
  none, none, none, none, none, some w530, none, none, none, none, none, none,
  none, none, none, none, none, some w11244, some w14892, some w340, some w202, some w2387, some w27113, some w28200,
  some w6147, some w4831, none, none, some w3142, some w359, some w203, some w2386, none, none, none, none,
  none, none, none, some w14937, some w18180, some w26652, some w11344, some w28202, some w2895, some w15502, none, none,
  none, none, some w7313, some w5247, some w582, some w3405, some w5846, some w326, none, none, none, none,
  none, some w6105, some w15120, some w11425, some w18910, some w2126, none, none, none, none, none, none,
  none, some w27525, some w7404, some w3411, none, none, none, none, none, none, none, some w2502,
  some w2024, none, none, none, none, none, none, none, none, none, some w2546, some w1769,
  none, none, none, none, none, none, none, none, none, some w2300, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w17532, some w24788, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w24921
]
private def group17_pathWords25 : PathTable 10 := ⟨#[
  0, 164625947185, 251665864225, 298089816865, 370567389985, 434991899425, 499661707825, 591216861745, 653478099505,
  728118944305, 0, 0, 0, 298089816850, 370567389970, 434991899410, 0, 0,
  0, 0, 0, 0, 0, 298091905555, 370569478675, 434993988115, 0,
  591216861715, 0, 728118944275, 0, 0, 0, 0, 369924675700, 0,
  517982987860, 0, 654885070420, 0, 0, 0, 0, 0, 0,
  421236672325, 517982987845, 591146411845, 654885070405, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 662249698390, 0, 0, 0, 0,
  0, 0, 0, 0, 591146411335, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249559160, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700388296585,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10275559985, 15729116705, 18916942625, 22675039009, 26970006305, 31241837105, 36951053857,
  40924176945, 45507434017, 0, 0, 15729116514, 18916942610, 22675038994, 26970006290, 0,
  0, 0, 0, 0, 0, 0, 18919031315, 22677127699, 26972094995,
  31228856739, 36951056915, 40924176915, 45507437075, 0, 0, 0, 0, 23122843764,
  26327292020, 32373941844, 36409779796, 40930322004, 43774408276, 0, 0, 0, 0,
  0, 26368116549, 32373941829, 36409779781, 40930321989, 43774408261, 0, 0, 0,
  0, 0, 0, 0, 34917217366, 41390606150, 43774407766, 0, 0,
  0, 0, 0, 0, 0, 36946732359, 41390597447, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391903864, 43774268536,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43795171209, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2275616325, 2586912325, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2591315496
]⟩

private def group17_seed25 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22299609950727, group17_pathWords25, 3, [4, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group17_pathWords25.checked 22299609950727 = true from checked_of_cells (cells := group17_pathCells25) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells26 : List (Option (WordWitness 10)) := [
  none, some w753, some w1, some w314, some w792, some w3428, none, some w76, some w38, some w13, none, none,
  none, some w313, none, none, none, some w75, none, some w12, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w276, none,
  none, some w630, none, some w67, none, none, none, none, none, some w175, none, none,
  none, none, none, none, none, none, none, none, some w179, some w1112, some w180, some w91,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w144, none, none, none, none, none,
  none, none, none, none, none, some w425, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w6095, some w2490, some w18366, some w10197, some w1707,
  some w80, some w141, none, none, some w17, some w3143, some w2489, some w15051, none, some w1706, some w85, some w142,
  none, none, none, none, none, none, none, some w1159, some w16, some w92, none, none,
  none, none, some w3826, some w2888, none, some w3847, some w162, some w365, none, none, none, none,
  none, some w3397, some w2891, some w2448, some w2898, some w189, none, none, none, none, none, none,
  some w3837, some w471, some w181, some w2991, none, none, none, none, none, none, none, some w115,
  some w170, some w619, none, none, none, none, none, none, none, none, some w3852, some w2680,
  none, none, none, none, none, none, none, none, none, some w5865, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w6845, none, none, some w772, some w2663, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1386, some w6875, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w17858
]
private def group17_pathWords26 : PathTable 10 := ⟨#[
  0, 156069697585, 251665994785, 298091905825, 371423982625, 445225587745, 0, 591218950945, 662372242465,
  728121033505, 0, 0, 0, 298091905810, 0, 0, 0, 591218950930,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371423981860, 0,
  0, 591218946340, 0, 728121028900, 0, 0, 0, 0, 0,
  445225570885, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 526539367510, 591215535190, 663441450070, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 663410188600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 718958367625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630744113, 23213998881, 27826598945, 32908727329, 36951184161,
  40926266145, 45507564321, 0, 0, 15729124674, 18630744114, 23213998866, 27826599234, 0,
  36951184146, 40926266130, 45507564306, 0, 0, 0, 0, 0, 0,
  0, 36951184419, 40926265875, 45507564579, 0, 0, 0, 0, 23213998884,
  27826598180, 0, 36951184164, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27826598469, 32908710469, 36950970949, 41465090629, 45507351109, 0, 0, 0,
  0, 0, 0, 32908715094, 36409779286, 40922850390, 44966159446, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 41463136824, 44934897976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44934898569, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1739162401, 0,
  0, 2557891361, 2808431393, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2553357398, 2805015638, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2808431497
]⟩

private def group17_seed26 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22299614004023, group17_pathWords26, 3, [0, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group17_pathWords26.checked 22299614004023 = true from checked_of_cells (cells := group17_pathCells26) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells27 : List (Option (WordWitness 10)) := [
  none, some w753, some w1, some w314, none, some w3428, none, some w107, some w38, some w750, none, none,
  none, some w313, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w276, none,
  none, some w630, none, some w67, none, none, none, none, none, some w175, none, none,
  none, none, none, none, none, none, none, none, some w179, some w1112, some w180, some w91,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w144, none, none, none, none, none,
  none, none, none, none, none, some w425, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1443, some w2490, some w1688, some w10197, some w1707,
  some w11539, some w141, none, none, some w17, some w3143, some w2489, some w15051, none, some w1706, some w267, some w142,
  none, none, none, none, none, some w11316, none, some w1159, some w16, some w92, none, none,
  none, none, some w3826, some w2888, none, some w3847, some w162, some w365, none, none, none, none,
  none, some w3397, some w2891, some w2448, some w2898, some w189, none, none, none, none, none, none,
  some w3837, some w10250, some w181, some w1195, none, none, none, none, none, none, none, some w115,
  some w170, some w619, none, none, none, none, none, none, none, none, some w3852, some w2680,
  none, none, none, none, none, none, none, none, none, some w5865, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w6845, none, none, some w772, some w14797, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w12612, some w3055, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w25378
]
private def group17_pathWords27 : PathTable 10 := ⟨#[
  0, 156069697585, 251665994785, 298091905825, 0, 445225587745, 0, 591152960545, 662372242465,
  728055043105, 0, 0, 0, 298091905810, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371423981860, 0,
  0, 591218946340, 0, 728121028900, 0, 0, 0, 0, 0,
  445225570885, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 526539367510, 591215535190, 663441450070, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 663410188600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 718958367625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18583488289, 23213998881, 27173422881, 32908727329, 36951184161,
  41465107489, 45507564321, 0, 0, 15729124674, 18630744114, 23213998866, 27826599234, 0,
  36951184146, 41398265154, 45507564306, 0, 0, 0, 0, 0, 27181689219,
  0, 36951184419, 40926265875, 45507564579, 0, 0, 0, 0, 23213998884,
  27826598180, 0, 36951184164, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27826598469, 32908710469, 36950970949, 41465090629, 45507351109, 0, 0, 0,
  0, 0, 0, 32908715094, 36950905686, 40922850390, 45507285846, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 41463136824, 44934897976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44934898569, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1739162401, 0,
  0, 2557891361, 2810401825, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2557612886, 2844205910, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2804175753
]⟩

private def group17_seed27 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22299614069527, group17_pathWords27, 3, [0, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group17_pathWords27.checked 22299614069527 = true from checked_of_cells (cells := group17_pathCells27) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells28 : List (Option (WordWitness 10)) := [
  none, some w439, some w4833, some w3, some w137, none, some w627, some w76, some w485, some w13, none, none,
  none, some w2, some w136, none, none, some w75, none, some w12, none, none, none, some w664,
  some w19383, none, none, none, none, none, none, none, none, none, some w2222, none,
  none, none, some w62, none, none, none, none, none, none, some w1856, some w31205, none,
  some w1101, none, none, none, none, none, none, none, some w1714, none, some w1717, none,
  none, none, none, none, none, none, none, none, none, some w325, none, none,
  none, none, none, none, none, none, some w212, none, none, none, none, none,
  none, none, none, none, none, some w1023, none, none, none, none, none, none,
  none, none, none, none, none, some w25863, some w25950, some w340, some w14, some w12852, some w12902, some w7385,
  some w80, some w1275, none, none, some w12763, some w359, some w15, none, some w1619, some w7384, some w85, some w1349,
  none, none, none, some w14937, some w3269, none, none, none, none, none, none, none,
  none, none, some w12831, some w12883, none, some w7361, some w584, some w326, none, none, none, none,
  none, some w12884, some w12960, some w18545, some w13155, some w2126, none, none, none, none, none, none,
  some w27479, none, some w28929, some w13207, none, none, none, none, none, none, none, none,
  some w2213, some w9401, none, none, none, none, none, none, none, none, some w28921, some w13205,
  none, none, none, none, none, none, none, none, none, some w29597, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w5767, none, none, none, some w4122, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w24923
]
private def group17_pathWords28 : PathTable 10 := ⟨#[
  0, 174390137905, 224789174305, 298089816865, 362514326305, 0, 508219267105, 591218950945, 662303045665,
  728121033505, 0, 0, 0, 298089816850, 362514326290, 0, 0, 591218950930,
  0, 728121033490, 0, 0, 0, 298091905555, 362516414995, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371423977780, 0,
  0, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  445225505605, 526538323045, 0, 662249698885, 0, 0, 0, 0, 0,
  0, 0, 526538323030, 0, 663440405590, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 728031774055, 0, 0,
  0, 0, 0, 0, 0, 0, 663410192680, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 718958432905,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10899383345, 14067341345, 18916942625, 23211909921, 27182921761, 31746332705, 36951180065,
  40926266145, 45507560225, 0, 0, 14049323394, 18916942610, 23211909906, 0, 31763704194,
  36951180050, 40926266130, 45507560210, 0, 0, 0, 18919031315, 23213998611, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23213998644,
  27826594100, 0, 34917217876, 41392043604, 43774408276, 0, 0, 0, 0,
  0, 27826594629, 32908645189, 34917217861, 41465025349, 43774408261, 0, 0, 0,
  0, 0, 0, 32908645190, 0, 41465025350, 44965114966, 0, 0,
  0, 0, 0, 0, 0, 0, 40837006695, 45501985895, 0,
  0, 0, 0, 0, 0, 0, 0, 41463066920, 44934902056,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44933780105, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1416078113, 0, 0,
  0, 2557887265, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2591564613
]⟩

private def group17_seed28 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22299609686567, group17_pathWords28, 3, [0, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group17_pathWords28.checked 22299609686567 = true from checked_of_cells (cells := group17_pathCells28) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells29 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w1453, some w143, some w147, some w2403, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w664,
  none, some w218, none, some w28, none, some w0, none, none, none, none, some w7, some w109,
  some w112, none, some w1016, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w126, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w4768, some w14, some w7879, some w275, some w837,
  some w4001, some w41, none, none, some w17, some w51, some w15, none, some w289, none, some w4174, none,
  none, none, none, some w4769, some w3269, some w8498, some w3281, some w2297, some w16, some w176, none, none,
  none, none, some w73, some w4148, some w956, some w3534, some w7395, some w326, none, none, none, none,
  none, some w146, some w21, none, some w583, none, none, none, none, none, none, none,
  some w159, some w471, some w2125, some w1069, none, none, none, none, none, none, none, some w200,
  some w35, none, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w996,
  none, some w8394, none, none, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w11086, none, none, some w2433, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w11158
]
private def group17_pathWords29 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 445225714225, 508218087985, 591218950705, 653444676145,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298091905555, 0, 445225714195, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  508292641060, 0, 654285877540, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630744097, 23211909921, 27826607137, 31768290081, 36951184417,
  40892867361, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 31768290066,
  0, 40892867346, 0, 0, 0, 0, 18630744099, 23213998611, 27826606611,
  32908853779, 36951183891, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27254206756, 31768290084, 35810586916, 40892867364, 43774408276, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 40930316869, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36409779286, 40930316886, 43774138486, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164419873, 0, 1703387937, 0,
  0, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1703387940, 0, 0, 2558144804, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2558145110
]⟩

private def group17_seed29 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22299643232919, group17_pathWords29, 3, [0, 3, 5, 8]⟩
  ears := ⟨#[

]⟩
  edges := 36
  validPaths := (show group17_pathWords29.checked 22299643232919 = true from checked_of_cells (cells := group17_pathCells29) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells30 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, some w1453, some w2907, some w147, some w19751, some w11, none, none,
  some w26, some w2, some w285, some w11681, some w2834, some w1028, some w19750, some w50, none, none, none, none,
  none, some w218, none, some w28, none, some w0, none, none, none, none, some w27, none,
  some w699, none, some w11734, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, some w978, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w14, some w7879, some w275, some w837,
  some w4001, some w41, none, none, some w17, some w51, some w15, some w11340, some w289, some w1903, some w4174, some w88,
  none, none, none, none, none, some w15052, some w3281, some w1744, some w16, some w93, none, none,
  none, none, some w201, some w11327, some w2148, some w11399, some w18868, none, none, none, none, none,
  none, some w239, some w86, none, some w1726, none, none, none, none, none, none, none,
  some w232, some w1551, some w4606, some w2081, none, none, none, none, none, none, none, some w268,
  some w113, none, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w24234, some w398, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w12628
]
private def group17_pathWords30 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 445225714225, 508292641345, 591218950705, 654285877825,
  728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 445225713970, 508292641090, 591218950450,
  654285877570, 728121033010, 0, 0, 0, 0, 0, 445225714195, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  508292641300, 0, 654285877780, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 654885131350, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211909921, 27826607137, 31768290081, 36951184417,
  40892867361, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27826607122, 31768290066,
  36951184402, 40892867346, 45507564562, 0, 0, 0, 0, 0, 27826607123,
  32908853779, 36951184403, 40926265875, 45507564563, 0, 0, 0, 0, 23211909908,
  27254206996, 31768290068, 35810587156, 40892867348, 0, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 0, 40930320709, 0, 0, 0, 0,
  0, 0, 0, 32373937238, 36409840726, 40930317398, 43789867126, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2238161682, 2557891602, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586973272
]⟩

private def group17_seed30 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22299639038495, group17_pathWords30, 3, [1, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group17_pathWords30.checked 22299639038495 = true from checked_of_cells (cells := group17_pathCells30) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells31 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w2178, none, some w147, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w7, some w109,
  some w72, some w1857, some w746, some w135, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w126, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w291, some w14, some w14996, some w820, some w837,
  some w79, some w41, none, none, some w17, some w51, some w15, none, none, none, none, none,
  none, none, none, some w134, some w319, some w4147, none, some w2297, some w16, some w176, none, none,
  none, none, some w73, some w22, some w352, some w3405, some w4809, some w474, none, none, none, none,
  none, some w146, some w21, some w6133, some w583, some w588, none, none, none, none, none, none,
  some w159, some w471, some w2125, none, none, none, none, none, none, none, none, some w200,
  some w35, none, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w996,
  some w4117, some w149, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w3258, some w472, none, none, none, none,
  none, none, none, none, none, some w1787
]
private def group17_pathWords31 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 434908985905, 0, 591218950705, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  517982987860, 588967999060, 654885070420, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630611505, 23211909921, 27155528241, 31763634737, 36951184417,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  0, 0, 0, 0, 0, 0, 18630611475, 22588918179, 27181811619,
  0, 36951183891, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32373936724, 36409779796, 40930316884, 43798525524, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36810499941, 40930316869, 43774478181, 0, 0, 0,
  0, 0, 0, 32373936726, 36409779286, 40930316886, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164419873, 1450742321, 1737073441, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450848548, 1737073444, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737073445
]⟩

private def group17_seed31 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22300142357143, group17_pathWords31, 3, [0, 3, 4, 5]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group17_pathWords31.checked 22300142357143 = true from checked_of_cells (cells := group17_pathCells31) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells32 : List (Option (WordWitness 10)) := [
  none, some w753, some w1, some w314, none, some w1453, none, some w147, some w38, some w11, none, none,
  none, some w313, none, none, none, none, none, none, none, none, none, none,
  none, some w218, none, some w28, none, some w0, none, none, none, none, some w276, some w19510,
  some w112, some w1857, some w555, some w907, none, none, none, none, none, some w175, none, none,
  none, none, none, none, none, none, none, none, some w179, none, some w180, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w144, none, none, none, none, none,
  none, none, none, none, none, some w425, none, none, none, none, none, none,
  none, none, none, none, none, some w18012, some w12772, some w291, some w2490, some w12882, some w275, some w5011,
  some w11538, some w283, none, none, some w17, some w3143, some w2489, none, some w289, none, some w11537, none,
  none, none, none, some w134, none, some w12859, some w3281, some w12974, some w16, some w13206, none, none,
  none, none, some w3826, some w2888, some w956, some w3534, some w13154, some w11589, none, none, none, none,
  none, some w3397, some w2891, some w6133, some w2898, some w1851, none, none, none, none, none, none,
  some w3837, some w471, some w4617, some w2991, none, none, none, none, none, none, none, some w115,
  some w170, some w619, none, none, none, none, none, none, none, none, some w3852, some w2680,
  none, none, none, none, none, none, none, none, none, some w19179, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, none, none, some w193, some w12692, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w7281, some w14796,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w25398
]
private def group17_pathWords32 : PathTable 10 := ⟨#[
  0, 156069697585, 251665994785, 298091905825, 0, 445225714225, 0, 591218950705, 662372242465,
  728121033265, 0, 0, 0, 298091905810, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 445225714195, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371423981860, 445219158100,
  508292641060, 588967999060, 663410454820, 726406821460, 0, 0, 0, 0, 0,
  445225570885, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 526539367510, 0, 663441450070, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 663410188600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 718958367625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11181381681, 15693351201, 18630611505, 23213998881, 27820315681, 31768290081, 35340571681,
  41463153441, 43896951841, 0, 0, 15729124674, 18630744114, 23213998866, 0, 31768290066,
  0, 41463153426, 0, 0, 0, 0, 18630611475, 0, 27254231571,
  32908853779, 35810611731, 40926265875, 44935189011, 0, 0, 0, 0, 23213998884,
  27826598180, 31768290084, 35810586916, 41463153444, 44935164196, 0, 0, 0, 0,
  0, 27826598469, 32908710469, 36810499941, 41465090629, 45400426341, 0, 0, 0,
  0, 0, 0, 32908715094, 36409779286, 41465095254, 44966159446, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 41463136824, 44934897976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44935164201, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 0,
  0, 2557891617, 2808447777, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2591568164, 2808447780, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2808447785
]⟩

private def group17_seed32 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22300184298007, group17_pathWords32, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 36
  validPaths := (show group17_pathWords32.checked 22300184298007 = true from checked_of_cells (cells := group17_pathCells32) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells33 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w1453, some w1543, some w147, some w6568, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w1824,
  none, some w218, none, some w28, none, some w0, none, none, none, none, some w7, some w109,
  some w112, none, some w1016, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w126, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w12797, some w14, some w7879, some w275, some w837,
  some w4001, some w41, none, none, some w17, some w51, some w15, none, some w289, none, some w4174, none,
  none, none, none, some w14927, some w12841, some w8498, some w3281, some w2297, some w16, some w176, none, none,
  none, none, some w73, some w4148, some w956, some w3534, some w7395, some w6511, none, none, none, none,
  none, some w146, some w21, none, some w583, none, none, none, none, none, none, none,
  some w159, some w471, some w2125, some w1069, none, none, none, none, none, none, none, some w200,
  some w35, none, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w996,
  none, some w8394, none, none, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w11086, none, none, some w2433, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w12622
]
private def group17_pathWords33 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 445225714225, 507415927345, 591218950705, 654246836785,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298662191635, 0, 445225714195, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  508292641060, 0, 654285877540, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18666386977, 23211909921, 27826607137, 31768290081, 36951184417,
  40892867361, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 31768290066,
  0, 40892867346, 0, 0, 0, 0, 18666386979, 23784284691, 27826606611,
  32908853779, 36951183891, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27254206756, 31768290084, 35810586916, 40892867364, 43774277716, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 40930316869, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36409779286, 40930316886, 43774138486, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164419873, 0, 1703387937, 0,
  0, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1703387940, 0, 0, 2558144804, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2558144806
]⟩

private def group17_seed33 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22299639040663, group17_pathWords33, 3, [0, 3, 5, 8]⟩
  ears := ⟨#[

]⟩
  edges := 36
  validPaths := (show group17_pathWords33.checked 22299639040663 = true from checked_of_cells (cells := group17_pathCells33) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells34 : List (Option (WordWitness 10)) := [
  none, some w4832, some w2686, some w3, some w19406, some w976, none, some w1134, none, some w19913, none, none,
  none, some w2, some w19405, some w975, none, some w1133, none, none, none, none, none, none,
  none, none, none, some w2696, none, some w2705, none, none, none, none, some w19402, none,
  some w72, none, some w746, none, none, none, none, none, none, some w19446, some w1244, some w931,
  some w8066, some w1458, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w19666, none, some w1278, none, none,
  none, none, none, none, none, none, some w19730, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w25824, some w26072, some w340, some w4331, some w18262, some w320, some w18683,
  some w4171, some w19190, none, none, some w18065, some w359, some w4566, some w18261, some w328, some w18682, some w4363, none,
  none, none, none, none, some w6895, none, some w3279, some w27871, none, some w29638, none, none,
  none, none, some w26443, some w18253, some w582, some w3405, some w5846, some w10315, none, none, none, none,
  none, some w26613, some w15120, some w11425, some w18910, some w7976, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w27957,
  some w18821, some w10328, none, none, none, none, none, none, none, none, some w28363, some w29119,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w9101, none,
  none, some w24391, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w17532
]
private def group17_pathWords34 : PathTable 10 := ⟨#[
  0, 164628036145, 251131090465, 298089816865, 370600813345, 435025322785, 0, 589574939425, 0,
  719562564145, 0, 0, 0, 298089816850, 370600813330, 435025322770, 0, 589574939410,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  582660481555, 0, 719562564115, 0, 0, 0, 0, 369924667540, 0,
  517982987860, 0, 654885070420, 0, 0, 0, 0, 0, 0,
  421236541765, 517982987845, 581466040645, 654885070405, 700388444485, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 589574575015, 0, 700388297095, 0, 0,
  0, 0, 0, 0, 0, 0, 637100178040, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10277648945, 15695693345, 18916942625, 22708462369, 27003429665, 31764095777, 36849558305,
  39819125537, 44972660257, 0, 0, 15695693154, 18916942610, 22708462354, 27003429650, 31764095762,
  36849558290, 39819125522, 0, 0, 0, 0, 0, 22708445715, 0,
  32367796755, 36416283155, 0, 44972663315, 0, 0, 0, 0, 23122835604,
  26327283860, 32373941844, 36409779796, 40930322004, 43774277780, 0, 0, 0, 0,
  0, 26367985989, 32373941829, 36409779781, 40930321989, 43795319109, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36849193895, 39818761127, 43795171719, 0,
  0, 0, 0, 0, 0, 0, 0, 39831288440, 43774268568,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1416078098, 0,
  0, 2303097394, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2275616325
]⟩

private def group17_seed34 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22301752977927, group17_pathWords34, 3, [1, 4, 7]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group17_pathWords34.checked 22301752977927 = true from checked_of_cells (cells := group17_pathCells34) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells35 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, none, some w107, none, some w11, none, none,
  none, some w2, some w136, none, none, none, none, none, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w211, some w19719,
  some w2840, some w1913, none, none, none, none, none, none, some w5, some w1112, some w126, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w638, none, some w2448, some w583, some w189, none, none, none, none, none, none,
  none, some w18769, some w4175, some w1487, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w509, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w3259, none, some w7796, some w2068, some w9181, none, none,
  none, none, none, none, none, some w14655, some w10032, some w14832, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w4756, some w2589, none, none, none, none, none, none, none, none,
  none, some w14749
]
private def group17_pathWords35 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 0, 591152960545, 0,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 591215535205, 654885069925, 728117617765, 0, 0, 0, 0,
  0, 0, 517982987350, 591215535190, 654885069910, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27810533957, 0, 36950970949, 40930316869, 45507351109, 0, 0, 0,
  0, 0, 0, 0, 36950970950, 40930316870, 45507351110, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1738740293, 0, 2306019909, 2557678149, 2842890821, 0, 0,
  0, 0, 0, 0, 0, 2306019910, 2557678150, 2842890822, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586986104,
  2735883896, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735883897
]⟩

private def group17_seed35 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22316785492503, group17_pathWords35, 2, [4, 5, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group17_pathWords35.checked 22316785492503 = true from checked_of_cells (cells := group17_pathCells35) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells36 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w823, none, some w431, some w76, some w3002, some w13, none, none,
  none, some w2, none, none, none, some w75, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w490,
  some w72, some w31741, some w746, some w4041, none, none, none, none, none, some w66, none, some w547,
  none, some w154, none, none, none, none, none, none, some w74, none, some w525, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w942, some w1090, some w1501, some w14, none, some w2751, some w1707,
  some w80, some w141, none, none, some w183, some w51, some w15, none, some w1387, some w1706, some w85, some w142,
  none, none, none, some w158, some w111, none, some w2290, none, some w15305, none, none, none,
  none, none, some w264, some w168, some w7893, some w10251, some w28613, some w1196, none, none, none, none,
  none, some w752, some w169, some w7382, some w1182, some w919, none, none, none, none, none, none,
  some w862, some w1674, some w5845, none, none, none, none, none, none, none, none, some w1053,
  some w167, none, none, none, none, none, none, none, none, none, some w1129, some w161,
  none, none, none, none, none, none, none, none, none, some w1202, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w996,
  none, none, none, none, some w772, some w2663, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w3380, some w2875,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1231
]
private def group17_pathWords36 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 361760323105, 0, 517983196705, 591218950945, 654885279265,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 591218950930,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 444690731860,
  517982987860, 591218742100, 654885070420, 728120824660, 0, 0, 0, 0, 0,
  444690731845, 0, 591218742085, 0, 728120824645, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 654884025430, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157361, 14335646241, 18162939425, 23211909921, 0, 32373954081, 36951184161,
  40926266145, 45507564321, 0, 0, 14049315234, 18630613554, 23211909906, 0, 32373949794,
  36951184146, 40926266130, 45507564306, 0, 0, 0, 18630613539, 23211909651, 0,
  32373892419, 0, 40930272579, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 32373892404, 36951171380, 40930272564, 45507551540, 0, 0, 0, 0,
  0, 27793170741, 32373871429, 36951171381, 40926057285, 45507551541, 0, 0, 0,
  0, 0, 0, 32373871446, 36408734806, 40930251606, 0, 0, 0,
  0, 0, 0, 0, 0, 36945605991, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373881976, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506821001, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164419873, 0, 0, 0,
  0, 2557891361, 2808431393, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2557878580, 2844222004, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735892361
]⟩

private def group17_seed36 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22437044439847, group17_pathWords36, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group17_pathWords36.checked 22437044439847 = true from checked_of_cells (cells := group17_pathCells36) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells37 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w314, none, some w994, some w853, some w76, some w8715, some w13, none, none,
  none, some w313, none, none, none, some w75, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w490,
  none, some w426, some w215, none, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, none, some w525, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w942, some w1090, some w5236, some w2490, some w8489, some w10169, some w1707,
  some w80, some w141, none, none, some w183, some w3143, some w2489, some w1725, some w1871, some w1706, some w85, some w142,
  none, none, none, some w158, some w111, none, none, none, none, none, none, none,
  none, none, some w264, some w168, some w1322, some w1522, some w10276, some w1130, none, none, none, none,
  none, some w752, some w169, some w1218, some w1767, none, none, none, none, none, none, none,
  some w862, some w1674, some w5845, none, none, none, none, none, none, none, none, some w1053,
  some w167, none, none, none, none, none, none, none, none, none, some w1129, some w161,
  none, none, none, none, none, none, none, none, none, some w1202, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, none, some w250, some w772, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w17590, some w5221, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w10054
]
private def group17_pathWords37 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298091905825, 0, 434923674145, 508219136545, 591218950945, 653713111585,
  728121033505, 0, 0, 0, 298091905810, 0, 0, 0, 591218950930,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 444690731860,
  0, 591129704020, 661982312020, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 654884025430, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157361, 14335646241, 18580281889, 23213998881, 27182791201, 31762979361, 36951184161,
  40926266145, 45507564321, 0, 0, 14049315234, 18630744114, 23213998866, 27182729634, 31763696034,
  36951184146, 40926266130, 45507564306, 0, 0, 0, 18630613539, 23211909651, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 32373871444, 36945753684, 40930251604, 43507021396, 0, 0, 0, 0,
  0, 27793170741, 32373871429, 36945606501, 40930251589, 0, 0, 0, 0,
  0, 0, 0, 32373871446, 36408734806, 40930251606, 0, 0, 0,
  0, 0, 0, 0, 0, 36945605991, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373881976, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506821001, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 0,
  2271560481, 2557891361, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2309449012, 2558140724, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2591446072
]⟩

private def group17_seed37 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22162175050535, group17_pathWords37, 3, [0, 3, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 36
  validPaths := (show group17_pathWords37.checked 22162175050535 = true from checked_of_cells (cells := group17_pathCells37) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells38 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w314, some w704, some w994, some w853, some w76, some w8715, some w13, none, none,
  none, some w313, none, none, none, some w75, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, none,
  some w265, some w426, some w1658, none, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, none, some w525, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w26168, some w2490, some w8489, none, some w15151,
  some w80, some w449, none, none, some w183, some w3143, some w2489, some w1725, some w1871, some w3283, some w85, some w204,
  none, none, none, some w158, some w111, none, none, none, none, none, none, none,
  none, none, some w264, some w168, some w1374, some w10224, some w11489, some w1130, none, none, none, none,
  none, some w308, some w169, some w1218, some w1767, none, none, none, none, none, none, none,
  some w336, some w1674, some w2505, none, none, none, none, none, none, none, none, some w385,
  some w167, none, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, none, some w250, some w24661, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w17531, some w5221, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w10054
]
private def group17_pathWords38 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298091905825, 361691126305, 434923674145, 508219136545, 591218950945, 653713111585,
  728121033505, 0, 0, 0, 298091905810, 0, 0, 0, 591218950930,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  517981943380, 591129704020, 654884025940, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 654884025430, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18626411041, 23213998881, 27182791201, 0, 35237820961,
  40926266145, 45507564593, 0, 0, 14049315234, 18630744114, 23213998866, 27182729634, 31763696034,
  36951184434, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 32373880404, 36408735316, 40930260564, 43507021396, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36945606501, 40930251589, 0, 0, 0, 0,
  0, 0, 0, 32373879894, 36408734806, 40930260054, 0, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 0,
  2271560481, 2553707041, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2275554900, 2558140724, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2591446072
]⟩

private def group17_seed38 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22162175054375, group17_pathWords38, 3, [0, 3, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group17_pathWords38.checked 22162175054375 = true from checked_of_cells (cells := group17_pathCells38) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells39 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w314, some w3556, some w1243, some w853, some w76, some w8715, some w13, none, none,
  none, some w313, none, some w1242, none, some w75, none, some w12, none, none, none, some w25,
  none, some w322, none, none, none, none, none, none, none, none, some w77, none,
  none, some w426, some w215, none, none, none, none, none, none, some w66, none, some w967,
  none, none, none, none, none, none, none, none, some w74, some w3435, some w525, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w209, some w10128, some w8489, none, some w15151,
  some w80, some w449, none, none, some w183, some w3143, some w10127, some w12853, some w1871, some w3283, some w85, some w204,
  none, none, none, some w158, some w1120, some w1789, none, none, none, none, none, none,
  none, none, some w264, some w168, none, some w1522, some w1226, some w1130, none, none, none, none,
  none, some w308, some w169, some w5833, some w1767, none, none, none, none, none, none, none,
  some w336, some w1674, some w2505, some w7964, none, none, none, none, none, none, none, some w385,
  some w167, none, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1703, none, some w250, some w24658, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w6404, some w1670, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w10054
]
private def group17_pathWords39 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298091905825, 371317053985, 434993988385, 508219136545, 591218950945, 653713111585,
  728121033505, 0, 0, 0, 298091905810, 0, 434993988370, 0, 591218950930,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 434991899155, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 591129704020, 661982312020, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 591129692005, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 591129703510, 654884025430, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613537, 22677127969, 27182791201, 0, 35237820961,
  40926266145, 45507564593, 0, 0, 14049315234, 18630744114, 22677127954, 27187124274, 31763696034,
  36951184434, 40926266130, 45507564594, 0, 0, 0, 18630613539, 22675038739, 27186993699,
  0, 0, 0, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 0, 36945753684, 41373890132, 43507021396, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36945606469, 40930251589, 0, 0, 0, 0,
  0, 0, 0, 32373879894, 36408734806, 40930260054, 43507020886, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1699185441, 0,
  2271560481, 2553575969, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2275554390, 2585867350, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2591446072
]⟩

private def group17_seed39 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22162175312423, group17_pathWords39, 3, [0, 5, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group17_pathWords39.checked 22162175312423 = true from checked_of_cells (cells := group17_pathCells39) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells40 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w697, some w19404, some w13322, none, some w76, none, some w13, none, none,
  none, none, none, none, none, some w75, none, some w12, none, none, none, some w25,
  some w19403, some w1289, none, some w1879, none, none, none, none, none, none, some w77, none,
  none, none, none, none, none, none, none, none, none, some w66, some w1405, some w3083,
  some w7489, some w1151, none, none, none, none, none, none, some w74, none, some w525, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w2071, some w2439, some w209, some w1156, some w11320, some w10174, some w7385,
  some w80, some w1275, none, none, some w183, none, some w1174, none, none, some w7384, some w85, some w1349,
  none, none, none, some w1463, some w10129, some w18260, some w1432, some w18681, some w10260, none, none, none,
  none, none, some w264, some w168, none, none, none, none, none, none, none, none,
  none, some w308, some w169, some w13001, some w1767, some w3683, none, none, none, none, none, none,
  some w1847, some w1674, some w7946, some w2818, none, none, none, none, none, none, none, some w1979,
  some w167, none, none, none, none, none, none, none, none, none, some w2171, some w161,
  none, none, none, none, none, none, none, none, none, some w2396, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w14513, none, none, some w24390,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w10016
]
private def group17_pathWords40 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816625, 370600813105, 435025322545, 0, 591218950945, 0,
  728121033505, 0, 0, 0, 0, 0, 0, 0, 591218950930,
  0, 728121033490, 0, 0, 0, 298089816595, 370600813075, 435025322515, 0,
  589574939155, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 517981942885, 589535815525, 654884025445, 696108287845, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 654884025430, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157105, 14067210785, 18630613537, 23211885345, 27189082657, 31764095537, 36951180065,
  40926266145, 45507560225, 0, 0, 14049315234, 0, 23211885330, 0, 0,
  36951180050, 40926266130, 45507560210, 0, 0, 0, 18916942355, 22708462099, 27003429395,
  31764095507, 36849558035, 39819125267, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36408734821, 40930251589, 43541694309, 0, 0, 0,
  0, 0, 0, 32373871430, 36408734806, 40930251590, 43506767990, 0, 0,
  0, 0, 0, 0, 0, 36945605735, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373877880, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506755465, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1416077843,
  0, 0, 2303097379, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2275545925
]⟩

private def group17_seed40 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22164314022439, group17_pathWords40, 3, [2, 4, 7]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group17_pathWords40.checked 22164314022439 = true from checked_of_cells (cells := group17_pathCells40) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells41 : List (Option (WordWitness 10)) := [
  none, some w24, some w3418, some w644, some w8003, none, some w8033, some w76, some w8715, some w13, none, none,
  none, some w643, none, none, none, some w75, none, some w12, none, none, none, some w1145,
  none, none, none, none, none, none, none, none, none, none, some w1854, some w15568,
  some w6201, some w15642, some w215, none, none, none, none, none, none, some w998, none, some w1118,
  none, none, none, none, none, none, none, none, some w74, none, some w525, none,
  none, none, none, none, none, none, none, some w81, none, some w799, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w942, some w14882, some w26150, some w26509, some w8489, some w902, some w1707,
  some w80, some w141, none, none, some w11249, some w26181, some w26508, none, some w917, some w1706, some w85, some w142,
  none, none, none, some w12789, some w9222, none, none, none, none, none, none, none,
  none, none, some w12836, some w11341, some w7887, some w11435, some w15278, some w1130, none, none, none, none,
  none, some w15057, some w1480, some w15213, some w11470, none, none, none, none, none, none, none,
  some w862, some w1674, some w5845, none, none, none, none, none, none, none, none, some w1053,
  some w167, some w6506, none, none, none, none, none, none, none, none, some w1129, some w161,
  none, none, none, none, none, none, none, none, none, some w1202, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, none, none, some w772, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w24615
]
private def group17_pathWords41 : PathTable 10 := ⟨#[
  0, 182946518065, 224791132705, 298125329185, 361726638625, 0, 516274166305, 591218950945, 653713111585,
  728121033505, 0, 0, 0, 298125329170, 0, 0, 0, 591218950930,
  0, 728121033490, 0, 0, 0, 298123239955, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371925328180, 453247112020,
  524543366740, 590149194580, 661982312020, 0, 0, 0, 0, 0, 0,
  453247112005, 0, 590149194565, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 654884025430, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 696108018055, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157361, 14337735201, 18129254945, 23247422241, 27182791201, 32369885985, 36951184161,
  40926266145, 45507564321, 0, 0, 14049445794, 18632833074, 23247422226, 0, 32369885970,
  36951184146, 40926266130, 45507564306, 0, 0, 0, 18632702499, 23245333011, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23245333044,
  28327944500, 31837000532, 36884324660, 40393380692, 43507021396, 0, 0, 0, 0,
  0, 28327944501, 31837000517, 36884324661, 40393380677, 0, 0, 0, 0,
  0, 0, 0, 32373871446, 36408734806, 40930251606, 0, 0, 0,
  0, 0, 0, 0, 0, 36945605991, 41373877607, 43506821511, 0,
  0, 0, 0, 0, 0, 0, 0, 41373881976, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506821001, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 0,
  0, 2557891361, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2524586292
]⟩

private def group17_seed41 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22170764854055, group17_pathWords41, 3, [0, 3, 8]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group17_pathWords41.checked 22170764854055 = true from checked_of_cells (cells := group17_pathCells41) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells42 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w994, none, some w76, some w110, some w13, none, none,
  none, some w2, none, none, none, some w75, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w490,
  none, some w426, none, none, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, some w5618, some w525, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, some w1212, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1401, some w1704, some w369, some w14, some w8488, none, some w914,
  some w80, some w982, none, none, some w183, some w377, some w15, some w1725, none, some w988, some w85, some w1015,
  none, none, none, some w1269, some w111, none, none, none, none, none, none, none,
  none, none, some w1617, some w168, some w1322, some w28022, some w10276, none, none, none, none, none,
  none, some w752, some w169, some w11438, some w1767, none, none, none, none, none, none, none,
  some w862, some w18705, some w5845, none, none, none, none, none, none, none, none, some w1053,
  some w167, none, none, none, none, none, none, none, none, none, some w1129, some w161,
  none, none, none, none, none, none, none, none, none, some w1433, none, none,
  none, none, none, none, none, none, none, none, none, some w4530, none, some w996,
  none, none, none, some w250, none, none, none, none, none, some w3129, none, none,
  none, some w1021, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w12583
]
private def group17_pathWords42 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 434923674145, 0, 591218950945, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 591218950930,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 444690731860,
  0, 591129704020, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 590459515990, 654884025430, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 696108017560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11433038897, 14049319457, 18630681377, 23211909921, 27182733857, 0, 36899734305,
  40926266145, 45489668897, 0, 0, 14049315234, 18630681362, 23211909906, 27182729634, 0,
  36899734290, 40926266130, 45489668882, 0, 0, 0, 18630681107, 23211909651, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23212990772,
  27793170740, 32373871444, 36903719764, 40930251604, 0, 0, 0, 0, 0,
  0, 27793170741, 32373871429, 36903719749, 40930251589, 0, 0, 0, 0,
  0, 0, 0, 32373871446, 36903719766, 40930251606, 0, 0, 0,
  0, 0, 0, 0, 0, 36945605991, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373881976, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751097, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 712397873, 0, 1164419873, 0, 0, 0,
  2271560481, 0, 0, 0, 0, 0, 1164419858, 0, 0,
  0, 2271560466, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2306482484
]⟩

private def group17_seed42 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22454224438055, group17_pathWords42, 3, [0, 1, 3, 7]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group17_pathWords42.checked 22454224438055 = true from checked_of_cells (cells := group17_pathCells42) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells43 : List (Option (WordWitness 10)) := [
  none, some w24, some w3418, some w626, none, none, some w603, some w76, some w110, some w13, none, none,
  none, some w625, none, none, none, some w75, none, some w12, none, none, none, some w1145,
  none, none, none, none, none, none, none, none, none, none, some w1854, some w15568,
  none, some w15642, none, none, none, none, none, none, none, some w998, none, some w1118,
  none, none, none, none, none, none, none, none, some w74, some w5618, some w525, none,
  none, none, none, none, none, none, none, some w81, none, some w799, none, none,
  none, none, none, none, none, none, some w94, some w5363, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1401, some w14882, some w11273, some w3148, none, some w902, some w914,
  some w80, some w982, none, none, some w11249, some w11272, some w3147, none, some w917, some w988, some w85, some w1015,
  none, none, none, some w26178, some w9222, none, none, none, none, none, none, none,
  none, none, some w26502, some w11341, some w7887, some w11435, some w15278, none, none, none, none, none,
  none, some w15057, some w1480, some w15213, some w11470, none, none, none, none, none, none, none,
  some w862, some w18705, some w5845, none, none, none, none, none, none, none, none, some w1053,
  some w167, some w6506, none, none, none, none, none, none, none, none, some w1129, some w161,
  none, none, none, none, none, none, none, none, none, some w1433, none, none,
  none, none, none, none, none, none, none, none, none, some w4530, none, some w996,
  none, none, none, some w250, none, none, none, none, none, some w3129, none, none,
  none, some w1021, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w12583
]
private def group17_pathWords43 : PathTable 10 := ⟨#[
  0, 182946518065, 224791132705, 298123240225, 0, 0, 517918177825, 591218950945, 654820260385,
  728121033505, 0, 0, 0, 298123240210, 0, 0, 0, 591218950930,
  0, 728121033490, 0, 0, 0, 298123239955, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371925328180, 453247112020,
  0, 590149194580, 0, 0, 0, 0, 0, 0, 0,
  453247112005, 0, 590149194565, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 590459515990, 654884025430, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 696108018055, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 696108018040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11433038897, 14337735201, 18632647457, 23245333281, 0, 32369885985, 36899734305,
  40926266145, 45489668897, 0, 0, 14049445794, 18632647442, 23245333266, 0, 32369885970,
  36899734290, 40926266130, 45489668882, 0, 0, 0, 18632647187, 23245333011, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23244448052,
  28327944500, 31837000532, 36884324660, 40393380692, 0, 0, 0, 0, 0,
  0, 28327944501, 31837000517, 36884324661, 40393380677, 0, 0, 0, 0,
  0, 0, 0, 32373871446, 36903719766, 40930251606, 0, 0, 0,
  0, 0, 0, 0, 0, 36945605991, 41373877607, 43506821511, 0,
  0, 0, 0, 0, 0, 0, 0, 41373881976, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751097, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 712397873, 0, 1164419873, 0, 0, 0,
  2271560481, 0, 0, 0, 0, 0, 1164419858, 0, 0,
  0, 2271560466, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2306482484
]⟩

private def group17_seed43 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22462814241575, group17_pathWords43, 3, [0, 1, 3, 7]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group17_pathWords43.checked 22462814241575 = true from checked_of_cells (cells := group17_pathCells43) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells44 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w241, some w704, some w120, none, some w76, some w13409, some w13, none, none,
  none, some w240, none, some w119, none, some w75, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, none,
  some w265, some w426, some w428, none, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, none, some w525, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2248, some w2492, some w2388, some w1260, some w2446,
  some w80, some w449, none, none, some w183, some w2247, some w2491, some w2495, some w1259, some w2543, some w85, some w204,
  none, none, none, some w158, some w111, none, none, none, some w1167, none, none, none,
  none, none, some w264, some w168, some w1374, some w1584, some w2603, none, none, none, none, none,
  none, some w308, some w169, some w1218, some w1767, none, none, none, none, none, none, none,
  some w336, some w1674, some w2505, none, none, none, none, none, none, none, none, some w385,
  some w167, none, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w12474,
  none, none, none, some w250, some w6417, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w9132, some w5221, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w4319
]
private def group17_pathWords44 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 299196965665, 361691126305, 444690940705, 0, 591218950945, 654818171425,
  728121033505, 0, 0, 0, 299196965650, 0, 444690940690, 0, 591218950930,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  517981943380, 591129704020, 654820647220, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 654884025430, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18699809569, 24319058721, 27289744161, 32374080289, 36949095201,
  40926266145, 45507564593, 0, 0, 14049315234, 18699809554, 24319058706, 27289744146, 32374080274,
  36949095186, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 0,
  0, 0, 40926290451, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 32373880404, 36345356596, 40926290484, 0, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36945606501, 40930251589, 0, 0, 0, 0,
  0, 0, 0, 32373879894, 36408734806, 40930260054, 0, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1168597793, 0, 0, 0,
  2271560481, 2589356833, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271584820, 2558140724, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2585867896
]⟩

private def group17_seed44 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨23261678293543, group17_pathWords44, 3, [0, 3, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group17_pathWords44.checked 23261678293543 = true from checked_of_cells (cells := group17_pathCells44) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells45 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w314, none, some w120, some w853, some w76, some w8715, some w13, none, none,
  none, some w313, none, some w119, none, some w75, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, none,
  none, some w426, some w428, none, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, none, some w525, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2248, some w2490, some w2388, some w1260, some w2446,
  some w80, some w449, none, none, some w183, some w2247, some w2489, some w2495, some w1259, some w2543, some w85, some w204,
  none, none, none, some w158, some w111, none, none, none, some w1167, none, none, none,
  none, none, some w264, some w168, none, some w1584, some w2603, some w1130, none, none, none, none,
  none, some w308, some w169, some w1218, some w1767, none, none, none, none, none, none, none,
  some w336, some w1674, some w2505, none, none, none, none, none, none, none, none, some w385,
  some w167, none, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, none, some w250, some w6417, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w9132, some w5221, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w10054
]
private def group17_pathWords45 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298091905825, 0, 444690940705, 508219136545, 591218950945, 653713111585,
  728121033505, 0, 0, 0, 298091905810, 0, 444690940690, 0, 591218950930,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 591129704020, 654820647220, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 654884025430, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18699809569, 23213998881, 27289744161, 32374080289, 36949095201,
  40926266145, 45507564593, 0, 0, 14049315234, 18699809554, 23213998866, 27289744146, 32374080274,
  36949095186, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 0,
  0, 0, 40926290451, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 0, 36345356596, 40926290484, 43507021396, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36945606501, 40930251589, 0, 0, 0, 0,
  0, 0, 0, 32373879894, 36408734806, 40930260054, 0, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 0,
  2271560481, 2589356833, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271584820, 2558140724, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2591446072
]⟩

private def group17_seed45 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨23261686678055, group17_pathWords45, 3, [0, 3, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group17_pathWords45.checked 23261686678055 = true from checked_of_cells (cells := group17_pathCells45) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells46 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w137, none, some w713, some w76, some w4429, some w13, none, none,
  none, some w2, some w136, none, some w712, some w75, some w4428, some w12, none, none, none, some w25,
  some w744, none, none, none, none, none, none, none, none, none, some w77, none,
  none, none, none, none, none, none, none, none, none, some w66, some w1405, none,
  some w1029, none, none, none, none, none, none, none, some w74, none, some w525, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w2071, some w2439, some w340, some w14, none, some w10194, some w5830,
  some w80, some w1275, none, none, some w183, some w359, some w15, none, some w11391, some w5829, some w85, some w1349,
  none, none, none, some w1463, some w111, none, none, none, none, none, none, none,
  none, none, some w264, some w168, none, none, some w1524, none, none, none, none, none,
  none, some w308, some w169, some w1504, some w1767, none, none, none, none, none, none, none,
  some w1847, some w1674, some w7946, none, none, none, none, none, none, none, none, some w1979,
  some w167, none, none, none, none, none, none, none, none, none, some w2171, some w161,
  none, none, none, none, none, none, none, none, none, some w2396, none, none,
  none, none, none, none, none, none, none, none, none, some w4530, none, none,
  none, none, none, some w250, some w2283, none, none, none, none, none, none, none,
  none, some w1021, some w3812, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w7278
]
private def group17_pathWords46 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 362514326305, 0, 517986403105, 591218950945, 654888485665,
  728121033505, 0, 0, 0, 298089816850, 362514326290, 0, 517986403090, 591218950930,
  654888485650, 728121033490, 0, 0, 0, 298089816595, 362514326035, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 517981942885, 0, 654825362245, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 654884025430, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157105, 14067210785, 18916942625, 23211909921, 0, 32374145825, 36413195041,
  40926266145, 45507560225, 0, 0, 14049315234, 18916942610, 23211909906, 0, 32374145810,
  36413195026, 40926266130, 45507560210, 0, 0, 0, 18916942355, 23211909651, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 0, 0, 40926585140, 0, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36350071621, 40930251589, 0, 0, 0, 0,
  0, 0, 0, 32373871430, 36408734806, 40930251590, 0, 0, 0,
  0, 0, 0, 0, 0, 36945605735, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373877880, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506755465, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 712397873, 0, 0, 0, 0, 0,
  2271560481, 2590327585, 0, 0, 0, 0, 0, 0, 0,
  0, 2271560466, 2590327570, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586003064
]⟩

private def group17_seed46 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨24636067701287, group17_pathWords46, 3, [0, 1, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group17_pathWords46.checked 24636067701287 = true from checked_of_cells (cells := group17_pathCells46) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells47 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w314, some w704, none, some w713, some w76, some w4429, some w13, none, none,
  none, some w313, none, none, some w712, some w75, some w4428, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, none,
  some w265, none, some w1658, none, none, none, none, none, none, some w66, none, none,
  some w1029, none, none, none, none, none, none, none, some w74, none, some w525, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w18099, some w2490, some w8489, some w9261, some w5830,
  some w80, some w449, none, none, some w183, some w18098, some w2489, none, some w2335, some w5829, some w85, some w204,
  none, none, none, some w158, some w111, none, none, none, none, none, none, none,
  none, none, some w264, some w168, some w1374, some w10224, some w1524, some w1130, none, none, none, none,
  none, some w308, some w169, some w1504, some w1767, none, none, none, none, none, none, none,
  some w336, some w1674, some w2505, none, none, none, none, none, none, none, none, some w385,
  some w167, none, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  some w23752, none, none, none, some w2283, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w12501, none, none, none, some w5221, none,
  none, none, none, none, none, none, none, none, some w12621
]
private def group17_pathWords47 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298091905825, 361691126305, 0, 517986403105, 591218950945, 654888485665,
  728121033505, 0, 0, 0, 298091905810, 0, 0, 517986403090, 591218950930,
  654888485650, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  517981943380, 0, 654884025940, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 654825362245, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 654884025430, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18633687841, 23213998881, 27182791201, 32267135521, 36413195041,
  40926266145, 45507564593, 0, 0, 14049315234, 18633687826, 23213998866, 0, 32374150194,
  36413195026, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 32373880404, 36408735316, 40926585140, 43507021396, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36350071621, 40930251589, 0, 0, 0, 0,
  0, 0, 0, 32373879894, 36408734806, 40930260054, 0, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 1453818657, 0, 0,
  0, 2590327585, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450844468, 0, 0, 0, 2558140724, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2558141253
]⟩

private def group17_seed47 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨24361198178855, group17_pathWords47, 3, [0, 3, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group17_pathWords47.checked 24361198178855 = true from checked_of_cells (cells := group17_pathCells47) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells48 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w1776, none, some w994, some w713, some w76, some w4429, some w13, none, none,
  none, some w1775, none, none, some w712, some w75, some w4428, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, none,
  none, some w426, some w215, none, none, none, none, none, none, some w66, none, none,
  some w1029, none, none, none, none, none, none, none, some w74, none, some w525, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w18099, some w2441, some w8489, some w9261, some w5830,
  some w80, some w449, none, none, some w183, some w18098, some w2594, some w1725, some w2335, some w5829, some w85, some w204,
  none, none, none, some w158, some w111, none, none, none, none, none, none, none,
  none, none, some w264, some w168, some w11369, some w1522, some w1524, some w1130, none, none, none, none,
  none, some w308, some w169, some w1504, some w1767, none, none, none, none, none, none, none,
  some w336, some w1674, some w2505, none, none, none, none, none, none, none, none, some w385,
  some w167, none, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w17259, none, none,
  none, none, some w3812, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w5221
]
private def group17_pathWords48 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298141119265, 0, 434923674145, 517986403105, 591218950945, 654888485665,
  728121033505, 0, 0, 0, 298141119250, 0, 0, 517986403090, 591218950930,
  654888485650, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 591129704020, 661982312020, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 654825362245, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 654884025430, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18633687841, 23263212321, 27182791201, 32267135521, 36413195041,
  40926266145, 45507564593, 0, 0, 14049315234, 18633687826, 23263212306, 27182729634, 32374150194,
  36413195026, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 32263808596, 36945753684, 40926585140, 43507021396, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36350071621, 40930251589, 0, 0, 0, 0,
  0, 0, 0, 32373879894, 36408734806, 40930260054, 0, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1164604178, 0, 0,
  0, 0, 2590327570, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2558140724
]⟩

private def group17_seed48 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨24361198305831, group17_pathWords48, 3, [1, 3, 8]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group17_pathWords48.checked 24361198305831 = true from checked_of_cells (cells := group17_pathCells48) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells49 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, none, some w845, some w977, some w1028, some w6572, some w50, none, none, none, some w25,
  none, some w1527, some w1038, some w1135, some w7005, some w56, none, none, none, none, some w27, none,
  none, some w311, some w11737, none, none, none, none, none, none, some w31, none, none,
  some w834, none, none, none, none, none, none, none, some w34, none, some w978, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w209, some w14, none, none, none,
  none, none, none, none, none, some w7308, some w15, some w6456, some w1445, some w1903, some w7947, some w88,
  none, none, none, some w6096, some w111, some w3655, some w1446, some w1744, some w10282, some w93, none, none,
  none, none, some w563, some w82, none, some w2296, some w1315, none, none, none, none, none,
  none, some w675, some w86, some w1422, some w1726, none, none, none, none, none, none, none,
  some w725, some w1551, some w4370, none, none, none, none, none, none, none, none, some w781,
  some w113, none, none, none, none, none, none, none, none, none, some w768, some w114,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w7249, none, none, none, some w14642,
  some w3516, none, none, none, none, none, none, none, none, some w8416, some w8434, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w10053
]
private def group17_pathWords49 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 434890119730, 517986402610, 591218950450,
  654888485170, 728121033010, 0, 0, 0, 298089816595, 0, 434890119715, 517986402595,
  591218950435, 654888485155, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 591147398740, 654734173780, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 654825431365, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 654885131350, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630613537, 23211909921, 0, 0, 0,
  0, 0, 0, 0, 0, 18633819922, 23211909906, 27180632482, 32374150162,
  36951184402, 40930530322, 45507564562, 0, 0, 0, 18633819923, 23211909651, 27180632483,
  32374150163, 36951184403, 40930530323, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 0, 36945622612, 40926589460, 0, 0, 0, 0, 0,
  0, 27793170757, 32373940549, 36350140741, 40930320709, 0, 0, 0, 0,
  0, 0, 0, 32373871702, 36409840726, 40930251862, 0, 0, 0,
  0, 0, 0, 0, 0, 36945610087, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373947512, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507869577, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1164419603, 0,
  0, 0, 2275824659, 2557911571, 0, 0, 0, 0, 0,
  0, 0, 0, 2271883796, 2558145044, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2590327160
]⟩

private def group17_seed49 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨24636067725839, group17_pathWords49, 3, [2, 3, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group17_pathWords49.checked 24636067725839 = true from checked_of_cells (cells := group17_pathCells49) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells50 : List (Option (WordWitness 10)) := [
  none, some w11628, none, some w3, some w137, none, some w15606, none, none, none, none, none,
  some w7438, some w2, some w136, none, some w19588, none, some w32322, some w8095, none, none, none, some w1360,
  none, none, none, none, some w32321, some w10483, none, none, none, none, some w15519, some w344,
  some w72, none, some w32318, some w5382, none, none, none, none, none, none, some w1244, none,
  none, none, none, none, none, none, none, none, some w4200, none, none, none,
  none, none, none, none, none, none, none, some w4648, some w31989, none, none, none,
  none, none, none, none, none, none, some w4653, none, none, none, none, none,
  none, none, none, none, none, some w4657, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w26073, some w399, none, none, none, none, some w28976, some w8644,
  none, none, none, some w26154, none, none, none, none, some w28977, some w13264, none, none,
  none, none, none, none, none, none, some w28974, some w15505, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w19076, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w9960, some w11058, none, none,
  none, none, some w24729, some w25445, none, none, none, some w2063, none, none, none, none,
  some w17730, some w2115, none, none, none, none, none, none, none, none, some w24744, some w25442,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1231
]
private def group17_pathWords50 : PathTable 10 := ⟨#[
  0, 153168077905, 0, 298089816865, 362514326305, 0, 517983069265, 0, 0,
  0, 0, 0, 251665990930, 298089816850, 362514326290, 0, 517982999650, 0,
  663696462130, 728120971570, 0, 0, 0, 296661518755, 0, 0, 0,
  0, 663696462115, 728120971555, 0, 0, 0, 0, 348490663780, 444690800980,
  517982987860, 0, 663696322900, 728120832340, 0, 0, 0, 0, 0,
  0, 517982987845, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983049030, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147390055, 655571899495, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265218680, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700638848905,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 15711225106, 18630615826, 0, 0, 0,
  0, 41481028882, 45507560722, 0, 0, 0, 18541344931, 0, 0,
  0, 0, 41481028883, 45507560723, 0, 0, 0, 0, 0,
  0, 0, 0, 41481019732, 45507551572, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43777288073, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 981951762, 1182311186, 0, 0,
  0, 0, 2557887762, 2826323218, 0, 0, 0, 1164413347, 0,
  0, 0, 0, 2592563731, 2844221971, 0, 0, 0, 0,
  0, 0, 0, 0, 2560827732, 2826314068, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735892361
]⟩

private def group17_seed50 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697652005447, group17_pathWords50, 2, [1, 2, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 16
  validPaths := (show group17_pathWords50.checked 26697652005447 = true from checked_of_cells (cells := group17_pathCells50) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells51 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w182, some w59, some w107, some w7497, some w1046, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w184, some w0, none, none, none, none, some w7, none,
  none, some w97, some w8078, some w790, none, none, none, none, none, some w4, none, none,
  some w1531, some w18, none, none, none, none, none, none, some w5, none, some w1831, some w91,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w14, some w4334, some w2498, some w188,
  some w1483, some w11591, none, none, some w17, some w399, some w15, none, some w254, some w246, some w13160, some w1695,
  none, none, none, none, none, some w277, none, none, some w16, some w465, none, none,
  none, none, some w581, some w22, none, some w3541, some w2152, some w165, none, none, none, none,
  none, some w720, some w21, some w1553, some w160, some w2348, none, none, none, none, none, none,
  some w763, some w23, some w181, some w3858, none, none, none, none, none, none, none, some w1355,
  some w9346, none, none, none, none, none, none, none, none, none, some w1449, some w37,
  none, none, none, none, none, none, none, none, none, some w1625, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, none, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2329
]
private def group17_pathWords51 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434906896945, 517983327265, 591152960545, 663693448225,
  728117957665, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 663692064340, 728116573780, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 663696380485, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 663693108310, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23211909921, 27181681201, 32383587361, 36946990113,
  40923190305, 45218157601, 0, 0, 15729124674, 18630615826, 23211909906, 0, 32373957954,
  36947060034, 41480840514, 45507372354, 0, 0, 0, 0, 0, 27181681059,
  0, 0, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27793174820, 0, 37095634516, 41481023780, 45507555620, 0, 0, 0, 0,
  0, 27793756741, 32373936709, 36946997829, 40926122565, 45221089861, 0, 0, 0,
  0, 0, 0, 32383247446, 36946650198, 40922850390, 45217817686, 0, 0,
  0, 0, 0, 0, 0, 36946990119, 40973521959, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41396028024, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43861157769, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 0,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844205366
]⟩

private def group17_seed51 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697652195863, group17_pathWords51, 3, [0, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group17_pathWords51.checked 26697652195863 = true from checked_of_cells (cells := group17_pathCells51) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells52 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w182, some w143, none, some w460, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w184, some w0, none, none, none, none, some w7, none,
  some w72, some w97, some w2463, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w14, some w4334, some w4782, none,
  some w959, some w41, none, none, some w17, some w399, some w15, none, none, none, none, none,
  none, none, none, some w1419, some w319, some w277, some w248, none, some w16, some w465, none, none,
  none, none, some w581, some w22, some w3402, some w266, some w5847, some w326, none, none, none, none,
  none, some w720, some w21, some w284, some w6494, none, none, none, none, none, none, none,
  some w763, some w23, some w756, none, none, none, none, none, none, none, none, some w927,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w515, some w14672, some w3381, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1230, some w5783, none, none, none, none, none, none, none,
  none, none, some w1966
]
private def group17_pathWords52 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 434906896945, 508218087985, 0, 663696523825,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 591146415700, 655570925140, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23211909921, 27181681201, 31763630641, 0,
  41481032737, 45507564577, 0, 0, 15729124674, 18630615826, 23211909906, 0, 0,
  0, 0, 0, 0, 0, 0, 18630216099, 22588918179, 27181681059,
  31763630499, 0, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27793174820, 32383247956, 36946650708, 40973182548, 43774408276, 0, 0, 0, 0,
  0, 27793756741, 32373936709, 36946650981, 40973182821, 0, 0, 0, 0,
  0, 0, 0, 32383247446, 36946650198, 40973182038, 0, 0, 0,
  0, 0, 0, 0, 0, 37095621991, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2023371044, 2318476884, 2586912340, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309165671, 2560823911, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586912376
]⟩

private def group17_seed52 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697656257047, group17_pathWords52, 3, [3, 6, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group17_pathWords52.checked 26697656257047 = true from checked_of_cells (cells := group17_pathCells52) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells53 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w182, some w59, none, some w460, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w184, some w0, none, none, none, none, some w7, none,
  none, some w97, some w8078, some w790, none, none, none, none, none, some w4, none, none,
  some w1531, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w14, some w4334, some w2498, some w188,
  some w2816, some w41, none, none, some w17, some w399, some w15, none, some w254, none, none, none,
  none, none, none, some w1419, none, some w277, some w248, none, some w16, some w465, none, none,
  none, none, some w581, some w22, some w7334, some w3541, some w2152, some w165, none, none, none, none,
  none, some w720, some w21, some w1553, some w160, some w2348, none, none, none, none, none, none,
  some w763, some w23, some w756, none, none, none, none, none, none, none, none, some w1355,
  some w9346, none, none, none, none, none, none, none, none, none, some w1449, some w37,
  none, none, none, none, none, none, none, none, none, some w1625, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w17257,
  none, none, none, none, some w2960, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w1442
]
private def group17_pathWords53 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434906896945, 517983327265, 0, 663696523825,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 663692064340, 728116573780, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 663696380485, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23211909921, 27181681201, 32383587361, 36946990113,
  40973521953, 45507564577, 0, 0, 15729124674, 18630615826, 23211909906, 0, 32373957954,
  0, 0, 0, 0, 0, 0, 18630216099, 0, 27181681059,
  31763630499, 0, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27793174820, 30745966164, 37095634516, 41481023780, 45507555620, 0, 0, 0, 0,
  0, 27793756741, 32373936709, 36946997829, 40926122565, 45221089861, 0, 0, 0,
  0, 0, 0, 32383247446, 36946650198, 40973182038, 0, 0, 0,
  0, 0, 0, 0, 0, 36946990119, 40973521959, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41396028024, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43861157769, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164159009, 0, 0, 0,
  0, 2592564001, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2557882660
]⟩

private def group17_seed53 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697656259095, group17_pathWords53, 3, [0, 3, 8]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group17_pathWords53.checked 26697656259095 = true from checked_of_cells (cells := group17_pathCells53) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells54 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, some w59, none, some w38, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w184, some w0, none, none, none, none, some w7, none,
  some w72, none, none, none, none, none, none, none, none, some w4, none, none,
  some w1531, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w1661, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w14, none, some w2498, some w188,
  some w8590, some w1404, none, none, some w17, some w399, some w15, none, some w254, none, some w267, none,
  none, none, none, none, some w319, none, none, none, some w16, some w465, none, none,
  none, none, some w581, some w22, some w3402, some w266, some w2152, some w165, none, none, none, none,
  none, some w720, some w21, none, some w160, some w2348, none, none, none, none, none, none,
  some w763, some w23, some w3682, some w192, none, none, none, none, none, none, none, some w927,
  some w170, some w5045, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w3131, none, some w2960, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w14728, some w2285, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1231
]
private def group17_pathWords54 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 517983327265, 0, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 663696380485, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 663623976295, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23211909921, 0, 32383587361, 36946990113,
  41476838433, 45503370273, 0, 0, 15729124674, 18630615826, 23211909906, 0, 32373957954,
  0, 41398265154, 0, 0, 0, 0, 0, 22588918179, 0,
  0, 0, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27793174820, 32383247956, 36946650708, 41481023780, 45507555620, 0, 0, 0, 0,
  0, 27793756741, 32373936709, 0, 40926122565, 45221089861, 0, 0, 0,
  0, 0, 0, 32383247446, 36946650198, 41476498518, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 37095621991, 40853718375, 45148685671, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2016826401,
  0, 2592564001, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2592281191, 2843939431,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735892361
]⟩

private def group17_seed54 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697660389911, group17_pathWords54, 3, [0, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group17_pathWords54.checked 26697660389911 = true from checked_of_cells (cells := group17_pathCells54) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells55 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, some w143, none, some w38, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w184, some w0, none, none, none, none, some w7, none,
  some w72, none, some w62, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w1661, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w14, some w483, some w4782, none,
  some w959, some w283, none, none, some w17, some w399, some w15, none, none, none, some w267, none,
  none, none, none, none, some w319, none, some w248, none, some w16, some w465, none, none,
  none, none, some w581, some w22, some w3402, some w266, some w13158, some w2220, none, none, none, none,
  none, some w720, some w21, none, some w1577, none, none, none, none, none, none, none,
  some w763, some w23, some w3682, some w192, none, none, none, none, none, none, none, some w927,
  some w170, some w5045, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w9117, none, some w193, some w2531, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w14728, some w2285, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1231
]
private def group17_pathWords55 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 508218087985, 0, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 663623976295, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23211909921, 27181750833, 31763630641, 0,
  41481032737, 43896951841, 0, 0, 15729124674, 18630615826, 23211909906, 0, 0,
  0, 41398265154, 0, 0, 0, 0, 0, 22588918179, 0,
  31763630499, 0, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27793174820, 32383247956, 36946650708, 41476499028, 45503030868, 0, 0, 0, 0,
  0, 27793756741, 32373936709, 0, 41398264389, 0, 0, 0, 0,
  0, 0, 0, 32383247446, 36946650198, 41476498518, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 37095621991, 40853718375, 45148685671, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1985226801,
  0, 2557891617, 2826327073, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2592281191, 2843939431,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735892361
]⟩

private def group17_seed55 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697664580119, group17_pathWords55, 3, [0, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group17_pathWords55.checked 26697664580119 = true from checked_of_cells (cells := group17_pathCells55) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells56 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w59, none, some w38, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w184, some w0, none, none, none, none, some w7, none,
  none, none, some w62, none, none, none, none, none, none, some w4, none, none,
  some w1531, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w1661, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w14, some w483, some w2498, some w188,
  some w8590, some w1404, none, none, some w17, some w399, some w15, none, some w254, none, some w267, none,
  none, none, none, none, none, none, some w248, none, some w16, some w465, none, none,
  none, none, some w581, some w22, none, none, some w2152, some w165, none, none, none, none,
  none, some w720, some w21, none, some w160, some w2348, none, none, none, none, none, none,
  some w763, some w23, some w3682, some w192, none, none, none, none, none, none, none, some w927,
  some w170, some w5045, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2960, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2328
]
private def group17_pathWords56 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 517983327265, 0, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 663696380485, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 663623976295, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23211909921, 27181750833, 32383587361, 36946990113,
  41476838433, 45503370273, 0, 0, 15729124674, 18630615826, 23211909906, 0, 32373957954,
  0, 41398265154, 0, 0, 0, 0, 0, 0, 0,
  31763630499, 0, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27793174820, 0, 0, 41481023780, 45507555620, 0, 0, 0, 0,
  0, 27793756741, 32373936709, 0, 40926122565, 45221089861, 0, 0, 0,
  0, 0, 0, 32383247446, 36946650198, 41476498518, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 37095621991, 40853718375, 45148685671, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2592564001, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2741322377
]⟩

private def group17_seed56 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697664582167, group17_pathWords56, 3, [0, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group17_pathWords56.checked 26697664582167 = true from checked_of_cells (cells := group17_pathCells56) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells57 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w2306, none, some w132, some w107, some w15704, some w1516, none, none,
  none, some w2, none, none, some w131, none, some w15703, some w1515, none, none, none, none,
  none, none, none, none, some w184, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, none,
  some w1531, some w18, none, none, none, none, none, none, some w5, none, some w1831, some w91,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w14, some w245, some w3277, some w188,
  some w19024, some w1750, none, none, some w17, some w399, some w15, some w258, some w3276, some w246, some w19023, some w1749,
  none, none, none, none, none, none, none, none, some w16, some w465, none, none,
  none, none, some w581, some w22, none, none, some w2152, some w165, none, none, none, none,
  none, some w720, some w21, none, some w160, some w2348, none, none, none, none, none, none,
  some w763, some w23, some w181, some w3858, none, none, none, none, none, none, none, some w927,
  some w19022, some w1796, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w24930, some w14842, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4128
]
private def group17_pathWords57 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371307676705, 0, 508224447265, 591152960545, 663645221665,
  728069731105, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  663645221650, 728069731090, 0, 0, 0, 0, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 663696380485, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 663693108310, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23211909921, 27188110113, 31764030241, 36946990113,
  41477825313, 45504357153, 0, 0, 15729124674, 18630615826, 23211909906, 27188110098, 31764030226,
  36947060034, 41477825298, 45504357138, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27793174820, 0, 0, 41481023780, 45507555620, 0, 0, 0, 0,
  0, 27793756741, 32373936709, 0, 40926122565, 45221089861, 0, 0, 0,
  0, 0, 0, 32383247446, 36946650198, 40922850390, 45217817686, 0, 0,
  0, 0, 0, 0, 0, 37095621991, 41477608295, 45504140135, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2592350518, 2844008758, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2742441097
]⟩

private def group17_seed57 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697668907543, group17_pathWords57, 3, [5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group17_pathWords57.checked 26697668907543 = true from checked_of_cells (cells := group17_pathCells57) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells58 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, none, some w59, none, some w38, some w11, none, none,
  some w26, some w2, some w285, none, some w422, none, some w354, some w50, none, none, none, none,
  none, none, none, none, some w184, some w0, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, none, none,
  some w9491, some w374, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w9488, some w408, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w14, some w1249, some w2498, some w188,
  some w8590, some w1404, none, none, some w1518, some w399, some w15, some w1035, some w12955, some w607, some w28954, some w3072,
  none, none, none, none, none, none, none, none, some w16, some w465, none, none,
  none, none, some w1919, some w82, none, none, some w11543, some w546, none, none, none, none,
  none, some w2118, some w86, none, some w564, some w10340, none, none, none, none, none, none,
  some w2120, some w90, some w19020, some w679, none, none, none, none, none, none, none, some w2124,
  some w657, some w19191, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, some w1812, none, none,
  none, none, none, none, none, some w244, none, none, none, none, none, none,
  none, none, none, some w806
]
private def group17_pathWords58 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 0, 517983327265, 0, 662372242465,
  728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 0, 517983327250, 0,
  662372242450, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 663696384325, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 663624959335, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23211909921, 27793175105, 32383587361, 36946990113,
  41476838433, 45503370273, 0, 0, 15711228946, 18630615826, 23211909906, 27793174850, 32383587346,
  36946990098, 41476838418, 45503370258, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45221233171, 0, 0, 0, 0, 23211946516,
  27793175060, 0, 0, 41481024020, 45507555860, 0, 0, 0, 0,
  0, 27793760581, 32373940549, 0, 40926126405, 45221093701, 0, 0, 0,
  0, 0, 0, 32383308886, 36946711638, 41476559958, 45503091798, 0, 0,
  0, 0, 0, 0, 0, 37096605031, 40854701415, 45149668711, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609646641, 0, 0, 0, 0, 0,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2844222226
]⟩

private def group17_seed58 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697660387871, group17_pathWords58, 3, [0, 1, 9]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group17_pathWords58.checked 26697660387871 = true from checked_of_cells (cells := group17_pathCells58) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells59 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, some w132, none, some w2466, some w11, none, none,
  none, some w2, none, none, some w131, none, none, none, none, none, none, none,
  none, none, none, none, some w184, some w0, none, none, none, none, some w7, none,
  none, none, some w2006, some w67, none, none, none, none, none, some w4, none, none,
  some w196, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w8738, some w1833, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w14, some w245, some w3277, none,
  some w3291, some w141, none, none, some w17, some w399, some w15, some w258, some w3276, none, some w3853, some w142,
  none, none, none, none, none, none, some w248, none, some w16, some w465, none, none,
  none, none, some w581, some w22, some w2077, none, some w162, some w3071, none, none, none, none,
  none, some w720, some w21, none, some w282, some w734, none, none, none, none, none, none,
  some w763, some w23, some w28957, some w3297, none, none, none, none, none, none, none, some w927,
  some w2984, some w19193, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w14610, none, none, some w3053, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w25427
]
private def group17_pathWords59 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 508224447265, 0, 662320940065,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 663696519460, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 663641732455, 728066241895, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23211909921, 27188110113, 31764030241, 0,
  41481032481, 45507564321, 0, 0, 15729124674, 18630615826, 23211909906, 27188110098, 31764030226,
  0, 41481032466, 45507564306, 0, 0, 0, 0, 0, 0,
  31763630499, 0, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27793174820, 31763109924, 0, 40926261540, 45221228836, 0, 0, 0, 0,
  0, 27793756741, 32373936709, 0, 41390606181, 43774150501, 0, 0, 0,
  0, 0, 0, 32383247446, 36946650198, 41477608278, 45504140118, 0, 0,
  0, 0, 0, 0, 0, 37095621991, 40871474535, 45166441831, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2023969825,
  0, 0, 2844021537, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2820748647
]⟩

private def group17_seed59 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697672966935, group17_pathWords59, 3, [0, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group17_pathWords59.checked 26697672966935 = true from checked_of_cells (cells := group17_pathCells59) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells60 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w143, none, some w38, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w184, some w0, none, none, none, none, some w7, none,
  some w112, none, some w62, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w129, none,
  none, none, none, none, none, none, none, some w6, some w1661, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w14, some w483, some w275, none,
  some w959, some w283, none, none, some w17, some w399, some w15, none, some w289, none, some w267, none,
  none, none, none, none, none, none, some w248, none, some w16, some w465, none, none,
  none, none, some w581, some w406, some w3663, none, some w584, some w326, none, none, none, none,
  none, some w720, some w21, none, some w282, none, none, none, none, none, none, none,
  some w763, some w23, some w3682, some w192, none, none, none, none, none, none, none, some w927,
  some w170, some w5045, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w8402, none, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2113
]
private def group17_pathWords60 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 508218087985, 0, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  508292641060, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 663623976295, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23211909921, 27181750833, 31768290081, 0,
  41481032737, 43896951841, 0, 0, 15729124674, 18630615826, 23211909906, 0, 31768290066,
  0, 41398265154, 0, 0, 0, 0, 0, 0, 0,
  31763630499, 0, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27256303908, 31768326436, 0, 41392043604, 43774408276, 0, 0, 0, 0,
  0, 27793756741, 32373936709, 0, 41390606181, 0, 0, 0, 0,
  0, 0, 0, 32383247446, 36946650198, 41476498518, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 37095621991, 40853718375, 45148685671, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1985520417,
  0, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2553431399
]⟩

private def group17_seed60 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697698132503, group17_pathWords60, 3, [0, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group17_pathWords60.checked 26697698132503 = true from checked_of_cells (cells := group17_pathCells60) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells61 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, some w100, some w59, none, some w13439, some w542, none, none,
  some w26, some w2, some w285, some w477, some w422, none, some w32319, some w2472, none, none, none, none,
  none, none, none, none, some w184, some w0, none, none, none, none, some w27, none,
  none, none, some w9492, some w397, none, none, none, none, none, some w31, none, none,
  some w9491, some w374, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w1030, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w14, some w5813, some w281, some w188,
  some w3291, some w141, none, none, some w1518, some w399, some w15, some w26899, some w851, some w607, some w3853, some w142,
  none, none, none, none, none, none, none, none, some w16, some w465, none, none,
  none, none, some w1919, some w82, none, none, some w684, some w19202, none, none, none, none,
  none, some w2118, some w86, none, some w564, some w10340, none, none, none, none, none, none,
  some w2120, some w90, some w1947, none, none, none, none, none, none, none, none, some w2124,
  some w113, none, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w24163, none, some w1615, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2871
]
private def group17_pathWords61 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 444690813985, 517983327265, 0, 663696397345,
  728120906785, 0, 0, 251665994770, 298089816850, 371390558530, 444690813970, 517983327250, 0,
  663696397330, 728120906770, 0, 0, 0, 0, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 663696519700, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 663696384325, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 655571895655, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23211909921, 27793773601, 32373953569, 36946990113,
  41481032481, 45507564321, 0, 0, 15711228946, 18630615826, 23211909906, 27793773586, 32373953554,
  36946990098, 41481032466, 45507564306, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45221233171, 0, 0, 0, 0, 23211946516,
  27793175060, 0, 0, 40926261780, 45221229076, 0, 0, 0, 0,
  0, 27793760581, 32373940549, 0, 40926126405, 45221093701, 0, 0, 0,
  0, 0, 0, 32383308886, 36946711638, 40973243478, 0, 0, 0,
  0, 0, 0, 0, 0, 37096605031, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2023969810, 0, 2557891346, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586920295
]⟩

private def group17_seed61 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697651999519, group17_pathWords61, 3, [1, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group17_pathWords61.checked 26697651999519 = true from checked_of_cells (cells := group17_pathCells61) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells62 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, none, some w59, some w107, some w7497, some w1046, none, none,
  some w26, some w2, some w285, none, some w422, some w473, some w32313, some w3452, none, none, none, none,
  none, none, none, none, some w184, some w0, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, none, none,
  some w9491, some w374, none, none, none, none, none, none, some w34, none, some w9489, some w457,
  none, none, none, none, none, none, none, some w39, some w1030, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w14, some w1249, some w2498, some w188,
  some w1483, some w11591, none, none, some w1518, some w399, some w15, some w1035, some w12955, some w607, some w4804, some w29653,
  none, none, none, none, none, none, none, none, some w16, some w465, none, none,
  none, none, some w1919, some w82, none, none, some w11543, some w546, none, none, none, none,
  none, some w2118, some w86, none, some w564, some w10340, none, none, none, none, none, none,
  some w2120, some w90, some w761, some w19197, none, none, none, none, none, none, none, some w2124,
  some w113, none, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w5490, none, some w14733, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2871
]
private def group17_pathWords62 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 0, 517983327265, 591152960545, 663693448225,
  728117957665, 0, 0, 251665994770, 298089816850, 371390558530, 0, 517983327250, 591152960530,
  663693448210, 728117957650, 0, 0, 0, 0, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 663696384325, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 663693169750, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 655571895655, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23211909921, 27793175105, 32383587361, 36946990113,
  40923190305, 45218157601, 0, 0, 15711228946, 18630615826, 23211909906, 27793174850, 32383587346,
  36946990098, 40923190290, 45218157586, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45221233171, 0, 0, 0, 0, 23211946516,
  27793175060, 0, 0, 41481024020, 45507555860, 0, 0, 0, 0,
  0, 27793760581, 32373940549, 0, 40926126405, 45221093701, 0, 0, 0,
  0, 0, 0, 32383308886, 36946711638, 40922911830, 45217879126, 0, 0,
  0, 0, 0, 0, 0, 37096605031, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2023371074, 0, 2592563986, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586920295
]⟩

private def group17_seed62 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697652130335, group17_pathWords62, 3, [1, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group17_pathWords62.checked 26697652130335 = true from checked_of_cells (cells := group17_pathCells62) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells63 : List (Option (WordWitness 10)) := [
  none, some w1773, some w1, some w1697, some w2306, none, some w7456, some w8708, some w15704, some w1516, none, none,
  none, some w1696, none, none, some w7455, none, some w15703, some w1515, none, none, none, none,
  none, none, none, none, some w184, some w0, none, none, none, none, some w1877, none,
  none, none, none, none, none, none, none, none, none, some w1878, none, none,
  some w19836, some w1937, none, none, none, none, none, none, some w1906, none, some w1831, some w91,
  none, none, none, none, none, none, none, some w1908, some w256, some w1960, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w1754, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w1108, some w1324,
  some w2023, some w19194, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w5588, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w14567, some w8409, some w6408, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2244, some w24931, some w10094, none, none, none, none, none, none,
  none, none, some w24844, some w17892, none, none, none, none, none, none, none, none,
  none, some w25432
]
private def group17_pathWords63 : PathTable 10 := ⟨#[
  0, 156069570865, 251665994785, 298089878305, 371307676705, 0, 508224508705, 595179492385, 663645221665,
  728069731105, 0, 0, 0, 298089878290, 0, 0, 508224508690, 0,
  663645221650, 728069731090, 0, 0, 0, 0, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371391541540, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444706525765, 0, 0, 663641732965, 728066242405, 0, 0, 0, 0,
  0, 0, 518234645590, 0, 663693108310, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 595172935015, 655570912615, 724021953895, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 723539730745,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 31764026145, 36833743905,
  40874963745, 45169931041, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  45221233209, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1940489249,
  2220258081, 2474005537, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2301773159, 2592350519, 2844008759,
  0, 0, 0, 0, 0, 0, 0, 0, 2587321672,
  2838979912, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2823120697
]⟩

private def group17_seed63 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26698742645271, group17_pathWords63, 2, [0, 6, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 16
  validPaths := (show group17_pathWords63.checked 26698742645271 = true from checked_of_cells (cells := group17_pathCells63) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

def batch97 : Array (CliqueBoxSeed 10 3 7 8 (by decide)) :=
  #[group17_seed0, group17_seed1, group17_seed2, group17_seed3, group17_seed4, group17_seed5, group17_seed6, group17_seed7, group17_seed8, group17_seed9, group17_seed10, group17_seed11, group17_seed12, group17_seed13, group17_seed14, group17_seed15, group17_seed16, group17_seed17, group17_seed18, group17_seed19, group17_seed20, group17_seed21, group17_seed22, group17_seed23, group17_seed24, group17_seed25, group17_seed26, group17_seed27, group17_seed28, group17_seed29, group17_seed30, group17_seed31, group17_seed32, group17_seed33, group17_seed34, group17_seed35, group17_seed36, group17_seed37, group17_seed38, group17_seed39, group17_seed40, group17_seed41, group17_seed42, group17_seed43, group17_seed44, group17_seed45, group17_seed46, group17_seed47, group17_seed48, group17_seed49, group17_seed50, group17_seed51, group17_seed52, group17_seed53, group17_seed54, group17_seed55, group17_seed56, group17_seed57, group17_seed58, group17_seed59, group17_seed60, group17_seed61, group17_seed62, group17_seed63]

end RamseyC11.CliqueProfiles.Ear3Length8
end

section
namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 8192
set_option maxHeartbeats 0

open ExactPathReplay TrianglePathBank

private def group18_pathCells0 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w19506, none, none, some w460, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, some w19505, none, none, some w184, some w0, none, none, none, none, some w7, none,
  some w19551, some w172, some w19740, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w19736, some w301,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w14, some w18362, some w12914, some w350,
  some w13078, some w41, none, none, some w17, some w399, some w15, none, some w12913, some w360, some w13077, none,
  none, none, none, none, none, some w368, some w18523, none, some w16, some w465, none, none,
  none, none, some w581, some w18302, some w622, some w1284, some w18830, none, none, none, none, none,
  none, some w720, some w21, none, none, none, none, none, none, none, none, none,
  some w763, some w23, some w756, some w1377, none, none, none, none, none, none, none, some w927,
  some w35, some w1161, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, some w23451, none,
  none, some w17366, none, none, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w23896, none, none,
  some w4546, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w612
]
private def group18_pathWords0 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444706669105, 0, 0, 663696523825,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 444706669075, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  508308369700, 581525188900, 641687236900, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 641058711670, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23211909921, 27794166817, 31769273121, 36345324321,
  40105452321, 45507564577, 0, 0, 15729124674, 18630615826, 23211909906, 0, 31769273106,
  36345324306, 40105452306, 0, 0, 0, 0, 0, 0, 27792851475,
  32389808659, 0, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27272032548, 31769375012, 36345324324, 40105452324, 0, 0, 0, 0, 0,
  0, 27793756741, 32373936709, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32383247446, 36946650198, 40973182038, 43793094774, 0, 0,
  0, 0, 0, 0, 0, 37095621991, 41390589287, 43774138759, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 982078497, 0, 0, 1704502049, 0,
  0, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1737053219, 0, 0, 2557891619, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2586911830
]⟩

private def group18_seed0 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26701946962455, group18_pathWords0, 3, [0, 2, 5, 8]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group18_pathWords0.checked 26701946962455 = true from checked_of_cells (cells := group18_pathCells0) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells1 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w823, none, some w431, none, some w765, some w13, none, none,
  none, some w2, none, none, none, none, some w764, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w490,
  some w72, none, some w32316, some w4041, none, none, none, none, none, some w66, none, none,
  some w9490, some w154, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, some w1329, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w372, some w14, none, none, none,
  some w80, some w1346, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w2210, none, none, none, some w11542, some w1196, none, none, none, none,
  none, none, none, none, some w15361, some w919, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1202, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w17245,
  some w2869, none, none, none, some w772, some w6080, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w12497, none, none, none, some w3380, some w17866,
  none, none, none, none, none, none, none, none, some w8430, some w25440, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1231
]
private def group18_pathWords1 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 361760323105, 0, 517983196705, 0, 663696524065,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  663696524050, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 444690731860,
  517982987860, 0, 663696315220, 728120824660, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 663696315205, 728120824645, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 655554200935, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630615841, 23211909921, 0, 0, 0,
  40926266145, 45221233441, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211942196,
  0, 0, 0, 41481019700, 45507551540, 0, 0, 0, 0,
  0, 0, 0, 0, 41481019701, 45507551541, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506821001, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1135113761, 1450746657, 0, 0,
  0, 2557891361, 2826326817, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450746420, 0, 0, 0, 2557878580, 2826314036, 0, 0, 0,
  0, 0, 0, 0, 0, 2557878581, 2826314037, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735892361
]⟩

private def group18_seed1 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26835090950951, group18_pathWords1, 2, [0, 3, 4, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 16
  validPaths := (show group18_pathWords1.checked 26835090950951 = true from checked_of_cells (cells := group18_pathCells1) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells2 : List (Option (WordWitness 10)) := [
  none, some w658, some w740, some w3, some w823, some w84, some w431, none, some w765, some w13, none, none,
  none, some w2, none, some w83, none, none, some w764, some w12, none, none, none, none,
  none, none, none, none, some w19838, some w741, none, none, none, none, some w4189, none,
  some w72, none, none, none, none, none, none, none, none, some w3705, none, some w252,
  some w9490, some w154, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w186, some w11741, none, none, none,
  none, none, none, none, none, none, some w429, none, none, none, none, none,
  none, none, none, none, none, some w530, none, none, none, none, none, none,
  none, none, none, none, none, some w12757, some w18066, some w372, some w202, some w3150, some w15131, some w1286,
  some w80, some w1346, none, none, some w3142, some w399, some w203, some w3390, some w1387, none, some w85, some w1367,
  none, none, none, none, none, none, none, none, some w2895, some w19198, none, none,
  none, none, some w7313, some w5247, some w3402, some w266, some w11542, some w1196, none, none, none, none,
  none, some w6105, some w3984, some w13062, some w1182, some w11592, none, none, none, none, none, none,
  none, none, some w19027, some w8640, none, none, none, none, none, none, none, some w13061,
  some w2024, none, none, none, none, none, none, none, none, none, some w2546, some w1769,
  none, none, none, none, none, none, none, none, none, some w2300, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w11173, some w1944, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1231
]
private def group18_pathWords2 : PathTable 10 := ⟨#[
  0, 164625947185, 251665864225, 298089816865, 361760323105, 434991899425, 517983196705, 0, 663696524065,
  728121033505, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  663696524050, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 663694434835, 728118944275, 0, 0, 0, 0, 369924675700, 0,
  517982987860, 0, 0, 0, 0, 0, 0, 0, 0,
  421236672325, 0, 591146411845, 663696315205, 728120824645, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146411335, 655570920775, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249559160, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700388296585,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10289121841, 15711098401, 18630615841, 22675039009, 27186996001, 32383456801, 36946859553,
  40926266145, 45221233441, 0, 0, 15729116514, 18630615826, 22675038994, 27186995986, 32373949794,
  0, 40926266130, 45221233426, 0, 0, 0, 0, 0, 0,
  0, 0, 40924176915, 45219144211, 0, 0, 0, 0, 23122843764,
  26327292020, 32383247956, 36946650708, 41481019700, 45507551540, 0, 0, 0, 0,
  0, 26368116549, 32373936741, 37095630661, 40926057285, 45221024581, 0, 0, 0,
  0, 0, 0, 0, 0, 41480892710, 45507424550, 0, 0,
  0, 0, 0, 0, 0, 37095630151, 41390597447, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391903864, 43774268536,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43795171209, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2592555809, 2844214049, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735892361
]⟩

private def group18_seed2 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697652259367, group18_pathWords2, 3, [0, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group18_pathWords2.checked 26697652259367 = true from checked_of_cells (cells := group18_pathCells2) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells3 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w704, none, some w853, none, some w765, some w13, none, none,
  none, some w2, none, none, none, none, some w764, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, none,
  some w265, none, some w215, none, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, some w1329, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1897, some w2438, some w372, some w14, some w1761, some w15079, some w526,
  some w80, some w1346, none, none, some w183, some w399, some w15, none, some w1871, none, some w85, some w1367,
  none, none, none, some w1642, some w111, none, none, none, none, none, none, none,
  none, none, some w2210, some w168, some w11393, some w1143, some w13117, some w1130, none, none, none, none,
  none, some w2496, some w169, none, some w1160, none, none, none, none, none, none, none,
  some w2540, some w174, some w2342, none, none, none, none, none, none, none, none, some w2678,
  some w167, none, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, none, none, some w2960, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w6069
]
private def group18_pathWords3 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 361691126305, 0, 508219136545, 0, 663696524065,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  663696524050, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  517981943380, 0, 661982312020, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 655554200935, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11416261681, 14049315361, 18630615841, 23211909921, 27182799393, 31763696161, 36344969761,
  40926266145, 45221233441, 0, 0, 14049315234, 18630615826, 23211909906, 0, 31763696034,
  0, 40926266130, 45221233426, 0, 0, 0, 18630615571, 23211909651, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211942196,
  27793170740, 32382203476, 36945606228, 40972138068, 43507021396, 0, 0, 0, 0,
  0, 27793691461, 32373871429, 0, 41373894501, 0, 0, 0, 0,
  0, 0, 0, 32382202966, 36945605718, 40972137558, 0, 0, 0,
  0, 0, 0, 0, 0, 37078910311, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 0,
  0, 2592564001, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2585867860
]⟩

private def group18_seed3 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26835099341351, group18_pathWords3, 3, [0, 3, 8]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group18_pathWords3.checked 26835099341351 = true from checked_of_cells (cells := group18_pathCells3) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells4 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w8019, some w853, none, some w765, some w13, none, none,
  none, some w2, none, none, none, none, some w764, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w1162,
  none, none, some w215, none, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, some w1245, some w8068, none,
  none, none, none, none, none, none, none, some w81, some w1329, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1897, some w2438, some w372, some w14, some w302, some w15079, some w526,
  some w80, some w1346, none, none, some w183, some w399, some w15, some w303, some w1871, none, some w85, some w1367,
  none, none, none, some w1642, some w111, some w1121, none, none, none, none, none, none,
  none, none, some w2210, some w12856, none, none, some w1587, some w1130, none, none, none, none,
  none, some w2496, some w169, none, some w1160, none, none, none, none, none, none, none,
  some w2540, some w174, some w2342, none, none, none, none, none, none, none, none, some w1521,
  some w18913, none, none, none, none, none, none, none, none, none, some w1622, some w161,
  none, none, none, none, none, none, none, none, none, some w1822, none, none,
  none, none, none, none, none, none, none, none, none, some w12447, none, none,
  none, none, none, none, some w2738, some w12696, none, none, none, none, none, none,
  none, none, some w10037, some w12695, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w17743
]
private def group18_pathWords4 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 443794627105, 508219136545, 0, 663696524065,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  663696524050, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 435815063860,
  0, 0, 661982312020, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 591129691510, 655554200950, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 655554200935, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11416261681, 14049315361, 18630615841, 23211909921, 27238441761, 31763696161, 36344969761,
  40926266145, 45221233441, 0, 0, 14049315234, 18630615826, 23211909906, 27238441746, 31763696034,
  0, 40926266130, 45221233426, 0, 0, 0, 18630615571, 23211909651, 27238441491,
  0, 0, 0, 0, 0, 0, 0, 0, 23211942196,
  27238474036, 0, 0, 41376314964, 43507021396, 0, 0, 0, 0,
  0, 27793691461, 32373871429, 0, 41373894501, 0, 0, 0, 0,
  0, 0, 0, 32382202966, 36945605718, 40972137558, 0, 0, 0,
  0, 0, 0, 0, 0, 36945605719, 40972137559, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373877624, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751369, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 713511985, 0, 0, 0, 0, 0,
  0, 2557821729, 2826257185, 0, 0, 0, 0, 0, 0,
  0, 0, 2557821714, 2826257170, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2721339273
]⟩

private def group18_seed4 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26835099861543, group18_pathWords4, 3, [0, 1, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group18_pathWords4.checked 26835099861543 = true from checked_of_cells (cells := group18_pathCells4) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells5 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, none, some w853, none, some w765, some w13, none, none,
  none, some w2, none, none, none, none, some w764, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, none,
  some w633, none, some w215, none, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, none, some w812, none,
  none, none, none, none, none, none, none, some w81, some w1329, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1897, some w2438, some w372, some w14, some w3830, some w275, some w526,
  some w80, some w1346, none, none, some w183, some w399, some w15, none, some w289, none, some w85, some w1367,
  none, none, none, some w1642, some w111, none, some w1158, none, none, none, none, none,
  none, none, some w2210, some w1571, some w9253, none, some w1587, some w1130, none, none, none, none,
  none, some w2496, some w169, none, some w1160, none, none, none, none, none, none, none,
  some w2540, some w174, some w2342, some w1793, none, none, none, none, none, none, none, some w2678,
  some w167, none, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, some w8402, none, some w7282, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w1788, none, some w3133, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2434
]
private def group18_pathWords5 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 0, 508219136545, 0, 663696524065,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  663696524050, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  508292636980, 0, 661982312020, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 661982042230, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 655554200935, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11416261681, 14049315361, 18630615841, 23211909921, 27788589601, 31768290081, 36344969761,
  40926266145, 45221233441, 0, 0, 14049315234, 18630615826, 23211909906, 0, 31768290066,
  0, 40926266130, 45221233426, 0, 0, 0, 18630615571, 23211909651, 0,
  31768289811, 0, 0, 0, 0, 0, 0, 0, 23211942196,
  27256299828, 31768322356, 0, 41376314964, 43507021396, 0, 0, 0, 0,
  0, 27793691461, 32373871429, 0, 41373894501, 0, 0, 0, 0,
  0, 0, 0, 32382202966, 36945605718, 40972137558, 43506751606, 0, 0,
  0, 0, 0, 0, 0, 37078910311, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 1985520417,
  0, 2592424737, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2023366964, 0, 2587391572, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586002791
]⟩

private def group18_seed5 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26835132891687, group18_pathWords5, 3, [0, 3, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group18_pathWords5.checked 26835132891687 = true from checked_of_cells (cells := group18_pathCells5) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells6 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w697, none, some w19508, none, none, some w765, some w13, none, none,
  none, none, none, some w19507, none, none, some w764, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, none,
  some w19550, some w1092, some w19739, none, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, none, some w19737, some w1304,
  none, none, none, none, none, none, none, some w81, some w1329, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1897, some w2438, some w209, some w1282, some w1025, some w18525, some w5014,
  some w80, some w1346, none, none, some w183, none, none, some w1043, some w18524, none, some w85, some w1367,
  none, none, none, some w1642, some w111, none, some w18444, some w1217, some w18827, none, none, none,
  none, none, some w2210, some w18301, some w1791, some w2600, some w18828, none, none, none, none, none,
  none, some w2496, some w169, none, none, none, none, none, none, none, none, none,
  some w2540, some w174, some w2342, some w3169, none, none, none, none, none, none, none, some w2678,
  some w167, some w2450, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, some w23381, none, none,
  none, some w17364, none, none, some w17624, none, none, none, none, none, none, some w23897,
  none, none, some w3810, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1670
]
private def group18_pathWords6 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816625, 0, 444706669345, 0, 0, 663696524065,
  728121033505, 0, 0, 0, 0, 0, 444706669330, 0, 0,
  663696524050, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  508308365620, 581525184820, 641687232820, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 641075423350, 696108030070, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 655554200935, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11416261681, 14049315361, 18630613537, 23211909681, 27792851745, 32389808929, 36345324081,
  40926266145, 45221233441, 0, 0, 14049315234, 0, 0, 27792851730, 32389808914,
  0, 40926266130, 45221233426, 0, 0, 0, 18630615571, 23211909651, 0,
  31769272851, 36345324051, 40105452051, 0, 0, 0, 0, 0, 23211942196,
  27272028468, 31769370932, 36345324084, 40105452084, 0, 0, 0, 0, 0,
  0, 27793691461, 32373871429, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32382202966, 36945605718, 40972137558, 43541436534, 0, 0,
  0, 0, 0, 0, 0, 37078910311, 41373877607, 43506751879, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 713643057, 0, 0, 0, 1704501809, 0,
  0, 2506590753, 0, 0, 0, 0, 0, 0, 1737053234,
  0, 0, 2557891634, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2585867350
]⟩

private def group18_seed6 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26564508008999, group18_pathWords6, 3, [0, 1, 5, 8]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group18_pathWords6.checked 26564508008999 = true from checked_of_cells (cells := group18_pathCells6) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells7 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, none, some w19504, none, none, some w1277, some w50, none, none, none, none,
  none, some w19503, none, none, some w1336, some w56, none, none, none, none, some w27, none,
  some w19552, some w689, some w19741, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, some w19735, some w1170,
  none, none, none, none, none, none, none, some w39, some w1030, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w3140, some w130, some w372, some w14, none, some w12914, some w350,
  some w13078, none, none, none, some w1518, some w399, some w15, some w18360, some w12913, some w360, some w13077, some w88,
  none, none, none, none, none, some w18361, some w18522, none, some w1850, some w93, none, none,
  none, none, some w1919, some w18303, some w1332, some w3988, some w18829, none, none, none, none, none,
  none, some w2118, some w86, none, none, none, none, none, none, none, none, none,
  some w2120, some w90, some w1947, some w4380, none, none, none, none, none, none, none, some w2124,
  some w113, some w2172, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w23450, none, none, some w17365,
  none, none, some w398, none, none, none, none, none, none, some w17382, none, none,
  some w611, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1165
]
private def group18_pathWords7 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 444706668850, 0, 0,
  663696523570, 728121033010, 0, 0, 0, 0, 0, 444706668835, 0,
  0, 663696523555, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  508308369940, 581525189140, 641687237140, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 641042983030, 700637878390, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 655571895655, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9571886401, 15729124673, 18630615841, 23211909921, 0, 31769273121, 36345324321,
  40105452321, 0, 0, 0, 15711228946, 18630615826, 23211909906, 27794166802, 31769273106,
  36345324306, 40105452306, 45507564562, 0, 0, 0, 0, 0, 27794166803,
  32389808419, 0, 41481032723, 45507564563, 0, 0, 0, 0, 23211946516,
  27272032788, 31769375252, 36345324308, 40105452308, 0, 0, 0, 0, 0,
  0, 27793760581, 32373940549, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32383308886, 36946711638, 40973243478, 43776317558, 0, 0,
  0, 0, 0, 0, 0, 37096605031, 41391572327, 43789867399, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 982078482, 0, 0, 1704502034,
  0, 0, 2557891602, 0, 0, 0, 0, 0, 0,
  1737053203, 0, 0, 2557891603, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2586973270
]⟩

private def group18_seed7 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26701946962447, group18_pathWords7, 3, [1, 2, 5, 8]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group18_pathWords7.checked 26701946962447 = true from checked_of_cells (cells := group18_pathCells7) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells8 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w415, none, some w2180, none, some w2228, some w11, none, none,
  none, some w2, none, none, some w2179, none, some w2227, none, none, none, none, none,
  some w195, none, none, none, some w184, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, none,
  some w2366, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w1661, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w14, some w3829, some w18437, some w290,
  some w959, some w3296, none, none, some w17, some w399, some w15, some w3828, some w18436, some w292, some w5037, some w3295,
  none, none, none, none, some w3972, some w554, none, none, some w16, some w465, none, none,
  none, none, some w581, some w22, none, none, none, none, none, none, none, none,
  none, some w720, some w21, none, some w6505, some w4826, none, none, none, none, none, none,
  some w763, some w23, some w3682, some w192, none, none, none, none, none, none, none, some w927,
  some w170, some w5045, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, some w1812, none, none,
  none, none, none, none, some w193, none, none, none, none, none, none, none,
  none, none, some w24939
]
private def group18_pathWords8 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390562865, 0, 508226536225, 0, 662589375265,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 508226536210, 0,
  662589375250, 0, 0, 0, 0, 0, 371390562835, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662533539685, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 663623976295, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23211909921, 27190199073, 31764153121, 36344996641,
  41481032737, 44114084641, 0, 0, 15729124674, 18630615826, 23211909906, 27190199058, 31764153106,
  36344996626, 41411835954, 44114084626, 0, 0, 0, 0, 23211950611, 27793179155,
  0, 0, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27793174820, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793756741, 32373936709, 0, 41408497509, 44058249061, 0, 0, 0,
  0, 0, 0, 32383247446, 36946650198, 41476498518, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 37095621991, 40853718375, 45148685671, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609646641, 0, 0, 0, 0, 0,
  0, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2592564546
]⟩

private def group18_seed8 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨27247416197655, group18_pathWords8, 3, [0, 1, 8]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group18_pathWords8.checked 27247416197655 = true from checked_of_cells (cells := group18_pathCells8) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells9 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w120, some w853, none, some w765, some w13, none, none,
  none, some w2, none, some w119, none, none, some w764, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, none,
  none, none, some w428, none, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, some w1329, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1897, some w2438, some w372, some w14, some w6909, some w1260, some w526,
  some w80, some w1346, none, none, some w183, some w399, some w15, some w6908, some w1259, none, some w85, some w1367,
  none, none, none, some w1642, some w111, none, none, none, some w1167, none, none, none,
  none, none, some w2210, some w168, none, some w1584, some w2603, some w1130, none, none, none, none,
  none, some w2496, some w169, none, some w1160, none, none, none, none, none, none, none,
  some w2540, some w174, some w2342, none, none, none, none, none, none, none, none, some w2678,
  some w167, none, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, none, none, some w10048, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w24906
]
private def group18_pathWords9 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 444690940705, 508219136545, 0, 663696524065,
  728121033505, 0, 0, 0, 298089816850, 0, 444690940690, 0, 0,
  663696524050, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 0, 654820647220, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 655554200935, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11416261681, 14049315361, 18630615841, 23211909921, 27793900321, 32374080289, 36344969761,
  40926266145, 45221233441, 0, 0, 14049315234, 18630615826, 23211909906, 27793900306, 32374080274,
  0, 40926266130, 45221233426, 0, 0, 0, 18630615571, 23211909651, 0,
  0, 0, 40926290451, 0, 0, 0, 0, 0, 23211942196,
  27793170740, 0, 36345356596, 40926290484, 43507021396, 0, 0, 0, 0,
  0, 27793691461, 32373871429, 0, 41373894501, 0, 0, 0, 0,
  0, 0, 0, 32382202966, 36945605718, 40972137558, 0, 0, 0,
  0, 0, 0, 0, 0, 37078910311, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 0,
  0, 2560967457, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2589358132
]⟩

private def group18_seed9 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨27934610965031, group18_pathWords9, 3, [0, 3, 8]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group18_pathWords9.checked 27934610965031 = true from checked_of_cells (cells := group18_pathCells9) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells10 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w182, some w390, none, some w460, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w2155,
  none, none, some w205, none, some w184, some w0, none, none, none, none, some w7, none,
  none, some w97, some w2463, none, none, none, none, none, none, some w4, none, none,
  some w263, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w14, some w4334, some w749, some w1523,
  some w959, some w41, none, none, some w17, some w399, some w15, none, none, none, none, none,
  none, none, none, some w14916, some w3653, some w277, some w3064, some w512, some w16, some w465, none, none,
  none, none, some w581, some w22, some w6466, some w3541, some w639, some w326, none, none, none, none,
  none, some w720, some w21, some w618, some w1240, none, none, none, none, none, none, none,
  some w763, some w23, some w756, none, none, none, none, none, none, none, none, some w927,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w5764, none, none, none, none,
  some w2872, none, none, none, none, none, none, none, none, none, some w4123
]
private def group18_pathWords10 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434906896945, 517986402865, 0, 663696523825,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298141118995, 0, 0, 517986402835,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 655570925140, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23211909921, 27181681201, 32374150177, 36950065713,
  41481032737, 45507564577, 0, 0, 15729124674, 18630615826, 23211909906, 0, 0,
  0, 0, 0, 0, 0, 0, 18633749011, 23263212051, 27181681059,
  32386662931, 36950065683, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27793174820, 32247096916, 37095634516, 40926589220, 43774408276, 0, 0, 0, 0,
  0, 27793756741, 32373936709, 36350136901, 40926589509, 0, 0, 0, 0,
  0, 0, 0, 32383247446, 36946650198, 40973182038, 0, 0, 0,
  0, 0, 0, 0, 0, 37095621991, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1164411411, 0,
  0, 0, 0, 2590327315, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2557911844
]⟩

private def group18_seed10 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨28896679510551, group18_pathWords10, 3, [2, 3, 8]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group18_pathWords10.checked 28896679510551 = true from checked_of_cells (cells := group18_pathCells10) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells11 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, none, some w845, some w977, none, some w1277, some w50, none, none, none, some w8002,
  none, none, some w1038, none, some w1336, some w56, none, none, none, none, some w27, none,
  none, some w311, some w5627, none, none, none, none, none, none, some w31, none, none,
  some w834, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w1030, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w3140, some w130, some w372, some w14, none, none, none,
  none, none, none, none, some w1518, some w399, some w15, some w10138, some w1445, some w2341, some w1821, some w88,
  none, none, none, some w6096, some w11304, some w3655, some w1446, some w1946, some w1850, some w93, none, none,
  none, none, some w1919, some w82, some w18459, some w8563, some w1315, some w1009, none, none, none, none,
  none, some w2118, some w86, some w1422, some w3546, none, none, none, none, none, none, none,
  some w2120, some w90, some w1947, none, none, none, none, none, none, none, none, some w2124,
  some w113, none, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w23537, none, none, none, none,
  some w611, none, none, none, none, none, none, none, none, none, some w10043
]
private def group18_pathWords11 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 434890119730, 517986402610, 0,
  663696523570, 728121033010, 0, 0, 0, 298141118755, 0, 0, 517986402595,
  0, 663696523555, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 591147398740, 655571908180, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 654825431365, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 655571895655, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9571886401, 15729124673, 18630615841, 23211909921, 0, 0, 0,
  0, 0, 0, 0, 15711228946, 18630615826, 23211909906, 27180632626, 32374150162,
  36950065458, 41481032722, 45507564562, 0, 0, 0, 18633819923, 23263211811, 27180632483,
  32374150163, 36950065443, 41481032723, 45507564563, 0, 0, 0, 0, 23211946516,
  27793175060, 32231368276, 37096617556, 40926589460, 43790136916, 0, 0, 0, 0,
  0, 27793760581, 32373940549, 36350140741, 40926589253, 0, 0, 0, 0,
  0, 0, 0, 32383308886, 36946711638, 40973243478, 0, 0, 0,
  0, 0, 0, 0, 0, 37096605031, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1164609299, 0,
  0, 0, 0, 2557891603, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2557911828
]⟩

private def group18_seed11 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨28896677380623, group18_pathWords11, 3, [2, 3, 8]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group18_pathWords11.checked 28896677380623 = true from checked_of_cells (cells := group18_pathCells11) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells12 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w1776, none, some w994, some w713, none, some w765, some w13, none, none,
  none, some w1775, none, none, some w712, none, some w764, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, none,
  none, some w426, some w6214, none, none, none, none, none, none, some w66, none, none,
  some w1029, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, some w1329, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1897, some w2438, some w14918, some w2441, some w11318, some w6924, some w1287,
  some w80, some w1346, none, none, some w183, some w14917, some w2594, some w1725, some w7360, some w1314, some w85, some w1367,
  none, none, none, some w1642, some w111, none, none, none, none, none, none, none,
  none, none, some w2210, some w168, some w11369, some w10254, some w1524, some w1130, none, none, none, none,
  none, some w2496, some w169, some w1504, some w2394, none, none, none, none, none, none, none,
  some w2540, some w174, some w2342, none, none, none, none, none, none, none, none, some w2678,
  some w167, none, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1498, none, none,
  none, none, some w3812, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w5782
]
private def group18_pathWords12 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298141119265, 0, 434923674145, 517986403105, 0, 663696524065,
  728121033505, 0, 0, 0, 298141119250, 0, 0, 517986403090, 0,
  663696524050, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 591129704020, 655554213460, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 654825362245, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 655554200935, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11416261681, 14049315361, 18633749281, 23263212321, 27182729761, 32386663201, 36950065953,
  40926266145, 45221233441, 0, 0, 14049315234, 18633749266, 23263212306, 27182729634, 32386663186,
  36950065938, 40926266130, 45221233426, 0, 0, 0, 18630615571, 23211909651, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211942196,
  27793170740, 32263808596, 37078922836, 40926585140, 43507021396, 0, 0, 0, 0,
  0, 27793691461, 32373871429, 36350071621, 40926585669, 0, 0, 0, 0,
  0, 0, 0, 32382202966, 36945605718, 40972137558, 0, 0, 0,
  0, 0, 0, 0, 0, 37078910311, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1164411666, 0, 0,
  0, 0, 2590327570, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2557911604
]⟩

private def group18_seed12 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨28759244816935, group18_pathWords12, 3, [1, 3, 8]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group18_pathWords12.checked 28759244816935 = true from checked_of_cells (cells := group18_pathCells12) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells13 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w2510, none, none, none, none, none, none, none, none,
  some w26, some w2509, none, some w19456, some w19609, some w8709, some w1277, some w50, none, none, none, some w8002,
  none, none, some w19608, some w9470, some w1336, some w56, none, none, none, none, some w6977, none,
  none, some w311, some w5627, none, none, none, none, none, none, some w6986, none, some w6998,
  some w834, none, none, none, none, none, none, none, some w6995, some w1058, some w7483, none,
  none, none, none, none, none, none, none, some w39, some w1030, none, none, none,
  none, none, none, none, none, none, some w47, some w1291, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w10138, some w27463, some w15253, some w1821, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w2120, some w90, some w1947, none, none, none, none, none, none, none, none, some w2124,
  some w113, none, none, none, none, none, none, none, none, none, some w337, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w23907,
  some w11117, some w10021, some w2870, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w24161, some w17593, some w1165, none, none, none, none, none,
  none, none, none, some w24484, some w24750, none, none, none, none, none, none, none,
  none, none, some w10053
]
private def group18_pathWords13 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298090799905, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298090799890, 0, 434890181170, 522012934450, 595245482290,
  663696523570, 728121033010, 0, 0, 0, 298141118755, 0, 0, 522012934435,
  595245482275, 663696523555, 728121032995, 0, 0, 0, 0, 371406287380, 0,
  0, 591147398740, 655571908180, 0, 0, 0, 0, 0, 0,
  444942459205, 0, 590400921925, 654825431365, 0, 0, 0, 0, 0,
  0, 0, 522009580630, 582407558230, 650858599510, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 655571895655, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 700637865880, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 27180632626, 32625808402,
  37202842642, 41481032722, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32383308886, 36946711638, 40973243478, 0, 0, 0,
  0, 0, 0, 0, 0, 37096605031, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1738056466,
  2024166418, 2306253586, 2557911826, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023953494, 2318537814, 2586973270, 0, 0,
  0, 0, 0, 0, 0, 0, 2309379095, 2561037335, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2590327160
]⟩

private def group18_seed13 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨28913855152655, group18_pathWords13, 2, [1, 5, 6, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 16
  validPaths := (show group18_pathWords13.checked 28913855152655 = true from checked_of_cells (cells := group18_pathCells13) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells14 : List (Option (WordWitness 10)) := [
  none, some w24, some w7436, some w1776, none, some w19462, some w19612, some w5904, some w765, some w13, none, none,
  none, some w1775, none, none, some w19611, some w5903, some w764, some w12, none, none, none, some w5315,
  none, none, none, none, none, none, none, none, none, none, some w7444, none,
  none, some w426, some w6214, none, none, none, none, none, none, some w7452, none, some w6997,
  some w1029, none, none, none, none, none, none, none, some w7466, some w1093, some w7482, none,
  none, none, none, none, none, none, none, some w81, some w1329, none, none, none,
  none, none, none, none, none, none, some w94, some w1212, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w11318, some w6924, some w914,
  some w80, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w2540, some w174, some w2342, none, none, none, none, none, none, none, none, some w2678,
  some w167, none, none, none, none, none, none, none, none, none, some w455, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w14565, some w23958, some w250, some w2327, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w24160, some w14671, some w1670, none, none, none, none, none,
  none, none, none, some w24486, some w24752, none, none, none, none, none, none, none,
  none, none, some w9153
]
private def group18_pathWords14 : PathTable 10 := ⟨#[
  0, 182946518065, 224789105185, 298141119265, 0, 434923735585, 522012934945, 595245482785, 663696524065,
  728121033505, 0, 0, 0, 298141119250, 0, 0, 522012934930, 595245482770,
  663696524050, 728121033490, 0, 0, 0, 298090799635, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371406283060, 0,
  0, 591129704020, 655554213460, 0, 0, 0, 0, 0, 0,
  444942390085, 0, 590400852805, 654825362245, 0, 0, 0, 0, 0,
  0, 0, 522008474710, 582406452310, 650857493590, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 655554200935, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 696108017560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 27182729761, 32386663201, 36899734305,
  40926266145, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32382202966, 36945605718, 40972137558, 0, 0, 0,
  0, 0, 0, 0, 0, 37078910311, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1788375841, 1933928993,
  2271560481, 2539995937, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023896150, 2317431894, 2585867350, 0, 0,
  0, 0, 0, 0, 0, 0, 2309379127, 2561037367, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2590327672
]⟩

private def group18_seed14 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨28776416297511, group18_pathWords14, 2, [0, 5, 6, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 16
  validPaths := (show group18_pathWords14.checked 28776416297511 = true from checked_of_cells (cells := group18_pathCells14) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells15 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w415, none, some w390, none, some w152, some w11, none, none,
  none, some w2, none, none, none, none, some w151, none, none, none, none, none,
  some w195, none, some w205, none, some w184, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, none,
  some w263, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w14, some w1764, some w749, some w290,
  some w959, some w41, none, none, some w17, some w399, some w15, none, none, some w292, some w1201, none,
  none, none, none, none, some w3972, some w554, some w3064, some w512, some w16, some w465, none, none,
  none, none, some w581, some w22, none, none, some w639, none, none, none, none, none,
  none, some w720, some w21, some w618, some w1240, none, none, none, none, none, none, none,
  some w763, some w23, some w756, none, none, none, none, none, none, none, none, some w927,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w2869, none, none, none, some w1759, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w2381
]
private def group18_pathWords15 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390562865, 0, 517986402865, 0, 654820287265,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  654820287250, 0, 0, 0, 0, 0, 371390562835, 0, 517986402835,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23211909921, 27793179185, 32374150177, 36344996641,
  41481032737, 45507564577, 0, 0, 15729124674, 18630615826, 23211909906, 0, 0,
  36344996626, 40926267954, 0, 0, 0, 0, 0, 23211950611, 27793179155,
  32386662931, 36950065683, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27793174820, 0, 0, 40926589220, 0, 0, 0, 0, 0,
  0, 27793756741, 32373936709, 36350136901, 40926589509, 0, 0, 0, 0,
  0, 0, 0, 32383247446, 36946650198, 40973182038, 0, 0, 0,
  0, 0, 0, 0, 0, 37095621991, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450746657, 0, 0,
  0, 2557911841, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2560823877
]⟩

private def group18_seed15 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨29446431064599, group18_pathWords15, 3, [0, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group18_pathWords15.checked 29446431064599 = true from checked_of_cells (cells := group18_pathCells15) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells16 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w697, some w592, none, some w713, none, some w765, some w13, none, none,
  none, none, some w591, none, some w712, none, some w764, some w12, none, none, none, some w25,
  none, none, none, none, some w541, none, none, none, none, none, some w77, none,
  none, none, none, none, none, none, none, none, none, some w66, none, none,
  some w1029, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, some w1329, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1897, some w2438, some w209, some w6451, some w1142, some w6924, some w1287,
  some w80, some w1346, none, none, some w183, none, some w6450, some w1128, some w7360, some w1314, some w85, some w1367,
  none, none, none, some w1642, some w111, none, none, some w957, some w2079, none, none, none,
  none, none, some w2210, some w168, none, none, some w1524, none, none, none, none, none,
  none, some w2496, some w169, some w1504, some w2394, none, none, none, none, none, none, none,
  some w2540, some w174, some w2342, none, none, none, none, none, none, none, none, some w2678,
  some w167, none, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w1786, none, none, none, some w2283, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w6412
]
private def group18_pathWords16 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816625, 371390563105, 0, 517986403105, 0, 663696524065,
  728121033505, 0, 0, 0, 0, 371390563090, 0, 517986403090, 0,
  663696524050, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 654820286995, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 654825362245, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 655554200935, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11416261681, 14049315361, 18630613537, 23211950881, 27793179425, 32386663201, 36950065953,
  40926266145, 45221233441, 0, 0, 14049315234, 0, 23211950866, 27793179410, 32386663186,
  36950065938, 40926266130, 45221233426, 0, 0, 0, 18630615571, 23211909651, 0,
  0, 36344996371, 40926267939, 0, 0, 0, 0, 0, 23211942196,
  27793170740, 0, 0, 40926585140, 0, 0, 0, 0, 0,
  0, 27793691461, 32373871429, 36350071621, 40926585669, 0, 0, 0, 0,
  0, 0, 0, 32382202966, 36945605718, 40972137558, 0, 0, 0,
  0, 0, 0, 0, 0, 37078910311, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450744353, 0, 0,
  0, 2590327585, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2560758597
]⟩

private def group18_seed16 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨29308992111143, group18_pathWords16, 3, [0, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group18_pathWords16.checked 29308992111143 = true from checked_of_cells (cells := group18_pathCells16) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells17 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, some w390, none, some w2224, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, some w205, none, some w184, some w0, none, none, none, none, some w7, none,
  some w1985, none, some w2006, some w67, none, none, none, none, none, some w4, none, none,
  some w263, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w14, some w5813, some w2293, some w4356,
  some w3291, some w141, none, none, some w17, some w399, some w15, some w373, some w2292, none, some w3853, some w142,
  none, none, none, none, none, none, some w3064, some w512, some w16, some w465, none, none,
  none, none, some w581, some w22, some w18521, some w3407, some w162, some w3071, none, none, none, none,
  none, some w720, some w21, some w618, some w1240, none, none, none, none, none, none, none,
  some w763, some w23, some w756, none, none, none, none, none, none, none, none, some w927,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w24170, none, some w772, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1307
]
private def group18_pathWords17 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 517986402865, 0, 654825444385,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 517986402835,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517986398500, 0, 663696519460, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23211909921, 27793773601, 32374149921, 36350153761,
  41481032481, 45507564321, 0, 0, 15729124674, 18630615826, 23211909906, 27793175874, 32374149906,
  0, 41481032466, 45507564306, 0, 0, 0, 0, 0, 0,
  32386662931, 36950065683, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27793174820, 32386658596, 36950061348, 40926261540, 45221228836, 0, 0, 0, 0,
  0, 27793756741, 32373936709, 36350136901, 40926589509, 0, 0, 0, 0,
  0, 0, 0, 32383247446, 36946650198, 40973182038, 0, 0, 0,
  0, 0, 0, 0, 0, 37095621991, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2024166177,
  0, 2557891361, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586985831
]⟩

private def group18_seed17 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨28896675250967, group18_pathWords17, 3, [0, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group18_pathWords17.checked 28896675250967 = true from checked_of_cells (cells := group18_pathCells17) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells18 : List (Option (WordWitness 10)) := [
  none, some w632, some w1, some w241, none, some w231, some w59, none, some w1380, some w11, none, none,
  none, some w240, none, none, none, none, none, none, none, none, none, none,
  none, some w63, none, none, some w184, some w0, none, none, none, none, some w125, none,
  some w145, none, some w122, none, none, none, none, none, none, some w4, none, none,
  some w1531, some w18, none, none, none, none, none, none, some w225, none, none, none,
  none, none, none, none, none, none, none, some w331, some w19778, none, none, none,
  none, none, none, none, none, none, some w567, none, none, none, none, none,
  none, none, none, none, none, some w909, none, none, none, none, none, none,
  none, none, none, none, none, some w17977, some w505, some w14934, some w2492, some w987, some w3161, some w188,
  some w353, some w41, none, none, some w17, some w14933, some w2491, none, some w3160, none, some w363, none,
  none, none, none, none, none, some w2887, some w424, none, some w16, some w465, none, none,
  none, none, some w18239, some w22, some w18520, some w3845, some w18921, some w165, none, none, none, none,
  none, some w720, some w21, none, some w160, some w2348, none, none, none, none, none, none,
  some w18519, some w3406, some w18920, none, none, none, none, none, none, none, none, some w18780,
  some w3168, none, none, none, none, none, none, none, none, none, some w5038, some w2990,
  none, none, none, none, none, none, none, none, none, some w5293, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w24166, none, some w24746, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w14721
]
private def group18_pathWords18 : PathTable 10 := ⟨#[
  0, 156138763825, 251665994785, 299196965665, 0, 444690940465, 517983327265, 0, 654818563105,
  728121033265, 0, 0, 0, 299196965650, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 444690940435, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 389104939300, 0,
  517985415460, 0, 654820651300, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 663696380485, 728120889925, 0, 0, 0, 0,
  0, 0, 517985280310, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591183090535, 655607599975, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662836426360, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 709778171785,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9758602801, 15711228961, 18698691361, 24319058721, 27793183777, 32374088481, 36946990113,
  40926290721, 45507564577, 0, 0, 15729124674, 18698691346, 24319058706, 0, 32374088466,
  0, 40926290706, 0, 0, 0, 0, 0, 0, 27793900051,
  32374080019, 0, 40926265875, 45221233171, 0, 0, 0, 0, 24301154596,
  27793174820, 32385675556, 36949078308, 40975610148, 45507555620, 0, 0, 0, 0,
  0, 27793756741, 32373936709, 0, 40926122565, 45221089861, 0, 0, 0,
  0, 0, 0, 32385540406, 36948943158, 40975474998, 0, 0, 0,
  0, 0, 0, 0, 0, 37132309351, 41427276647, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41427285624, 44361135736,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44361279369, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2024104737,
  0, 2560975649, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2589205351
]⟩

private def group18_seed18 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨27797163627031, group18_pathWords18, 3, [0, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group18_pathWords18.checked 27797163627031 = true from checked_of_cells (cells := group18_pathCells18) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells19 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, none, some w713, none, some w765, some w13, none, none,
  none, some w2, none, none, some w712, none, some w764, some w12, none, none, none, none,
  none, none, some w205, none, some w184, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, none,
  some w263, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w14, some w448, some w6924, some w1287,
  some w80, some w1346, none, none, some w17, some w399, some w15, none, some w7360, some w1314, some w85, some w1367,
  none, none, none, none, none, none, some w3064, some w512, some w16, some w465, none, none,
  none, none, some w581, some w22, none, none, some w639, none, none, none, none, none,
  none, some w720, some w21, some w618, some w1240, none, none, none, none, none, none, none,
  some w763, some w23, some w756, none, none, none, none, none, none, none, none, some w927,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w2869, none, none, none, some w2283, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w2381
]
private def group18_pathWords19 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 0, 517986403105, 0, 663696524065,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 517986403090, 0,
  663696524050, 728121033490, 0, 0, 0, 0, 0, 0, 517986402835,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23211909921, 27793175585, 32386663201, 36950065953,
  40926266145, 45221233441, 0, 0, 15729124674, 18630615826, 23211909906, 0, 32386663186,
  36950065938, 40926266130, 45221233426, 0, 0, 0, 0, 0, 0,
  32386662931, 36950065683, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27793174820, 0, 0, 40926589220, 0, 0, 0, 0, 0,
  0, 27793756741, 32373936709, 36350136901, 40926589509, 0, 0, 0, 0,
  0, 0, 0, 32383247446, 36946650198, 40973182038, 0, 0, 0,
  0, 0, 0, 0, 0, 37095621991, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450746657, 0, 0,
  0, 2590327585, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2560823877
]⟩

private def group18_seed19 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨28896675250743, group18_pathWords19, 3, [0, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group18_pathWords19.checked 28896675250743 = true from checked_of_cells (cells := group18_pathCells19) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells20 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, some w152, none, none, none,
  some w26, some w2, some w769, none, some w977, none, some w151, some w50, none, none, none, none,
  some w1010, none, some w1038, none, some w1336, some w56, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, none, none,
  some w834, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w1030, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w3140, some w130, some w372, some w14, none, none, some w290,
  some w2985, none, none, none, some w1518, some w399, some w15, some w2076, some w1445, some w292, some w1821, some w88,
  none, none, none, none, some w1598, some w2288, some w1446, some w1946, some w1850, some w93, none, none,
  none, none, some w1919, some w82, none, none, some w1315, none, none, none, none, none,
  none, some w2118, some w86, some w1422, some w3546, none, none, none, none, none, none, none,
  some w2120, some w90, some w1947, none, none, none, none, none, none, none, none, some w2124,
  some w113, none, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w6046, none,
  none, none, some w2870, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w10047
]
private def group18_pathWords20 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 654820287265,
  0, 0, 0, 251665994770, 298089816850, 371390562610, 0, 517986402610, 0,
  654820287250, 728121033010, 0, 0, 0, 0, 371390562595, 0, 517986402595,
  0, 663696523555, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 654825431365, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 655571895655, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9571886401, 15729124673, 18630615841, 23211909921, 0, 0, 36344996641,
  40926267953, 0, 0, 0, 15711228946, 18630615826, 23211909906, 27793178930, 32374150162,
  36344996626, 41481032722, 45507564562, 0, 0, 0, 0, 23211910163, 27793178915,
  32374150163, 36950065443, 41481032723, 45507564563, 0, 0, 0, 0, 23211946516,
  27793175060, 0, 0, 40926589460, 0, 0, 0, 0, 0,
  0, 27793760581, 32373940549, 36350140741, 40926589253, 0, 0, 0, 0,
  0, 0, 0, 32383308886, 36946711638, 40973243478, 0, 0, 0,
  0, 0, 0, 0, 0, 37096605031, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1450746642, 0,
  0, 0, 2557911826, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2560827717
]⟩

private def group18_seed20 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨29446431064591, group18_pathWords20, 3, [1, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group18_pathWords20.checked 29446431064591 = true from checked_of_cells (cells := group18_pathCells20) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells21 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w915, some w84, some w59, none, some w19840, some w208, none, none,
  none, some w2, none, some w83, none, none, some w19839, some w207, none, none, none, none,
  none, none, none, none, some w184, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, some w127,
  some w1531, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w202, some w3150, some w2498, some w188,
  some w1646, some w19200, none, none, some w17, some w399, some w203, some w3390, some w254, none, some w1621, some w19199,
  none, none, none, none, none, none, none, none, some w16, some w465, none, none,
  none, none, some w581, some w22, none, none, some w2152, some w165, none, none, none, none,
  none, some w720, some w21, some w6141, some w160, some w2348, none, none, none, none, none, none,
  some w763, some w23, some w19026, some w1923, none, none, none, none, none, none, none, some w927,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2960, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1842
]
private def group18_pathWords21 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 370350257185, 434991899425, 517983327265, 0, 663694435105,
  728118944545, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  663694435090, 728118944530, 0, 0, 0, 0, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 663696380485, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 22675039009, 27186996001, 32383587361, 36946990113,
  40924177185, 45219144481, 0, 0, 15729124674, 18630615826, 22675038994, 27186995986, 32373957954,
  0, 40924177170, 45219144466, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27793174820, 0, 0, 41481023780, 45507555620, 0, 0, 0, 0,
  0, 27793756741, 32373936709, 37095622501, 40926122565, 45221089861, 0, 0, 0,
  0, 0, 0, 32383247446, 36946650198, 41480888630, 45507420470, 0, 0,
  0, 0, 0, 0, 0, 37095621991, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2592564001, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735884169
]⟩

private def group18_seed21 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697652261399, group18_pathWords21, 3, [0, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group18_pathWords21.checked 26697652261399 = true from checked_of_cells (cells := group18_pathCells21) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells22 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, none, some w152, none, none, none,
  some w26, some w2, some w769, some w6192, none, some w5621, some w151, some w50, none, none, none, some w25,
  some w1010, some w5608, none, some w5901, some w541, some w56, none, none, none, none, some w27, none,
  none, some w311, some w5627, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, some w11736, none,
  none, none, none, none, none, none, none, some w39, some w1030, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w372, none, none, none, none,
  some w3850, none, none, none, some w1518, some w399, none, none, none, none, some w1821, none,
  none, none, none, some w1642, none, none, none, none, some w1850, none, none, none,
  none, none, none, none, none, none, some w928, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w14455, some w14470, some w8380,
  none, none, none, none, some w24938, none, none, none, some w11047, some w14505, none, none,
  none, none, some w398, none, none, none, none, some w14504, none, none, none, none,
  some w611, none, none, none, none, none, none, none, none, none, some w7807
]
private def group18_pathWords22 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 0, 654820287265,
  0, 0, 0, 251665994770, 298089816850, 371390562610, 435043201330, 0, 591167648050,
  654820287250, 728121033010, 0, 0, 0, 298089816595, 371390562595, 435043201315, 0,
  591167648035, 654820286995, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 591147398740, 655571908180, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 654734173270, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 655571895655, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630615841, 0, 0, 0, 0,
  40926267937, 0, 0, 0, 15711228946, 18630615826, 0, 0, 0,
  0, 41481032722, 0, 0, 0, 0, 18630615571, 0, 0,
  0, 0, 41481032723, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 41391584852, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 713516353, 981951809, 1164413473, 0, 0, 0,
  0, 2592564545, 0, 0, 0, 977626898, 1251504434, 0, 0,
  0, 0, 2557891602, 0, 0, 0, 0, 1251504419, 0,
  0, 0, 0, 2557891603, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2585884244
]⟩

private def group18_seed22 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨27384846795279, group18_pathWords22, 2, [0, 1, 2, 3, 8]⟩
  ears := ⟨#[

]⟩
  edges := 16
  validPaths := (show group18_pathWords22.checked 27384846795279 = true from checked_of_cells (cells := group18_pathCells22) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells23 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, none, some w788, none, some w1028, some w1277, some w50, none, none, none, none,
  none, some w731, none, some w1135, some w1336, some w56, none, none, none, none, some w27, none,
  none, none, some w550, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, some w978, none,
  none, none, none, none, none, none, none, some w39, some w1030, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w3140, some w130, some w372, some w14, none, none, none,
  some w353, none, none, none, some w1518, some w399, some w15, some w1343, some w1920, some w1903, some w363, some w88,
  none, none, none, none, none, some w1354, some w2169, some w1744, some w1850, some w93, none, none,
  none, none, some w1919, some w82, none, some w997, some w3286, none, none, none, none, none,
  none, some w2118, some w86, none, some w1726, none, none, none, none, none, none, none,
  some w2120, some w1551, some w1947, none, none, none, none, none, none, none, none, some w2124,
  some w113, none, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w5763, none, none, none,
  none, none, some w398, none, none, none, none, none, none, none, none, none,
  some w611
]
private def group18_pathWords23 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 444690940210, 0, 591218950450,
  663696523570, 728121033010, 0, 0, 0, 0, 0, 444690940195, 0,
  591218950435, 663696523555, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 654820651540, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 654885131350, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 655571895655, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9571886401, 15729124673, 18630615841, 23211909921, 0, 0, 0,
  40926290721, 0, 0, 0, 15711228946, 18630615826, 23211909906, 27793183762, 32374079794,
  36951184402, 40926290706, 45507564562, 0, 0, 0, 0, 0, 27793183763,
  32374079779, 36951184403, 41481032723, 45507564563, 0, 0, 0, 0, 23211946516,
  27793175060, 0, 36345360916, 40926290708, 0, 0, 0, 0, 0,
  0, 27793760581, 32373940549, 0, 40930320709, 0, 0, 0, 0,
  0, 0, 0, 32383308886, 36409840726, 40973243478, 0, 0, 0,
  0, 0, 0, 0, 0, 37096605031, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 980833298, 0, 0, 0,
  0, 0, 2557891602, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2557891603
]⟩

private def group18_seed23 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨32195210134031, group18_pathWords23, 3, [1, 2, 8]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group18_pathWords23.checked 32195210134031 = true from checked_of_cells (cells := group18_pathCells23) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells24 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w231, none, some w147, some w460, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, some w63, none, some w28, some w184, some w0, none, none, none, none, some w7, none,
  none, none, some w122, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w126, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w14, some w987, some w1466, some w837,
  some w353, some w41, none, none, some w17, some w399, some w15, none, none, none, some w363, none,
  none, none, none, none, none, some w2887, some w424, some w3284, some w16, some w465, none, none,
  none, none, some w581, some w22, none, some w502, some w1325, none, none, none, none, none,
  none, some w720, some w21, none, some w583, none, none, none, none, none, none, none,
  some w763, some w471, some w756, none, none, none, none, none, none, none, none, some w927,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, some w2654, none,
  none, none, none, none, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w12624
]
private def group18_pathWords24 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690940465, 0, 591218950705, 663696523825,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 444690940435, 0,
  591218950675, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 654820651300, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23211909921, 27793183777, 32374080049, 36951184417,
  40926290721, 45507564577, 0, 0, 15729124674, 18630615826, 23211909906, 0, 0,
  0, 40926290706, 0, 0, 0, 0, 0, 0, 27793900051,
  32374080019, 37168169491, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27793174820, 0, 36345360676, 40926290724, 0, 0, 0, 0, 0,
  0, 27793756741, 32373936709, 0, 40930316869, 0, 0, 0, 0,
  0, 0, 0, 32383247446, 36409779286, 40973182038, 0, 0, 0,
  0, 0, 0, 0, 0, 37095621991, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 980833313, 0, 0, 0, 0,
  0, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2560967187
]⟩

private def group18_seed24 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨32195210134039, group18_pathWords24, 3, [0, 2, 8]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group18_pathWords24.checked 32195210134039 = true from checked_of_cells (cells := group18_pathCells24) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells25 : List (Option (WordWitness 10)) := [
  none, some w65, some w3862, some w3, none, some w529, some w634, none, none, none, none, none,
  some w26, some w2, some w698, some w845, some w793, none, none, some w50, none, none, none, some w4015,
  some w609, some w30505, none, none, none, some w3890, none, none, none, none, some w27, some w13317,
  some w72, some w13388, none, some w580, none, none, none, none, none, some w31, none, some w15650,
  none, some w800, none, none, none, none, none, none, some w4642, some w13387, none, none,
  none, none, none, none, none, none, none, some w13389, none, none, none, none,
  none, none, none, none, none, none, some w13429, none, none, none, none, none,
  none, none, none, none, none, some w13456, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w139, some w14, some w8485, some w1572, some w1067,
  none, some w1037, none, none, some w10112, some w51, some w15, none, some w1270, some w7377, some w124, some w88,
  none, none, none, some w6441, some w14968, some w7319, none, none, some w4368, some w176, none, none,
  none, none, some w201, some w82, some w352, some w18732, some w1116, some w920, none, none, none, none,
  none, some w146, some w86, some w28078, some w1288, some w1359, none, none, none, none, none, none,
  some w159, some w5837, some w18961, some w30025, none, none, none, none, none, none, none, some w10237,
  some w13131, none, none, none, none, none, none, none, none, none, some w11518, some w13180,
  none, none, none, none, none, none, none, none, none, some w11576, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w4114, none, some w829, none,
  none, none, none, some w17951, none, none, none, none, some w23639, none, none, none,
  none, some w2115, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w25732
]
private def group18_pathWords25 : PathTable 10 := ⟨#[
  0, 153168078145, 251665982785, 298089816865, 0, 444690801985, 517983069505, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 361107130210, 434890119730, 517982995810, 0,
  0, 728121033010, 0, 0, 0, 297998453155, 361086028195, 422317623715, 0,
  0, 0, 728120841235, 0, 0, 0, 0, 371390558740, 434390009620,
  517982987860, 591147656980, 0, 728121025300, 0, 0, 0, 0, 0,
  444690800965, 0, 591147725125, 0, 728120832325, 0, 0, 0, 0,
  0, 0, 517982995750, 591147647350, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147717655, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662270460280, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700722714505,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630613553, 23211909921, 27149375601, 32373941569, 36946732353,
  0, 45507564081, 0, 0, 15729103954, 18630613554, 23211909906, 0, 32373937234,
  36946671186, 40926265650, 45507564562, 0, 0, 0, 18557143459, 23120546211, 27147078051,
  0, 0, 40926073875, 45507564051, 0, 0, 0, 0, 23211909908,
  27793175060, 32373936724, 36946732820, 40926257940, 45507564052, 0, 0, 0, 0,
  0, 27793174821, 32373940549, 36946671141, 40926064965, 45507551557, 0, 0, 0,
  0, 0, 0, 32373936726, 36946658598, 41391833462, 45507233062, 0, 0,
  0, 0, 0, 0, 0, 36946727959, 41391903767, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391833464, 43795169656,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43794044809, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 983070290, 0, 1450744370, 0,
  0, 0, 0, 2844202066, 0, 0, 0, 0, 1377274275,
  0, 0, 0, 0, 2844221971, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844201765
]⟩

private def group18_seed25 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559007887, group18_pathWords25, 3, [1, 2, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 41
  validPaths := (show group18_pathWords25.checked 17901559007887 = true from checked_of_cells (cells := group18_pathCells25) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells26 : List (Option (WordWitness 10)) := [
  none, some w2905, some w8001, some w3, none, some w19449, some w634, some w499, none, some w3205, none, none,
  some w26, some w2, some w698, some w477, some w793, some w549, none, some w50, none, none, none, none,
  some w609, some w458, none, none, none, some w8092, none, none, none, none, some w27, some w2831,
  some w2909, some w2774, none, some w397, none, none, none, none, none, some w31, none, none,
  none, some w800, none, none, none, none, none, none, some w2772, some w3877, none, some w506,
  none, none, none, none, none, none, none, some w6562, none, none, none, none,
  none, none, none, none, none, none, some w7006, none, none, none, none, none,
  none, none, none, none, none, some w7011, none, none, none, none, none, none,
  none, none, none, none, none, some w3522, some w130, some w1443, some w14, some w1688, some w2751, some w1575,
  some w4603, some w141, none, none, none, some w51, some w15, none, some w851, some w1273, some w124, some w142,
  none, none, none, some w1967, some w767, none, none, none, some w10270, some w93, none, none,
  none, none, some w3652, some w82, some w582, some w4165, some w684, some w1451, none, none, none, none,
  none, some w239, some w86, some w284, some w1288, some w919, none, none, none, none, none, none,
  some w232, some w3843, some w774, some w1195, none, none, none, none, none, none, none, some w3539,
  some w7953, none, none, none, none, none, none, none, none, none, some w3851, some w7418,
  none, none, none, none, none, none, none, none, none, some w4383, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, some w24146, some w11136, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2326, some w1866, none, none, none, none, none, none,
  none, none, none, some w24456
]
private def group18_pathWords26 : PathTable 10 := ⟨#[
  0, 165232129345, 251665737025, 298089816865, 0, 422930167105, 517983069505, 591147787585, 0,
  728120833345, 0, 0, 251665994770, 298089816850, 361107130210, 444690813970, 517982995810, 591146538610,
  0, 728121033010, 0, 0, 0, 0, 361086028195, 434884807075, 0,
  0, 0, 728116909075, 0, 0, 0, 0, 371390558740, 434774766100,
  517983265300, 591150871060, 0, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 728120832325, 0, 0, 0, 0,
  0, 0, 517983256870, 591150715510, 0, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591146538535, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662251594360, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700420859785,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10613306689, 15729124673, 18583488289, 23211909921, 27173422881, 32373954081, 36946929441,
  40926065985, 45507564321, 0, 0, 0, 18630613554, 23211909906, 0, 32373953554,
  36946658658, 40926265650, 45507564306, 0, 0, 0, 18625300899, 22567946659, 0,
  0, 0, 40922141715, 45507564563, 0, 0, 0, 0, 22457905684,
  27793175060, 32373941844, 36946928148, 40926261780, 45507552020, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36946650981, 40926064965, 45507551541, 0, 0, 0,
  0, 0, 0, 32373937238, 36946919718, 40921928790, 45507285846, 0, 0,
  0, 0, 0, 0, 0, 36946919719, 41390724647, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41394901624, 43776303736,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43843135369, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 2023372097,
  2309183009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023371046, 2267223126, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309183015
]⟩

private def group18_seed26 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559040783, group18_pathWords26, 3, [0, 5, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 41
  validPaths := (show group18_pathWords26.checked 17901559040783 = true from checked_of_cells (cells := group18_pathCells26) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells27 : List (Option (WordWitness 10)) := [
  none, some w2305, none, some w3, none, some w529, none, some w19696, none, some w3333, none, none,
  some w26, some w2, none, some w600, some w422, some w549, none, some w50, none, none, none, some w476,
  none, some w458, none, none, none, some w56, none, none, none, none, some w27, some w4404,
  some w2692, some w31681, none, some w580, none, none, none, none, none, some w31, none, some w2264,
  none, some w374, none, none, none, none, none, none, some w34, some w4647, none, some w19977,
  none, none, none, none, none, none, none, some w2094, none, none, none, none,
  none, none, none, none, none, none, some w2268, none, none, none, none, none,
  none, none, none, none, none, some w2269, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w2533, some w14, some w2493, some w1673, some w28118,
  some w6150, some w1037, none, none, some w436, some w51, some w15, some w3274, some w3836, some w607, some w124, some w88,
  none, none, none, some w2742, some w767, some w2885, none, none, some w123, some w176, none, none,
  none, none, some w5802, some w82, some w7356, some w3996, some w1116, some w546, none, none, none, none,
  none, some w400, some w86, some w10244, some w564, some w2766, none, none, none, none, none, none,
  some w479, some w90, some w18877, some w30035, none, none, none, none, none, none, none, some w13041,
  some w4373, none, none, none, none, none, none, none, none, none, some w13136, some w3173,
  none, none, none, none, none, none, none, none, none, some w11583, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w4114, none, none, some w312,
  none, none, none, some w806, none, none, none, none, none, some w11081, none, none,
  none, some w17953, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2329
]
private def group18_pathWords27 : PathTable 10 := ⟨#[
  0, 169812911425, 0, 298089816865, 0, 444690801985, 0, 591151965505, 0,
  728120894785, 0, 0, 251665994770, 298089816850, 0, 444690797650, 517983327250, 591146538610,
  0, 728121033010, 0, 0, 0, 279800416675, 0, 434884807075, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 434455028500,
  517983326740, 591151965460, 0, 728121025300, 0, 0, 0, 0, 0,
  444690800965, 0, 591151964485, 0, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 591146537590, 0, 728116838710, 0, 0, 0,
  0, 0, 0, 0, 591151841575, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662336443000, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 701778438025,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18563504689, 23211909921, 27153439281, 32373957921, 36946997841,
  40926127425, 45507564081, 0, 0, 15729124626, 18630613554, 23211909906, 27793174866, 32373957906,
  36946990098, 40926265650, 45507564562, 0, 0, 0, 18541414819, 22567946659, 27131349411,
  0, 0, 40926265635, 45507564051, 0, 0, 0, 0, 22138168084,
  27793175060, 32373941524, 36946989588, 40926257940, 45507555860, 0, 0, 0, 0,
  0, 27793175061, 32373940549, 36946997781, 40926126405, 45507555861, 0, 0, 0,
  0, 0, 0, 32373940566, 36946711638, 40922071350, 45507301686, 0, 0,
  0, 0, 0, 0, 0, 36946989351, 41396027687, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41396015736, 43861152376,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43860961161, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 983070290, 0, 0, 1737073426,
  0, 0, 0, 2844222226, 0, 0, 0, 0, 0,
  1697089955, 0, 0, 0, 2844206355, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844205366
]⟩

private def group18_seed27 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559042767, group18_pathWords27, 3, [1, 2, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 39
  validPaths := (show group18_pathWords27.checked 17901559042767 = true from checked_of_cells (cells := group18_pathCells27) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells28 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w529, none, some w499, none, some w3097, none, none,
  some w26, some w2, none, some w600, none, some w549, some w354, some w50, none, none, none, some w476,
  none, some w458, none, none, none, some w56, none, none, none, none, some w27, some w4404,
  none, some w3311, some w2842, some w580, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w4647, some w2185, some w506,
  none, none, none, none, none, none, none, some w39, none, some w408, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w2533, some w14, some w2493, some w1572, some w4359,
  some w1727, some w1037, none, none, some w436, some w51, some w15, some w3274, some w1270, some w3842, some w2817, some w771,
  none, none, none, some w2742, some w767, some w2885, none, none, some w123, some w176, none, none,
  none, none, some w5802, some w82, some w7356, some w407, some w1116, some w3294, none, none, none, none,
  none, some w400, some w86, some w284, some w3289, some w929, none, none, none, none, none, none,
  some w479, some w90, some w11529, some w2903, none, none, none, none, none, none, none, some w5557,
  some w657, some w19282, none, none, none, none, none, none, none, none, some w6154, some w114,
  none, none, none, none, none, none, none, none, none, some w6957, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w312,
  none, none, some w398, some w6871, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w12614, some w6878, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w25061
]
private def group18_pathWords28 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 444690801985, 0, 591147787585, 0,
  728049870145, 0, 0, 251665994770, 298089816850, 0, 444690797650, 0, 591146538610,
  662372242450, 728121033010, 0, 0, 0, 279800416675, 0, 434884807075, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 434455028500,
  0, 591147787540, 662372241940, 728121025300, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591146537590, 662371963990, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18563504689, 23211909921, 27153439281, 32373941569, 36946736721,
  41398265121, 45507564081, 0, 0, 15729124626, 18630613554, 23211909906, 27793174866, 32373937234,
  36946663026, 41398265106, 43896951826, 0, 0, 0, 18541414819, 22567946659, 27131349411,
  0, 0, 40926265635, 45507564051, 0, 0, 0, 0, 22138168084,
  27793175060, 32373941524, 36946736724, 40926257940, 43896951316, 0, 0, 0, 0,
  0, 27793175061, 32373940549, 36946650981, 41398247749, 45507293509, 0, 0, 0,
  0, 0, 0, 32373940566, 36946711638, 41398247766, 45507293526, 0, 0,
  0, 0, 0, 0, 0, 36946658599, 40854701415, 45503038759, 0,
  0, 0, 0, 0, 0, 0, 0, 41390723704, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776288649, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1737073426,
  0, 0, 2557891602, 2743559442, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2557620566, 2843943254, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736072585
]⟩

private def group18_seed28 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901567427279, group18_pathWords28, 3, [1, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 47
  validPaths := (show group18_pathWords28.checked 17901567427279 = true from checked_of_cells (cells := group18_pathCells28) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells29 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w100, some w59, some w721, some w38, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w97, none, some w67, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, some w758,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1443, some w14, some w448, some w281, some w188,
  some w80, some w141, none, none, some w17, some w51, some w15, some w373, some w254, some w1199, some w85, some w142,
  none, none, none, none, none, some w277, none, none, some w16, some w92, none, none,
  none, none, some w73, some w22, none, some w1585, some w162, some w165, none, none, none, none,
  none, some w87, some w21, some w1553, some w160, some w475, none, none, none, none, none, none,
  some w96, some w23, some w1423, some w5878, none, none, none, none, none, none, none, some w1355,
  some w170, some w4182, none, none, none, none, none, none, none, none, some w1449, some w37,
  none, none, none, none, none, none, none, none, none, some w1625, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w7776, some w149, none, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2141, none, none, none, some w5512, none, none,
  none, none, none, none, none, none, none, some w2329
]
private def group18_pathWords29 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 444690813985, 517983327265, 591149754145, 662372242465,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728116573270, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18583488289, 23211909921, 27793175585, 32373953569, 36946990113,
  40926266145, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27793175874, 32373957954,
  36946859634, 40926266130, 45507564306, 0, 0, 0, 0, 0, 27181681059,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36946929444, 40926261540, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946997829, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41398248534, 45507298614, 0, 0,
  0, 0, 0, 0, 0, 36946990119, 40853718375, 45503370279, 0,
  0, 0, 0, 0, 0, 0, 0, 41396028024, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43861157769, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450718241, 1737073441, 0,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1736643141, 0, 0, 0, 2844205365, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844205366
]⟩

private def group18_seed29 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901567431479, group18_pathWords29, 3, [0, 4, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 37
  validPaths := (show group18_pathWords29.checked 17901567431479 = true from checked_of_cells (cells := group18_pathCells29) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells30 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w100, some w59, some w148, none, some w542, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, some w97, some w62, some w67, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1443, some w14, some w1688, some w281, some w188,
  some w1448, some w141, none, none, some w17, some w51, some w15, some w373, some w254, none, none, some w142,
  none, none, none, some w134, some w319, some w277, some w248, some w324, some w16, some w92, none, none,
  none, none, some w73, some w22, some w1620, some w1585, some w162, some w165, none, none, none, none,
  none, some w87, some w21, some w1553, some w160, some w919, none, none, none, none, none, none,
  some w1283, some w23, some w2216, some w5878, none, none, none, none, none, none, none, some w1355,
  some w35, some w7429, none, none, none, none, none, none, none, none, some w1449, some w8617,
  none, none, none, none, none, none, none, none, none, some w1625, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w7765,
  some w5765, none, none, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w11061, none, none, none, none, some w1051,
  none, none, none, none, none, none, none, none, none, some w5512
]
private def group18_pathWords30 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 444690813985, 517983327265, 581519448625, 0,
  728120906785, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 591146415700, 662249698900, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18583488289, 23211909921, 27173422881, 32373953569, 36946990113,
  40926139425, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27793175874, 32373957954,
  0, 0, 45507564306, 0, 0, 0, 18630611475, 22588918179, 27181681059,
  31763630499, 36344965539, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32373954084, 36946929444, 40926261540, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946997829, 40926122565, 45507551541, 0, 0, 0,
  0, 0, 0, 32373953574, 36946650198, 41394907254, 45507298614, 0, 0,
  0, 0, 0, 0, 0, 36946990119, 41390589287, 45502190439, 0,
  0, 0, 0, 0, 0, 0, 0, 41396028024, 45403682424,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43861157769, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1161197601, 1403619105, 0, 0,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1403619108, 0, 0, 0, 0, 2844222244, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844205365
]⟩

private def group18_seed30 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902100110103, group18_pathWords30, 3, [0, 3, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group18_pathWords30.checked 17902100110103 = true from checked_of_cells (cells := group18_pathCells30) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells31 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w100, some w143, some w107, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, some w97, some w62, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1443, some w14, some w1688, some w281, some w1575,
  some w418, some w141, none, none, some w17, some w51, some w15, some w373, none, some w246, none, some w142,
  none, none, none, some w134, some w319, some w277, some w248, some w324, some w16, some w92, none, none,
  none, none, some w73, some w22, some w1620, some w1585, some w162, some w365, none, none, none, none,
  none, some w87, some w21, some w1447, some w282, some w919, none, none, none, none, none, none,
  some w1283, some w23, some w181, some w5598, none, none, none, none, none, none, none, some w1468,
  some w35, some w1389, none, none, none, none, none, none, none, none, some w1376, some w1485,
  none, none, none, none, none, none, none, none, none, some w1450, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w4115,
  none, none, some w14576, some w2067, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w515, some w1476, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w11135
]
private def group18_pathWords31 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 444690813985, 508218087985, 591152960545, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 591146415700, 662249698900, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18583488289, 23211909921, 27173422881, 32373953569, 36946929441,
  41397146657, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27793175874, 0,
  36947060034, 0, 45507564306, 0, 0, 0, 18630611475, 22588918179, 27181681059,
  31763630499, 36344965539, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32373954084, 36946929444, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36947059269, 41390606181, 45507551541, 0, 0, 0,
  0, 0, 0, 32373953574, 36946650198, 40922850390, 45507367974, 0, 0,
  0, 0, 0, 0, 0, 36946920039, 41390589287, 45501986151, 0,
  0, 0, 0, 0, 0, 0, 0, 41397146664, 45400413816,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43879056009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1161467937, 0, 0, 1985194273,
  2309182497, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2023371044, 2271555876, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309182503
]⟩

private def group18_seed31 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902100237079, group18_pathWords31, 3, [0, 3, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group18_pathWords31.checked 17902100237079 = true from checked_of_cells (cells := group18_pathCells31) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells32 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, some w59, some w107, some w38, some w542, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w97, none, some w67, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1443, some w14, some w1688, some w281, some w188,
  some w1448, some w141, none, none, some w17, some w51, some w15, some w373, some w254, some w246, some w267, some w142,
  none, none, none, some w134, none, some w277, none, some w324, some w16, some w92, none, none,
  none, none, some w73, some w22, some w1643, some w1585, some w162, some w165, none, none, none, none,
  none, some w87, some w21, some w1553, some w160, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w5878, none, none, none, none, none, none, none, some w1355,
  some w170, some w4182, none, none, none, none, none, none, none, none, some w1449, some w5297,
  none, none, none, none, none, none, none, none, none, some w1183, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, some w3131, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w14597, none, none, some w2329, none, none, none, none,
  none, none, none, none, none, some w11227
]
private def group18_pathWords32 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 517983327265, 591152960545, 662372242465,
  728120906785, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18583488289, 23211909921, 27173422881, 32373953569, 36946990113,
  40926139425, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27793175874, 32373957954,
  36947060034, 41398265154, 45507564306, 0, 0, 0, 18630611475, 0, 27181681059,
  0, 36344965539, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32365426260, 36946929444, 40926261540, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946997829, 40926122565, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45507298614, 0, 0,
  0, 0, 0, 0, 0, 36946990119, 40853718375, 45503370279, 0,
  0, 0, 0, 0, 0, 0, 0, 41396028024, 45403694904,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43896951849, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 2016826401,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2022851894, 0, 0, 2844205366, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2843956263
]⟩

private def group18_seed32 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902104433431, group18_pathWords32, 3, [0, 5, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group18_pathWords32.checked 17902104433431 = true from checked_of_cells (cells := group18_pathCells32) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells33 : List (Option (WordWitness 10)) := [
  none, some w658, some w740, some w3, none, some w84, none, some w15628, none, some w4867, none, none,
  none, some w2, none, some w83, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w741, none, none, none, none, some w4189, some w109,
  some w72, some w4032, none, some w135, none, none, none, none, none, some w3705, none, some w252,
  none, none, none, none, none, none, none, none, none, some w4201, none, some w1254,
  none, none, none, none, none, none, none, some w186, none, none, none, none,
  none, none, none, none, none, none, some w429, none, none, none, none, none,
  none, none, none, none, none, some w530, none, none, none, none, none, none,
  none, none, none, none, none, some w5231, some w6440, some w291, some w202, some w3149, some w18409, some w18588,
  some w6147, some w4831, none, none, some w3142, some w51, some w203, some w692, none, none, none, none,
  none, none, none, some w134, none, some w1311, none, some w15162, some w2895, some w6188, none, none,
  none, none, some w26341, some w9240, some w352, some w266, some w7401, some w474, none, none, none, none,
  none, some w146, some w3984, some w4358, some w3679, some w2217, none, none, none, none, none, none,
  some w159, some w28083, some w8581, some w2082, none, none, none, none, none, none, none, some w5275,
  some w2024, none, none, none, none, none, none, none, none, none, some w5281, some w1769,
  none, none, none, none, none, none, none, none, none, some w6510, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2110,
  none, some w149, none, some w14629, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w17343, none, some w2661, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2143
]
private def group18_pathWords33 : PathTable 10 := ⟨#[
  0, 164625947185, 251665864225, 298089816865, 0, 434991899425, 0, 580984674865, 0,
  728118944305, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728118944275, 0, 0, 0, 0, 369924675700, 444690797140,
  517982987860, 591146407540, 0, 700391650900, 0, 0, 0, 0, 0,
  421236672325, 0, 591146411845, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 591146407030, 0, 700391650390, 0, 0, 0,
  0, 0, 0, 0, 591146411335, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249559160, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700388296585,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10007124529, 15729116449, 18630611505, 22675039009, 27186991665, 31228860977, 36311308849,
  40924176945, 45507434017, 0, 0, 15729116514, 18630613554, 22675038994, 27186993714, 0,
  0, 0, 0, 0, 0, 0, 18630611475, 0, 27186991635,
  0, 36311542179, 40924176915, 45507432979, 0, 0, 0, 0, 22032324724,
  27793175124, 32373936724, 36946650708, 41390593652, 43798525524, 0, 0, 0, 0,
  0, 27793174821, 32373936741, 36946732869, 41390597957, 43774478149, 0, 0, 0,
  0, 0, 0, 32373936726, 36946728054, 41390593142, 43798525014, 0, 0,
  0, 0, 0, 0, 0, 36946650439, 41390597447, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593144, 43774268536,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774199689, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1200202529, 0, 1737073441, 0,
  2269471281, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1648007284, 0, 2309165652, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309165654
]⟩

private def group18_seed33 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902096108167, group18_pathWords33, 3, [0, 3, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group18_pathWords33.checked 17902096108167 = true from checked_of_cells (cells := group18_pathCells33) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells34 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, some w59, some w107, some w38, some w542, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, some w62, some w67, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1519, some w14, some w4777, some w281, some w188,
  some w1448, some w141, none, none, some w17, some w51, some w15, some w373, some w254, some w246, some w267, some w142,
  none, none, none, some w134, none, none, some w248, some w324, some w16, some w92, none, none,
  none, none, some w73, some w22, some w2077, some w1996, some w162, some w165, none, none, none, none,
  none, some w87, some w21, some w1872, some w160, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w192, none, none, none, none, none, none, none, some w115,
  some w170, some w4625, none, none, none, none, none, none, none, none, some w1376, some w5297,
  none, none, none, none, none, none, none, none, none, some w1183, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, none, none, some w772, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w1442, some w642,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w5505
]
private def group18_pathWords34 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 517983327265, 591152960545, 662372242465,
  728120906785, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 662249698900, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18626549793, 23211909921, 27792655665, 32373953569, 36946990113,
  40926139425, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27793175874, 32373957954,
  36947060034, 41398265154, 45507564306, 0, 0, 0, 18630611475, 0, 0,
  31763630499, 36344965539, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 31763109924, 36344932644, 40926261540, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36343288389, 40926122565, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45502191159, 0,
  0, 0, 0, 0, 0, 0, 0, 41397146664, 45403694904,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43896951849, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 0,
  0, 2557891361, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2557882660, 2844209444, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2742441001
]⟩

private def group18_seed34 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902108562199, group18_pathWords34, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group18_pathWords34.checked 17902108562199 = true from checked_of_cells (cells := group18_pathCells34) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells35 : List (Option (WordWitness 10)) := [
  none, some w65, some w3299, some w3, none, none, none, none, some w443, some w464, none, none,
  some w26, some w2, some w730, none, some w624, some w453, some w527, some w50, none, none, none, none,
  some w19378, none, some w417, some w279, none, some w3328, none, none, none, none, some w27, none,
  some w401, none, some w62, some w135, none, none, none, none, none, some w31, none, none,
  some w3005, some w2775, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w604, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w3572, none, none, none, none, none, none,
  none, none, none, none, none, none, some w691, some w291, some w14, none, none, none,
  none, some w1204, none, none, some w950, some w1540, some w15, some w1224, some w1312, none, some w124, some w88,
  none, none, none, some w134, some w2666, some w755, some w1166, none, some w3998, some w93, none, none,
  none, none, some w787, some w82, some w4153, some w1109, some w4816, some w4382, none, none, none, none,
  none, some w992, some w86, none, some w282, some w5290, none, none, none, none, none, none,
  some w1022, some w90, none, some w1055, none, none, none, none, none, none, none, some w904,
  some w113, some w1144, none, none, none, none, none, none, none, none, some w1002, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w2202, none, none, none,
  none, none, none, some w2963, none, none, none, none, none, none, none, none,
  none, some w17883
]
private def group18_pathWords35 : PathTable 10 := ⟨#[
  0, 153168078145, 251566449985, 298089816865, 0, 0, 0, 0, 662272697665,
  700776408385, 0, 0, 251665994770, 298089816850, 361154255410, 0, 508216715650, 581519358610,
  662251595650, 728121033010, 0, 0, 0, 0, 361154226595, 0, 508216641955,
  581519354275, 0, 726528316435, 0, 0, 0, 0, 371390558740, 0,
  517983049300, 0, 662249698900, 700391650900, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 662272696645, 700776407365, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700420880425,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13581641025, 18630611505, 23211909921, 0, 0, 0,
  0, 43797407041, 0, 0, 13226113170, 17556871730, 23211909906, 27180378498, 31763544722,
  0, 40926265650, 45507564562, 0, 0, 0, 18630611475, 22572140835, 27180304803,
  31763540387, 0, 39333549075, 45507564563, 0, 0, 0, 0, 23211877140,
  27793175060, 32365549140, 36946712148, 41392043540, 43798525460, 0, 0, 0, 0,
  0, 27792650565, 32373940549, 0, 41390606181, 43797406021, 0, 0, 0,
  0, 0, 0, 32365548630, 36946711638, 0, 45502108758, 0, 0,
  0, 0, 0, 0, 0, 36812440935, 41391572327, 45501990247, 0,
  0, 0, 0, 0, 0, 0, 0, 39243241080, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 983070226, 0, 0, 0,
  0, 0, 0, 2844221746, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2838001171
]⟩

private def group18_seed35 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902100039183, group18_pathWords35, 3, [1, 2, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group18_pathWords35.checked 17902100039183 = true from checked_of_cells (cells := group18_pathCells35) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells36 : List (Option (WordWitness 10)) := [
  none, some w658, some w740, some w3, none, some w84, none, some w9464, some w2467, some w15749, none, none,
  none, some w2, none, some w83, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w741, none, none, none, none, some w4189, none,
  some w72, some w97, none, some w4041, none, none, none, none, none, some w3705, none, some w252,
  none, some w1611, none, none, none, none, none, none, none, some w905, none, some w2099,
  none, none, none, none, none, none, none, some w186, none, some w459, none, none,
  none, none, none, none, none, none, some w429, some w2621, none, none, none, none,
  none, none, none, none, none, some w530, none, none, none, none, none, none,
  none, none, none, none, none, some w6882, some w9202, some w116, some w202, some w1216, some w2751, some w18671,
  some w15265, some w1335, none, none, some w3142, some w121, some w203, some w1232, none, some w10242, some w15344, some w1348,
  none, none, none, some w1967, none, none, none, none, some w2895, some w5300, none, none,
  none, none, some w12816, some w26616, some w1481, some w266, some w5566, some w8638, none, none, none, none,
  none, some w11309, some w3984, some w1692, some w13090, some w919, none, none, none, none, none, none,
  none, some w13040, some w5843, some w6969, none, none, none, none, none, none, none, some w6480,
  some w4600, some w7426, none, none, none, none, none, none, none, none, some w7386, some w1769,
  none, none, none, none, none, none, none, none, none, some w2300, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w11136, some w4754, some w11228, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w24834, some w25521, none, none, none, none, none, none, none, none,
  none, some w25164
]
private def group18_pathWords36 : PathTable 10 := ⟨#[
  0, 164625947185, 251665864225, 298089816865, 0, 434991899425, 0, 591150741025, 662372111905,
  726796621345, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728118944275, 0, 0, 0, 0, 369924675700, 0,
  517982987860, 591146415700, 0, 728120824660, 0, 0, 0, 0, 0,
  421236672325, 0, 591146411845, 0, 728048494405, 0, 0, 0, 0,
  0, 0, 0, 591146415190, 0, 728118931750, 0, 0, 0,
  0, 0, 0, 0, 591146411335, 0, 728048493895, 0, 0,
  0, 0, 0, 0, 0, 0, 662249559160, 726674068600, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700388296585,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10289121585, 15442662945, 18630611745, 22675039009, 27186991905, 32373954081, 36831524385,
  39601853985, 45507433249, 0, 0, 15729116514, 18630611730, 22675038994, 27186991890, 0,
  36946921314, 41398256994, 45507433234, 0, 0, 0, 18625300899, 0, 0,
  0, 0, 40924176915, 45507434019, 0, 0, 0, 0, 23120287860,
  26433135444, 32366470740, 36946650708, 40926057300, 45507285844, 0, 0, 0, 0,
  0, 26327222085, 32373936741, 36946650949, 40853727045, 45507551541, 0, 0, 0,
  0, 0, 0, 0, 36946921254, 40924164390, 45507433254, 0, 0,
  0, 0, 0, 0, 0, 36827194695, 40853726535, 45417129287, 0,
  0, 0, 0, 0, 0, 0, 0, 39479301240, 43774268536,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43795171209, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2309183009, 2557760289, 2843956769, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2587189880,
  2838848120, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2740332425
]⟩

private def group18_seed36 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902641433351, group18_pathWords36, 3, [0, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 39
  validPaths := (show group18_pathWords36.checked 17902641433351 = true from checked_of_cells (cells := group18_pathCells36) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells37 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w915, some w84, some w59, some w107, none, some w208, none, none,
  none, some w2, none, some w83, none, none, none, some w207, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, some w127,
  none, some w18, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w202, some w1216, some w1313, some w188,
  some w1646, some w1469, none, none, some w17, some w121, some w203, some w1232, some w254, some w246, some w1621, some w3692,
  none, none, none, none, none, none, none, none, some w16, some w92, none, none,
  none, none, some w156, some w22, none, none, none, some w165, none, none, none, none,
  none, some w191, some w21, some w2338, some w160, some w189, none, none, none, none, none, none,
  some w222, some w23, some w181, some w1923, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w3951, some w149, none, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w3511, none, none, none, some w1539, none, none,
  none, none, none, none, none, none, none, some w6881
]
private def group18_pathWords37 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 370350257185, 434991899425, 517983327265, 591152960545, 0,
  728118944545, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 728118944530, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 22675039009, 27186991905, 32366810145, 36946990113,
  40924177185, 45423678497, 0, 0, 15729124674, 18630611730, 22675038994, 27186991890, 32373957954,
  36947060034, 40924177170, 45507434034, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 0, 0, 45507555620, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36827187045, 40926122565, 45507351109, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 40922850390, 45507420470, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1417188129, 1737073441, 0,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737044549, 0, 0, 0, 2844209733, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844213814
]⟩

private def group18_seed37 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902633112087, group18_pathWords37, 3, [0, 4, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 36
  validPaths := (show group18_pathWords37.checked 17902633112087 = true from checked_of_cells (cells := group18_pathCells37) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells38 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w84, none, some w107, some w38, some w13, none, none,
  none, some w2, none, some w83, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, none, none, none, none, none, none, none, none, some w4, none, some w127,
  none, some w568, none, none, none, none, none, none, some w5, some w1560, none, some w91,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w202, some w1216, none, some w1324,
  none, some w973, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w191, none, some w2338, none, some w189, none, none, none, none, none, none,
  none, some w23, none, some w192, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1771,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w3951, some w1703, none, some w250, none, some w1944, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2141, none, some w631, none, some w1194, none, none,
  none, none, none, none, none, some w1372, none, some w926, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2435
]
private def group18_pathWords38 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 434991899425, 0, 591152960545, 662372242465,
  728121033505, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 728048486245, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403670, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 22675039009, 27186991905, 0, 36833743905,
  0, 45507494689, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27792708165, 0, 36827187045, 0, 45507351109, 0, 0, 0,
  0, 0, 0, 0, 36946650198, 0, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 45417121144,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1417188129, 1699185441, 0,
  2271560481, 0, 2844214049, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1736643141, 0, 2309165637, 0, 2843939397, 0, 0,
  0, 0, 0, 0, 0, 2268144726, 0, 2838570070, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2838570104
]⟩

private def group18_seed38 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902642020919, group18_pathWords38, 2, [0, 4, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group18_pathWords38.checked 17902642020919 = true from checked_of_cells (cells := group18_pathCells38) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells39 : List (Option (WordWitness 10)) := [
  none, some w658, some w740, some w3, some w15527, some w84, some w11684, some w9464, some w2467, some w15749, none, none,
  none, some w2, none, some w83, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w741, none, none, none, none, some w4189, none,
  some w72, none, some w62, some w4041, none, none, none, none, none, some w3705, none, some w252,
  none, some w1611, none, none, none, none, none, none, none, none, some w260, some w2099,
  none, none, none, none, none, none, none, some w186, none, some w459, none, none,
  none, none, none, none, none, none, some w429, some w2621, none, none, none, none,
  none, none, none, none, none, some w530, none, none, none, none, none, none,
  none, none, none, none, none, some w6882, some w9202, some w116, some w202, some w1216, some w2751, some w18671,
  some w15265, some w1335, none, none, some w3142, some w121, some w203, some w1232, none, some w10242, some w15344, some w1348,
  none, none, none, none, some w14961, none, some w11344, none, some w2895, some w5300, none, none,
  none, none, some w18168, some w5247, some w18417, some w266, some w5566, some w13262, none, none, none, none,
  none, some w11309, some w3984, some w9303, some w13090, some w919, none, none, none, none, none, none,
  some w18408, none, some w5843, some w6969, none, none, none, none, none, none, none, some w6480,
  some w4600, some w8629, none, none, none, none, none, none, none, none, some w18970, some w29773,
  none, none, none, none, none, none, none, none, none, some w19109, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w11136, some w4754, some w11228, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w24562, some w25161, none, none, none, none, none, none, none, none,
  none, some w1231
]
private def group18_pathWords39 : PathTable 10 := ⟨#[
  0, 164625947185, 251665864225, 298089816865, 362759625265, 434991899425, 499661707825, 591150741025, 662372111905,
  726796621345, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728118944275, 0, 0, 0, 0, 369924675700, 0,
  517982987860, 0, 662249698900, 728120824660, 0, 0, 0, 0, 0,
  421236672325, 0, 591146411845, 0, 728048494405, 0, 0, 0, 0,
  0, 0, 0, 0, 662249698390, 728118931750, 0, 0, 0,
  0, 0, 0, 0, 591146411335, 0, 728048493895, 0, 0,
  0, 0, 0, 0, 0, 0, 662249559160, 726674068600, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700388296585,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10289121585, 15442662945, 18630611745, 22675039009, 27186991905, 32373954081, 36831524385,
  39601853985, 45507433249, 0, 0, 15729116514, 18630611730, 22675038994, 27186991890, 0,
  36946921314, 41398256994, 45507433234, 0, 0, 0, 0, 22672476579, 0,
  31228856739, 0, 40924176915, 45507434019, 0, 0, 0, 0, 22457886324,
  26327292020, 31717958484, 36946650708, 40926057300, 45507552084, 0, 0, 0, 0,
  0, 26327222085, 32373936741, 36827195205, 40853727045, 45507551541, 0, 0, 0,
  0, 0, 0, 31226239014, 0, 40924164390, 45507433254, 0, 0,
  0, 0, 0, 0, 0, 36827194695, 40853726535, 45501986119, 0,
  0, 0, 0, 0, 0, 0, 0, 41394927144, 45421458984,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43843543689, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2309183009, 2557760289, 2843956769, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2471786024,
  2740221480, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735892361
]⟩

private def group18_seed39 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902645562119, group18_pathWords39, 3, [0, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group18_pathWords39.checked 17902645562119 = true from checked_of_cells (cells := group18_pathCells39) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells40 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w84, none, some w107, none, some w117, none, none,
  none, some w2, none, some w83, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w97, none, some w135, none, none, none, none, none, some w4, none, some w127,
  none, none, none, none, none, none, none, none, some w5, some w905, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w202, some w1216, some w820, some w1324,
  some w418, some w1469, none, none, some w17, some w121, some w203, some w1232, none, some w246, none, some w456,
  none, none, none, some w134, none, some w1311, none, some w324, some w16, some w92, none, none,
  none, none, some w156, some w22, none, some w1285, some w343, some w1526, none, none, none, none,
  none, some w191, some w21, some w1692, some w896, some w189, none, none, none, none, none, none,
  some w222, some w23, some w181, some w523, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, none, some w5778, none, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1372, none, some w926, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2435
]
private def group18_pathWords40 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434991899425, 0, 591152960545, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146415190, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 22675039009, 27186991905, 31763634737, 36833743905,
  41397146657, 45423678497, 0, 0, 15729124674, 18630611730, 22675038994, 27186991890, 0,
  36947060034, 0, 43914847554, 0, 0, 0, 18630611475, 0, 27186991635,
  0, 36344965539, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 36827199060, 41390601812, 45417133652, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36946650949, 41390589797, 45507351109, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 0,
  2309190689, 0, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2268144726, 0, 2838570070, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2838570104
]⟩

private def group18_seed40 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903170044439, group18_pathWords40, 3, [0, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 37
  validPaths := (show group18_pathWords40.checked 17903170044439 = true from checked_of_cells (cells := group18_pathCells40) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells41 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, some w59, some w148, none, some w542, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  none, none, some w62, some w67, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w1464, some w281, some w188,
  some w1448, some w141, none, none, some w17, some w121, some w15, some w373, some w254, none, none, some w142,
  none, none, none, some w134, none, none, some w248, some w324, some w16, some w176, none, none,
  none, none, some w156, some w22, some w1541, some w1996, some w162, some w165, none, none, none, none,
  none, some w146, some w21, some w1872, some w160, some w897, none, none, none, none, none, none,
  some w159, some w23, some w2216, some w10348, none, none, none, none, none, none, none, some w200,
  some w35, some w7429, none, none, none, none, none, none, none, none, some w234, some w8617,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w7765,
  none, none, none, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1051
]
private def group18_pathWords41 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 517983327265, 581519448625, 0,
  728120906785, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 0, 662249698900, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27792725025, 32373953569, 36946990113,
  40926139425, 45507564321, 0, 0, 15729124674, 18630611730, 23211909906, 27793175874, 32373957954,
  0, 0, 45507564306, 0, 0, 0, 18630611475, 0, 0,
  31763630499, 36344965539, 40926265875, 45507564051, 0, 0, 0, 0, 23211880740,
  27793174820, 32373957924, 36344932644, 40926261540, 45507555620, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36343288389, 40926122565, 45507555621, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 41394907254, 45421439094, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 45502190439, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 45403682424,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1161197601, 0, 0, 0,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2844222244
]⟩

private def group18_seed41 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903173784471, group18_pathWords41, 3, [0, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group18_pathWords41.checked 17903173784471 = true from checked_of_cells (cells := group18_pathCells41) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells42 : List (Option (WordWitness 10)) := [
  none, some w658, some w740, some w3, some w4018, some w84, some w8034, some w70, some w2467, some w616, none, none,
  none, some w2, none, some w83, none, some w69, none, some w615, none, none, none, none,
  none, none, none, none, none, some w741, none, none, none, none, some w4189, none,
  some w72, none, none, none, none, none, none, none, none, some w3705, none, some w252,
  none, some w1611, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w186, none, some w459, none, none,
  none, none, none, none, none, none, some w429, some w2621, none, none, none, none,
  none, none, none, none, none, some w530, none, none, none, none, none, none,
  none, none, none, none, none, some w6882, some w9202, some w116, some w7315, some w1216, some w1995, some w1323,
  some w1980, some w15405, none, none, some w3142, some w121, some w7314, some w1232, some w2119, some w1333, some w1997, some w3689,
  none, none, none, none, some w6895, none, some w3279, none, some w2895, some w5300, none, none,
  none, none, some w12816, some w5247, some w1481, some w266, none, some w2220, none, none, none, none,
  none, some w11309, some w27155, some w9303, some w13090, some w15447, none, none, none, none, none, none,
  none, some w18595, none, some w29817, none, none, none, none, none, none, none, some w6480,
  some w4600, some w7426, none, none, none, none, none, none, none, none, some w7386, some w19245,
  none, none, none, none, none, none, none, none, none, some w2300, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w4969, some w17667, some w8452, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w24578, some w17899, none, none, none, none, none, none, none, none,
  none, some w17764
]
private def group18_pathWords42 : PathTable 10 := ⟨#[
  0, 164625947185, 251665864225, 298089816865, 363364644385, 434991899425, 516378875425, 581519909665, 662372111905,
  727013884705, 0, 0, 0, 298089816850, 0, 434991899410, 0, 581519909650,
  0, 727013884690, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728118944275, 0, 0, 0, 0, 369924675700, 0,
  517982987860, 0, 0, 0, 0, 0, 0, 0, 0,
  421236672325, 0, 591146411845, 0, 728048494405, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146411335, 0, 728048493895, 0, 0,
  0, 0, 0, 0, 0, 0, 662249559160, 726674068600, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700388296585,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10289121585, 15442662945, 18630611745, 23207707425, 27186991905, 31764087585, 36344992545,
  39819117345, 43896821281, 0, 0, 15729116514, 18630611730, 23207707410, 27186991890, 31764087570,
  36344992530, 39819117330, 45438367794, 0, 0, 0, 0, 22708445715, 0,
  32367796755, 0, 40924176915, 45507434019, 0, 0, 0, 0, 23120287860,
  26327292020, 32366470740, 36946650708, 0, 45503030868, 0, 0, 0, 0,
  0, 26327222085, 31710218565, 36827195205, 40853727045, 45417129797, 0, 0, 0,
  0, 0, 0, 0, 36316000550, 0, 45440577830, 0, 0,
  0, 0, 0, 0, 0, 36827194695, 40853726535, 45417129287, 0,
  0, 0, 0, 0, 0, 0, 0, 39479301240, 45438345528,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43795171209, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2269750049, 2557761057, 2840036129, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2488672568,
  2839896632, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735891785
]⟩

private def group18_seed42 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17904788851207, group18_pathWords42, 3, [0, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 36
  validPaths := (show group18_pathWords42.checked 17904788851207 = true from checked_of_cells (cells := group18_pathCells42) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells43 : List (Option (WordWitness 10)) := [
  none, some w658, some w740, some w3, some w15527, some w84, some w11684, some w31245, none, some w4867, none, none,
  none, some w2, none, some w83, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w741, none, none, none, none, some w4189, none,
  some w72, some w1510, some w62, some w11759, none, none, none, none, none, some w3705, none, some w252,
  none, none, none, none, none, none, none, none, none, some w31232, some w260, some w32472,
  none, none, none, none, none, none, none, some w186, none, none, none, none,
  none, none, none, none, none, none, some w429, some w9495, none, none, none, none,
  none, none, none, none, none, some w530, none, none, none, none, none, none,
  none, none, none, none, none, some w12758, some w26093, some w369, some w202, some w2442, none, some w28009,
  some w6147, some w4831, none, none, some w3142, some w377, some w203, some w2494, none, none, none, none,
  none, none, none, some w11269, some w14961, some w26725, some w11344, some w28008, some w2895, some w29885, none, none,
  none, none, some w7313, some w5247, some w2675, some w266, some w584, some w326, none, none, none, none,
  none, some w6105, some w3984, some w4358, some w3679, some w29143, none, none, none, none, none, none,
  none, some w27535, some w3288, some w3411, none, none, none, none, none, none, none, some w2502,
  some w2024, none, none, none, none, none, none, none, none, none, some w2546, some w1769,
  none, none, none, none, none, none, none, none, none, some w13166, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, none, some w24426, none, some w25646, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w12573, none, some w12662, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w25647
]
private def group18_pathWords43 : PathTable 10 := ⟨#[
  0, 164625947185, 251665864225, 298089816865, 362759625265, 434991899425, 499661707825, 560044939825, 0,
  728118944305, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728118944275, 0, 0, 0, 0, 369924675700, 0,
  517982987860, 582407497300, 662249698900, 700390667860, 0, 0, 0, 0, 0,
  421236672325, 0, 591146411845, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 558675620950, 662249698390, 700390667350, 0, 0, 0,
  0, 0, 0, 0, 591146411335, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249559160, 700388296600, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700388296585,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10289125937, 15727875617, 18630681377, 22675039009, 27187061537, 0, 36897645105,
  40924176945, 45507434017, 0, 0, 15729116514, 18630681362, 22675038994, 27187061522, 0,
  0, 0, 0, 0, 0, 0, 18630672915, 22672476579, 27187053075,
  31228856739, 36897645075, 40924176915, 45487579667, 0, 0, 0, 0, 23122843764,
  26327292020, 32651683412, 36946650708, 41392043604, 43774408276, 0, 0, 0, 0,
  0, 26368116549, 32373936741, 36946732869, 41390597957, 43774416709, 0, 0, 0,
  0, 0, 0, 0, 34958046294, 41392043094, 43774407766, 0, 0,
  0, 0, 0, 0, 0, 36946732359, 41390597447, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391903864, 43774268536,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774268537, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 0,
  2306102817, 0, 2842973729, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2275029286, 0, 2737337430, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2842973736
]⟩

private def group18_seed43 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17918743300615, group18_pathWords43, 3, [0, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group18_pathWords43.checked 17918743300615 = true from checked_of_cells (cells := group18_pathCells43) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells44 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w15549, some w143, some w15614, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, some w11703, some w62, some w11759, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w14, some w302, some w4339, some w1366,
  some w79, some w41, none, none, some w17, some w377, some w15, some w303, none, none, none, none,
  none, none, none, some w11269, none, some w15001, some w248, some w362, some w16, some w381, none, none,
  none, none, some w553, some w7868, none, some w12967, some w584, some w326, none, none, none, none,
  none, some w638, some w21, some w649, some w282, some w19070, none, none, none, none, none, none,
  some w693, some w23, some w2025, some w29144, none, none, none, none, none, none, none, some w286,
  some w35, none, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w9096,
  none, some w8393, none, some w1089, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w6050, none, some w2162, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1140
]
private def group18_pathWords44 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434907879985, 508218087985, 559510166065, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 558675621460, 662249698900, 700390667860, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23211909921, 27238441761, 31476718129, 36899734065,
  40926265905, 45507564577, 0, 0, 15729124674, 18630681362, 23211909906, 27238441746, 0,
  0, 0, 0, 0, 0, 0, 18630672915, 0, 27181742499,
  31763630499, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27239526692, 0, 34958046804, 41392043604, 43774408276, 0, 0, 0, 0,
  0, 27810533957, 32373936709, 36400468549, 41390606181, 43774416741, 0, 0, 0,
  0, 0, 0, 32651682902, 36946650198, 41390606166, 43774416726, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1165599521, 0, 1702470433, 0,
  2306233377, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1738158372, 0, 2275029284, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309170262
]⟩

private def group18_seed44 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17918743560727, group18_pathWords44, 3, [0, 3, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group18_pathWords44.checked 17918743560727 = true from checked_of_cells (cells := group18_pathCells44) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells45 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w15549, some w143, some w15614, none, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w11703, some w62, some w659, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w26699, some w1973, some w1366,
  some w79, some w41, none, none, some w17, some w121, some w15, none, none, none, none, some w456,
  none, none, none, some w11269, none, some w15001, some w248, some w362, some w16, some w381, none, none,
  none, none, some w156, some w22, none, some w27521, some w1345, some w326, none, none, none, none,
  none, some w191, some w21, some w649, some w282, some w1603, none, none, none, none, none, none,
  some w222, some w3537, none, some w29390, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w29389,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w4747,
  none, none, none, some w1089, none, some w1181, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w2162, none, some w2802,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w17925
]
private def group18_pathWords45 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434907879985, 508218087985, 559510166065, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 558675621460, 662249698900, 726674208340, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27181742385, 31763630385, 36899734065,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 0, 0,
  0, 0, 43914847554, 0, 0, 0, 18630672915, 0, 27181742499,
  31763630499, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 34917152340, 39479440980, 43774408276, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36400468549, 41390606181, 45417138021, 0, 0, 0,
  0, 0, 0, 32366470230, 36393002070, 0, 43913847894, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43913729064,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164415777, 0, 0, 0,
  2306233377, 0, 2843104289, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2275029284, 0, 2737337940, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2843104296
]⟩

private def group18_seed45 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17919816778263, group18_pathWords45, 3, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group18_pathWords45.checked 17919816778263 = true from checked_of_cells (cells := group18_pathCells45) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells46 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w994, none, none, some w110, some w13, none, none,
  none, some w2, none, some w1491, none, none, none, some w12, none, none, none, some w25,
  none, some w2005, none, none, none, none, none, none, none, none, some w77, some w19452,
  none, some w19678, some w2917, some w1781, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, some w19677, none, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w18023, some w4764, some w209, some w14, some w6459, some w6126, some w526,
  some w80, some w449, none, none, some w436, some w51, some w15, some w12848, some w4351, some w3670, some w85, some w15497,
  none, none, none, some w158, some w111, some w10137, some w5820, some w13026, some w7945, some w1251, none, none,
  none, none, some w264, some w168, some w895, some w9288, some w3545, some w3550, none, none, none, none,
  none, some w400, some w169, some w1218, none, none, none, none, none, none, none, none,
  some w479, some w174, some w10272, some w3416, none, none, none, none, none, none, none, some w18708,
  some w167, none, none, none, none, none, none, none, none, none, some w18928, some w161,
  none, none, none, none, none, none, none, none, none, some w19043, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2140,
  none, none, none, none, some w2163, some w25738, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w5220, some w24960,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w7812
]
private def group18_pathWords46 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 434923674145, 0, 0, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 444690810130, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 444690732355, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 434104796980,
  0, 591129831220, 654820059700, 728121020980, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 591129822070, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434144849, 13599536721, 18630613537, 23211909921, 27793175633, 32373879889, 36344969761,
  40926266145, 45507564593, 0, 0, 15729124626, 18630613554, 23211909906, 27132397986, 32373949714,
  36947059986, 40926266130, 45507364114, 0, 0, 0, 18630613539, 23211909651, 27131549811,
  32373871939, 36945614451, 40926253731, 45507563811, 0, 0, 0, 0, 23211909684,
  27793170740, 32373940564, 36344769076, 40926253620, 45507563828, 0, 0, 0, 0,
  0, 27793175061, 32373871429, 36945606501, 0, 0, 0, 0, 0,
  0, 0, 0, 32373940566, 36945605718, 40923439446, 45507354966, 0, 0,
  0, 0, 0, 0, 0, 36945613879, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41374008184, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43508840329, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164392993, 0, 0, 0,
  0, 2557891633, 2844210257, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2557890868, 2719311668, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2719311753
]⟩

private def group18_seed46 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038998057575, group18_pathWords46, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group18_pathWords46.checked 18038998057575 = true from checked_of_cells (cells := group18_pathCells46) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells47 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w974, none, some w59, none, some w614, some w11, none, none,
  none, some w2, none, none, none, none, some w1396, none, none, none, none, some w25,
  none, none, some w15579, none, some w15683, some w0, none, none, none, none, some w7, none,
  some w265, none, some w598, none, none, none, none, none, none, some w4, some w15571, none,
  some w15692, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w15662, some w1610, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w14, none, some w18433, none,
  some w79, some w41, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w21, none, some w160, some w15401, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w35, some w2398, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w15400, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w1786, none, some w6395, none, some w2017, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1139, none, some w4121, some w8458, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w24637, some w11222, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4549
]
private def group18_pathWords47 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361491887665, 0, 517983327265, 0, 654820256305,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  662255920450, 0, 0, 0, 0, 298089816595, 0, 0, 508218218515,
  0, 662034610195, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517981943380, 0, 662265427540, 0, 0, 0, 0, 0, 0,
  444690797125, 507789185605, 0, 662338802245, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 653164430695, 728017028455, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 23211909921, 0, 31763638657, 0,
  40926265905, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 32373936709, 0, 40926122565, 43863511621, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 41390589287, 45501007207, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43861156233, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450744353, 0, 1985227313,
  0, 2587251745, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2023371333, 0, 2557882949, 2843816517, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2551358311, 2843812711,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2719180681
]⟩

private def group18_seed47 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039000027671, group18_pathWords47, 2, [0, 4, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group18_pathWords47.checked 18039000027671 = true from checked_of_cells (cells := group18_pathCells47) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells48 : List (Option (WordWitness 10)) := [
  none, some w883, some w3177, some w3, some w30333, some w84, some w30838, some w6565, some w7484, some w208, none, none,
  none, some w2, none, some w83, none, none, none, some w207, none, none, none, some w25,
  none, some w322, none, none, none, none, none, none, none, none, some w11648, none,
  some w265, some w97, some w215, some w790, none, none, none, none, none, some w10393, none, some w1059,
  none, none, none, none, none, none, none, none, none, some w905, some w898, some w6597,
  none, none, none, none, none, none, none, some w798, none, none, none, none,
  none, none, none, none, none, none, some w1511, none, none, none, none, none,
  none, none, none, none, none, some w1779, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1318, some w202, some w10141, none, some w15163,
  some w1646, some w8641, none, none, some w8470, some w51, some w203, some w692, some w27097, some w9323, some w1621, some w3692,
  none, none, none, some w158, some w1120, some w1789, none, some w28054, none, none, none, none,
  none, none, some w26450, some w14991, some w1374, some w1143, some w1403, some w9410, none, none, none, none,
  none, some w26628, some w11379, some w1692, some w7948, some w9404, none, none, none, none, none, none,
  none, some w18733, some w28470, some w29948, none, none, none, none, none, none, none, some w7924,
  some w7400, none, none, none, none, none, none, none, none, none, some w28690, some w7962,
  none, none, none, none, none, none, none, none, none, some w29100, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, none, some w4751, some w5781, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w17506, some w6069, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w17716
]
private def group18_pathWords48 : PathTable 10 := ⟨#[
  0, 182946387505, 233345423905, 298089816865, 362760673825, 434991899425, 499662756385, 591151843105, 654786837025,
  728118944545, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 728118944530, 0, 0, 0, 298089816595, 0, 434991899155, 0,
  0, 0, 0, 0, 0, 0, 0, 370192062580, 0,
  517981943380, 591146415700, 661982312020, 728116573780, 0, 0, 0, 0, 0,
  425514862405, 0, 591129700165, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 591146415190, 661982311510, 728048497750, 0, 0, 0,
  0, 0, 0, 0, 591129699655, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982172280, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696110106505,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630588961, 22675039009, 27186969121, 0, 36311546401,
  40924177185, 45507434033, 0, 0, 14584088994, 18630613554, 22675038994, 27186993714, 31228922274,
  36946990194, 40924177170, 45507434034, 0, 0, 0, 18630613539, 22675038739, 27186993699,
  0, 36946003299, 0, 0, 0, 0, 0, 0, 23144800884,
  26594678900, 32373880404, 36945606228, 40921806420, 45507294804, 0, 0, 0, 0,
  0, 26719430469, 32373871461, 36946650949, 41373886277, 45503031109, 0, 0, 0,
  0, 0, 0, 0, 36946736214, 40853730390, 45503116374, 0, 0,
  0, 0, 0, 0, 0, 36945749319, 41373885767, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41380238904, 43506881656,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43608531849, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 0,
  2269471521, 2557884961, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2267100756, 2585867860, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2587251832
]⟩

private def group18_seed48 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039006646791, group18_pathWords48, 3, [0, 3, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group18_pathWords48.checked 18039006646791 = true from checked_of_cells (cells := group18_pathCells48) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells49 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w823, some w3182, some w431, some w2697, some w485, some w13, none, none,
  none, some w2, none, some w1982, none, some w1880, none, some w12, none, none, none, some w25,
  none, none, none, some w2512, none, some w13495, none, none, none, none, some w77, none,
  some w72, some w311, some w6215, some w2706, none, none, none, none, none, some w66, none, some w11716,
  none, some w154, none, none, none, none, none, none, some w74, none, some w15684, some w2406,
  none, none, none, none, none, none, none, some w9463, none, some w19961, none, none,
  none, none, none, none, none, none, some w7495, none, none, none, none, none,
  none, none, none, none, none, some w7500, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1501, some w14, some w2668, none, some w1286,
  some w80, some w2764, none, none, some w183, some w51, some w15, none, some w1387, none, some w85, some w204,
  none, none, none, some w158, some w111, none, some w2290, none, some w13098, none, none, none,
  none, none, some w264, some w168, some w582, some w11443, some w3409, some w1196, none, none, none, none,
  none, some w308, some w169, some w958, some w1182, some w3691, none, none, none, none, none, none,
  some w336, some w174, some w3164, some w1356, none, none, none, none, none, none, none, some w385,
  some w10294, some w2028, none, none, none, none, none, none, none, none, some w455, some w7979,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1281,
  none, none, none, none, some w5501, some w1815, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w3380, some w9189,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w5503
]
private def group18_pathWords49 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 361760323105, 434918561905, 517983196705, 591131858545, 662303045665,
  728121033505, 0, 0, 0, 298089816850, 0, 434926880530, 0, 591149754130,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  591129961795, 0, 728115602755, 0, 0, 0, 0, 371390554420, 0,
  517982987860, 591147398740, 662254921300, 728115652180, 0, 0, 0, 0, 0,
  444690731845, 0, 591135183685, 0, 728120824645, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 662103471190, 728115590230, 0, 0, 0,
  0, 0, 0, 0, 591149752855, 0, 728037147415, 0, 0,
  0, 0, 0, 0, 0, 0, 662303043880, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 701244052105,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18162939425, 23211909921, 27182929953, 0, 36946859553,
  40926266145, 43827755041, 0, 0, 14049315234, 18630613554, 23211909906, 0, 32373949794,
  0, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 0,
  32373892419, 0, 40920835395, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 32373941844, 36945948980, 40920884820, 45507551540, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36946712421, 40926057285, 45507224389, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 40920822870, 45501985878, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41393938967, 45502121319, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43827753256,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411441, 0, 0, 0,
  0, 2587121185, 2844222001, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2557878580, 2844201524, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2739233417
]⟩

private def group18_seed49 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039002155559, group18_pathWords49, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 34
  validPaths := (show group18_pathWords49.checked 18039002155559 = true from checked_of_cells (cells := group18_pathCells49) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells50 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w989, some w627, none, some w485, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w1162,
  none, none, some w62, some w1113, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, some w1245, none, some w7512,
  none, none, none, none, none, none, none, some w81, none, some w325, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1500, some w213, some w274, some w14, some w302, some w1644, some w526,
  some w80, some w973, none, none, some w183, some w273, some w15, some w303, some w1619, none, some w85, some w993,
  none, none, none, some w1052, some w111, some w1121, none, none, some w3068, some w176, none, none,
  none, none, some w1599, some w168, some w8507, none, some w1554, some w6970, none, none, none, none,
  none, some w146, some w169, none, some w282, none, none, none, none, none, none, none,
  some w159, some w174, some w2025, some w1356, none, none, none, none, none, none, none, some w1521,
  some w2213, some w6185, none, none, none, none, none, none, none, none, some w1622, some w161,
  none, none, none, none, none, none, none, none, none, some w1822, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, some w3130, none, none, some w1119, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1865, none, none, some w5509, none, none, none, none,
  none, none, none, none, none, some w9184
]
private def group18_pathWords50 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 444690810145, 508219267105, 0, 662303045665,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 435815063860,
  0, 0, 662249698900, 728121024820, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 591129691510, 0, 728031774070, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 728031774055, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434153009, 15729124641, 18648507169, 23211909921, 27238441761, 32373949729, 36344969761,
  40926266145, 45507494689, 0, 0, 14049315234, 18648507154, 23211909906, 27238441746, 31763704194,
  0, 40926266130, 45507494674, 0, 0, 0, 18648506899, 23211909651, 27238441491,
  0, 0, 41381487939, 45507564051, 0, 0, 0, 0, 23498203444,
  27793170740, 31761930804, 0, 40926257460, 45507486004, 0, 0, 0, 0,
  0, 27793174821, 32373871429, 0, 41390606181, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36945605718, 41390606166, 45501985878, 0, 0,
  0, 0, 0, 0, 0, 36945605719, 40837006695, 45501985879, 0,
  0, 0, 0, 0, 0, 0, 0, 41373877624, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751369, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 1985231393,
  0, 0, 2844222753, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023371350, 0, 0, 2843882582, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2843882583
]⟩

private def group18_seed50 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039002645159, group18_pathWords50, 3, [0, 5, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group18_pathWords50.checked 18039002645159 = true from checked_of_cells (cells := group18_pathCells50) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells51 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w1363, none, some w38, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w25,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w112, none, some w215, none, none, none, none, none, none, some w4, some w198, none,
  none, none, none, none, none, none, none, none, some w5, none, some w129, none,
  none, none, none, none, none, none, none, some w6, some w2267, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w14, some w2747, some w275, some w1375,
  some w2604, some w283, none, none, some w17, some w349, some w15, none, some w289, none, some w267, none,
  none, none, none, some w1431, some w111, none, some w1158, none, some w16, some w392, none, none,
  none, none, some w510, some w406, some w484, none, some w1587, some w1130, none, none, none, none,
  none, some w671, some w21, none, some w1160, none, none, none, none, none, none, none,
  some w96, some w23, some w1710, some w192, none, none, none, none, none, none, none, some w115,
  some w170, some w619, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w850, none, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2113
]
private def group18_pathWords51 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 508218218545, 0, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  508292641060, 0, 661982312020, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249429095, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23211909921, 27181881393, 31768290081, 36344965681,
  41398195233, 43896951841, 0, 0, 15729124674, 18631729938, 23211909906, 0, 31768290066,
  0, 41398265154, 0, 0, 0, 0, 18631729683, 23211909651, 0,
  31768289811, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27256303908, 31819706660, 0, 41376314964, 43507021396, 0, 0, 0, 0,
  0, 28078969413, 32373936709, 0, 41373894501, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41391773814, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1988731681,
  0, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2553431399
]⟩

private def group18_seed51 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039106978327, group18_pathWords51, 3, [0, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group18_pathWords51.checked 18039106978327 = true from checked_of_cells (cells := group18_pathCells51) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells52 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, some w2691, none, none, none, none, none,
  some w26, some w2, some w730, none, some w422, some w1044, some w228, some w50, none, none, none, some w25,
  some w1589, none, some w2614, some w1327, some w227, some w56, none, none, none, none, some w27, none,
  some w401, none, none, some w461, none, none, none, none, none, some w31, some w11698, some w13365,
  some w2700, some w374, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w10460, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w209, some w14, none, some w1503, some w4162,
  none, none, none, none, none, some w683, some w15, none, some w10185, some w607, some w124, some w88,
  none, none, none, some w678, some w111, none, some w2443, some w3994, some w123, some w93, none, none,
  none, none, some w563, some w82, some w18496, some w15175, some w4369, some w546, none, none, none, none,
  none, some w675, some w86, some w4354, some w564, some w1274, none, none, none, none, none, none,
  some w725, some w90, none, none, none, none, none, none, none, none, none, some w781,
  some w113, some w10335, none, none, none, none, none, none, none, none, some w768, some w114,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w14519, none, some w17469, none,
  none, some w5513, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w8401, none, none, some w6434, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w936
]
private def group18_pathWords52 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 517982086465, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 361154255410, 0, 517983327250, 581519383090,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 361154255395, 0, 517981947235,
  581519383075, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517983049300, 0, 0, 700643309140, 0, 0, 0, 0, 0,
  444690800965, 517982085445, 581484319045, 654818550085, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 696696183175, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630613537, 23211909921, 0, 32373957953, 36945749313,
  0, 0, 0, 0, 0, 18630611250, 23211909906, 0, 32364582450,
  36946990098, 40926265650, 45507564562, 0, 0, 0, 18630611235, 23211909651, 0,
  31763569187, 36945610083, 40926265635, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 32373880340, 36342769940, 40926159380, 45507555860, 0, 0, 0, 0,
  0, 27793170757, 32373940549, 36343259461, 40926126405, 45507555653, 0, 0, 0,
  0, 0, 0, 32373871702, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945610087, 41391572327, 43861154183, 0,
  0, 0, 0, 0, 0, 0, 0, 41373947512, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507869577, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1450742051,
  0, 2023367011, 0, 0, 2844221731, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 1983521093, 0, 0, 2844221765, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2736866663
]⟩

private def group18_seed52 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039266366991, group18_pathWords52, 3, [2, 4, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group18_pathWords52.checked 18039266366991 = true from checked_of_cells (cells := group18_pathCells52) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells53 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, some w2402, none, none, none, none,
  some w26, some w2, some w730, some w19457, none, some w473, some w228, some w50, none, none, none, some w25,
  some w1589, some w2996, none, some w1327, some w227, some w56, none, none, none, none, some w27, none,
  some w401, some w31327, some w8719, some w3741, none, none, none, none, none, some w31, none, some w9461,
  none, none, none, none, none, none, none, none, some w34, some w15626, some w2461, some w457,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w15710, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w12849, none, some w13007, some w1091, some w88,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w90, some w761, some w1434, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w768, some w114,
  none, none, none, none, none, none, none, none, none, some w15374, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w312,
  none, some w14668, some w398, some w1418, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w24263, some w10034, some w10099, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w4755, some w2529, none, none, none, none, none, none, none, none,
  none, some w25199
]
private def group18_pathWords53 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 591132058945, 0,
  0, 0, 0, 251665994770, 298089816850, 361154255410, 434892207010, 0, 591152960530,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 361154255395, 434885007475, 0,
  581519383075, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517983049300, 580670527060, 654775031380, 728117679700, 0, 0, 0, 0, 0,
  444690800965, 0, 591132057925, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 580670526550, 654775030870, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 696714084760, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 27180762930, 0,
  36796983090, 41397146642, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 36946711638, 40922911830, 45507351638, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373947512, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43544630297, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1737073426,
  0, 2309191186, 2557891602, 2742440978, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2268244246, 2557714966, 2844209686, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586973816,
  2719241848, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2742440985
]⟩

private def group18_seed53 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039266493967, group18_pathWords53, 2, [1, 5, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 34
  validPaths := (show group18_pathWords53.checked 18039266493967 = true from checked_of_cells (cells := group18_pathCells53) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells54 : List (Option (WordWitness 10)) := [
  none, some w19341, some w166, some w11635, none, none, none, some w2402, some w3722, none, none, none,
  some w30155, some w9413, none, some w3867, some w5068, some w31254, none, some w3451, none, none, none, some w25,
  none, some w2996, some w4197, some w1327, some w3319, some w56, none, none, none, none, some w30402, none,
  none, some w426, some w215, some w19846, none, none, none, none, none, some w30657, none, none,
  none, none, none, none, none, none, none, none, some w30831, some w15626, none, some w457,
  none, none, none, none, none, none, none, some w4856, none, some w408, none, none,
  none, none, none, none, none, none, some w19780, some w15710, none, none, none, none,
  none, none, none, none, none, some w11754, none, none, none, none, none, none,
  none, none, none, none, none, some w430, none, some w209, some w14973, none, none, none,
  some w4813, some w11617, none, none, some w18047, some w18091, some w12822, some w12849, some w11358, some w13007, some w4601, some w88,
  none, none, none, some w678, some w111, some w4773, some w2443, none, some w123, some w93, none, none,
  none, none, some w563, some w26808, none, some w9298, some w1226, some w9390, none, none, none, none,
  none, some w675, some w27076, some w18583, some w1160, some w739, none, none, none, none, none, none,
  some w725, some w5834, some w761, some w679, none, none, none, none, none, none, none, some w781,
  some w657, some w1357, none, none, none, none, none, none, none, none, some w768, some w19038,
  none, none, none, none, none, none, none, none, none, some w15374, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w5773, some w3261, none, some w3966, none, none, none, none,
  none, none, none, some w10012, none, some w14742, none, none, none, none, none, none,
  none, none, none, some w2529
]
private def group18_pathWords54 : PathTable 10 := ⟨#[
  0, 182942393665, 217592587585, 298084506145, 0, 0, 0, 591132058945, 662021039425,
  0, 0, 0, 242503391650, 298089388450, 0, 434885855650, 508216707490, 564625938850,
  0, 728055043090, 0, 0, 0, 298089816595, 0, 434885007475, 508216650115,
  581519383075, 661983160195, 728121032995, 0, 0, 0, 0, 371305587220, 0,
  0, 591129704020, 661982312020, 696212747860, 0, 0, 0, 0, 0,
  443331256645, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 496230339670, 580670526550, 0, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591131657575, 0, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 661983160120, 696714084760, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696731980825,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 0, 18630613537, 23206599201, 0, 0, 0,
  41376245057, 45503440193, 0, 0, 14870124962, 18630281490, 23211481506, 27180762930, 31763568690,
  36796983090, 40860275730, 45507564562, 0, 0, 0, 18630611235, 23211909651, 27180312963,
  31763569187, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211909652,
  27708203540, 0, 36794758740, 41373890132, 45384693332, 0, 0, 0, 0,
  0, 27793170757, 31014396229, 36291907909, 41373894501, 45507354949, 0, 0, 0,
  0, 0, 0, 32373871702, 36945728598, 40922911830, 45503091798, 0, 0,
  0, 0, 0, 0, 0, 36945610087, 40854701415, 45503038823, 0,
  0, 0, 0, 0, 0, 0, 0, 41373947512, 43507869496,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43544630297, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2016547926, 2268206166, 0, 2843939926, 0,
  0, 0, 0, 0, 0, 0, 2199995751, 0, 2721138023,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2719241848
]⟩

private def group18_seed54 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17764396974607, group18_pathWords54, 3, [5, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 41
  validPaths := (show group18_pathWords54.checked 17764396974607 = true from checked_of_cells (cells := group18_pathCells54) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells55 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w823, some w797, some w431, some w721, some w110, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, none,
  some w72, some w97, none, some w419, none, none, none, none, none, some w66, none, none,
  none, some w154, none, none, none, none, none, none, some w74, none, none, some w758,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w116, some w14, some w6902, some w5819, some w1286,
  some w80, some w7987, none, none, some w183, some w121, some w15, some w1550, some w1387, some w1199, some w85, some w204,
  none, none, none, some w158, some w111, none, some w2290, some w2150, none, some w15494, none, none,
  none, none, some w264, some w168, some w1481, some w266, some w343, some w1196, none, none, none, none,
  none, some w308, some w169, some w7903, some w1182, some w1100, none, none, none, none, none, none,
  some w336, some w174, some w1175, some w1875, none, none, none, none, none, none, none, some w5838,
  some w167, some w7412, none, none, none, none, none, none, none, none, some w7958, some w15450,
  none, none, none, none, none, none, none, none, none, some w7978, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w7764,
  some w1106, none, none, none, none, some w6877, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w23701, none, none, none, none, some w3817,
  none, none, none, none, none, none, none, none, none, some w7301
]
private def group18_pathWords55 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 361760323105, 434926880545, 517983196705, 591149754145, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  517982987860, 591146415700, 0, 696113460820, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 728120824645, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 728116573270, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611745, 23211909921, 27182860065, 32366679585, 36946859553,
  40926266145, 45420472097, 0, 0, 14049315234, 18630611730, 23211909906, 27182930034, 32373949794,
  36946859634, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 0,
  32373892419, 36946011459, 0, 45507306819, 0, 0, 0, 0, 23211909684,
  27793170740, 32366470740, 36946650708, 41390601812, 45507551540, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36342240069, 40926057285, 45507285829, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 40921805910, 45507294294, 0, 0,
  0, 0, 0, 0, 0, 36946859559, 41373877607, 43592726919, 0,
  0, 0, 0, 0, 0, 0, 0, 41393939064, 45420470904,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43827734409, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1134065185, 1450742561, 0, 0,
  0, 0, 2838779425, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1445431604, 0, 0, 0, 0, 2844205364, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844205893
]⟩

private def group18_seed55 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18040071735847, group18_pathWords55, 3, [0, 3, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 39
  validPaths := (show group18_pathWords55.checked 18040071735847 = true from checked_of_cells (cells := group18_pathCells55) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells56 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w4835, none, some w11660, none, some w807, none, some w13, none, none,
  none, none, none, none, none, none, none, some w12, none, none, none, some w25,
  none, some w322, none, none, none, none, none, none, none, none, some w77, some w490,
  none, some w7000, none, some w419, none, none, none, none, none, some w66, none, some w967,
  none, none, none, none, none, none, none, none, some w74, some w6999, none, some w4039,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w9198, some w7842, some w116, some w18202, some w1216, some w1901, some w18589,
  some w80, some w1335, none, none, some w183, some w121, none, some w1232, none, some w1573, some w85, some w1348,
  none, none, none, some w158, some w1120, some w1789, none, none, none, none, none, none,
  none, none, some w264, some w168, some w1322, some w10233, some w10284, some w1036, none, none, none, none,
  none, some w752, some w169, some w3282, some w2299, some w6163, none, none, none, none, none, none,
  some w862, some w174, some w13120, some w6165, none, none, none, none, none, none, none, some w7923,
  some w167, none, none, none, none, none, none, none, none, none, some w9347, some w161,
  none, none, none, none, none, none, none, none, none, some w10308, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w14498,
  none, some w17353, none, some w250, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1841, none, some w6856, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w6406
]
private def group18_pathWords56 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 289213553185, 0, 434672015905, 0, 581519514145, 0,
  728121033505, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 434991899155, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 444690731860,
  0, 591129695860, 0, 696113460820, 0, 0, 0, 0, 0,
  444690731845, 0, 591129692005, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 591129695350, 0, 696113460310, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434149169, 14302091809, 18630611745, 23207320097, 27186991905, 31763700257, 36311374369,
  40926266145, 45507433249, 0, 0, 14049315234, 18630611730, 0, 27186991890, 0,
  36344969634, 40926266130, 45507433234, 0, 0, 0, 18630613539, 22675038739, 27186993699,
  0, 0, 0, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 32373871444, 36945745524, 41373881972, 43546867284, 0, 0, 0, 0,
  0, 27793170741, 32373871429, 36945741669, 41373878117, 43507091269, 0, 0, 0,
  0, 0, 0, 32373871446, 36945605718, 41373881462, 43546866774, 0, 0,
  0, 0, 0, 0, 0, 36945605959, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373881464, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506812809, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1200202289, 0, 1698929185, 0,
  2271560481, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073204, 0, 2309100372, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309100374
]⟩

private def group18_seed56 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17765194023719, group18_pathWords56, 3, [0, 3, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group18_pathWords56.checked 17765194023719 = true from checked_of_cells (cells := group18_pathCells56) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells57 : List (Option (WordWitness 10)) := [
  none, some w658, some w740, some w3, some w30332, some w84, some w30837, some w19633, some w2467, some w15749, none, none,
  none, some w2, none, some w83, none, none, none, none, none, none, none, some w25,
  none, some w322, none, none, none, some w741, none, none, none, none, some w4189, none,
  some w72, none, some w215, some w419, none, none, none, none, none, some w3705, none, some w252,
  none, some w1611, none, none, none, none, none, none, none, none, some w898, some w4039,
  none, none, none, none, none, none, none, some w186, none, some w459, none, none,
  none, none, none, none, none, none, some w429, some w2621, none, none, none, none,
  none, none, none, none, none, some w530, none, none, none, none, none, none,
  none, none, none, none, none, some w6882, some w9202, some w116, some w202, some w1216, some w18410, some w18590,
  some w15265, some w15405, none, none, some w3142, some w121, some w203, some w1232, none, none, some w15344, some w29782,
  none, none, none, some w158, some w1120, some w1789, some w27095, some w18591, some w2895, some w5300, none, none,
  none, none, some w26446, some w5247, some w1481, some w266, some w1587, some w2220, none, none, none, none,
  none, some w26617, some w3984, some w9303, some w13090, some w15447, none, none, none, none, none, none,
  none, none, some w7951, some w7964, none, none, none, none, none, none, none, some w6480,
  some w4600, some w7426, none, none, none, none, none, none, none, none, some w7386, some w1769,
  none, none, none, none, none, none, none, none, none, some w29096, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, none, none, none, some w10084, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w25512
]
private def group18_pathWords57 : PathTable 10 := ⟨#[
  0, 164625947185, 251665864225, 298089816865, 362759755825, 434991899425, 499661838385, 580984678705, 662372111905,
  726796621345, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 434991899155, 0,
  0, 0, 728118944275, 0, 0, 0, 0, 369924675700, 0,
  517982987860, 0, 661982312020, 696113460820, 0, 0, 0, 0, 0,
  421236672325, 0, 591146411845, 0, 728048494405, 0, 0, 0, 0,
  0, 0, 0, 0, 661982311510, 696113460310, 0, 0, 0,
  0, 0, 0, 0, 591146411335, 0, 728048493895, 0, 0,
  0, 0, 0, 0, 0, 0, 662249559160, 726674068600, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700388296585,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10289121585, 15442662945, 18630611745, 22675039009, 27186991905, 31228864817, 36311542321,
  39601853985, 43896821281, 0, 0, 15729116514, 18630611730, 22675038994, 27186991890, 0,
  0, 41398256994, 45424788834, 0, 0, 0, 18630613539, 22675038739, 27186993699,
  31228864899, 36311542419, 40924176915, 45507434019, 0, 0, 0, 0, 23130093684,
  26327292020, 32366470740, 36946650708, 41376314964, 45503030868, 0, 0, 0, 0,
  0, 26484115269, 32373936741, 36827195205, 40853727045, 45417129797, 0, 0, 0,
  0, 0, 0, 0, 0, 41376314454, 43507020886, 0, 0,
  0, 0, 0, 0, 0, 36827194695, 40853726535, 45417129287, 0,
  0, 0, 0, 0, 0, 0, 0, 39479301240, 43774268536,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43592742969, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 0,
  0, 0, 2839049761, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2838570580
]⟩

private def group18_seed57 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18040080321031, group18_pathWords57, 3, [0, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group18_pathWords57.checked 18040080321031 = true from checked_of_cells (cells := group18_pathCells57) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells58 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w30913, some w1592, some w614, some w117, none, none,
  none, some w2, none, none, none, none, some w1396, some w6593, none, none, none, some w25,
  none, none, some w15579, none, some w15683, some w0, none, none, none, none, some w7, none,
  none, none, some w598, some w3329, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w15662, some w7018, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w32412, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w3979, some w1375,
  some w79, some w41, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w6395, some w751, some w193, some w17752, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w14614, some w2205, some w351, none, none, none, none, none, none,
  none, none, some w1991, some w427, none, none, none, none, none, none, none, none,
  none, some w4757
]
private def group18_pathWords58 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 508218194305, 581519452465, 654820256305,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  662255920450, 726680429890, 0, 0, 0, 298089816595, 0, 0, 508218218515,
  0, 662034610195, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 662265427540, 726689936980, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 653164430695, 702631003495, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696949113145,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 31763638577, 36344965681,
  40926265905, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1985227313,
  2271560241, 2557891617, 2722457473, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2167555431, 2467448167, 2735883623,
  0, 0, 0, 0, 0, 0, 0, 0, 2468632184,
  2737067640, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2722457481
]⟩

private def group18_seed58 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18040073765399, group18_pathWords58, 2, [0, 6, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group18_pathWords58.checked 18040073765399 = true from checked_of_cells (cells := group18_pathCells58) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells59 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w19361, some w704, none, some w7461, some w807, none, some w13, none, none,
  none, none, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w490,
  some w15599, some w3193, none, some w419, none, none, none, none, none, some w66, some w6990, some w416,
  none, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, some w1716, some w799, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w116, some w12810, none, some w902, some w12976,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1968, none, some w8512, some w1520, none, none, none, none, none, none,
  none, none, some w15104, some w4792, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1053,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w4533,
  some w1106, none, some w1499, some w250, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w4965, none, some w3512, some w14622, none, none,
  none, none, none, none, none, none, some w12543, some w17504, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w4973
]
private def group18_pathWords59 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 297266616865, 361691126305, 0, 517095004705, 581519514145, 0,
  728121033505, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 444690731860,
  517168304980, 581592814420, 0, 696113460820, 0, 0, 0, 0, 0,
  444690731845, 517168304965, 581592814405, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 661982041735, 696108018055, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611745, 22605765153, 0, 32369885985, 36058667553,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23229767988,
  0, 32323019060, 36349550900, 0, 0, 0, 0, 0, 0,
  0, 0, 32323019061, 36349550901, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945605991, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164481313, 1450742561, 0, 2019902241,
  2271560481, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1452941620, 0, 1989812532, 2258247988, 0, 0, 0, 0, 0,
  0, 0, 0, 1989812533, 2258247989, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309100391
]⟩

private def group18_seed59 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17773850809127, group18_pathWords59, 2, [0, 3, 4, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group18_pathWords59.checked 17773850809127 = true from checked_of_cells (cells := group18_pathCells59) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells60 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w19464, some w853, some w1859, some w110, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, none,
  none, some w15615, some w215, some w15708, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, some w1093, none, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, some w1212, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w5237, none, none, none, some w914,
  some w80, some w982, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w15150, some w1587, some w1130, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w1433, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, none, some w250, some w2327, some w4556, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w3956, some w3133, some w6865,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1868, some w17926, none, none, none, none, none, none, none, none,
  none, some w5224
]
private def group18_pathWords60 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 434924657185, 508219136545, 590395750945, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 562953811540, 661982312020, 696112477780, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 582406452310, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 696108017560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630673185, 0, 0, 0, 36899734305,
  40926266145, 45489668897, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 35209705044, 41376314964, 43507021396, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751097, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 0,
  2271560481, 2539995937, 2843104305, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2275025204, 2587391572, 2721609300, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2587121272,
  2843104312, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2721339001
]⟩

private def group18_seed60 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18056186184231, group18_pathWords60, 2, [0, 3, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group18_pathWords60.checked 18056186184231 = true from checked_of_cells (cells := group18_pathCells60) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells61 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w823, none, some w431, some w13376, some w110, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w490,
  some w72, some w1510, none, some w4041, none, none, none, none, none, some w66, none, none,
  none, some w154, none, none, none, none, none, none, some w74, some w1093, none, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, some w1212, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1401, some w1704, some w369, some w14, none, some w2751, some w914,
  some w80, some w982, none, none, some w183, some w377, some w15, none, some w1387, some w988, some w85, some w1015,
  none, none, none, some w1269, some w111, none, some w2290, some w15194, none, none, none, none,
  none, none, some w1617, some w168, some w7893, some w27831, some w5566, some w1196, none, none, none, none,
  none, some w752, some w169, some w15217, some w1182, some w919, none, none, none, none, none, none,
  some w862, some w9296, none, none, none, none, none, none, none, none, none, some w1053,
  some w167, none, none, none, none, none, none, none, none, none, some w1129, some w161,
  none, none, none, none, none, none, none, none, none, some w1433, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w14482,
  none, none, none, some w250, none, some w3134, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w14656, none, some w25652,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w6864
]
private def group18_pathWords61 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 361760323105, 0, 517983196705, 582407706145, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 444690731860,
  517982987860, 582407497300, 0, 728120824660, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 728120824645, 0, 0, 0, 0,
  0, 0, 517981942870, 582406452310, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 696108017560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11433038897, 14049319457, 18630681377, 23211909921, 0, 32373954081, 36899734305,
  40926266145, 45489668897, 0, 0, 14049315234, 18630681362, 23211909906, 0, 32373949794,
  36899734290, 40926266130, 45489668882, 0, 0, 0, 18630681107, 23211909651, 0,
  32373892419, 36400424259, 0, 0, 0, 0, 0, 0, 23212990772,
  27793170740, 32373892404, 36400424244, 40926057300, 45507551540, 0, 0, 0, 0,
  0, 27793170741, 32373871429, 36899525445, 40926057285, 45507551541, 0, 0, 0,
  0, 0, 0, 32373871446, 36400403286, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945605991, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373881976, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751097, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1135179297, 0, 0, 0,
  2271560481, 0, 2843104033, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2306220340, 0, 2843091252, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2719176312
]⟩

private def group18_seed61 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18056177797927, group18_pathWords61, 3, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group18_pathWords61.checked 18056177797927 = true from checked_of_cells (cells := group18_pathCells61) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells62 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w15514, some w704, some w994, none, some w807, none, some w13, none, none,
  none, none, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, none,
  some w265, some w4412, none, some w419, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, some w1093, none, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, some w1212, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1401, some w1704, some w116, some w12809, some w8488, some w1901, some w914,
  some w80, some w982, none, none, some w183, some w121, some w4329, some w1725, none, some w988, some w85, some w1015,
  none, none, none, some w1269, some w111, none, none, none, none, none, none, none,
  none, none, some w1617, some w168, some w6128, some w1143, some w1226, some w1036, none, none, none, none,
  none, some w1870, some w169, some w1848, none, some w1110, none, none, none, none, none, none,
  some w1977, some w174, none, none, none, none, none, none, none, none, none, some w385,
  some w167, none, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w1433, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w4747,
  none, none, none, some w250, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w3956, none, some w25740,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1595
]
private def group18_pathWords62 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298021591585, 361691126305, 434923674145, 0, 581519514145, 0,
  728121033505, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  517981943380, 582406452820, 0, 696113460820, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 582406452310, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 696108017560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11433038897, 14049319457, 18630611745, 22605699617, 27182733857, 31763700257, 36899734305,
  40926266145, 45489668897, 0, 0, 14049315234, 18630611730, 22605695394, 27182729634, 0,
  36899734290, 40926266130, 45489668882, 0, 0, 0, 18630681107, 23211909651, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23212990772,
  27793170740, 32650638932, 36945606228, 41373890132, 43546867284, 0, 0, 0, 0,
  0, 27810468677, 32373871429, 36400403269, 0, 43507091301, 0, 0, 0,
  0, 0, 0, 32650638422, 36945605718, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751097, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164415777, 0, 0, 0,
  2271560481, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2275025204, 0, 2844210772, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2721339000
]⟩

private def group18_seed62 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17782373765671, group18_pathWords62, 3, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group18_pathWords62.checked 17782373765671 = true from checked_of_cells (cells := group18_pathCells62) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells63 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w994, some w603, some w1859, some w110, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, none,
  none, some w426, none, some w4863, none, none, none, none, none, some w66, none, some w416,
  none, none, none, none, none, none, none, none, some w74, some w1093, none, none,
  none, none, none, none, none, none, none, some w81, none, some w799, none, none,
  none, none, none, none, none, none, some w94, some w5363, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1401, some w1704, some w2208, some w14, some w8488, some w902, some w914,
  some w80, some w982, none, none, some w183, some w2246, some w15, some w1725, some w917, some w988, some w85, some w1015,
  none, none, none, some w1269, some w111, none, none, none, none, none, none, none,
  none, none, some w1617, some w168, some w7880, some w1520, some w1226, some w19034, none, none, none, none,
  none, some w1870, some w1480, some w1848, none, some w6953, none, none, none, none, none, none,
  some w1977, some w174, none, none, none, none, none, none, none, none, none, some w385,
  some w167, some w2763, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w1433, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w23536,
  none, none, none, some w250, none, some w1537, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w3956, none, some w9155,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w10089
]
private def group18_pathWords63 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 434923674145, 517918177825, 590395750945, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 591129704020, 0, 696111371860, 0, 0, 0, 0, 0,
  444690731845, 0, 581592814405, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 582406452310, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 696108018055, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 696108018040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11433038897, 14049319457, 18632700705, 23211909921, 27182733857, 32369885985, 36899734305,
  40926266145, 45489668897, 0, 0, 14049315234, 18632700690, 23211909906, 27182729634, 32369885970,
  36899734290, 40926266130, 45489668882, 0, 0, 0, 18630681107, 23211909651, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23212990772,
  27793170740, 30889645652, 36349550900, 41373890132, 43506964052, 0, 0, 0, 0,
  0, 27810468677, 31837000517, 36400403269, 0, 43506960741, 0, 0, 0,
  0, 0, 0, 32650638422, 36945605718, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 43541424519, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751097, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164538657, 0, 0, 0,
  2271560481, 0, 2841985825, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2275025204, 0, 2719184468, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2841985912
]⟩

private def group18_seed63 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18064767861287, group18_pathWords63, 3, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group18_pathWords63.checked 18064767861287 = true from checked_of_cells (cells := group18_pathCells63) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

def batch98 : Array (CliqueBoxSeed 10 3 7 8 (by decide)) :=
  #[group18_seed0, group18_seed1, group18_seed2, group18_seed3, group18_seed4, group18_seed5, group18_seed6, group18_seed7, group18_seed8, group18_seed9, group18_seed10, group18_seed11, group18_seed12, group18_seed13, group18_seed14, group18_seed15, group18_seed16, group18_seed17, group18_seed18, group18_seed19, group18_seed20, group18_seed21, group18_seed22, group18_seed23, group18_seed24, group18_seed25, group18_seed26, group18_seed27, group18_seed28, group18_seed29, group18_seed30, group18_seed31, group18_seed32, group18_seed33, group18_seed34, group18_seed35, group18_seed36, group18_seed37, group18_seed38, group18_seed39, group18_seed40, group18_seed41, group18_seed42, group18_seed43, group18_seed44, group18_seed45, group18_seed46, group18_seed47, group18_seed48, group18_seed49, group18_seed50, group18_seed51, group18_seed52, group18_seed53, group18_seed54, group18_seed55, group18_seed56, group18_seed57, group18_seed58, group18_seed59, group18_seed60, group18_seed61, group18_seed62, group18_seed63]

end RamseyC11.CliqueProfiles.Ear3Length8
end
