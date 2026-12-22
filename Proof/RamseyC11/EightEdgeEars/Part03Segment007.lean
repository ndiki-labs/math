module
import all RamseyC11.EightEdgeEars.Part01
import all RamseyC11.CliqueEarChecking

import all RamseyC11.EightEdgeEars.Part03Segment006


section
namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 8192
set_option maxHeartbeats 0

open ExactPathReplay TrianglePathBank

private def group13_pathCells0 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1604, some w100, some w2308, some w990, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w1607, none, some w62, some w67, none, none, none, none, none, some w4, none, some w68,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w291, some w14, some w4777, some w4343, some w1421,
  some w1905, some w141, none, none, some w17, some w51, some w15, some w373, none, some w2756, none, some w142,
  none, none, none, some w134, some w3970, none, some w297, some w324, some w16, some w92, none, none,
  none, none, some w73, some w22, some w1792, some w503, some w162, some w365, none, none, none, none,
  none, some w87, some w532, some w1188, some w282, some w9399, none, none, none, none, none, none,
  some w96, some w23, some w2216, some w3414, none, none, none, none, none, none, none, some w115,
  some w35, some w1389, none, none, none, none, none, none, none, none, some w140, some w1485,
  none, none, none, none, none, none, none, none, none, some w10333, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w955,
  none, none, some w4313, none, none, some w3963, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w2428, none, none, some w2590,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w7293
]
private def group13_pathWords0 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361456114225, 444690813985, 516005730865, 581592896545, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  515953563220, 0, 662249698900, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611505, 23211909921, 27792655665, 31837082657, 36344932641,
  41395058721, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27793175874, 0,
  36349556034, 0, 45507564306, 0, 0, 0, 18630611475, 22591007139, 0,
  32369885715, 36344965539, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32369881380, 36349554980, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793175109, 31837065797, 36349555269, 41390606181, 45474128181, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41394907254, 43843229814, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 45501986151, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 45400413816,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43843225449, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164550945, 0, 0, 2023117601,
  0, 0, 2740353057, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1989816612, 0, 0, 2841981220, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2837525863
]⟩

private def group13_seed0 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910689973015, group13_pathWords0, 3, [0, 3, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group13_pathWords0.checked 17910689973015 = true from checked_of_cells (cells := group13_pathCells0) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells1 : List (Option (WordWitness 10)) := [
  none, some w2685, some w1, some w3, some w1604, some w84, some w2308, some w666, none, some w11, none, none,
  none, some w2, none, some w83, none, some w665, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w1607, none, some w62, some w135, none, none, none, none, none, some w4, none, some w68,
  none, some w2703, none, none, none, none, none, none, some w5, none, some w260, some w1254,
  none, none, none, none, none, none, none, some w2693, none, some w1780, none, none,
  none, none, none, none, none, none, some w8, some w8082, none, none, none, none,
  none, none, none, none, none, some w1496, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w291, some w3526, some w3149, some w3157, some w15164,
  some w79, some w41, none, none, some w17, some w51, some w3525, some w692, some w3156, some w6927, none, none,
  none, none, none, some w134, some w2970, some w1311, some w297, some w8529, some w16, some w92, none, none,
  none, none, some w73, some w22, some w11367, some w503, some w584, some w326, none, none, none, none,
  none, some w87, some w532, some w1188, some w1922, some w11566, none, none, none, none, none, none,
  some w96, some w23, some w3288, some w3411, none, none, none, none, none, none, none, some w27534,
  some w35, some w10317, none, none, none, none, none, none, none, none, some w140, some w13183,
  none, none, none, none, none, none, none, none, none, some w19102, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w2142, some w1296, none, some w4129, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w4753, none, some w25140, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group13_pathWords1 : PathTable 10 := ⟨#[
  0, 173750524465, 251665994785, 298089816865, 361456114225, 434991899425, 516005730865, 580985135905, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 434991899410, 0, 580985135890,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  515953563220, 0, 662249698900, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 700390664005, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249698390, 700391650390, 0, 0, 0,
  0, 0, 0, 0, 558675617095, 0, 700390663495, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700391511160, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700390524265,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611505, 22672941857, 27186991665, 31229322017, 36311568945,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 22672941842, 27186993714, 31229322002,
  36311570994, 0, 0, 0, 0, 0, 18630611475, 23245308435, 27186991635,
  32369885715, 36311568915, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32249648724, 36349554980, 41392043604, 43774408276, 0, 0, 0, 0,
  0, 27793175109, 31837065797, 36349555269, 41390606149, 43774469957, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41392043094, 43774407766, 0, 0,
  0, 0, 0, 0, 0, 34958042439, 41390589287, 43774469447, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43798385784,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43797398889, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2023117857,
  2271847201, 0, 2841985585, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309165639, 0, 2737399111,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group13_seed1 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910690234903, group13_pathWords1, 3, [0, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group13_pathWords1.checked 17910690234903 = true from checked_of_cells (cells := group13_pathCells1) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells2 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1825, some w84, some w646, some w666, some w38, some w1936, none, none,
  none, some w2, none, some w83, none, some w665, none, some w1935, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w907, none, none, none, none, none, some w4, none, some w68,
  none, some w194, none, none, none, none, none, none, some w5, none, none, some w6226,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w8082, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w25866, some w26009, some w291, some w12812, some w18388, some w12896, some w2809,
  some w13081, some w283, none, none, some w17, some w51, some w12811, some w692, some w12895, some w6927, some w13080, some w19267,
  none, none, none, some w134, some w2970, some w1311, some w297, some w8529, some w16, some w92, none, none,
  none, none, some w73, some w22, some w11368, some w503, some w1849, some w2902, none, none, none, none,
  none, some w87, some w2497, some w1188, some w2503, some w3860, none, none, none, none, none, none,
  some w96, some w23, some w7934, some w192, none, none, none, none, none, none, none, some w27539,
  some w170, some w10317, none, none, none, none, none, none, none, none, some w140, some w2257,
  none, none, none, none, none, none, none, none, none, some w1183, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1296, none, some w3518, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w7296
]
private def group13_pathWords2 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371954578465, 434991899425, 516379005985, 580985135905, 662372242465,
  727548658465, 0, 0, 0, 298089816850, 0, 434991899410, 0, 580985135890,
  0, 727548658450, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 726406821460, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 727586116165, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 726406820950, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700391511160, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11112052785, 15154374945, 18630611505, 22672933665, 28357194785, 31229313825, 35342668833,
  40353891105, 43896951841, 0, 0, 15729124674, 18630613554, 22672933650, 27186993714, 31229313810,
  36311570994, 40353891090, 45471791154, 0, 0, 0, 18630611475, 23245308435, 27186991635,
  32369885715, 36311568915, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32263804500, 36349554980, 39212054100, 45474132260, 0, 0, 0, 0,
  0, 27793175109, 31834968645, 36349555269, 40391348805, 45474132549, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 39212053590, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 35184534855, 40853718375, 43774469447, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 45471768888,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43896951849, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2271847201, 0, 2842133281, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2841985592
]⟩

private def group13_seed2 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910694429207, group13_pathWords2, 3, [0, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group13_pathWords2.checked 17910694429207 = true from checked_of_cells (cells := group13_pathCells2) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells3 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1604, none, some w646, some w148, some w38, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w1607, none, some w62, some w907, none, none, none, none, none, some w4, none, some w68,
  none, some w194, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w12791, some w14, some w483, some w1297, some w2809,
  some w79, some w283, none, none, some w17, some w51, some w15, none, some w4152, none, some w267, none,
  none, none, none, some w134, some w3970, none, some w297, some w324, some w16, some w92, none, none,
  none, none, some w73, some w22, some w11368, some w503, some w584, some w2902, none, none, none, none,
  none, some w87, some w2497, some w1188, some w2503, some w3860, none, none, none, none, none, none,
  some w96, some w23, none, some w192, none, none, none, none, none, none, none, some w115,
  some w170, some w619, none, none, none, none, none, none, none, none, some w140, some w2257,
  none, none, none, none, none, none, none, none, none, some w1183, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, none, none, some w193, some w3518, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w10028, some w9180,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2530
]
private def group13_pathWords3 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361456114225, 0, 516379005985, 581519448625, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  515953563220, 0, 662249698900, 726406821460, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 727586116165, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18632816673, 23211909921, 27181750833, 32369885745, 35342668833,
  40926265905, 43896951841, 0, 0, 15729124674, 18630613554, 23211909906, 0, 32273687874,
  0, 41398265154, 0, 0, 0, 0, 18630611475, 22591007139, 0,
  32369885715, 36344965539, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32263804500, 36349554980, 41392043604, 45474132260, 0, 0, 0, 0,
  0, 27793175109, 31834968645, 36349555269, 40391348805, 45474132549, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 45471768888,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43896951849, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 0,
  0, 2557891617, 2842133281, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2524459300, 2842133284, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735883625
]⟩

private def group13_seed3 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910698361367, group13_pathWords3, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 18
  validPaths := (show group13_pathWords3.checked 17910698361367 = true from checked_of_cells (cells := group13_pathCells3) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells4 : List (Option (WordWitness 10)) := [
  none, some w796, some w1, some w469, none, some w1855, none, some w148, none, some w11, none, none,
  none, some w468, none, some w661, none, some w6561, none, none, none, none, none, some w30194,
  none, none, none, none, none, some w0, none, none, none, none, some w287, some w19494,
  some w288, some w3433, none, some w667, none, none, none, none, none, some w4, none, some w68,
  none, none, none, none, none, none, none, none, some w5, none, some w129, some w3444,
  none, none, none, none, none, none, none, some w6, none, some w810, none, none,
  none, none, none, none, none, none, some w8, some w13446, none, none, none, none,
  none, none, none, none, none, some w528, none, none, none, none, none, none,
  none, none, none, none, none, some w971, none, some w9207, some w2385, none, some w2974, none,
  some w79, some w41, none, none, some w436, some w3523, some w2384, some w15034, some w2973, some w2753, none, some w1132,
  none, none, none, some w9206, none, some w3528, some w297, some w12993, some w16, some w1251, none, none,
  none, none, some w4992, some w406, some w8515, some w3838, some w1225, some w1131, none, none, none, none,
  none, some w400, some w532, some w5015, none, some w588, none, none, none, none, none, none,
  some w479, some w23, some w4371, some w13215, none, none, none, none, none, none, none, some w662,
  some w35, some w4821, none, none, none, none, none, none, none, none, some w711, some w2506,
  none, none, none, none, none, none, none, none, none, some w29208, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w5215, none, some w8454,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w25049
]
private def group13_pathWords4 : PathTable 10 := ⟨#[
  0, 156102990385, 251665994785, 298624590625, 0, 444617366065, 0, 581519448625, 0,
  728121033265, 0, 0, 0, 298624590610, 0, 444690797890, 0, 581592880450,
  0, 0, 0, 0, 0, 283829037475, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 379946938660, 444614289700,
  516849021220, 581516372260, 0, 728121021220, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 700436355190, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386216295, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700436354680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386215785,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004881, 0, 18664034865, 23746683681, 0, 32303063841, 0,
  40926265905, 45507564577, 0, 0, 15729124626, 18664036914, 23746683666, 27788393106, 32303063826,
  36344773266, 0, 45507563826, 0, 0, 0, 18664034835, 0, 27792655635,
  32369885715, 36349035795, 40926265875, 45507563811, 0, 0, 0, 0, 23746683684,
  27256303908, 32369873700, 35812684068, 40926253860, 45507563812, 0, 0, 0, 0,
  0, 27793175061, 31837065797, 36349555221, 0, 43774478181, 0, 0, 0,
  0, 0, 0, 32373940566, 36946650198, 41391577206, 45402380406, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 41390589287, 43774477671, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 45402379896,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789944681, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271548196, 0, 2841973540, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2735904344
]⟩

private def group13_seed4 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910719332951, group13_pathWords4, 3, [3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group13_pathWords4.checked 17910719332951 = true from checked_of_cells (cells := group13_pathCells4) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells5 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w469, none, none, none, none, none, some w464, none, none,
  some w26, some w468, none, some w477, none, some w7467, none, some w50, none, none, none, none,
  none, some w4194, none, some w279, none, some w56, none, none, none, none, some w5604, some w15562,
  some w5614, some w2183, none, some w397, none, none, none, none, none, some w31, none, some w846,
  none, none, none, none, none, none, none, none, some w34, none, some w813, some w5097,
  none, none, none, none, none, none, none, some w39, none, some w6584, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w5913, none, none, none, none, none, none,
  none, none, none, none, none, none, some w691, some w9207, some w2385, some w10153, some w2974, some w1421,
  none, some w141, none, none, some w25908, some w3523, some w2384, none, some w2973, none, some w124, some w142,
  none, none, none, some w9206, none, some w3152, some w1817, some w18626, some w123, some w93, none, none,
  none, none, some w26543, some w986, some w7891, some w6474, some w684, some w1276, none, none, none, none,
  none, some w992, some w1402, some w7365, none, some w588, none, none, none, none, none, none,
  some w1022, some w90, some w8565, some w10341, none, none, none, none, none, none, none, some w904,
  some w113, some w838, none, none, none, none, none, none, none, none, some w1002, some w1485,
  none, none, none, none, none, none, none, none, none, some w10318, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w4971, none, some w14828,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w8447
]
private def group13_pathWords5 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298624590625, 0, 0, 0, 0, 0,
  700776408385, 0, 0, 251665994770, 298624590610, 0, 444690813970, 0, 581592896530,
  0, 728121033010, 0, 0, 0, 0, 0, 444617271715, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 379946938900, 444616839700,
  516849021460, 581518922260, 0, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 0, 581592883525, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662265157750, 726438008950, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700637874535, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637874025,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13581641025, 18664034865, 23746683681, 27788552481, 32303063841, 36344932641,
  0, 45507564321, 0, 0, 13226243730, 18664036914, 23746683666, 0, 32303063826,
  0, 40926265650, 45507564306, 0, 0, 0, 18664034835, 0, 27792643155,
  32369885475, 36349023315, 40926265635, 45507564563, 0, 0, 0, 0, 23746650900,
  27256304148, 32369881620, 35812684308, 40926261780, 45507564308, 0, 0, 0, 0,
  0, 27792650565, 31837069637, 36349030725, 0, 43774478181, 0, 0, 0,
  0, 0, 0, 32365548630, 36946711638, 39243241590, 45400414326, 0, 0,
  0, 0, 0, 0, 0, 36812440935, 41391572327, 45402375527, 0,
  0, 0, 0, 0, 0, 0, 0, 39243241080, 45400413816,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776313193, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271556116, 0, 2841981460, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2837648472
]⟩

private def group13_seed5 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910719333135, group13_pathWords5, 3, [3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group13_pathWords5.checked 17910719333135 = true from checked_of_cells (cells := group13_pathCells5) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells6 : List (Option (WordWitness 10)) := [
  none, some w796, some w1, some w469, some w133, some w1855, some w5891, some w148, none, some w11, none, none,
  none, some w468, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w287, none,
  some w288, none, some w757, some w135, none, none, none, none, none, some w4, none, some w68,
  none, none, none, none, none, none, none, none, some w5, none, some w129, none,
  none, none, none, none, none, none, none, some w6, none, some w810, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w528, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w9207, some w2385, some w5803, some w2974, some w11397,
  some w79, some w41, none, none, some w17, some w3523, some w2384, none, some w2973, none, none, none,
  none, none, none, some w9206, some w319, some w2596, some w297, some w324, some w16, some w92, none, none,
  none, none, some w4992, some w406, some w6467, some w3838, some w6946, some w474, none, none, none, none,
  none, some w87, some w532, some w1188, some w4610, some w588, none, none, none, none, none, none,
  some w96, some w23, some w1710, some w1069, none, none, none, none, none, none, none, some w115,
  some w35, some w4821, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w6174, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w955,
  none, none, some w2142, none, none, some w4129, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w2428, none, none, some w14755,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w11231
]
private def group13_pathWords6 : PathTable 10 := ⟨#[
  0, 156102990385, 251665994785, 298624590625, 361422690865, 444617366065, 516807891505, 581519448625, 0,
  728121033265, 0, 0, 0, 298624590610, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 379946938660, 0,
  516849021220, 0, 662249568340, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386216295, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386215785,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18664034865, 23746683681, 26379590193, 32303063841, 35771554353,
  40926265905, 45507564577, 0, 0, 15729124674, 18664036914, 23746683666, 0, 32303063826,
  0, 0, 0, 0, 0, 0, 18664034835, 22588918179, 27788585379,
  32369885715, 36344965539, 40926265875, 45507564579, 0, 0, 0, 0, 23746683684,
  27256303908, 32303063844, 35812684068, 41391913044, 43798525524, 0, 0, 0, 0,
  0, 27793175109, 31837065797, 36349555269, 41390598021, 43774478181, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41391773814, 43774138486, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774477671, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793090409, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164550945, 0, 0, 2023117857,
  0, 0, 2841985585, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1989816612, 0, 0, 2735904340, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2844082791
]⟩

private def group13_seed6 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910719334935, group13_pathWords6, 3, [0, 3, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group13_pathWords6.checked 17910719334935 = true from checked_of_cells (cells := group13_pathCells6) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells7 : List (Option (WordWitness 10)) := [
  none, some w796, some w1, some w469, none, some w1855, some w59, some w148, some w695, some w11, none, none,
  none, some w468, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w287, none,
  some w288, none, none, some w135, none, none, none, none, none, some w4, none, some w68,
  none, some w18, none, none, none, none, none, none, some w5, none, some w129, none,
  none, none, none, none, none, none, none, some w6, none, some w309, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w528, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w9207, some w2385, some w2806, some w2974, some w188,
  some w79, some w41, none, none, some w17, some w3523, some w2384, none, some w2973, none, some w3680, none,
  none, none, none, some w9206, none, some w2596, some w297, some w324, some w16, some w92, none, none,
  none, none, some w4992, some w406, some w6467, some w3838, some w11462, some w2550, none, none, none, none,
  none, some w87, some w2078, some w1188, some w160, some w475, none, none, none, none, none, none,
  some w10181, some w23, some w1710, some w2303, none, none, none, none, none, none, none, some w10201,
  some w2393, some w4183, none, none, none, none, none, none, none, none, some w140, some w19260,
  none, none, none, none, none, none, none, none, none, some w9387, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2735,
  none, none, some w2142, none, none, some w2962, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w6053, none, none, some w5793,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w351
]
private def group13_pathWords7 : PathTable 10 := ⟨#[
  0, 156102990385, 251665994785, 298624590625, 0, 444617366065, 517983327265, 581519448625, 662338819105,
  728121033265, 0, 0, 0, 298624590610, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 379946938660, 0,
  516849021220, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728085173095, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386215785,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18664034865, 23746683681, 26752865313, 32303063841, 36946990113,
  40926265905, 45507564577, 0, 0, 15729124674, 18664036914, 23746683666, 0, 32303063826,
  0, 41396176194, 0, 0, 0, 0, 18664034835, 0, 27788585379,
  32369885715, 36344965539, 40926265875, 45507564579, 0, 0, 0, 0, 23746683684,
  27256303908, 32303063844, 35812684068, 39211923540, 45505458468, 0, 0, 0, 0,
  0, 27793175109, 32369742405, 36349555269, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32300505654, 36946650198, 41391773814, 45505323318, 0, 0,
  0, 0, 0, 0, 0, 35771753319, 40890405735, 45505323879, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 45469475928,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43863528489, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1166500641, 0, 0, 2023117857,
  0, 0, 2844091169, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2018914596, 0, 0, 2844091172, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2735883623
]⟩

private def group13_seed7 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910719336983, group13_pathWords7, 3, [0, 3, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group13_pathWords7.checked 17910719336983 = true from checked_of_cells (cells := group13_pathCells7) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells8 : List (Option (WordWitness 10)) := [
  none, some w796, some w1, some w469, some w1604, some w1855, some w2308, some w148, none, some w11, none, none,
  none, some w468, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w287, none,
  some w288, none, some w62, some w135, none, none, none, none, none, some w4, none, some w68,
  none, none, none, none, none, none, none, none, some w5, none, some w129, none,
  none, none, none, none, none, none, none, some w6, none, some w810, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w528, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w9207, some w2385, some w483, some w2974, some w5823,
  some w79, some w41, none, none, some w17, some w3523, some w2384, none, some w2973, none, none, none,
  none, none, none, some w9206, some w3970, some w2596, some w297, some w324, some w16, some w92, none, none,
  none, none, some w4992, some w406, some w6467, some w3838, some w584, some w326, none, none, none, none,
  none, some w87, some w532, some w1188, some w282, some w588, none, none, none, none, none, none,
  some w96, some w23, some w1710, some w1069, none, none, none, none, none, none, none, some w115,
  some w35, some w4821, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w6174, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w955,
  none, none, some w2142, none, none, some w4129, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w2428, none, none, some w2802,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w351
]
private def group13_pathWords8 : PathTable 10 := ⟨#[
  0, 156102990385, 251665994785, 298624590625, 361456114225, 444617366065, 516005730865, 581519448625, 0,
  728121033265, 0, 0, 0, 298624590610, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 379946938660, 0,
  516849021220, 0, 662249698900, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386216295, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386215785,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18664034865, 23746683681, 27181750833, 32303063841, 34969393713,
  40926265905, 45507564577, 0, 0, 15729124674, 18664036914, 23746683666, 0, 32303063826,
  0, 0, 0, 0, 0, 0, 18664034835, 22591007139, 27788585379,
  32369885715, 36344965539, 40926265875, 45507564579, 0, 0, 0, 0, 23746683684,
  27256303908, 32303063844, 35812684068, 41392043604, 43774408276, 0, 0, 0, 0,
  0, 27793175109, 31837065797, 36349555269, 41390606181, 43774478181, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41391773814, 43774138486, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774477671, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793090409, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164550945, 0, 0, 2023117857,
  0, 0, 2841985585, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1989816612, 0, 0, 2737337940, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2735883623
]⟩

private def group13_seed8 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910723527191, group13_pathWords8, 3, [0, 3, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group13_pathWords8.checked 17910723527191 = true from checked_of_cells (cells := group13_pathCells8) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells9 : List (Option (WordWitness 10)) := [
  none, some w796, some w1, some w469, none, some w1855, some w646, some w148, some w38, some w11, none, none,
  none, some w468, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w287, none,
  some w288, none, none, some w907, none, none, none, none, none, some w4, none, some w68,
  none, some w194, none, none, none, none, none, none, some w5, none, some w129, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w528, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w9207, some w2385, some w10161, some w2974, some w2809,
  some w79, some w283, none, none, some w17, some w3523, some w2384, none, some w2973, none, some w267, none,
  none, none, none, some w9206, none, some w2596, some w297, some w324, some w16, some w92, none, none,
  none, none, some w4992, some w406, some w6467, some w3838, some w1849, some w11606, none, none, none, none,
  none, some w87, some w2497, some w1188, some w2503, some w3860, none, none, none, none, none, none,
  some w96, some w23, some w1710, some w192, none, none, none, none, none, none, none, some w115,
  some w170, some w619, none, none, none, none, none, none, none, none, some w140, some w2257,
  none, none, none, none, none, none, none, none, none, some w1183, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, some w2142, none, none, some w11218, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w9119, none, none, some w14829,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w351
]
private def group13_pathWords9 : PathTable 10 := ⟨#[
  0, 156102990385, 251665994785, 298624590625, 0, 444617366065, 516379005985, 581519448625, 662372242465,
  728121033265, 0, 0, 0, 298624590610, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 379946938660, 0,
  516849021220, 0, 0, 726406821460, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 727586116165, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386215785,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18664034865, 23746683681, 28357186593, 32303063841, 35342668833,
  40926265905, 43896951841, 0, 0, 15729124674, 18664036914, 23746683666, 0, 32303063826,
  0, 41398265154, 0, 0, 0, 0, 18664034835, 0, 27788585379,
  32369885715, 36344965539, 40926265875, 45507564579, 0, 0, 0, 0, 23746683684,
  27256303908, 32303063844, 35812684068, 39212054100, 45472035108, 0, 0, 0, 0,
  0, 27793175109, 31834968645, 36349555269, 40391348805, 45474132549, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41391773814, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 45471768888,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43896951849, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 2023117857,
  0, 0, 2842002209, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1985491236, 0, 0, 2842002212, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2735883623
]⟩

private def group13_seed9 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910727721495, group13_pathWords9, 3, [0, 3, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group13_pathWords9.checked 17910727721495 = true from checked_of_cells (cells := group13_pathCells9) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells10 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w2612, some w148, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w11695, some w1039, none, some w135, none, none, none, none, none, some w4, some w2087, some w68,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, some w157, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w14, none, some w1297, some w4586,
  some w79, some w41, none, none, some w17, some w349, some w15, none, none, none, none, none,
  none, none, none, some w134, none, none, some w297, some w324, some w16, some w392, none, none,
  none, none, some w510, some w22, some w3665, some w503, none, some w474, none, none, none, none,
  none, some w146, some w11371, some w1819, none, some w588, none, none, none, none, none, none,
  some w159, some w23, none, none, none, none, none, none, none, none, none, some w200,
  some w35, some w1054, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w955,
  none, none, some w7786, some w1296, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w2428, some w14623, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w7271
]
private def group13_pathWords10 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 517094939185, 581519448625, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  517168370260, 581592879700, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 517168370245, 581592879685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23211909921, 0, 32369885745, 36058602033,
  40926265905, 45507564577, 0, 0, 15729124674, 18631729938, 23211909906, 0, 0,
  0, 0, 0, 0, 0, 0, 18630611475, 0, 0,
  32369885715, 36344965539, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27793174820, 32323023140, 36349554980, 0, 43798525524, 0, 0, 0, 0,
  0, 27793174821, 32323023141, 36349554981, 0, 43774478181, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 43774137991, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164550945, 0, 0, 2020188961,
  2271847201, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1989816612, 2258252068, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309170535
]⟩

private def group13_seed10 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910752887447, group13_pathWords10, 3, [0, 3, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group13_pathWords10.checked 17910752887447 = true from checked_of_cells (cells := group13_pathCells10) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells11 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, some w2612, some w148, none, some w11, none, none,
  none, some w2, some w136, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w135, none, none, none, none, none, some w4, some w2087, some w68,
  none, some w1680, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, some w157, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w2535, none, some w1297, some w4586,
  some w79, some w41, none, none, some w17, some w349, some w2592, none, none, none, none, none,
  none, none, none, some w134, some w2330, none, some w297, some w324, some w16, some w392, none, none,
  none, none, some w510, some w22, some w3665, some w503, none, some w474, none, none, none, none,
  none, some w671, some w532, some w4587, none, some w3069, none, none, none, none, none, none,
  some w321, some w23, none, none, none, none, none, none, none, none, none, some w376,
  some w35, some w1054, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w3509, none, some w7786, some w1296, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w4540, some w631, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w4119
]
private def group13_pathWords11 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 517094939185, 581519448625, 0,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 517168370245, 581592879685, 0, 700391650885, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 22658261793, 0, 32369885745, 36058602033,
  40926265905, 45507564577, 0, 0, 15729124674, 18631729938, 22658261778, 0, 0,
  0, 0, 0, 0, 0, 0, 18630611475, 22657143315, 0,
  32369885715, 36344965539, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27793174820, 32323023140, 36349554980, 0, 43798525524, 0, 0, 0, 0,
  0, 28078969413, 31837065797, 36132033093, 0, 43798525509, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 43774137991, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1416209185, 0, 2020188961,
  2271847201, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 1989816901, 2309165637, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309170279
]⟩

private def group13_seed11 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910752895511, group13_pathWords11, 3, [0, 4, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group13_pathWords11.checked 17910752895511 = true from checked_of_cells (cells := group13_pathCells11) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells12 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, none, some w1328, none, some w11, none, none,
  none, some w2, none, none, none, none, none, some w1103, none, none, none, none,
  none, none, none, some w874, none, some w0, none, none, none, none, some w7, some w109,
  none, some w1039, none, some w6582, none, none, none, none, none, some w4, none, some w68,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, some w794, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w139, some w14, none, some w1297, some w7363,
  some w79, some w41, none, none, some w1268, some w683, some w15, none, none, none, none, some w8601,
  none, none, none, some w6888, none, none, some w297, some w6131, some w16, some w176, none, none,
  none, none, some w1320, some w22, some w5543, some w503, none, some w1746, none, none, none, none,
  none, some w146, some w532, some w1819, none, some w1203, none, none, none, none, none, none,
  some w159, some w23, none, none, none, none, none, none, none, none, none, some w200,
  some w35, some w1347, none, none, none, none, none, none, none, none, some w234, some w5046,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w955,
  none, none, none, some w1296, none, some w1119, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w17519, none, some w1198,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1581
]
private def group13_pathWords12 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 0, 581519424145, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 700507972930, 0, 0, 0, 0, 0, 0, 0,
  581519415715, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 581592879700, 0, 700507972900, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726170621560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630613553, 23211909921, 0, 32369885745, 36344838801,
  40926265905, 45507564577, 0, 0, 13313205570, 18630611250, 23211909906, 0, 0,
  0, 0, 43781748306, 0, 0, 0, 17807411475, 0, 0,
  32369885715, 36344830371, 40926265875, 45507564051, 0, 0, 0, 0, 23211873060,
  27793174820, 31837065812, 36349554980, 0, 43781748308, 0, 0, 0, 0,
  0, 27793174821, 31837065797, 36349554981, 0, 43790206821, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 45385663847, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 45385668216,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164550945, 0, 0, 0,
  2271847201, 0, 2844222753, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271810340, 0, 2844222756, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2735887992
]⟩

private def group13_seed12 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910417343127, group13_pathWords12, 3, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group13_pathWords12.checked 17910417343127 = true from checked_of_cells (cells := group13_pathCells12) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells13 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, none, some w990, none, some w11, none, none,
  none, some w2, none, none, none, none, none, some w1103, none, none, none, none,
  none, none, none, some w874, none, some w0, none, none, none, none, some w7, none,
  none, some w5897, none, some w67, none, none, none, none, none, some w4, none, some w68,
  none, none, none, none, none, none, none, none, some w5, none, none, some w7502,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, some w794, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1739, some w291, some w14, some w4777, some w4343, some w1421,
  some w79, some w141, none, none, some w1268, some w683, some w15, some w7873, none, some w5266, none, some w142,
  none, none, none, some w134, none, some w8495, some w297, some w8535, some w16, some w92, none, none,
  none, none, some w1320, some w22, some w1792, some w503, some w162, some w365, none, none, none, none,
  none, some w1479, some w532, some w8539, none, some w1203, none, none, none, none, none, none,
  some w1502, some w23, none, some w3414, none, none, none, none, none, none, none, some w1467,
  some w35, some w1347, none, none, none, none, none, none, none, none, some w1505, some w1485,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1476, none, some w2590,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w12701
]
private def group13_pathWords13 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 0, 581592896545, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 700507972930, 0, 0, 0, 0, 0, 0, 0,
  581519415715, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 581518922020, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 701491157110, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726170621560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13494548625, 18630611505, 23211909921, 27792655665, 31837082657, 36344932641,
  40926265905, 45507564321, 0, 0, 13313205570, 18630611250, 23211909906, 27792586050, 0,
  36344932626, 0, 45507564306, 0, 0, 0, 18630611475, 0, 27792581715,
  32369885715, 36344965395, 40926265875, 45507564579, 0, 0, 0, 0, 23211873060,
  27793174820, 32369881380, 36349554980, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27792585285, 31837065797, 36348965445, 0, 43790206821, 0, 0, 0,
  0, 0, 0, 32364504150, 36946650198, 0, 43843229814, 0, 0,
  0, 0, 0, 0, 0, 36795729255, 41390589287, 45385663847, 0,
  0, 0, 0, 0, 0, 0, 0, 38975854200, 45400413816,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271555876, 0, 2841981220, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2836616824
]⟩

private def group13_seed13 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910954214167, group13_pathWords13, 3, [3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group13_pathWords13.checked 17910954214167 = true from checked_of_cells (cells := group13_pathCells13) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells14 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w59, some w1328, none, some w11, none, none,
  none, some w2, none, none, none, none, none, some w1103, none, none, none, none,
  none, none, none, some w874, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w461, none, none, none, none, none, some w4, none, some w68,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w5916, none, none,
  none, none, none, none, none, none, some w8, some w794, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1739, some w139, some w14, none, some w1297, some w188,
  some w79, some w41, none, none, some w1268, some w683, some w15, none, some w6468, none, none, none,
  none, none, none, some w678, some w7311, none, some w297, none, some w16, some w92, none, none,
  none, none, some w1320, some w22, some w4788, some w503, none, some w165, none, none, none, none,
  none, some w1479, some w2078, some w8539, some w160, some w475, none, none, none, none, none, none,
  some w1502, some w23, none, none, none, none, none, none, none, none, none, some w1467,
  some w35, some w1347, none, none, none, none, none, none, none, none, some w1505, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w2142, some w1296, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w7267, none, some w351, none, none, none, none, none, none,
  none, none, none, some w6082
]
private def group13_pathWords14 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 517983327265, 581519424145, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 700507972930, 0, 0, 0, 0, 0, 0, 0,
  581519415715, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 700643309140, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 701778499975, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726170621560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13494548625, 18630613553, 23211909921, 0, 32369885745, 36946990113,
  40926265905, 45507564577, 0, 0, 13313205570, 18630611250, 23211909906, 0, 32364520770,
  0, 0, 0, 0, 0, 0, 18630611235, 22583805795, 0,
  32369885715, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211873060,
  27793174820, 32364443220, 36349554980, 0, 45507555620, 0, 0, 0, 0,
  0, 27792585285, 32369742405, 36348965445, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32364504150, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36795729255, 41390589287, 45385663847, 0,
  0, 0, 0, 0, 0, 0, 0, 38975854200, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2023117857,
  2271847201, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2299676007, 0, 2735883623,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2836543096
]⟩

private def group13_seed14 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910417347095, group13_pathWords14, 3, [0, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group13_pathWords14.checked 17910417347095 = true from checked_of_cells (cells := group13_pathCells14) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells15 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w84, none, some w666, none, some w11, none, none,
  none, some w2, none, some w83, none, some w665, none, some w1103, none, none, none, none,
  none, none, none, some w874, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w461, none, none, none, none, none, some w4, none, some w68,
  none, some w1544, none, none, none, none, none, none, some w5, none, none, some w3885,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, some w32528, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1739, some w139, some w3526, some w2075, some w3157, some w15165,
  some w79, some w41, none, none, some w1268, some w683, some w3525, some w4774, some w3156, some w27681, none, none,
  none, none, none, some w678, some w2970, some w4335, some w297, some w27680, some w16, some w92, none, none,
  none, none, some w1320, some w22, none, some w503, none, some w1746, none, none, none, none,
  none, some w1479, some w532, some w8539, some w896, some w29223, none, none, none, none, none, none,
  some w1502, some w23, none, some w9379, none, none, none, none, none, none, none, some w1467,
  some w35, some w29222, none, none, none, none, none, none, none, none, some w1505, some w29183,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1296, none, some w4129, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w9173
]
private def group13_pathWords15 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434991899425, 0, 580985135905, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 434991899410, 0, 580985135890,
  0, 700507972930, 0, 0, 0, 0, 0, 0, 0,
  581519415715, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 700643309140, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 700386347365, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 700643308630, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700643169400, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13494548625, 18630613553, 22672941857, 27186993713, 31229322017, 36311570993,
  40926265905, 45507564577, 0, 0, 13313205570, 18630611250, 22672941842, 27186991410, 31229322002,
  36311568690, 0, 0, 0, 0, 0, 18630611235, 23245308435, 27186991395,
  32369885715, 36311568675, 40926265875, 45507564579, 0, 0, 0, 0, 23211873060,
  27793174820, 0, 36349554980, 0, 43781748308, 0, 0, 0, 0,
  0, 27792585285, 31837065797, 36348965445, 41390589797, 43790198597, 0, 0, 0,
  0, 0, 0, 32364504150, 36946650198, 0, 43781747798, 0, 0,
  0, 0, 0, 0, 0, 36795729255, 41390589287, 43790198087, 0,
  0, 0, 0, 0, 0, 0, 0, 38975854200, 43781608568,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2271847201, 0, 2841985585, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2836604024
]⟩

private def group13_seed15 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910417605143, group13_pathWords15, 3, [0, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group13_pathWords15.checked 17910417605143 = true from checked_of_cells (cells := group13_pathCells15) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells16 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1604, none, some w2308, some w1328, none, some w11, none, none,
  none, some w2, none, none, none, none, none, some w1103, none, none, none, some w3699,
  none, none, none, some w874, none, some w0, none, none, none, none, some w7, none,
  some w1607, none, some w62, some w3735, none, none, none, none, none, some w4, none, some w68,
  none, some w32510, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w4656, none, none,
  none, none, none, none, none, none, some w8, some w794, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1739, some w9204, some w14, some w483, some w1297, some w5823,
  some w79, some w41, none, none, some w1268, some w683, some w15, none, none, none, none, none,
  none, none, none, some w678, some w26377, none, some w297, none, some w16, some w92, none, none,
  none, none, some w1320, some w22, some w27296, some w503, some w6487, some w29185, none, none, none, none,
  none, some w1479, some w532, some w8539, some w282, some w6964, none, none, none, none, none, none,
  some w1502, some w23, none, some w7972, none, none, none, none, none, none, none, some w1467,
  some w35, some w1347, none, none, none, none, none, none, none, none, some w1505, some w29182,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w2142, some w1296, none, some w4129, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w7267, none, some w351, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group13_pathWords16 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361456114225, 0, 516005730865, 581519424145, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 700507972930, 0, 0, 0, 298089322915, 0, 0, 0,
  581519415715, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  515953563220, 0, 662249698900, 726170891860, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 700505883205, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700507637095, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726170621560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13494548625, 17858730545, 23211909921, 27181750833, 32369885745, 34969393713,
  40926265905, 45507564577, 0, 0, 13313205570, 18630611250, 23211909906, 0, 0,
  0, 0, 0, 0, 0, 0, 18630611235, 22591006995, 0,
  32369885715, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211873060,
  27793174820, 32249058900, 36349554980, 38976124500, 43781617700, 0, 0, 0, 0,
  0, 27792585285, 31837065797, 36348965445, 41390606181, 45385680741, 0, 0, 0,
  0, 0, 0, 32364504150, 36946650198, 0, 43781727318, 0, 0,
  0, 0, 0, 0, 0, 36795729255, 41390589287, 45385663847, 0,
  0, 0, 0, 0, 0, 0, 0, 38975854200, 43781608488,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2023117857,
  2271847201, 0, 2841985585, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2299676007, 0, 2735883623,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group13_seed16 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910421537303, group13_pathWords16, 3, [0, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group13_pathWords16.checked 17910421537303 = true from checked_of_cells (cells := group13_pathCells16) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells17 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w646, some w1328, some w38, some w11, none, none,
  none, some w2, none, none, none, none, none, some w3010, none, none, none, none,
  none, none, none, some w874, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w3203, none, none, none, none, none, some w4, none, some w68,
  none, some w194, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w794, none, none, none, none,
  none, none, none, none, none, some w2133, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1739, some w139, some w14, none, some w1297, some w2809,
  some w79, some w283, none, none, some w1268, some w683, some w15, none, some w27302, none, some w4361, none,
  none, none, none, some w678, some w26370, none, some w297, none, some w16, some w92, none, none,
  none, none, some w1320, some w22, some w18466, some w503, some w5277, some w2902, none, none, none, none,
  none, some w1479, some w2497, some w8539, some w2503, some w3860, none, none, none, none, none, none,
  some w1502, some w23, none, some w192, none, none, none, none, none, none, none, some w1467,
  some w170, some w1347, none, none, none, none, none, none, none, none, some w1505, some w2257,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1296, some w193, some w3518, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w8424, some w7296, none, none, none, none, none, none, none, none,
  none, some w2530
]
private def group13_pathWords17 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 516379005985, 581519424145, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 726177113410, 0, 0, 0, 0, 0, 0, 0,
  581519415715, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 726155163220, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 727586116165, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726170621560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 702351229465,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13494548625, 18630613553, 23211909921, 0, 32369885745, 35342668833,
  40926265905, 43896951841, 0, 0, 13313205570, 18630611250, 23211909906, 0, 32264250690,
  0, 38982346050, 0, 0, 0, 0, 18630611235, 22583797635, 0,
  32369885715, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211873060,
  27793174820, 32264787540, 36349554980, 38960395860, 45474132260, 0, 0, 0, 0,
  0, 27792585285, 31834968645, 36348965445, 40391348805, 45474132549, 0, 0, 0,
  0, 0, 0, 32364504150, 36946650198, 0, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36795729255, 40853718375, 45385663847, 0,
  0, 0, 0, 0, 0, 0, 0, 38975854200, 45471768888,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2271847201, 2557891617, 2842133281, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2522095928,
  2841985592, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735883625
]⟩

private def group13_seed17 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910425731607, group13_pathWords17, 3, [0, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group13_pathWords17.checked 17910425731607 = true from checked_of_cells (cells := group13_pathCells17) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells18 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w100, none, some w990, none, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w67, none, none, none, none, none, some w4, none, some w68,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w448, some w902, some w4355,
  some w80, some w141, none, none, some w17, some w121, some w15, some w373, some w917, some w2756, some w85, some w142,
  none, none, none, none, none, none, some w297, none, some w16, some w92, none, none,
  none, none, some w156, some w22, some w1792, some w503, some w162, some w365, none, none, none, none,
  none, some w191, some w532, some w2337, none, none, none, none, none, none, none, none,
  some w222, some w23, none, none, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, some w2798, none, some w955,
  none, none, none, none, none, some w1537, none, none, none, some w2109, none, none,
  none, none, none, some w4322, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2590
]
private def group13_pathWords18 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 444690813985, 0, 581592896545, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27793175585, 32369885985, 36349555745,
  40926266145, 45507564321, 0, 0, 15729124674, 18630611730, 23211909906, 27793175874, 32369885970,
  36349556034, 40926266130, 45507564306, 0, 0, 0, 0, 0, 0,
  32369885715, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 32369881380, 36349554980, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27792708165, 31837065797, 36349088325, 0, 0, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609655345, 0, 1164550945, 0, 0, 0,
  0, 0, 2841985825, 0, 0, 0, 1164550930, 0, 0,
  0, 0, 0, 2841985810, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2841981220
]⟩

private def group13_seed18 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17911222649655, group13_pathWords18, 3, [0, 1, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group13_pathWords18.checked 17911222649655 = true from checked_of_cells (cells := group13_pathCells18) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells19 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, none, some w990, none, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  none, some w1039, none, some w67, none, none, none, none, none, some w4, none, some w68,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w1464, some w4343, some w12994,
  some w79, some w141, none, none, some w17, some w121, some w15, some w373, none, some w2756, none, some w142,
  none, none, none, some w522, none, none, some w297, none, some w16, some w176, none, none,
  none, none, some w156, some w22, some w1792, some w503, some w162, some w365, none, none, none, none,
  none, some w146, some w532, some w1819, none, none, none, none, none, none, none, none,
  some w159, some w23, none, none, none, none, none, none, none, none, none, some w200,
  some w35, some w187, none, none, none, none, none, none, none, none, some w234, some w1368,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w955,
  none, none, none, some w1296, none, some w5788, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1476, none, some w2590,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1581
]
private def group13_pathWords19 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 0, 581592896545, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 581592879700, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27792725025, 31837082657, 36349105185,
  40926265905, 45507564321, 0, 0, 15729124674, 18630611730, 23211909906, 27793175874, 0,
  36349556034, 0, 45507564306, 0, 0, 0, 17807411619, 0, 0,
  32369885715, 0, 40926265875, 45507564051, 0, 0, 0, 0, 23211880740,
  27793174820, 32369881380, 36349554980, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793174821, 31837065797, 36349554981, 0, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 45417125496,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164550945, 0, 0, 0,
  2271847201, 0, 2744538145, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271555876, 0, 2841981220, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2735887992
]⟩

private def group13_seed19 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17911222649751, group13_pathWords19, 3, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group13_pathWords19.checked 17911222649751 = true from checked_of_cells (cells := group13_pathCells19) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells20 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w59, none, none, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  none, some w1039, none, some w801, none, none, none, none, none, some w4, none, some w68,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, none, some w1313, some w188,
  some w79, some w41, none, none, some w17, some w121, some w15, none, some w254, none, none, some w456,
  none, none, none, some w522, none, none, some w297, none, some w16, some w176, none, none,
  none, none, some w156, some w22, some w1541, some w503, some w2214, some w165, none, none, none, none,
  none, some w146, some w2078, some w1819, some w160, some w897, none, none, none, none, none, none,
  some w159, some w23, none, none, none, none, none, none, none, none, none, some w200,
  some w35, some w187, none, none, none, none, none, none, none, none, some w234, some w1368,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w2586, none, none, some w8414, none, some w1051,
  none, none, none, none, none, none, none, some w17521, none, some w4326, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1581
]
private def group13_pathWords20 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 517983327265, 0, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 581592879700, 0, 728120889940, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 0, 32366810145, 36946990113,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 0, 32373957954,
  0, 0, 43914847554, 0, 0, 0, 17807411619, 0, 0,
  32369885715, 0, 40926265875, 45507564051, 0, 0, 0, 0, 23211880740,
  27793174820, 32373957924, 36349554980, 40926122580, 45507555620, 0, 0, 0, 0,
  0, 27793174821, 32369742405, 36349554981, 40926122565, 45507555621, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 45417125496,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1452945700, 0, 0, 2271818020, 0, 2844222244, 0, 0, 0,
  0, 0, 0, 0, 2271818021, 0, 2844222245, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2735887992
]⟩

private def group13_seed20 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17911222653591, group13_pathWords20, 3, [3, 4, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group13_pathWords20.checked 17911222653591 = true from checked_of_cells (cells := group13_pathCells20) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells21 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, some w59, some w990, none, some w542, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w67, none, none, none, none, none, some w4, none, some w68,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w1464, some w15116, some w12994,
  some w1448, some w141, none, none, some w17, some w121, some w15, some w373, some w254, some w2756, none, some w142,
  none, none, none, none, none, none, some w297, none, some w16, some w92, none, none,
  none, none, some w156, some w22, some w1792, some w503, some w162, some w165, none, none, none, none,
  none, some w191, some w2078, some w2337, some w160, some w475, none, none, none, none, none, none,
  some w222, some w23, none, none, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w4313, some w1296, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2244, none, some w351, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group13_pathWords21 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 517983327265, 581592896545, 0,
  728120906785, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27792725025, 32369759265, 36349105185,
  40926139425, 45507564321, 0, 0, 15729124674, 18630611730, 23211909906, 27793175874, 32373957954,
  36349556034, 0, 45507564306, 0, 0, 0, 0, 0, 0,
  32369885715, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 32369881380, 36349554980, 40926261540, 45507555620, 0, 0, 0, 0,
  0, 27792708165, 32369742405, 36349088325, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2023117601,
  2271847201, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2301773159, 0, 2735883623,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group13_seed21 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17911222653719, group13_pathWords21, 3, [0, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group13_pathWords21.checked 17911222653719 = true from checked_of_cells (cells := group13_pathCells21) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells22 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, some w59, none, none, some w117, none, none,
  none, some w2, some w136, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w211, some w68,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w1319, none, some w1313, some w188,
  some w79, some w41, none, none, some w17, some w121, some w1412, none, some w254, none, none, some w456,
  none, none, none, none, none, none, some w297, none, some w16, some w445, none, none,
  none, none, some w156, some w22, none, some w503, none, some w165, none, none, none, none,
  none, some w191, some w2078, some w2337, some w160, some w475, none, none, none, none, none, none,
  some w321, some w23, none, none, none, none, none, none, none, none, none, some w376,
  some w35, some w187, none, none, none, none, none, none, none, none, some w509, some w1795,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w1106, none, some w2142, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w12542, none, none, some w6429, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w3965
]
private def group13_pathWords22 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 517983327265, 0, 0,
  702637560865, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 581592879685, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 22657143585, 0, 32366810145, 36946990113,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 22657143570, 0, 32373957954,
  0, 0, 43914847554, 0, 0, 0, 0, 0, 0,
  32369885715, 0, 40926265875, 45507559955, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 36349554980, 0, 45507555620, 0, 0, 0, 0,
  0, 27792708165, 32369742405, 36349088325, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 45417121400,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450742561, 0, 2023117857,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 1989349957, 0, 0, 2841842245, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2838570087
]⟩

private def group13_seed22 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17911222661655, group13_pathWords22, 3, [0, 4, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group13_pathWords22.checked 17911222661655 = true from checked_of_cells (cells := group13_pathCells22) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells23 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w84, none, some w666, none, some w13, none, none,
  none, some w2, none, some w83, none, some w665, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, some w68,
  none, some w1544, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w8481, some w1216, some w902, some w10206,
  some w80, some w41, none, none, some w17, some w121, some w8480, some w1232, some w917, some w10205, some w85, some w204,
  none, none, none, none, some w2970, none, some w297, none, some w16, some w92, none, none,
  none, none, some w156, some w22, none, some w503, none, none, none, none, none, none,
  none, some w191, some w532, some w2337, some w896, some w5869, none, none, none, none, none, none,
  some w222, some w23, none, some w7968, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w17302, none, none, some w250, none, some w1537, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w631, none, some w4758, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2435
]
private def group13_pathWords23 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 434991899425, 0, 580985135905, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 434991899410, 0, 580985135890,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 700386347365, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23245308705, 27186991905, 32369885985, 36311569185,
  40926266145, 45507564577, 0, 0, 15729124674, 18630611730, 23245308690, 27186991890, 32369885970,
  36311569170, 40926266130, 45507564594, 0, 0, 0, 0, 23245308435, 0,
  32369885715, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 36349554980, 0, 0, 0, 0, 0, 0,
  0, 27792708165, 31837065797, 36349088325, 41390589797, 45417121637, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 0, 43774146710, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1417057057, 0, 0,
  2271560481, 0, 2841985825, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309165637, 0, 2735884133, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2838570104
]⟩

private def group13_seed23 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17911222911543, group13_pathWords23, 3, [0, 4, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group13_pathWords23.checked 17911222911543 = true from checked_of_cells (cells := group13_pathCells23) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells24 : List (Option (WordWitness 10)) := [
  none, some w658, some w1, some w3, some w1207, some w84, none, some w666, none, some w117, none, none,
  none, some w2, none, some w83, none, some w665, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, none, none, none, none, none, none, none, none, some w4, none, some w68,
  none, some w4433, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w186, none, some w157, none, none,
  none, none, none, none, none, none, some w429, some w2621, none, none, none, none,
  none, none, none, none, none, some w530, none, none, none, none, none, none,
  none, none, none, none, none, some w6882, some w150, some w116, some w3526, some w1216, some w3157, some w10206,
  some w79, some w41, none, none, some w17, some w121, some w3525, some w1232, some w3156, some w10205, none, some w456,
  none, none, none, none, some w2970, none, some w297, none, some w16, some w92, none, none,
  none, none, some w156, some w22, some w1481, some w503, none, some w29128, none, none, none, none,
  none, some w191, some w532, some w2337, some w3679, some w2989, none, none, none, none, none, none,
  some w222, some w23, none, some w7968, none, none, none, none, none, none, none, some w6480,
  some w2024, some w7426, none, none, none, none, none, none, none, none, some w7386, some w1769,
  none, none, none, none, none, none, none, none, none, some w2300, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w17302, none, none, some w1296, none, some w5788, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w631, none, some w1896, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2435
]
private def group13_pathWords24 : PathTable 10 := ⟨#[
  0, 164625947185, 251665994785, 298089816865, 369979071025, 434991899425, 0, 580985135905, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 434991899410, 0, 580985135890,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 700388575045, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146411335, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249559160, 726674068600, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700388296585,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10289121585, 15442793505, 18630611745, 22672941857, 27186991905, 31229322017, 36311569185,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 22672941842, 27186991890, 31229322002,
  36311569170, 0, 43914847554, 0, 0, 0, 0, 23245308435, 0,
  32369885715, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 32366470740, 36349554980, 0, 43774285940, 0, 0, 0, 0,
  0, 27792708165, 31837065797, 36349088325, 41390597957, 43914846789, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 0, 43774146710, 0, 0,
  0, 0, 0, 0, 0, 36827194695, 41390597447, 45417129287, 0,
  0, 0, 0, 0, 0, 0, 0, 39479301240, 43774268536,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43795171209, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1417057057, 0, 0,
  2271847201, 0, 2744538145, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309165637, 0, 2844222021, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2838570104
]⟩

private def group13_seed24 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17911222913559, group13_pathWords24, 3, [0, 4, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 32
  validPaths := (show group13_pathWords24.checked 17911222913559 = true from checked_of_cells (cells := group13_pathCells24) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells25 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w915, some w84, some w59, some w666, none, some w208, none, none,
  none, some w2, none, some w83, none, some w665, none, some w207, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, some w68,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14963, some w1216, some w3157, some w10206,
  some w1646, some w41, none, none, some w17, some w121, some w14962, some w1232, some w3156, some w10205, some w1621, some w3692,
  none, none, none, none, some w2970, none, some w297, none, some w16, some w92, none, none,
  none, none, some w156, some w22, none, some w503, none, some w165, none, none, none, none,
  none, some w191, some w2078, some w2337, some w160, some w475, none, none, none, none, none, none,
  some w222, some w23, none, some w1923, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w19261,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w23967, some w4751, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w17559, none, some w17910, none, none, none, none, none, none,
  none, none, none, some w2435
]
private def group13_pathWords25 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 370350257185, 434991899425, 517983327265, 580985135905, 0,
  728118944545, 0, 0, 0, 298089816850, 0, 434991899410, 0, 580985135890,
  0, 728118944530, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 22675022625, 27186991905, 31229322017, 36311569185,
  40924177185, 45507564577, 0, 0, 15729124674, 18630611730, 22675022610, 27186991890, 31229322002,
  36311569170, 40924177170, 45507434034, 0, 0, 0, 0, 23245308435, 0,
  32369885715, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 36349554980, 0, 45507555620, 0, 0, 0, 0,
  0, 27792708165, 32369742405, 36349088325, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 0, 45507420470, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 45469475960,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1951830817,
  2269471521, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2304971335, 0, 2841842247,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2838570104
]⟩

private def group13_seed25 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17911222915607, group13_pathWords25, 3, [0, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 36
  validPaths := (show group13_pathWords25.checked 17911222915607 = true from checked_of_cells (cells := group13_pathCells25) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells26 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, some w11692, none, some w443, some w3011, none, none,
  some w26, some w2, some w11637, none, some w624, none, some w527, some w579, none, none, none, none,
  some w11636, none, some w11691, none, none, some w56, none, none, none, none, some w27, none,
  some w1607, none, some w62, some w659, none, none, none, none, none, some w31, none, some w846,
  none, some w32618, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w3009, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w1309, some w130, some w116, some w14, none, some w27297, some w12966,
  some w3672, some w1204, none, none, some w613, some w121, some w15, some w1224, some w1846, none, some w124, some w88,
  none, none, none, some w14896, some w26357, some w755, some w1817, some w12965, some w123, some w93, none, none,
  none, none, some w656, some w82, some w15092, some w1272, some w1345, some w29387, none, none, none, none,
  none, some w773, some w1402, some w11417, some w15277, some w13237, none, none, none, none, none, none,
  some w832, some w90, none, some w5043, none, none, none, none, none, none, none, some w870,
  some w113, some w795, none, none, none, none, none, none, none, none, some w972, some w29384,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w24610, some w25633,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w5786
]
private def group13_pathWords26 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 515994379585, 0, 662272697665,
  726697207105, 0, 0, 251665994770, 298089816850, 361107122050, 0, 508216715650, 0,
  662251595650, 702637560850, 0, 0, 0, 0, 361088117155, 0, 515954272675,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  515953563220, 0, 662249698900, 726674208340, 0, 0, 0, 0, 0,
  444690800965, 0, 581592883525, 0, 702604124485, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 702631986535, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9555109185, 15729124673, 18630611745, 23211909921, 0, 32249570625, 34958042433,
  39502439745, 43797407041, 0, 0, 15442793490, 18630611730, 23211909906, 27180378498, 32369885490,
  0, 40926265650, 45507564562, 0, 0, 0, 17490733475, 22568007315, 27180304803,
  32369885475, 34917935523, 40926265635, 45507564563, 0, 0, 0, 0, 23211880980,
  27793175060, 32247092820, 36349555220, 39479440980, 43912757780, 0, 0, 0, 0,
  0, 27792712005, 31837069637, 36349092165, 40391291205, 45474128197, 0, 0, 0,
  0, 0, 0, 32366531670, 36946711638, 0, 43914499158, 0, 0,
  0, 0, 0, 0, 0, 36828169575, 41391572327, 45418104167, 0,
  0, 0, 0, 0, 0, 0, 0, 39494899320, 43912610088,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2524455700, 2842133012, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736866665
]⟩

private def group13_seed26 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17911226843663, group13_pathWords26, 3, [3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group13_pathWords26.checked 17911226843663 = true from checked_of_cells (cells := group13_pathCells26) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells27 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w646, none, some w38, some w847, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  none, some w1039, none, some w6229, none, none, none, none, none, some w4, none, some w68,
  none, some w194, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, none, some w12926, some w2809,
  some w1298, some w283, none, none, some w17, some w121, some w15, none, some w4152, none, some w267, some w1852,
  none, none, none, some w522, none, none, some w297, none, some w16, some w176, none, none,
  none, none, some w156, some w22, some w12928, some w503, some w1555, some w2902, none, none, none, none,
  none, some w146, some w2497, some w1819, some w2503, some w9400, none, none, none, none, none, none,
  some w159, some w23, none, some w192, none, none, none, none, none, none, none, some w200,
  some w170, some w1184, none, none, none, none, none, none, none, none, some w234, some w2257,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1990, none, none, some w8414, none, some w9180,
  none, none, none, none, none, none, none, some w17521, none, some w25634, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w25612
]
private def group13_pathWords27 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 516379005985, 0, 662372242465,
  726796751905, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 581592879700, 0, 727586116180, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 727586116165, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 0, 32272438305, 35342668833,
  39601984545, 43896951841, 0, 0, 15729124674, 18630611730, 23211909906, 0, 32273687874,
  0, 41398265154, 45424796994, 0, 0, 0, 17807411619, 0, 0,
  32369885715, 0, 40926265875, 45507564051, 0, 0, 0, 0, 23211880740,
  27793174820, 32273687844, 36349554980, 41398265124, 45474132260, 0, 0, 0, 0,
  0, 27793174821, 31834968645, 36349554981, 40391348805, 45474132261, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 0, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 40853718375, 45503030631, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 45471768888,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450717476, 0, 0, 2271818020, 0, 2842133284, 0, 0, 0,
  0, 0, 0, 0, 2271818021, 0, 2842133285, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2841977144
]⟩

private def group13_seed27 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17911231038103, group13_pathWords27, 3, [3, 4, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group13_pathWords27.checked 17911231038103 = true from checked_of_cells (cells := group13_pathCells27) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells28 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, some w646, some w990, some w38, some w3889, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w67, none, none, none, none, none, some w4, none, some w68,
  none, some w194, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w1464, some w11364, some w12994,
  some w10262, some w141, none, none, some w17, some w121, some w15, some w373, some w4152, some w2756, some w267, some w142,
  none, none, none, none, none, none, some w297, none, some w16, some w92, none, none,
  none, none, some w156, some w22, some w1792, some w503, some w162, some w2902, none, none, none, none,
  none, some w191, some w2497, some w2337, some w2503, some w3860, none, none, none, none, none, none,
  some w222, some w23, none, some w192, none, none, none, none, none, none, none, some w272,
  some w170, some w187, none, none, none, none, none, none, none, none, some w347, some w2257,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1296, some w772, some w3518, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w8424, some w7296, none, none, none, none, none, none, none, none,
  none, some w2530
]
private def group13_pathWords28 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 516379005985, 581592896545, 662372242465,
  727586133025, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 727586116165, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27792725025, 31834985505, 36349105185,
  40391365665, 45507564321, 0, 0, 15729124674, 18630611730, 23211909906, 27793175874, 32273687874,
  36349556034, 41398265154, 45507564306, 0, 0, 0, 0, 0, 0,
  32369885715, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 32369881380, 36349554980, 40926261540, 45474132260, 0, 0, 0, 0,
  0, 27792708165, 31834968645, 36349088325, 40391348805, 45474132549, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 0, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 40853718375, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 45471768888,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2271847201, 2557891361, 2842133281, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2522095928,
  2841985592, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735883625
]⟩

private def group13_seed28 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17911231038231, group13_pathWords28, 3, [0, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 36
  validPaths := (show group13_pathWords28.checked 17911231038231 = true from checked_of_cells (cells := group13_pathCells28) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells29 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, some w646, none, some w38, some w847, none, none,
  none, some w2, some w136, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w211, some w68,
  none, some w194, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w1319, none, some w12926, some w2809,
  some w1298, some w283, none, none, some w17, some w121, some w1412, none, some w4152, none, some w267, some w1852,
  none, none, none, none, none, none, some w297, none, some w16, some w445, none, none,
  none, none, some w156, some w22, none, some w503, none, some w2902, none, none, none, none,
  none, some w191, some w2497, some w2337, some w2503, some w3860, none, none, none, none, none, none,
  some w321, some w23, none, some w192, none, none, none, none, none, none, none, some w376,
  some w170, some w2000, none, none, none, none, none, none, none, none, some w509, some w2257,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w12542, some w631, none, some w1194, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w10017, none, some w3965, none, none, none, none, none, none,
  none, none, none, some w25604
]
private def group13_pathWords29 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 516379005985, 0, 662372242465,
  726796751905, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 581592879685, 0, 727586116165, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 22657143585, 0, 32272438305, 35342668833,
  39601984545, 43896951841, 0, 0, 15729124674, 18630611730, 22657143570, 0, 32273687874,
  0, 41398265154, 45424796994, 0, 0, 0, 0, 0, 0,
  32369885715, 0, 40926265875, 45507559955, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 36349554980, 0, 45474132260, 0, 0, 0, 0,
  0, 27792708165, 31834968645, 36349088325, 40391348805, 45474132549, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 0, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 40853718375, 45503030375, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 45471768888,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 1989349957, 2309165637, 0, 2843939397, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2301699175, 0, 2838570087,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2841911608
]⟩

private def group13_seed29 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17911231046167, group13_pathWords29, 3, [4, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group13_pathWords29.checked 17911231046167 = true from checked_of_cells (cells := group13_pathCells29) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells30 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1825, some w84, some w646, some w666, some w38, some w1936, none, none,
  none, some w2, none, some w83, none, some w665, none, some w1935, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, some w68,
  none, some w194, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w12812, some w1216, some w12896, some w10206,
  some w13081, some w283, none, none, some w17, some w121, some w12811, some w1232, some w12895, some w10205, some w13080, some w19267,
  none, none, none, none, some w2970, none, some w297, none, some w16, some w92, none, none,
  none, none, some w156, some w22, none, some w503, none, some w2902, none, none, none, none,
  none, some w191, some w2497, some w2337, some w2503, some w3860, none, none, none, none, none, none,
  some w222, some w23, none, some w192, none, none, none, none, none, none, none, some w272,
  some w170, some w187, none, none, none, none, none, none, none, none, some w347, some w2257,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1296, some w193, some w3518, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w8424, some w7296, none, none, none, none, none, none, none, none,
  none, some w2530
]
private def group13_pathWords30 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371954578465, 434991899425, 516379005985, 580985135905, 662372242465,
  727548658465, 0, 0, 0, 298089816850, 0, 434991899410, 0, 580985135890,
  0, 727548658450, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 727586116165, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 22672933665, 27186991905, 31229313825, 36311569185,
  40353891105, 43896951841, 0, 0, 15729124674, 18630611730, 22672933650, 27186991890, 31229313810,
  36311569170, 40353891090, 45471791154, 0, 0, 0, 0, 23245308435, 0,
  32369885715, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 36349554980, 0, 45474132260, 0, 0, 0, 0,
  0, 27792708165, 31834968645, 36349088325, 40391348805, 45474132549, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 0, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 40853718375, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 45471768888,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2271847201, 2557891617, 2842133281, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2522095928,
  2841985592, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735883625
]⟩

private def group13_seed30 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17911231300119, group13_pathWords30, 3, [0, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 36
  validPaths := (show group13_pathWords30.checked 17911231300119 = true from checked_of_cells (cells := group13_pathCells30) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells31 : List (Option (WordWitness 10)) := [
  none, some w796, some w1, some w469, some w133, none, some w5891, none, none, some w117, none, none,
  none, some w468, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w287, none,
  some w288, none, some w757, some w7506, none, none, none, none, none, some w4, none, some w68,
  none, none, none, none, none, none, none, none, some w5, none, some w129, some w1094,
  none, none, none, none, none, none, none, some w6, none, some w810, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w528, none, none, none, none, none, none,
  none, none, none, none, none, some w14861, some w150, some w11278, some w2385, some w5803, some w2974, some w11397,
  some w79, some w41, none, none, some w17, some w11277, some w2384, none, some w2973, none, none, some w456,
  none, none, none, none, some w319, none, some w297, none, some w16, some w92, none, none,
  none, none, some w14984, some w406, some w15099, some w3838, some w7935, some w6511, none, none, none, none,
  none, some w191, some w532, some w2337, some w4610, some w2989, none, none, none, none, none, none,
  some w222, some w23, some w2894, some w1069, none, none, none, none, none, none, none, some w272,
  some w35, some w13194, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w6174, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w955,
  none, none, some w14592, none, none, some w5788, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w2428, none, none, some w14781,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w11231
]
private def group13_pathWords31 : PathTable 10 := ⟨#[
  0, 156102990385, 251665994785, 298624590625, 361422690865, 0, 516807891505, 0, 0,
  702637560865, 0, 0, 0, 298624590610, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 379946938660, 0,
  516849021220, 0, 662249568340, 726674077780, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 726673938550, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386216295, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386215785,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9756436785, 15442793505, 18664035105, 23746683681, 26379590193, 32303063841, 35771554353,
  40926265905, 45507564577, 0, 0, 15729124674, 18664035090, 23746683666, 0, 32303063826,
  0, 0, 43914847554, 0, 0, 0, 0, 22588918179, 0,
  32369885715, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23746654500,
  27256303908, 32303034660, 35812684068, 39479310420, 43774277716, 0, 0, 0, 0,
  0, 27792708165, 31837065797, 36349088325, 41390598021, 43914846789, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 39479171190, 43774138486, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 43914707559, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793090409, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164550945, 0, 0, 2018939681,
  0, 0, 2744538145, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1989816612, 0, 0, 2744669732, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2844082791
]⟩

private def group13_seed31 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17911256205847, group13_pathWords31, 3, [0, 3, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 32
  validPaths := (show group13_pathWords31.checked 17911256205847 = true from checked_of_cells (cells := group13_pathCells31) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells32 : List (Option (WordWitness 10)) := [
  none, some w796, some w1, some w469, none, none, some w646, none, some w38, some w847, none, none,
  none, some w468, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w287, none,
  some w288, none, none, none, none, none, none, none, none, some w4, none, some w68,
  none, some w194, none, none, none, none, none, none, some w5, none, some w129, some w1094,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w528, none, none, none, none, none, none,
  none, none, none, none, none, some w14861, some w150, some w11278, some w2385, some w10161, some w2974, some w2809,
  some w1298, some w283, none, none, some w17, some w11277, some w2384, none, some w2973, none, some w267, some w1852,
  none, none, none, none, none, none, some w297, none, some w16, some w92, none, none,
  none, none, some w14984, some w406, some w15099, some w3838, none, some w11606, none, none, none, none,
  none, some w191, some w2497, some w2337, some w2503, some w3860, none, none, none, none, none, none,
  some w222, some w23, some w2894, some w192, none, none, none, none, none, none, none, some w272,
  some w170, some w187, none, none, none, none, none, none, none, none, some w347, some w2257,
  none, none, none, none, none, none, none, none, none, some w6174, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w193, some w11218, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2530
]
private def group13_pathWords32 : PathTable 10 := ⟨#[
  0, 156102990385, 251665994785, 298624590625, 0, 0, 516379005985, 0, 662372242465,
  726796751905, 0, 0, 0, 298624590610, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 379946938660, 0,
  516849021220, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 727586116165, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 726673938550, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386215785,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9756436785, 15442793505, 18664035105, 23746683681, 28357186593, 32303063841, 35342668833,
  39601984545, 43896951841, 0, 0, 15729124674, 18664035090, 23746683666, 0, 32303063826,
  0, 41398265154, 45424796994, 0, 0, 0, 0, 0, 0,
  32369885715, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23746654500,
  27256303908, 32303034660, 35812684068, 0, 45472035108, 0, 0, 0, 0,
  0, 27792708165, 31834968645, 36349088325, 40391348805, 45474132549, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 39479171190, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 40853718375, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 45471768888,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793090409, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2557891617, 2842002209, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735883625
]⟩

private def group13_seed32 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17911264592407, group13_pathWords32, 3, [0, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group13_pathWords32.checked 17911264592407 = true from checked_of_cells (cells := group13_pathCells32) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells33 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, none, none, none, none, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w2087, some w68,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, some w1594, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w448, some w902, some w4355,
  some w80, some w1334, none, none, some w17, some w121, some w15, none, some w917, none, some w85, some w1358,
  none, none, none, none, none, none, some w297, none, some w16, some w392, none, none,
  none, none, some w156, some w22, some w3665, some w503, none, none, none, none, none, none,
  none, some w191, some w11370, some w2337, none, none, none, none, none, none, none, none,
  some w222, some w23, none, none, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w348, some w1648,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2244, some w2205, some w351, none, none, none, none, none, none,
  none, none, some w6065, some w2245, none, none, none, none, none, none, none, none,
  none, some w2530
]
private def group13_pathWords33 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 0, 0, 0, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517168370245, 581592879685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 726673938055, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27793175585, 32369885985, 36349555745,
  40926266145, 45506446113, 0, 0, 15729124674, 18630611730, 23211909906, 0, 32369885970,
  0, 40926266130, 45506446098, 0, 0, 0, 0, 0, 0,
  32369885715, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23211880740,
  27793174820, 32323023140, 36349554980, 0, 0, 0, 0, 0, 0,
  0, 27792708165, 32322556485, 36349088325, 0, 0, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 0, 0, 0, 0,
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
  0, 0, 0, 0, 0, 0, 2301773159, 2467448167, 2735883623,
  0, 0, 0, 0, 0, 0, 0, 0, 2467448168,
  2735883624, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735883625
]⟩

private def group13_seed33 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17911289758263, group13_pathWords33, 3, [6, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 16
  validPaths := (show group13_pathWords33.checked 17911289758263 = true from checked_of_cells (cells := group13_pathCells33) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells34 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w59, none, none, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w2087, some w68,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, some w1594, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, none, some w1313, some w188,
  some w79, some w41, none, none, some w17, some w121, some w15, none, some w254, none, none, some w456,
  none, none, none, none, none, none, some w297, none, some w16, some w392, none, none,
  none, none, some w156, some w22, some w3665, some w503, none, some w165, none, none, none, none,
  none, some w191, some w2078, some w2337, some w160, some w2084, none, none, none, none, none, none,
  some w222, some w23, none, none, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w348, some w1648,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w3377, some w2429, none, some w6429, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2244, none, some w351, none, none, none, none, none, none,
  none, none, none, some w2245
]
private def group13_pathWords34 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 517983327265, 0, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517168370245, 581592879685, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 726673938055, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 0, 32366810145, 36946990113,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 0, 32373957954,
  0, 0, 43914847554, 0, 0, 0, 0, 0, 0,
  32369885715, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23211880740,
  27793174820, 32323023140, 36349554980, 0, 45507555620, 0, 0, 0, 0,
  0, 27792708165, 32369742405, 36349088325, 40926122565, 45506302533, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 45417121128,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2019758661, 2271416901, 0, 2841842245, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2301773159, 0, 2735883623,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2735883624
]⟩

private def group13_seed34 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17911289762327, group13_pathWords34, 3, [4, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group13_pathWords34.checked 17911289762327 = true from checked_of_cells (cells := group13_pathCells34) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells35 : List (Option (WordWitness 10)) := [
  none, some w796, some w1, some w469, none, none, none, none, none, some w117, none, none,
  none, some w468, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w287, none,
  some w288, none, none, none, none, none, none, none, none, some w4, some w2087, some w68,
  none, none, none, none, none, none, none, none, some w5, none, some w129, some w1094,
  none, none, none, none, none, none, none, some w6, some w2267, some w8754, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w528, none, none, none, none, none, none,
  none, none, none, none, none, some w14861, some w150, some w11278, some w2385, none, some w2974, none,
  some w79, some w41, none, none, some w17, some w11277, some w2384, none, some w2973, none, none, some w456,
  none, none, none, none, none, none, some w297, none, some w16, some w392, none, none,
  none, none, some w14984, some w406, some w15099, some w3838, none, none, none, none, none, none,
  none, some w191, some w11370, some w2337, none, none, none, none, none, none, none, none,
  some w222, some w23, some w2894, some w1069, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w348, some w1648,
  none, none, none, none, none, none, none, none, none, some w6174, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2244, some w2205, some w351, none, none, none, none, none, none,
  none, none, some w3811, some w5508, none, none, none, none, none, none, none, none,
  none, some w2530
]
private def group13_pathWords35 : PathTable 10 := ⟨#[
  0, 156102990385, 251665994785, 298624590625, 0, 0, 0, 0, 0,
  702637560865, 0, 0, 0, 298624590610, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 379946938660, 0,
  516849021220, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517168370245, 581592879685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 726673938550, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249429095, 726673938535, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386215785,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9756436785, 15442793505, 18664035105, 23746683681, 0, 32303063841, 0,
  40926265905, 45507564577, 0, 0, 15729124674, 18664035090, 23746683666, 0, 32303063826,
  0, 0, 43914847554, 0, 0, 0, 0, 0, 0,
  32369885715, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23746654500,
  27256303908, 32303034660, 35812684068, 0, 0, 0, 0, 0, 0,
  0, 27792708165, 32322556485, 36349088325, 0, 0, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 39479171190, 43774138486, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 45417121128,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793090409, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2301773159, 2467448167, 2735883623,
  0, 0, 0, 0, 0, 0, 0, 0, 2586911832,
  2838570072, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735883625
]⟩

private def group13_seed35 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17911323312663, group13_pathWords35, 3, [6, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group13_pathWords35.checked 17911323312663 = true from checked_of_cells (cells := group13_pathCells35) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells36 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, none, some w148, none, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  none, some w1039, none, some w135, none, none, none, none, none, some w4, none, some w68,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, none, some w1297, some w2122,
  some w79, some w41, none, none, some w17, some w121, some w15, none, none, none, none, some w456,
  none, none, none, some w134, none, none, some w297, some w324, some w16, some w176, none, none,
  none, none, some w156, some w22, some w5543, some w503, none, some w2218, none, none, none, none,
  none, some w146, some w532, some w1819, none, some w588, none, none, none, none, none, none,
  some w159, some w23, none, none, none, none, none, none, none, none, none, some w200,
  some w35, some w187, none, none, none, none, none, none, none, none, some w234, some w1368,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w955,
  none, none, none, some w1296, none, some w5788, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w8414, none, some w1198,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1581
]
private def group13_pathWords36 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 0, 581519448625, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 581592879700, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 0, 32369885745, 36344965425,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 0, 0,
  0, 0, 43914847554, 0, 0, 0, 18630611475, 0, 0,
  32369885715, 36344965539, 40926265875, 45507564051, 0, 0, 0, 0, 23211880740,
  27793174820, 31837065812, 36349554980, 0, 43914847524, 0, 0, 0, 0,
  0, 27793174821, 31837065797, 36349554981, 0, 43774478181, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 45417125496,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164550945, 0, 0, 0,
  2271847201, 0, 2744538145, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271818020, 0, 2844222756, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2735887992
]⟩

private def group13_seed36 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17911759520407, group13_pathWords36, 3, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group13_pathWords36.checked 17911759520407 = true from checked_of_cells (cells := group13_pathCells36) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells37 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w59, some w148, none, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w135, none, none, none, none, none, some w4, none, some w68,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, none, some w1313, some w188,
  some w79, some w41, none, none, some w17, some w121, some w15, none, some w254, none, none, some w456,
  none, none, none, some w134, none, none, some w297, some w324, some w16, some w92, none, none,
  none, none, some w156, some w22, some w1643, some w503, none, some w165, none, none, none, none,
  none, some w191, some w2078, some w2337, some w160, some w475, none, none, none, none, none, none,
  some w222, some w23, none, none, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w2142, some w1296, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2244, none, some w351, none, none, none, none, none, none,
  none, none, none, some w2961
]
private def group13_pathWords37 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 517983327265, 581519448625, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 0, 32366810145, 36946990113,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 0, 32373957954,
  0, 0, 43914847554, 0, 0, 0, 18630611475, 0, 0,
  32369885715, 36344965539, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 32365426260, 36349554980, 0, 45507555620, 0, 0, 0, 0,
  0, 27792708165, 32369742405, 36349088325, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2023117857,
  2271847201, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2301773159, 0, 2735883623,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2837526136
]⟩

private def group13_seed37 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17911759524375, group13_pathWords37, 3, [0, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group13_pathWords37.checked 17911759524375 = true from checked_of_cells (cells := group13_pathCells37) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells38 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, none, some w148, none, some w117, none, none,
  none, some w2, some w136, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w135, none, none, none, none, none, some w4, some w211, some w68,
  none, some w1680, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w1319, none, some w1297, some w2122,
  some w79, some w41, none, none, some w17, some w121, some w1412, none, none, none, none, some w456,
  none, none, none, some w134, some w2330, none, some w297, some w324, some w16, some w445, none, none,
  none, none, some w156, some w22, none, some w503, none, some w474, none, none, none, none,
  none, some w191, some w532, some w2337, none, some w3069, none, none, none, none, none, none,
  some w321, some w23, none, none, none, none, none, none, none, none, none, some w376,
  some w35, some w187, none, none, none, none, none, none, none, none, some w509, some w1795,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w12542, some w631, none, some w3264, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w10017, none, some w3965, none, none, none, none, none, none,
  none, none, none, some w2589
]
private def group13_pathWords38 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 0, 581519448625, 0,
  702637560865, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 581592879685, 0, 700391650885, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 22657143585, 0, 32369885745, 36344965425,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 22657143570, 0, 0,
  0, 0, 43914847554, 0, 0, 0, 18630611475, 22657143315, 0,
  32369885715, 36344965539, 40926265875, 45507559955, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 36349554980, 0, 43798525524, 0, 0, 0, 0,
  0, 27792708165, 31837065797, 36349088325, 0, 43798525509, 0, 0, 0,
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
  0, 0, 0, 1989349957, 2309165637, 0, 2744677957, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2301699175, 0, 2838570087,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2735883896
]⟩

private def group13_seed38 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17911759528471, group13_pathWords38, 3, [4, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group13_pathWords38.checked 17911759528471 = true from checked_of_cells (cells := group13_pathCells38) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells39 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, none, some w845, none, some w15622, none, some w579, none, none, none, none,
  none, none, none, none, none, some w56, none, none, none, none, some w27, none,
  none, some w311, none, some w13453, none, none, none, none, none, some w31, none, some w846,
  none, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w1017, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w1309, some w130, some w116, some w14, none, none, none,
  none, some w2765, none, none, some w613, some w121, some w15, some w5249, some w1846, some w27646, some w124, some w88,
  none, none, none, some w14914, none, some w3655, some w1817, some w27647, some w123, some w93, none, none,
  none, none, some w656, some w82, some w18399, some w1272, some w928, some w4623, none, none, none, none,
  none, some w773, some w1402, some w11417, none, some w19090, none, none, none, none, none, none,
  some w832, some w90, none, some w11586, none, none, none, none, none, none, none, some w870,
  some w113, some w795, none, none, none, none, none, none, none, none, some w972, some w29385,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w2109, none, none,
  none, some w2243, none, some w9165, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w14639, none, some w10064,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w25618
]
private def group13_pathWords39 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 434890119730, 0, 580161804850,
  0, 702637560850, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 591147398740, 0, 700641220180, 0, 0, 0, 0, 0,
  444690800965, 0, 581592883525, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700637866375, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9555109185, 15729124673, 18630611745, 23211909921, 0, 0, 0,
  0, 43914847553, 0, 0, 15442793490, 18630611730, 23211909906, 27180632370, 32369885490,
  36260112690, 40926265650, 45507564562, 0, 0, 0, 18632700195, 0, 27180632483,
  32369885475, 36260112803, 40926265635, 45507564563, 0, 0, 0, 0, 23211880980,
  27793175060, 30370600532, 36349555220, 41391584852, 45418116692, 0, 0, 0, 0,
  0, 27792712005, 31837069637, 36349092165, 0, 43790076261, 0, 0, 0,
  0, 0, 0, 32366531670, 36946711638, 0, 43914826838, 0, 0,
  0, 0, 0, 0, 0, 36828169575, 41391572327, 45418104167, 0,
  0, 0, 0, 0, 0, 0, 0, 39494899320, 43912610168,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1164550930, 0, 0,
  0, 2271847186, 0, 2744538130, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271818260, 0, 2736879188, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2841985400
]⟩

private def group13_seed39 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17911222682127, group13_pathWords39, 3, [1, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group13_pathWords39.checked 17911222682127 = true from checked_of_cells (cells := group13_pathCells39) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells40 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w84, none, some w666, none, some w117, none, none,
  none, some w2, none, some w83, none, some w665, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w135, none, none, none, none, none, some w4, none, some w68,
  none, some w1544, none, none, none, none, none, none, some w5, none, none, some w1254,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, some w8082, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w3526, some w1216, some w3157, some w10206,
  some w79, some w41, none, none, some w17, some w121, some w3525, some w1232, some w3156, some w10205, none, some w456,
  none, none, none, some w134, some w2970, some w1311, some w297, some w8529, some w16, some w92, none, none,
  none, none, some w156, some w22, none, some w503, none, some w474, none, none, none, none,
  none, some w191, some w532, some w2337, some w896, some w11566, none, none, none, none, none, none,
  some w222, some w23, none, some w2082, none, none, none, none, none, none, none, some w272,
  some w35, some w10317, none, none, none, none, none, none, none, none, some w347, some w13183,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1296, none, some w5788, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2435
]
private def group13_pathWords40 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434991899425, 0, 580985135905, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 434991899410, 0, 580985135890,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 700386347365, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 700391650390, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700391511160, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 22672941857, 27186991905, 31229322017, 36311569185,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 22672941842, 27186991890, 31229322002,
  36311569170, 0, 43914847554, 0, 0, 0, 18630611475, 23245308435, 27186991635,
  32369885715, 36311568915, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 36349554980, 0, 43798525524, 0, 0, 0, 0,
  0, 27792708165, 31837065797, 36349088325, 41390589797, 43774469957, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 0, 43798525014, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 43774469447, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43798385784,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2271847201, 0, 2744538145, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2838570104
]⟩

private def group13_seed40 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17911759782423, group13_pathWords40, 3, [0, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group13_pathWords40.checked 17911759782423 = true from checked_of_cells (cells := group13_pathCells40) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells41 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w646, some w148, some w38, some w847, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w907, none, none, none, none, none, some w4, none, some w68,
  none, some w194, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, none, some w12926, some w2809,
  some w1298, some w283, none, none, some w17, some w121, some w15, none, some w4152, none, some w267, some w1852,
  none, none, none, some w134, none, none, some w297, some w324, some w16, some w92, none, none,
  none, none, some w156, some w22, some w11368, some w503, some w1849, some w2902, none, none, none, none,
  none, some w191, some w2497, some w2337, some w2503, some w3860, none, none, none, none, none, none,
  some w222, some w23, none, some w192, none, none, none, none, none, none, none, some w272,
  some w170, some w187, none, none, none, none, none, none, none, none, some w347, some w2257,
  none, none, none, none, none, none, none, none, none, some w1183, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1296, some w193, some w3518, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w8424, some w7296, none, none, none, none, none, none, none, none,
  none, some w2530
]
private def group13_pathWords41 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 516379005985, 581519448625, 662372242465,
  726796751905, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 726406821460, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 727586116165, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 0, 32272438305, 35342668833,
  39601984545, 43896951841, 0, 0, 15729124674, 18630611730, 23211909906, 0, 32273687874,
  0, 41398265154, 45424796994, 0, 0, 0, 18630611475, 0, 0,
  32369885715, 36344965539, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 32263804500, 36349554980, 39212054100, 45474132260, 0, 0, 0, 0,
  0, 27792708165, 31834968645, 36349088325, 40391348805, 45474132549, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 0, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 40853718375, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 45471768888,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43896951849, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2271847201, 2557891617, 2842133281, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2522095928,
  2841985592, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735883625
]⟩

private def group13_seed41 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17911767908887, group13_pathWords41, 3, [0, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group13_pathWords41.checked 17911767908887 = true from checked_of_cells (cells := group13_pathCells41) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells42 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w2612, some w148, none, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w135, none, none, none, none, none, some w4, some w2087, some w68,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, some w1594, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, none, some w1297, some w2122,
  some w79, some w41, none, none, some w17, some w121, some w15, none, none, none, none, some w456,
  none, none, none, some w134, none, none, some w297, some w324, some w16, some w392, none, none,
  none, none, some w156, some w22, some w3665, some w503, none, some w474, none, none, none, none,
  none, some w191, some w11370, some w2337, none, some w588, none, none, none, none, none, none,
  some w222, some w23, none, none, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w348, some w1648,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w7786, some w1296, none, some w1918, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2244, none, some w351, none, none, none, none, none, none,
  none, none, none, some w2245
]
private def group13_pathWords42 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 517094939185, 581519448625, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 517168370245, 581592879685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 726673938055, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 0, 32369885745, 36344965425,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 0, 0,
  0, 0, 43914847554, 0, 0, 0, 18630611475, 0, 0,
  32369885715, 36344965539, 40926265875, 45506445843, 0, 0, 0, 0, 23211880740,
  27793174820, 32323023140, 36349554980, 0, 43798525524, 0, 0, 0, 0,
  0, 27792708165, 32322556485, 36349088325, 0, 43774478181, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 45417121128,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2020188961,
  2271847201, 0, 2844152865, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2301773159, 0, 2735883623,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2735883624
]⟩

private def group13_seed42 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17911826629143, group13_pathWords42, 3, [0, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group13_pathWords42.checked 17911826629143 = true from checked_of_cells (cells := group13_pathCells42) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells43 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, some w100, none, some w70, none, some w2776, none, none,
  some w26, some w2, some w285, some w477, none, some w69, none, some w7017, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w27, none,
  none, none, none, some w397, none, none, none, none, none, some w31, none, some w846,
  none, some w825, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w1017, none, none,
  none, none, none, none, none, none, some w47, some w1665, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w2877, none, none, some w14, none, none, some w18630,
  none, some w141, none, none, none, none, some w15, none, none, some w18629, none, some w142,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w18627, none, some w3172, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w11603,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w2798, none, none,
  some w3645, none, none, some w1296, none, some w25171, none, none, none, none, some w4536, none,
  none, some w2243, none, some w25170, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w24309, none, some w17778, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1141
]
private def group13_pathWords43 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 444690813985, 0, 581519909665, 0,
  701530412065, 0, 0, 251665994770, 298089816850, 371390558530, 444690813970, 0, 581519909650,
  0, 701530412050, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 0, 581592883525, 0, 700638136165, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700637866375, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726958036600, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9823544625, 0, 0, 23211909921, 0, 0, 36349170465,
  0, 45507564321, 0, 0, 0, 0, 23211909906, 0, 0,
  36349170450, 0, 45507564306, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 36349157685, 0, 43776575333, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 45433968248,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609655345, 0, 0, 1450742817, 0, 0,
  2271847201, 0, 2740360225, 0, 0, 0, 0, 1450742802, 0,
  0, 2271847186, 0, 2740360210, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2271822133, 0, 2736867685, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2736019064
]⟩

private def group13_seed43 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17912296391455, group13_pathWords43, 2, [0, 1, 4, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group13_pathWords43.checked 17912296391455 = true from checked_of_cells (cells := group13_pathCells43) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells44 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, none, some w59, some w70, none, some w11, none, none,
  some w26, some w2, some w285, none, some w422, some w69, none, some w50, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, none, some w846,
  none, some w374, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w1017, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w1597, some w1249, some w1444, some w188,
  some w79, some w41, none, none, some w17, some w51, some w1616, some w1035, some w1465, some w607, some w124, some w88,
  none, none, none, none, some w280, none, some w297, none, some w16, some w93, none, none,
  none, none, some w201, some w82, none, some w1272, none, some w546, none, none, none, none,
  none, some w239, some w7354, some w2978, some w564, some w1274, none, none, none, none, none, none,
  some w232, some w90, none, some w1770, none, none, none, none, none, none, none, some w268,
  some w113, some w3548, none, none, none, none, none, none, none, none, some w337, some w1999,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w4536, none,
  none, none, none, some w3814, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w14826
]
private def group13_pathWords44 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 0, 517983327265, 581519909665, 0,
  728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 0, 517983327250, 581519909650,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 581592883525, 0, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700637866375, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 22708445985, 27793175105, 32367797025, 36946990113,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 22708445970, 27793174850, 32367797010,
  36946990098, 40926265650, 45507564562, 0, 0, 0, 0, 23211885075, 0,
  32369885715, 0, 40926265875, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 0, 36349555220, 0, 45507555860, 0, 0, 0, 0,
  0, 27793174853, 32369746245, 36349555013, 40926126405, 45507555653, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 0, 43789883510, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 43776305543, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 45434877560,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1450742802, 0,
  0, 0, 0, 2839896850, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2841846085
]⟩

private def group13_seed44 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17912296395295, group13_pathWords44, 3, [1, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group13_pathWords44.checked 17912296395295 = true from checked_of_cells (cells := group13_pathCells44) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells45 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, some w59, some w70, none, some w542, none, none,
  none, some w2, none, none, none, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w67, none, none, none, none, none, some w4, none, some w68,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, some w1665, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w2877, some w4136, some w2804, some w1597, some w3154, some w1444, some w18630,
  some w1448, some w141, none, none, some w17, some w2879, some w1616, some w3271, some w1465, some w18629, none, some w142,
  none, none, none, none, some w280, none, some w297, none, some w16, some w92, none, none,
  none, none, some w73, some w22, some w1792, some w503, some w162, some w165, none, none, none, none,
  none, some w3394, some w2078, some w18627, some w160, some w475, none, none, none, none, none, none,
  some w3835, some w23, none, some w918, none, none, none, none, none, none, none, some w3667,
  some w35, some w3415, none, none, none, none, none, none, none, none, some w4169, some w1999,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w24055, some w3262, none, some w1993, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w6855, none, some w6426, none, none, none, none, none, none,
  none, none, none, some w6428
]
private def group13_pathWords45 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 517983327265, 581519909665, 0,
  728120906785, 0, 0, 0, 298089816850, 0, 0, 0, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726958036600, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9823544625, 14335644705, 19737760545, 22708445985, 27792790305, 32367797025, 36349170465,
  40926139425, 45507564321, 0, 0, 15729124674, 19737760530, 22708445970, 27792790290, 32367797010,
  36349170450, 0, 45507564306, 0, 0, 0, 0, 23211885075, 0,
  32369885715, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32369881380, 36349554980, 40926261540, 45507555620, 0, 0, 0, 0,
  0, 27792777525, 32369742405, 36349157685, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32367579990, 36946650198, 0, 43774154870, 0, 0,
  0, 0, 0, 0, 0, 36844942695, 41390589287, 45434877287, 0,
  0, 0, 0, 0, 0, 0, 0, 39763269240, 45434877560,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1989432097,
  2303025953, 0, 2839896865, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2302808935, 0, 2839679847,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2839688824
]⟩

private def group13_seed45 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17912296395543, group13_pathWords45, 3, [0, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 32
  validPaths := (show group13_pathWords45.checked 17912296395543 = true from checked_of_cells (cells := group13_pathCells45) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells46 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, none, some w70, none, some w13, none, none,
  none, some w2, some w136, none, none, some w69, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w211, some w68,
  none, some w178, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w617, some w599, some w340, some w1156, some w448, some w902, some w3536,
  some w80, some w1275, none, none, some w17, some w359, some w1174, none, some w917, some w3535, some w85, some w1349,
  none, none, none, none, some w280, none, some w297, none, some w16, some w445, none, none,
  none, none, some w73, some w22, none, some w503, none, none, none, none, none, none,
  none, some w87, some w532, some w1188, none, some w1168, none, none, none, none, none, none,
  some w321, some w23, none, some w918, none, none, none, none, none, none, none, some w376,
  some w35, some w4618, none, none, none, none, none, none, none, none, some w509, some w37,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, some w2798, none, none,
  some w5206, none, none, none, none, some w1537, none, none, none, none, some w8384, none,
  none, none, none, some w4322, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w5504
]
private def group13_pathWords46 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 0, 581519909665, 0,
  728121033505, 0, 0, 0, 298089816850, 362514326290, 0, 0, 581519909650,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 581592879685, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 15729124385, 18916942625, 23211885345, 27793175585, 32369885985, 36344275745,
  40926266145, 45507560225, 0, 0, 15729124674, 18916942610, 23211885330, 0, 32369885970,
  36344275730, 40926266130, 45507560210, 0, 0, 0, 0, 23211885075, 0,
  32369885715, 0, 40926265875, 45507559955, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36349554980, 0, 0, 0, 0, 0, 0,
  0, 27793175109, 31837065797, 36349555269, 0, 43793352549, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 0, 43774154870, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 43774142855, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609655345, 0, 0, 1447666465, 0, 0,
  0, 0, 2841985825, 0, 0, 0, 0, 1447666450, 0,
  0, 0, 0, 2841985810, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2739504997
]⟩

private def group13_seed46 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17912296399415, group13_pathWords46, 3, [0, 1, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group13_pathWords46.checked 17912296399415 = true from checked_of_cells (cells := group13_pathCells46) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells47 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, some w59, some w70, none, some w11, none, none,
  none, some w2, some w136, none, none, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w211, some w68,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w617, some w599, some w340, some w1597, none, some w1444, some w3536,
  some w79, some w41, none, none, some w17, some w359, some w1616, none, some w1465, some w3535, none, none,
  none, none, none, none, some w280, none, some w297, none, some w16, some w445, none, none,
  none, none, some w73, some w22, none, some w503, none, some w165, none, none, none, none,
  none, some w87, some w2078, some w1188, some w160, some w475, none, none, none, none, none, none,
  some w321, some w23, none, some w918, none, none, none, none, none, none, none, some w376,
  some w35, some w4618, none, none, none, none, none, none, none, none, some w509, some w1999,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w5206, none, some w12550, none, none, some w1993, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w10007, none, none, some w6429, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w6426
]
private def group13_pathWords47 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 517983327265, 581519909665, 0,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 0, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 581592879685, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 15729124385, 18916942625, 22708445985, 0, 32367797025, 36344275745,
  40926265905, 45507564577, 0, 0, 15729124674, 18916942610, 22708445970, 0, 32367797010,
  36344275730, 0, 0, 0, 0, 0, 0, 23211885075, 0,
  32369885715, 0, 40926265875, 45507559955, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36349554980, 0, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32369742405, 36349555269, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 0, 43774154870, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 43774142855, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 45434877560,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1447666465, 0, 2022990625,
  0, 0, 2839896865, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2023109189, 0, 0, 2841842245, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2839679847
]⟩

private def group13_seed47 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17912296403479, group13_pathWords47, 3, [0, 4, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group13_pathWords47.checked 17912296403479 = true from checked_of_cells (cells := group13_pathCells47) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells48 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, none, none, some w70, none, some w13, none, none,
  none, some w2, none, none, none, some w69, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, some w68,
  none, some w178, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, some w1533, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w3268, some w3385, some w2208, some w1156, some w1790, some w902, some w1765,
  some w80, some w1772, none, none, some w17, some w2246, some w1174, some w1762, some w917, some w1743, some w85, some w1748,
  none, none, none, none, some w280, none, some w297, none, some w16, some w92, none, none,
  none, none, some w3527, some w22, none, some w503, none, none, none, none, none, none,
  none, some w3832, some w532, some w3668, none, some w3174, none, none, none, none, none, none,
  some w96, some w23, some w181, some w523, none, none, none, none, none, none, none, some w2981,
  some w35, some w2992, none, none, none, none, none, none, none, none, some w3542, some w4829,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w23683, none, none, some w250, none, some w1537, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w631, none, some w10090, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w6427
]
private def group13_pathWords48 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 0, 0, 581519909665, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 581519909650,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 727548302200, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754478385, 14908019745, 18632700705, 23211885345, 27189080865, 32369885985, 36848431905,
  40926266145, 45438366497, 0, 0, 15729124674, 18632700690, 23211885330, 27189080850, 32369885970,
  36848431890, 40926266130, 45438366482, 0, 0, 0, 0, 23211885075, 0,
  32369885715, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23245304100,
  27793174820, 0, 36349554980, 0, 0, 0, 0, 0, 0,
  0, 28327481925, 31837065797, 36883862085, 0, 45473796677, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36881834295, 41390589287, 45471768887, 0,
  0, 0, 0, 0, 0, 0, 0, 40353534840, 45471769464,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1419146017, 0, 0,
  2271560481, 0, 2841985825, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309165637, 0, 2842112581, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2839679864
]⟩

private def group13_seed48 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17912296522295, group13_pathWords48, 3, [0, 4, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group13_pathWords48.checked 17912296522295 = true from checked_of_cells (cells := group13_pathCells48) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells49 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1027, none, some w646, some w70, some w38, some w616, none, none,
  some w26, some w2, some w5057, none, some w7460, some w69, some w354, some w615, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, none, some w846,
  none, some w7511, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w408, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w12815, some w5534, some w1995, some w2809,
  some w1980, some w283, none, none, some w17, some w51, some w12814, some w9232, some w2119, some w7362, some w1997, some w771,
  none, none, none, none, some w280, none, some w297, none, some w16, some w93, none, none,
  none, none, some w201, some w82, none, some w1272, none, some w7989, none, none, none, none,
  none, some w239, some w7349, some w2978, some w7391, some w10354, none, none, none, none, none, none,
  some w232, some w90, none, some w679, none, none, none, none, none, none, none, some w268,
  some w657, some w1357, none, none, none, none, none, none, none, none, some w337, some w2257,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w4536, none,
  none, none, none, some w9179, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w2069
]
private def group13_pathWords49 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371384292385, 0, 516379005985, 581519909665, 662372242465,
  727013884705, 0, 0, 251665994770, 298089816850, 371384292370, 0, 516379005970, 581519909650,
  662372242450, 727013884690, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 581592883525, 0, 727586120005, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 22706357025, 27786908705, 31764087585, 35342668833,
  39819117345, 43896951841, 0, 0, 15729124674, 18630613554, 22706357010, 27786908690, 31764087570,
  35342668818, 39819117330, 43896951826, 0, 0, 0, 0, 23211885075, 0,
  32369885715, 0, 40926265875, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 0, 36349555220, 0, 45474132500, 0, 0, 0, 0,
  0, 27793174853, 31834972485, 36349555013, 40391352645, 45474132293, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 0, 45503091798, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 40854701415, 45503038823, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 45471768888,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1450742802, 0,
  0, 0, 0, 2842133266, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2843943237
]⟩

private def group13_seed49 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17912304779807, group13_pathWords49, 3, [1, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group13_pathWords49.checked 17912304779807 = true from checked_of_cells (cells := group13_pathCells49) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells50 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, none, some w2038, some w70, none, some w13, none, none,
  none, some w2, none, none, some w2037, some w69, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w2087, some w68,
  none, some w178, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, some w157, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w1156, some w448, some w902, some w2892,
  some w80, some w1334, none, none, some w17, some w349, some w1174, none, some w917, some w2975, some w85, some w1358,
  none, none, none, none, some w280, none, some w297, none, some w16, some w392, none, none,
  none, none, some w510, some w22, some w3665, some w503, none, none, none, none, none, none,
  none, some w671, some w532, some w4587, none, some w1168, none, none, none, none, none, none,
  some w96, some w23, none, some w918, none, none, none, none, none, none, none, some w115,
  some w35, some w5286, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1499, none, none, some w1537, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w351
]
private def group13_pathWords50 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 0, 517095400225, 581519909665, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 517095400210, 581519909650,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517168370245, 581592879685, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23211885345, 27793175585, 32369885985, 36059063073,
  40926266145, 45506446113, 0, 0, 15729124674, 18631729938, 23211885330, 0, 32369885970,
  36059063058, 40926266130, 45506446098, 0, 0, 0, 0, 23211885075, 0,
  32369885715, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27793174820, 32323023140, 36349554980, 0, 0, 0, 0, 0, 0,
  0, 28078969413, 31837065797, 36132033093, 0, 43793352549, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 43774154870, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774154855, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2019902241,
  0, 0, 2841985825, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2735883623
]⟩

private def group13_seed50 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17912363500087, group13_pathWords50, 3, [0, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group13_pathWords50.checked 17912363500087 = true from checked_of_cells (cells := group13_pathCells50) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells51 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w2038, some w70, none, some w11, none, none,
  none, some w2, none, none, some w2037, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w2087, some w68,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, some w157, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w1597, none, some w1444, some w2892,
  some w79, some w41, none, none, some w17, some w349, some w1616, none, some w1465, some w2975, none, none,
  none, none, none, none, some w280, none, some w297, none, some w16, some w392, none, none,
  none, none, some w510, some w22, some w3665, some w503, none, some w165, none, none, none, none,
  none, some w671, some w2078, some w4587, some w160, some w2084, none, none, none, none, none, none,
  some w96, some w23, none, some w918, none, none, none, none, none, none, none, some w115,
  some w35, some w5286, none, none, none, none, none, none, none, none, some w348, some w1999,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, some w8376, none, none,
  none, none, some w7786, some w3262, none, none, none, none, none, none, none, none,
  some w17455, some w12578, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w6855
]
private def group13_pathWords51 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 517095400225, 581519909665, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 517095400210, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517168370245, 581592879685, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 22708445985, 0, 32367797025, 36059063073,
  40926265905, 45507564577, 0, 0, 15729124674, 18631729938, 22708445970, 0, 32367797010,
  36059063058, 0, 0, 0, 0, 0, 0, 23211885075, 0,
  32369885715, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27793174820, 32323023140, 36349554980, 0, 45507555620, 0, 0, 0, 0,
  0, 28078969413, 32369742405, 36132033093, 40926122565, 45506302533, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 43774154870, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774154855, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 45434877560,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 613971505, 0, 0, 0, 0, 2020188961,
  2303025953, 0, 0, 0, 0, 0, 0, 0, 0,
  2020188946, 2303025938, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2302808935
]⟩

private def group13_seed51 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17912363504151, group13_pathWords51, 3, [0, 1, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group13_pathWords51.checked 17912363504151 = true from checked_of_cells (cells := group13_pathCells51) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells52 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, some w2038, some w70, none, some w11, none, none,
  none, some w2, some w136, none, some w2037, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w2087, some w68,
  none, some w178, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, some w157, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w566, none, none, some w2535, none, some w320, some w2892,
  none, none, none, none, none, none, some w2592, none, some w328, some w2975, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w532, some w4587, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w376,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w2798, none, none,
  some w5206, none, some w12535, some w14620, none, none, none, none, none, none, some w8384, none,
  some w17416, some w24237, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w4540, some w631, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w4119
]
private def group13_pathWords52 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 517095400225, 581519909665, 0,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 517095400210, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517168370245, 581592879685, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 0, 0, 22658261793, 0, 31764095777, 36059063073,
  0, 0, 0, 0, 0, 0, 22658261778, 0, 31764095762,
  36059063058, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 31837065797, 36132033093, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609655345, 0, 0, 1447666465, 0, 1984537377,
  2252972833, 0, 0, 0, 0, 0, 0, 1447666450, 0,
  1984537362, 2252972818, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 1989816901, 2309165637, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309170279
]⟩

private def group13_seed52 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17912363508247, group13_pathWords52, 2, [0, 1, 4, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group13_pathWords52.checked 17912363508247 = true from checked_of_cells (cells := group13_pathCells52) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells53 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, none, some w70, none, some w11, none, none,
  none, some w2, some w136, none, none, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w135, none, none, none, none, none, some w4, some w211, some w68,
  none, some w1680, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, some w1381, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w617, some w599, some w340, some w14, none, some w320, some w3536,
  some w79, some w41, none, none, some w17, some w359, some w15, none, some w328, some w3535, none, none,
  none, none, none, some w134, some w280, none, some w297, some w1574, some w16, some w445, none, none,
  none, none, some w73, some w22, none, some w503, none, some w474, none, none, none, none,
  none, some w87, some w532, some w1188, none, some w3069, none, none, none, none, none, none,
  some w321, some w23, none, some w918, none, none, none, none, none, none, none, some w376,
  some w35, some w2346, none, none, none, none, none, none, none, none, some w509, some w13167,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w4540, some w631, none, some w25048, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w4119, none, some w14754, none, none, none, none, none, none,
  none, none, none, some w2589
]
private def group13_pathWords53 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 0, 581519909665, 0,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 0, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 581592879685, 0, 700391650885, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700391380600, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 15729124385, 18916942625, 23211909921, 0, 31764095777, 36344275745,
  40926265905, 45507564577, 0, 0, 15729124674, 18916942610, 23211909906, 0, 31764095762,
  36344275730, 0, 0, 0, 0, 0, 18630611475, 23211885075, 0,
  32369885715, 36344992275, 40926265875, 45507559955, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36349554980, 0, 43798525524, 0, 0, 0, 0,
  0, 27793175109, 31837065797, 36349555269, 0, 43798525509, 0, 0, 0,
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
  0, 0, 0, 1989816901, 2309165637, 0, 2735904325, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309170279, 0, 2735903847,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2735883896
]⟩

private def group13_seed53 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17912833270295, group13_pathWords53, 3, [4, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group13_pathWords53.checked 17912833270295 = true from checked_of_cells (cells := group13_pathCells53) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells54 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, none, some w70, none, some w1802, none, none,
  none, some w2, none, none, none, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w135, none, none, none, none, none, some w4, none, some w68,
  none, some w178, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, some w1533, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w3268, some w3385, some w2208, some w14, some w1790, some w320, some w1765,
  some w418, some w1772, none, none, some w17, some w2246, some w15, some w1762, some w328, some w1743, none, some w1748,
  none, none, none, some w134, some w280, none, some w297, some w1574, some w16, some w92, none, none,
  none, none, some w3527, some w22, none, some w503, none, some w2083, none, none, none, none,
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
  none, none, none, some w6427
]
private def group13_pathWords54 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 0, 581519909665, 0,
  702102787105, 0, 0, 0, 298089816850, 0, 0, 0, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 727548302200, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754478385, 14908019745, 18632700705, 23211909921, 27189080865, 31764095777, 36848431905,
  41397146657, 45438366497, 0, 0, 15729124674, 18632700690, 23211909906, 27189080850, 31764095762,
  36848431890, 0, 45438366482, 0, 0, 0, 18630611475, 23211885075, 0,
  32369885715, 36344992275, 40926265875, 45507564579, 0, 0, 0, 0, 23245304100,
  27793174820, 0, 36349554980, 0, 45400421972, 0, 0, 0, 0,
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
  2839679864
]⟩

private def group13_seed54 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17912833393175, group13_pathWords54, 3, [0, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group13_pathWords54.checked 17912833393175 = true from checked_of_cells (cells := group13_pathCells54) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells55 : List (Option (WordWitness 10)) := [
  none, some w597, some w1, some w3, some w1799, none, some w2308, some w70, none, some w11, none, none,
  none, some w2, none, none, none, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w1607, none, some w62, some w135, none, none, none, none, none, some w4, none, some w68,
  none, some w5090, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w1279, none, none,
  none, none, none, none, none, none, some w8, some w1381, none, none, none, none,
  none, none, none, none, none, some w306, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w291, some w14, some w7328, some w320, some w2541,
  some w79, some w41, none, none, some w17, some w51, some w15, none, some w328, some w903, none, none,
  none, none, none, some w134, some w280, none, some w297, some w1574, some w16, some w92, none, none,
  none, none, some w73, some w22, some w11367, some w503, some w584, some w326, none, none, none, none,
  none, some w87, some w532, some w1188, some w282, some w29258, none, none, none, none, none, none,
  some w96, some w23, none, some w4009, none, none, none, none, none, none, none, some w115,
  some w35, some w2346, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w2301, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w2142, some w1296, none, some w4129, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w17491, none, some w351, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group13_pathWords55 : PathTable 10 := ⟨#[
  0, 173783947825, 251665994785, 298089816865, 371382852145, 0, 516005730865, 581519909665, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  515953563220, 0, 662249698900, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 700390533445, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700390655335, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700391380600, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700390532425,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611505, 23211909921, 27785468465, 31764095777, 36344992305,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 31764095762,
  36344994354, 0, 0, 0, 0, 0, 18630611475, 23211885075, 0,
  32369885715, 36344992275, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32249648724, 36349554980, 41392043604, 43774408276, 0, 0, 0, 0,
  0, 27793175109, 31837065797, 36349555269, 41390606181, 43797408069, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 43774415958, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774461287, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43797407049, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2023117857,
  2271847201, 0, 2841985585, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2182326631, 0, 2735883623,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group13_seed55 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17912837456407, group13_pathWords55, 3, [0, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group13_pathWords55.checked 17912837456407 = true from checked_of_cells (cells := group13_pathCells55) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells56 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1027, none, some w646, some w70, some w38, some w616, none, none,
  none, some w2, none, none, none, some w69, none, some w615, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w907, none, none, none, none, none, some w4, none, some w68,
  none, some w194, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w1381, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w6436, some w6437, some w291, some w12815, some w5534, some w1995, some w2809,
  some w1980, some w283, none, none, some w17, some w51, some w12814, none, some w2119, some w903, some w1997, some w3689,
  none, none, none, some w134, some w280, none, some w297, some w1574, some w16, some w92, none, none,
  none, none, some w73, some w22, some w11368, some w503, some w1849, some w2902, none, none, none, none,
  none, some w87, some w2497, some w1188, some w2503, some w3860, none, none, none, none, none, none,
  some w96, some w23, none, some w192, none, none, none, none, none, none, none, some w115,
  some w170, some w619, none, none, none, none, none, none, none, none, some w140, some w2257,
  none, none, none, none, none, none, none, none, none, some w1183, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1296, none, some w3518, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w7296
]
private def group13_pathWords56 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371384292385, 0, 516379005985, 581519909665, 662372242465,
  727013884705, 0, 0, 0, 298089816850, 0, 0, 0, 581519909650,
  0, 727013884690, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 726406821460, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 727586116165, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700391380600, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11078629425, 15156463905, 18630611505, 22706357025, 27786908705, 31764087585, 35342668833,
  39819117345, 43896951841, 0, 0, 15729124674, 18630613554, 22706357010, 0, 31764087570,
  36344994354, 39819117330, 45438367794, 0, 0, 0, 18630611475, 23211885075, 0,
  32369885715, 36344992275, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32263804500, 36349554980, 39212054100, 45474132260, 0, 0, 0, 0,
  0, 27793175109, 31834968645, 36349555269, 40391348805, 45474132549, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 45471768888,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43896951849, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2271847201, 0, 2842133281, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2841985592
]⟩

private def group13_seed56 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17912841650711, group13_pathWords56, 3, [0, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group13_pathWords56.checked 17912841650711 = true from checked_of_cells (cells := group13_pathCells56) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells57 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, none, some w70, none, some w11, none, none,
  none, some w2, none, none, none, some w69, none, some w1103, none, none, none, none,
  none, none, none, some w874, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w461, none, none, none, none, none, some w4, none, some w68,
  none, some w178, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, some w794, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1739, some w139, some w14, none, some w320, some w1818,
  some w79, some w41, none, none, some w1268, some w683, some w15, none, some w328, some w5826, none, none,
  none, none, none, some w678, some w280, none, some w297, some w5553, some w16, some w92, none, none,
  none, none, some w1320, some w22, none, some w503, none, some w1746, none, none, none, none,
  none, some w1479, some w532, some w8539, none, some w1203, none, none, none, none, none, none,
  some w1502, some w23, none, some w918, none, none, none, none, none, none, none, some w1467,
  some w35, some w1347, none, none, none, none, none, none, none, none, some w1505, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, some w4531, none,
  none, none, none, some w1296, none, some w4129, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1223,
  none, some w4321, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group13_pathWords57 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 0, 581519909665, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 581519909650,
  0, 700507972930, 0, 0, 0, 0, 0, 0, 0,
  581519415715, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 700643309140, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726170621560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13494548625, 18630613553, 23211909921, 0, 31764095777, 36344994353,
  40926265905, 45507564577, 0, 0, 13313205570, 18630611250, 23211909906, 0, 31764095762,
  36344992050, 0, 0, 0, 0, 0, 18630611235, 23211885075, 0,
  32369885715, 36344992035, 40926265875, 45507564579, 0, 0, 0, 0, 23211873060,
  27793174820, 0, 36349554980, 0, 43781748308, 0, 0, 0, 0,
  0, 27792585285, 31837065797, 36348965445, 0, 43790206821, 0, 0, 0,
  0, 0, 0, 32364504150, 36946650198, 0, 43774154870, 0, 0,
  0, 0, 0, 0, 0, 36795729255, 41390589287, 45385663847, 0,
  0, 0, 0, 0, 0, 0, 0, 38975854200, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 982930465, 0, 0, 0, 0,
  2271847201, 0, 2841985585, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2271560211, 0, 2841985555, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group13_seed57 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17912564826647, group13_pathWords57, 3, [0, 2, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group13_pathWords57.checked 17912564826647 = true from checked_of_cells (cells := group13_pathCells57) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells58 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, none, none, some w70, none, some w13, none, none,
  none, some w2, none, none, none, some w69, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, some w68,
  none, some w178, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w1156, some w448, some w902, some w1323,
  some w80, some w41, none, none, some w17, some w121, some w1174, none, some w917, some w1333, some w85, some w204,
  none, none, none, none, some w280, none, some w297, none, some w16, some w92, none, none,
  none, none, some w156, some w22, none, some w503, none, none, none, none, none, none,
  none, some w191, some w532, some w2337, none, some w1168, none, none, none, none, none, none,
  some w222, some w23, none, some w918, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w1106, none, none, some w250, none, some w1537, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w631, none, some w5504, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group13_pathWords58 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 0, 0, 581519909665, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 581519909650,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211885345, 27793175585, 32369885985, 36344992545,
  40926266145, 45507564577, 0, 0, 15729124674, 18630611730, 23211885330, 0, 32369885970,
  36344992530, 40926266130, 45507564594, 0, 0, 0, 0, 23211885075, 0,
  32369885715, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 36349554980, 0, 0, 0, 0, 0, 0,
  0, 27792708165, 31837065797, 36349088325, 0, 43793352549, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 0, 43774154870, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450742561, 0, 0,
  2271560481, 0, 2841985825, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309165637, 0, 2739504997, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group13_seed58 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17913370133047, group13_pathWords58, 3, [0, 4, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group13_pathWords58.checked 17913370133047 = true from checked_of_cells (cells := group13_pathCells58) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells59 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w59, some w70, none, some w117, none, none,
  none, some w2, none, none, none, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, some w68,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w1597, none, some w1444, some w1323,
  some w79, some w41, none, none, some w17, some w121, some w1616, none, some w1465, some w1333, none, some w456,
  none, none, none, none, some w280, none, some w297, none, some w16, some w92, none, none,
  none, none, some w156, some w22, none, some w503, none, some w165, none, none, none, none,
  none, some w191, some w2078, some w2337, some w160, some w475, none, none, none, none, none, none,
  some w222, some w23, none, some w918, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w1999,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w4539, some w3262, none, some w1993, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w6855, none, some w6426, none, none, none, none, none, none,
  none, none, none, some w6428
]
private def group13_pathWords59 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 517983327265, 581519909665, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 22708445985, 0, 32367797025, 36344992545,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 22708445970, 0, 32367797010,
  36344992530, 0, 43914847554, 0, 0, 0, 0, 23211885075, 0,
  32369885715, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 36349554980, 0, 45507555620, 0, 0, 0, 0,
  0, 27792708165, 32369742405, 36349088325, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 0, 43774154870, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 45434877560,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1985254177,
  2303025953, 0, 2839896865, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2302808935, 0, 2839679847,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2839688824
]⟩

private def group13_seed59 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17913370137111, group13_pathWords59, 3, [0, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group13_pathWords59.checked 17913370137111 = true from checked_of_cells (cells := group13_pathCells59) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells60 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, none, some w70, none, some w117, none, none,
  none, some w2, some w136, none, none, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w211, some w68,
  none, some w178, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w1319, none, some w320, some w1323,
  some w79, some w41, none, none, some w17, some w121, some w1412, none, some w328, some w1333, none, some w456,
  none, none, none, none, some w280, none, some w297, none, some w16, some w445, none, none,
  none, none, some w156, some w22, none, some w503, none, none, none, none, none, none,
  none, some w191, some w532, some w2337, none, some w1168, none, none, none, none, none, none,
  some w321, some w23, none, some w918, none, none, none, none, none, none, none, some w376,
  some w35, some w187, none, none, none, none, none, none, none, none, some w509, some w1795,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w1106, none, none, some w17514, none, some w5788, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w631, none, some w3264, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2589
]
private def group13_pathWords60 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 0, 581519909665, 0,
  702637560865, 0, 0, 0, 298089816850, 362514326290, 0, 0, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 581592879685, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 22657143585, 0, 31764095777, 36344992545,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 22657143570, 0, 31764095762,
  36344992530, 0, 43914847554, 0, 0, 0, 0, 23211885075, 0,
  32369885715, 0, 40926265875, 45507559955, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 36349554980, 0, 0, 0, 0, 0, 0,
  0, 27792708165, 31837065797, 36349088325, 0, 43793352549, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 0, 43774154870, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 45417121400,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450742561, 0, 0,
  2271515425, 0, 2744538145, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309165637, 0, 2744677957, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2735883896
]⟩

private def group13_seed60 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17913370141207, group13_pathWords60, 3, [0, 4, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group13_pathWords60.checked 17913370141207 = true from checked_of_cells (cells := group13_pathCells60) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells61 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1027, none, some w646, some w70, some w38, some w616, none, none,
  none, some w2, none, none, none, some w69, none, some w615, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, some w68,
  none, some w194, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w12815, some w5534, some w1995, some w1323,
  some w1980, some w283, none, none, some w17, some w121, some w12814, none, some w2119, some w1333, some w1997, some w3689,
  none, none, none, none, some w280, none, some w297, none, some w16, some w92, none, none,
  none, none, some w156, some w22, none, some w503, none, some w2902, none, none, none, none,
  none, some w191, some w2497, some w2337, some w2503, some w3860, none, none, none, none, none, none,
  some w222, some w23, none, some w192, none, none, none, none, none, none, none, some w272,
  some w170, some w187, none, none, none, none, none, none, none, none, some w347, some w2257,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1296, some w193, some w3518, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w8424, some w7296, none, none, none, none, none, none, none, none,
  none, some w4553
]
private def group13_pathWords61 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371384292385, 0, 516379005985, 581519909665, 662372242465,
  727013884705, 0, 0, 0, 298089816850, 0, 0, 0, 581519909650,
  0, 727013884690, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 727586116165, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 22706357025, 27786908705, 31764087585, 36344992545,
  39819117345, 43896951841, 0, 0, 15729124674, 18630611730, 22706357010, 0, 31764087570,
  36344992530, 39819117330, 45438367794, 0, 0, 0, 0, 23211885075, 0,
  32369885715, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 36349554980, 0, 45474132260, 0, 0, 0, 0,
  0, 27792708165, 31834968645, 36349088325, 40391348805, 45474132549, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 0, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 40853718375, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 45471768888,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2271847201, 2557891617, 2842133281, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2522095928,
  2841985592, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2743559497
]⟩

private def group13_seed61 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17913378521623, group13_pathWords61, 3, [0, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 36
  validPaths := (show group13_pathWords61.checked 17913378521623 = true from checked_of_cells (cells := group13_pathCells61) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells62 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w2038, some w70, none, some w117, none, none,
  none, some w2, none, none, some w2037, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w2087, some w68,
  none, some w178, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, some w1594, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, none, some w9266, some w1323,
  some w79, some w41, none, none, some w17, some w121, some w15, none, some w9265, some w1333, none, some w456,
  none, none, none, none, some w280, none, some w297, none, some w16, some w392, none, none,
  none, none, some w156, some w22, some w3665, some w503, none, none, none, none, none, none,
  none, some w191, some w11370, some w2337, none, some w1168, none, none, none, none, none, none,
  some w222, some w23, none, some w918, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w348, some w1648,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2244, some w2205, some w351, none, none, none, none, none, none,
  none, none, some w6065, some w2245, none, none, none, none, none, none, none, none,
  none, some w2530
]
private def group13_pathWords62 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 517095400225, 581519909665, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 517095400210, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517168370245, 581592879685, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 726673938055, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 0, 32318460705, 36344992545,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 0, 32318460690,
  36344992530, 0, 43914847554, 0, 0, 0, 0, 23211885075, 0,
  32369885715, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23211880740,
  27793174820, 32323023140, 36349554980, 0, 0, 0, 0, 0, 0,
  0, 27792708165, 32322556485, 36349088325, 0, 43793352549, 0, 0, 0,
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
  0, 0, 0, 0, 0, 0, 2301773159, 2467448167, 2735883623,
  0, 0, 0, 0, 0, 0, 0, 0, 2467448168,
  2735883624, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735883625
]⟩

private def group13_seed62 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17913437241879, group13_pathWords62, 3, [6, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group13_pathWords62.checked 17913437241879 = true from checked_of_cells (cells := group13_pathCells62) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells63 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, none, none, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w3430, some w172, none, none, none, none, none, none, none, some w4, some w2087, some w68,
  none, none, none, none, none, none, none, none, some w5, none, none, some w301,
  none, none, none, none, none, none, none, some w6, some w247, some w3728, none, none,
  none, none, none, none, none, none, some w8, some w3571, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w14, some w1233, some w5006, some w350,
  some w79, some w41, none, none, some w17, some w349, some w15, none, some w5545, some w360, none, none,
  none, none, none, some w522, none, some w368, some w297, some w4159, some w16, some w392, none, none,
  none, none, some w510, some w22, some w622, some w6129, none, none, none, none, none, none,
  none, some w146, some w11371, some w1819, none, none, none, none, none, none, none, none,
  some w159, some w23, none, some w3170, none, none, none, none, none, none, none, some w200,
  some w35, some w19065, none, none, none, none, none, none, none, none, some w348, some w29107,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w7271, some w3263, some w351, none, none, none, none, none, none,
  none, none, some w24786, some w2245, none, none, none, none, none, none, none, none,
  none, some w2530
]
private def group13_pathWords63 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 0, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  517100679460, 581525188900, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517168370245, 581592879685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 700386220135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386219640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23211909921, 27792851505, 32318792481, 36345324321,
  40926265905, 45507564577, 0, 0, 15729124674, 18631729938, 23211909906, 0, 32318792466,
  36345324306, 0, 0, 0, 0, 0, 17807411619, 0, 27792851475,
  32369885715, 36349231635, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27793174820, 31769375012, 36064342308, 0, 0, 0, 0, 0, 0,
  0, 27793174821, 32323023141, 36349554981, 0, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 0, 43774220406, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 43774220391, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774138728,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309170535, 2586912103, 2735883623,
  0, 0, 0, 0, 0, 0, 0, 0, 2586912104,
  2735883624, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735883625
]⟩

private def group13_seed63 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17914510983831, group13_pathWords63, 3, [6, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group13_pathWords63.checked 17914510983831 = true from checked_of_cells (cells := group13_pathCells63) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

def batch61 : Array (CliqueBoxSeed 10 3 7 8 (by decide)) :=
  #[group13_seed0, group13_seed1, group13_seed2, group13_seed3, group13_seed4, group13_seed5, group13_seed6, group13_seed7, group13_seed8, group13_seed9, group13_seed10, group13_seed11, group13_seed12, group13_seed13, group13_seed14, group13_seed15, group13_seed16, group13_seed17, group13_seed18, group13_seed19, group13_seed20, group13_seed21, group13_seed22, group13_seed23, group13_seed24, group13_seed25, group13_seed26, group13_seed27, group13_seed28, group13_seed29, group13_seed30, group13_seed31, group13_seed32, group13_seed33, group13_seed34, group13_seed35, group13_seed36, group13_seed37, group13_seed38, group13_seed39, group13_seed40, group13_seed41, group13_seed42, group13_seed43, group13_seed44, group13_seed45, group13_seed46, group13_seed47, group13_seed48, group13_seed49, group13_seed50, group13_seed51, group13_seed52, group13_seed53, group13_seed54, group13_seed55, group13_seed56, group13_seed57, group13_seed58, group13_seed59, group13_seed60, group13_seed61, group13_seed62, group13_seed63]

end RamseyC11.CliqueProfiles.Ear3Length8
end

section
namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 8192
set_option maxHeartbeats 0

open ExactPathReplay TrianglePathBank

private def group14_pathCells0 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, none, none, none, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w3430, some w172, none, none, none, none, none, none, none, some w4, some w2087, some w68,
  none, none, none, none, none, none, none, none, some w5, none, none, some w301,
  none, none, none, none, none, none, none, some w6, some w247, some w3728, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w1233, some w5006, some w350,
  some w79, some w41, none, none, some w17, some w121, some w15, none, some w5545, some w360, none, some w456,
  none, none, none, none, none, some w368, some w297, some w4159, some w16, some w392, none, none,
  none, none, some w156, some w22, some w15102, some w2336, none, none, none, none, none, none,
  none, some w191, some w11370, some w2337, none, none, none, none, none, none, none, none,
  some w222, some w23, none, some w1377, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w348, some w1648,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2244, some w2205, some w351, none, none, none, none, none, none,
  none, none, some w6065, some w2245, none, none, none, none, none, none, none, none,
  none, some w2530
]
private def group14_pathWords0 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 0, 0, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517100679460, 581525188900, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517168370245, 581592879685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 700386220135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27792851505, 32318792481, 36345324321,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 0, 32318792466,
  36345324306, 0, 43914847554, 0, 0, 0, 0, 0, 27792851475,
  32369885715, 36349231635, 40926265875, 45506445843, 0, 0, 0, 0, 23211880740,
  27793174820, 32318763300, 36345295140, 0, 0, 0, 0, 0, 0,
  0, 27792708165, 32322556485, 36349088325, 0, 0, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 0, 43793094774, 0, 0,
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
  0, 0, 0, 0, 0, 0, 2301773159, 2467448167, 2735883623,
  0, 0, 0, 0, 0, 0, 0, 0, 2467448168,
  2735883624, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735883625
]⟩

private def group14_seed0 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17915584725527, group14_pathWords0, 3, [6, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group14_pathWords0.checked 17915584725527 = true from checked_of_cells (cells := group14_pathCells0) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells1 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, none, some w70, none, some w1802, none, none,
  none, some w2, none, none, none, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w172, none, none, none, none, none, none, none, some w4, none, some w68,
  none, some w178, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, some w1533, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w3268, some w3385, some w2208, some w14, some w1790, some w320, some w1765,
  some w418, some w1772, none, none, some w17, some w2246, some w15, some w1762, some w328, some w1743, none, some w1748,
  none, none, none, none, some w280, some w368, some w297, some w4159, some w16, some w92, none, none,
  none, none, some w3527, some w3392, some w622, some w2812, none, some w2901, none, none, none, none,
  none, some w3832, some w532, some w3668, none, some w3174, none, none, none, none, none, none,
  some w96, some w23, some w181, some w523, none, none, none, none, none, none, none, some w2981,
  some w35, some w2992, none, none, none, none, none, none, none, none, some w3542, some w2681,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w4543, none, some w3266, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w6427
]
private def group14_pathWords1 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 0, 581519909665, 0,
  702102787105, 0, 0, 0, 298089816850, 0, 0, 0, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 581525188900, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 727548302200, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754478385, 14908019745, 18632700705, 23211909921, 27189080865, 31764095777, 36848431905,
  41397146657, 45438366497, 0, 0, 15729124674, 18632700690, 23211909906, 27189080850, 31764095762,
  36848431890, 0, 45438366482, 0, 0, 0, 0, 23211885075, 27792851475,
  32369885715, 36349231635, 40926265875, 45507564579, 0, 0, 0, 0, 23245304100,
  27271835940, 31769375012, 36866306340, 0, 45456240932, 0, 0, 0, 0,
  0, 28327481925, 31837065797, 36883862085, 0, 45473796677, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36881834295, 41390589287, 45471768887, 0,
  0, 0, 0, 0, 0, 0, 0, 40353534840, 45453808504,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2304144161, 0, 2841015073, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2839679864
]⟩

private def group14_seed1 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17916591489559, group14_pathWords1, 3, [0, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group14_pathWords1.checked 17916591489559 = true from checked_of_cells (cells := group14_pathCells1) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells2 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, none, some w70, none, some w117, none, none,
  none, some w2, none, none, none, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w172, none, none, none, none, none, none, none, some w4, none, some w68,
  none, some w178, none, none, none, none, none, none, some w5, none, none, some w301,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w1233, some w320, some w1323,
  some w79, some w41, none, none, some w17, some w121, some w15, none, some w328, some w1333, none, some w456,
  none, none, none, none, some w280, some w368, some w297, some w4159, some w16, some w92, none, none,
  none, none, some w156, some w22, some w622, some w2336, none, none, none, none, none, none,
  none, some w191, some w532, some w2337, none, some w1168, none, none, none, none, none, none,
  some w222, some w23, none, some w918, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, some w2798, none, some w955,
  none, none, none, some w5492, none, none, none, none, none, some w2109, none, none,
  none, some w8412, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w8414
]
private def group14_pathWords2 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 0, 581519909665, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 581525188900, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27792851505, 31764095777, 36344992545,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 0, 31764095762,
  36344992530, 0, 43914847554, 0, 0, 0, 0, 23211885075, 27792851475,
  32369885715, 36349231635, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 31769375012, 36345295140, 0, 0, 0, 0, 0, 0,
  0, 27792708165, 31837065797, 36349088325, 0, 43793352549, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 0, 43774154870, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609655345, 0, 1164550945, 0, 0, 0,
  2271580961, 0, 0, 0, 0, 0, 1164550930, 0, 0,
  0, 2271580946, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271818020
]⟩

private def group14_seed2 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17917665100311, group14_pathWords2, 3, [0, 1, 3, 7]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group14_pathWords2.checked 17917665100311 = true from checked_of_cells (cells := group14_pathCells2) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells3 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w100, none, none, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w72, some w1510, none, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w14, some w4336, some w281, some w5269,
  some w79, some w141, none, none, some w17, some w377, some w15, some w373, none, none, none, some w142,
  none, none, none, some w1994, some w319, none, none, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, some w1620, some w2500, some w162, some w2507, none, none, none, none,
  none, some w146, some w21, some w649, none, some w919, none, none, none, none, none, none,
  some w1283, some w12998, none, none, none, none, none, none, none, none, none, some w1468,
  some w35, none, none, none, none, none, none, none, none, none, some w1711, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w6050, some w515, some w1476, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2326, some w12573, none, none, none, none, none, none,
  none, none, none, some w1230
]
private def group14_pathWords3 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 444690813985, 0, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  517982987860, 582407497300, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23211909921, 27810550817, 32373953569, 36400485409,
  40926265905, 45507564321, 0, 0, 15729124674, 18630681362, 23211909906, 27793175874, 0,
  0, 0, 45507564306, 0, 0, 0, 18562386339, 22588918179, 0,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 32373954084, 36899729700, 40926261540, 45489664292, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36400468549, 0, 45507551541, 0, 0, 0,
  0, 0, 0, 32373953574, 36400485414, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946920039, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41394906744, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1738158372, 2023371044, 2271555876, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023371046, 2275029286, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309165671
]⟩

private def group14_seed3 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17918738844567, group14_pathWords3, 3, [3, 5, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group14_pathWords3.checked 17918738844567 = true from checked_of_cells (cells := group14_pathCells3) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells4 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, some w100, some w59, some w1424, none, some w542, none, none,
  some w26, some w2, some w285, some w477, some w422, some w8699, none, some w2472, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w27, none,
  none, none, none, some w397, none, none, none, none, none, some w31, none, none,
  none, some w374, none, none, none, none, none, none, some w34, some w1058, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w1291, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w14, some w4336, some w281, some w9307,
  some w1448, some w141, none, none, some w1740, some w377, some w15, some w18365, some w851, some w28014, some w3410, some w142,
  none, none, none, none, none, none, none, some w362, some w16, some w381, none, none,
  none, none, some w1900, some w82, none, some w13024, some w684, some w11607, none, none, none, none,
  none, some w2019, some w86, some w7921, some w564, some w7991, none, none, none, none, none, none,
  some w2121, some w90, none, none, none, none, none, none, none, none, none, some w268,
  some w113, none, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w1647, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w14657, none, some w9182, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1141
]
private def group14_pathWords4 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 444690813985, 517983327265, 582407836705, 0,
  728120906785, 0, 0, 251665994770, 298089816850, 371390558530, 444690813970, 517983327250, 582407836690,
  0, 728120906770, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 582407558230, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 700637865880, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23211909921, 27810550817, 32373953569, 36899607585,
  40926139425, 45507564321, 0, 0, 15728006162, 18630681362, 23211909906, 27810550802, 32373953554,
  36899607570, 40926139410, 45507564306, 0, 0, 0, 0, 0, 0,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212995092,
  27793175060, 0, 36899729940, 40926261780, 45489664532, 0, 0, 0, 0,
  0, 27810537797, 32373940549, 36899594565, 40926126405, 45489529157, 0, 0, 0,
  0, 0, 0, 32651744342, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866617, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2306233106, 0, 2843104018, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2736019064
]⟩

private def group14_seed4 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17918738846495, group14_pathWords4, 3, [1, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group14_pathWords4.checked 17918738846495 = true from checked_of_cells (cells := group14_pathCells4) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells5 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w100, some w59, some w1424, none, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w67, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w14, some w448, some w281, some w914,
  some w80, some w982, none, none, some w17, some w377, some w15, some w373, some w254, some w988, some w85, some w1015,
  none, none, none, none, none, none, none, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, none, some w2500, some w162, some w2507, none, none, none, none,
  none, some w638, some w21, some w1691, some w160, some w1950, none, none, none, none, none, none,
  some w693, some w23, none, none, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w9968,
  some w2280, none, none, none, none, some w3134, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w4964, none, none, none, none, some w4760,
  none, none, none, none, none, none, none, none, none, some w7829
]
private def group14_pathWords5 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 444690813985, 517983327265, 582407836705, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23211909921, 27793175585, 32373953569, 36899734305,
  40926266145, 45489668897, 0, 0, 15729124674, 18630681362, 23211909906, 27793175874, 32373957954,
  36899734290, 40926266130, 45489668882, 0, 0, 0, 0, 0, 0,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 0, 36899729700, 40926261540, 45489664292, 0, 0, 0, 0,
  0, 27810533957, 32373936709, 36899590725, 40926122565, 45489525317, 0, 0, 0,
  0, 0, 0, 32651682902, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164417585, 1450812193, 0, 0,
  0, 0, 2843104033, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450812196, 0, 0, 0, 0, 2843095332, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2843095621
]⟩

private def group14_seed5 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17918738846519, group14_pathWords5, 3, [0, 3, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group14_pathWords5.checked 17918738846519 = true from checked_of_cells (cells := group14_pathCells5) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells6 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, some w59, some w1424, none, some w542, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  none, none, none, some w67, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w14, some w4336, some w281, some w9307,
  some w1448, some w141, none, none, some w17, some w377, some w15, some w373, some w254, some w2757, none, some w142,
  none, none, none, some w522, none, none, none, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, some w1541, some w2500, some w162, some w2507, none, none, none, none,
  none, some w146, some w21, some w1691, some w160, some w897, none, none, none, none, none, none,
  some w159, some w3666, none, none, none, none, none, none, none, none, none, some w200,
  some w35, none, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, some w17485, some w4315, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w17484, some w2143, none, none, none, none, none, none,
  none, none, none, some w7271
]
private def group14_pathWords6 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 517983327265, 582407836705, 0,
  728120906785, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23211909921, 27810550817, 32373953569, 36899607585,
  40926139425, 45507564321, 0, 0, 15729124674, 18630681362, 23211909906, 27793175874, 32373957954,
  36400489794, 0, 45507564306, 0, 0, 0, 17807411619, 0, 0,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 32373957924, 36899729700, 40926261540, 45489664292, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36899590725, 40926122565, 45507555621, 0, 0, 0,
  0, 0, 0, 32373936726, 36400468566, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 2040747041,
  2306233121, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2040730198, 2309165654, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309170535
]⟩

private def group14_seed6 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17918738846615, group14_pathWords6, 3, [0, 5, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group14_pathWords6.checked 17918738846615 = true from checked_of_cells (cells := group14_pathCells6) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells7 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, some w59, some w1424, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w72, some w1510, none, some w801, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w14, none, some w2390, some w188,
  some w79, some w41, none, none, some w17, some w377, some w15, none, some w254, some w2757, none, none,
  none, none, none, some w1994, some w319, none, none, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, some w1541, some w12999, some w2214, some w165, none, none, none, none,
  none, some w146, some w21, some w1691, some w160, some w897, none, none, none, none, none, none,
  some w159, some w3666, none, none, none, none, none, none, none, none, none, some w200,
  some w35, none, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w6836,
  none, none, none, some w1089, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w4752, none, some w4760,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1581
]
private def group14_pathWords7 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 517983327265, 582407836705, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  517982987860, 582407497300, 0, 728120889940, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23211909921, 0, 32652022817, 36946990113,
  40926265905, 45507564577, 0, 0, 15729124674, 18630681362, 23211909906, 0, 32373957954,
  36400489794, 0, 0, 0, 0, 0, 18562386339, 22588918179, 0,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 32373957924, 36400489764, 40926122580, 45507555620, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36899590725, 40926122565, 45507555621, 0, 0, 0,
  0, 0, 0, 32373936726, 36400468566, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1114085937, 0, 0, 0,
  2306233377, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2306224420, 0, 2843095332, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2735887992
]⟩

private def group14_seed7 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17918738848407, group14_pathWords7, 3, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group14_pathWords7.checked 17918738848407 = true from checked_of_cells (cells := group14_pathCells7) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells8 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w100, some w59, some w1424, none, some w542, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, some w1510, none, some w67, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w14, some w4336, some w281, some w9307,
  some w1448, some w141, none, none, some w17, some w377, some w15, some w373, some w254, some w2757, none, some w142,
  none, none, none, none, some w319, none, none, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, some w1620, some w2500, some w162, some w2507, none, none, none, none,
  none, some w638, some w21, some w1691, some w160, some w919, none, none, none, none, none, none,
  some w1283, some w12998, none, none, none, none, none, none, none, none, none, some w1468,
  some w35, none, none, none, none, none, none, none, none, none, some w1711, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w6836,
  none, none, none, some w4315, none, some w3134, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1476, none, some w4760,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w12672
]
private def group14_pathWords8 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 444690813985, 517983327265, 582407836705, 0,
  728120906785, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 582407497300, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23211909921, 27810550817, 32373953569, 36899607585,
  40926139425, 45507564321, 0, 0, 15729124674, 18630681362, 23211909906, 27793175874, 32373957954,
  36400489794, 0, 45507564306, 0, 0, 0, 0, 22588918179, 0,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 32373954084, 36899729700, 40926261540, 45489664292, 0, 0, 0, 0,
  0, 27810533957, 32373936709, 36899590725, 40926122565, 45507551541, 0, 0, 0,
  0, 0, 0, 32373953574, 36400485414, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946920039, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41394906744, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1114085937, 0, 0, 0,
  2306233121, 0, 2843104033, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271555876, 0, 2843095332, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2740201080
]⟩

private def group14_seed8 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17918738848535, group14_pathWords8, 3, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 37
  validPaths := (show group14_pathWords8.checked 17918738848535 = true from checked_of_cells (cells := group14_pathCells8) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells9 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, some w59, some w1424, none, some w11, none, none,
  some w26, some w2, some w136, none, some w422, some w8699, none, some w50, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, some w833, some w9455,
  none, some w374, none, none, none, none, none, none, some w34, some w1058, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w1291, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w535, none, none, some w2883, none, none, some w188,
  none, some w41, none, none, none, none, some w3825, none, none, some w607, none, some w88,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w7921, none, some w7991, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w114,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w9088, none, none,
  some w2280, none, none, some w1089, none, some w244, none, none, none, none, some w4309, none,
  none, some w2587, none, some w806, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w4970, none, some w17922, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w10063
]
private def group14_pathWords9 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 517983327265, 582407836705, 0,
  728121033265, 0, 0, 251665994770, 298089816850, 362514326290, 0, 517983327250, 582407836690,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 517983048805, 582407558245, 0, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 582407558230, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 700637865880, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 0, 0, 22657213217, 0, 0, 36946990113,
  0, 45507564577, 0, 0, 0, 0, 22657213202, 0, 0,
  36946990098, 0, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 36899594565, 0, 45489529157, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 610769457, 0, 0, 1450812193, 0, 0,
  2306233377, 0, 2844222241, 0, 0, 0, 0, 1450812178, 0,
  0, 2306233362, 0, 2844222226, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2271420741, 0, 2843095365, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2736866936
]⟩

private def group14_seed9 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17918738854431, group14_pathWords9, 2, [0, 1, 4, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group14_pathWords9.checked 17918738854431 = true from checked_of_cells (cells := group14_pathCells9) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells10 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, some w59, some w1424, none, some w13, none, none,
  none, some w2, some w136, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w211, some w2695,
  none, some w18, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w2883, some w448, some w2390, some w914,
  some w80, some w982, none, none, some w17, some w377, some w3825, none, some w254, some w988, some w85, some w1015,
  none, none, none, none, none, none, none, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, none, none, none, some w165, none, none, none, none,
  none, some w638, some w21, some w1691, some w160, some w1950, none, none, none, none, none, none,
  some w321, some w4593, none, none, none, none, none, none, none, none, none, some w376,
  some w35, none, none, none, none, none, none, none, none, none, some w509, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w2280, none, none, some w250, none, some w10091, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2429, none, some w7829, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2589
]
private def group14_pathWords10 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 517983327265, 582407836705, 0,
  728121033505, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 582407496805, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 22657213217, 27793175585, 32652022817, 36899734305,
  40926266145, 45489668897, 0, 0, 15729124674, 18630681362, 22657213202, 0, 32373957954,
  36899734290, 40926266130, 45489668882, 0, 0, 0, 0, 0, 0,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 0, 0, 0, 45507555620, 0, 0, 0, 0,
  0, 27810533957, 32373936709, 36899590725, 40926122565, 45489525317, 0, 0, 0,
  0, 0, 0, 32373936710, 36400468550, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450812193, 0, 0,
  2271560481, 0, 2843099937, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2271416901, 0, 2843095621, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2735883896
]⟩

private def group14_seed10 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17918738854455, group14_pathWords10, 3, [0, 4, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group14_pathWords10.checked 17918738854455 = true from checked_of_cells (cells := group14_pathCells10) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells11 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, some w59, some w1424, none, some w11, none, none,
  none, some w2, some w136, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, some w1510, none, none, none, none, none, none, none, some w4, some w1244, some w8698,
  none, some w18, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w369, some w2883, none, some w2390, some w188,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w553, none, some w2675, some w266, none, none, none, none, none, none,
  none, none, some w21, some w1691, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w376,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w9972,
  some w2280, none, some w24190, some w1089, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w4964, none, some w515, some w4752, none, none,
  none, none, none, none, none, none, some w6058, some w2429, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1230
]
private def group14_pathWords11 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 517983327265, 582407836705, 0,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 582407497300, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987845, 582407497285, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630681377, 22657213217, 0, 32652022817, 36946990113,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23212994852,
  0, 32651683412, 36946650708, 0, 0, 0, 0, 0, 0,
  0, 0, 32373936709, 36899590725, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1182376737, 1450812193, 0, 2040751137,
  2306233377, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450812196, 0, 2023371044, 2306224420, 0, 0, 0, 0, 0,
  0, 0, 0, 2040730181, 2271416901, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309165671
]⟩

private def group14_seed11 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17918738856471, group14_pathWords11, 2, [0, 3, 4, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group14_pathWords11.checked 17918738856471 = true from checked_of_cells (cells := group14_pathCells11) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells12 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w100, none, some w721, none, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w97, none, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w173, none, some w758,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w14, some w448, some w281, some w914,
  some w80, some w982, none, none, some w17, some w377, some w15, some w373, none, some w988, some w85, some w1015,
  none, none, none, none, none, some w277, none, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, none, some w2500, some w162, some w2507, none, none, none, none,
  none, some w638, some w21, some w649, none, some w1100, none, none, none, none, none, none,
  some w693, some w23, some w1175, some w1195, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, none, some w250, none, some w3134, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w17563, none, some w25638, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group14_pathWords12 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 444690813985, 0, 591149754145, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 728116573270, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23211909921, 27793175585, 32373953569, 36899734305,
  40926266145, 45489668897, 0, 0, 15729124674, 18630681362, 23211909906, 27793175874, 0,
  36899734290, 40926266130, 45489668882, 0, 0, 0, 0, 0, 27181681059,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 0, 36899729700, 40926261540, 45489664292, 0, 0, 0, 0,
  0, 27810533957, 32373936709, 36400468549, 0, 45507285829, 0, 0, 0,
  0, 0, 0, 32651682902, 36946650198, 40921805910, 45507285846, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 0,
  2271560481, 0, 2843104033, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2305954646, 0, 2842825558, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group14_seed12 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17918738907959, group14_pathWords12, 3, [0, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group14_pathWords12.checked 17918738907959 = true from checked_of_cells (cells := group14_pathCells12) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells13 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w797, some w59, some w1424, none, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w97, none, some w790, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, some w173, none, some w758,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w14, some w448, some w2390, some w914,
  some w80, some w982, none, none, some w17, some w377, some w15, some w1550, some w254, some w988, some w85, some w1015,
  none, none, none, none, none, some w277, none, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, none, some w10228, some w1403, some w165, none, none, none, none,
  none, some w638, some w21, some w1691, some w160, some w1950, none, none, none, none, none, none,
  some w693, some w23, some w1175, some w7990, none, none, none, none, none, none, none, some w1355,
  some w35, none, none, none, none, none, none, none, none, none, some w1449, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, none, some w250, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1140, none, some w2329, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w4551
]
private def group14_pathWords13 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 434926880545, 517983327265, 582407836705, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 0, 728116573780, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 728116573270, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23211909921, 27793175585, 32652022817, 36899734305,
  40926266145, 45489668897, 0, 0, 15729124674, 18630681362, 23211909906, 27182930034, 32373957954,
  36899734290, 40926266130, 45489668882, 0, 0, 0, 0, 0, 27181681059,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 0, 36895274580, 40921806420, 45507555620, 0, 0, 0, 0,
  0, 27810533957, 32373936709, 36899590725, 40926122565, 45489525317, 0, 0, 0,
  0, 0, 0, 32651682902, 36946650198, 40921805910, 45485208662, 0, 0,
  0, 0, 0, 0, 0, 36946990119, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41396028024, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 0,
  2271560481, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309170262, 0, 2844205366, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2741322360
]⟩

private def group14_seed13 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17918738911799, group14_pathWords13, 3, [0, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 39
  validPaths := (show group14_pathWords13.checked 17918738911799 = true from checked_of_cells (cells := group14_pathCells13) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells14 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w182, some w59, some w1424, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  none, some w97, none, some w801, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w14, some w4146, some w2390, some w188,
  some w79, some w41, none, none, some w17, some w377, some w15, none, some w254, some w2757, none, none,
  none, none, none, some w522, none, some w277, none, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, some w1541, some w12999, some w2214, some w165, none, none, none, none,
  none, some w146, some w21, some w1691, some w160, some w897, none, none, none, none, none, none,
  some w159, some w3666, none, none, none, none, none, none, none, none, none, some w1355,
  some w35, none, none, none, none, none, none, none, none, none, some w1449, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w17252,
  none, none, none, some w1089, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w4752, none, some w4760,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w4551
]
private def group14_pathWords14 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434906896945, 517983327265, 582407836705, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 591146415700, 0, 728120889940, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23211909921, 27181685297, 32652022817, 36946990113,
  40926265905, 45507564577, 0, 0, 15729124674, 18630681362, 23211909906, 0, 32373957954,
  36400489794, 0, 0, 0, 0, 0, 17807411619, 0, 27181681059,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 32373957924, 36400489764, 40926122580, 45507555620, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36899590725, 40926122565, 45507555621, 0, 0, 0,
  0, 0, 0, 32373936726, 36400468566, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946990119, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41396028024, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1160223281, 0, 0, 0,
  2306233377, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2306224420, 0, 2843095332, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2741322360
]⟩

private def group14_seed14 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17918738911895, group14_pathWords14, 3, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group14_pathWords14.checked 17918738911895 = true from checked_of_cells (cells := group14_pathCells14) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells15 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, some w59, some w1424, none, some w542, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w97, none, some w67, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w14, some w4336, some w281, some w9307,
  some w1448, some w141, none, none, some w17, some w377, some w15, some w373, some w254, some w2757, none, some w142,
  none, none, none, none, none, some w277, none, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, none, some w2500, some w162, some w2507, none, none, none, none,
  none, some w638, some w21, some w1691, some w160, some w1950, none, none, none, none, none, none,
  some w693, some w23, none, some w5878, none, none, none, none, none, none, none, some w1355,
  some w35, none, none, none, none, none, none, none, none, none, some w1449, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w17254,
  none, none, none, some w4315, none, some w3134, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1476, none, some w4760,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w4551
]
private def group14_pathWords15 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 517983327265, 582407836705, 0,
  728120906785, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23211909921, 27810550817, 32373953569, 36899607585,
  40926139425, 45507564321, 0, 0, 15729124674, 18630681362, 23211909906, 27793175874, 32373957954,
  36400489794, 0, 45507564306, 0, 0, 0, 0, 0, 27181681059,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 0, 36899729700, 40926261540, 45489664292, 0, 0, 0, 0,
  0, 27810533957, 32373936709, 36899590725, 40926122565, 45489525317, 0, 0, 0,
  0, 0, 0, 32651682902, 36946650198, 0, 45507298614, 0, 0,
  0, 0, 0, 0, 0, 36946990119, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41396028024, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1161467681, 0, 0, 0,
  2306233121, 0, 2843104033, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271555876, 0, 2843095332, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2741322360
]⟩

private def group14_seed15 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17918738912023, group14_pathWords15, 3, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group14_pathWords15.checked 17918738912023 = true from checked_of_cells (cells := group14_pathCells15) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells16 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w182, some w59, some w1424, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, some w1510, none, some w790, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w14, some w4146, some w2390, some w188,
  some w79, some w41, none, none, some w17, some w377, some w15, none, some w254, some w2757, none, none,
  none, none, none, some w1967, some w319, some w277, none, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, some w2675, some w266, some w1403, some w165, none, none, none, none,
  none, some w638, some w21, some w1691, some w160, some w1950, none, none, none, none, none, none,
  some w693, some w23, none, none, none, none, none, none, none, none, none, some w1355,
  some w35, none, none, none, none, none, none, none, none, none, some w1449, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w6836,
  none, none, none, some w1089, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w4752, none, some w4760,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w4551
]
private def group14_pathWords16 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 434906896945, 517983327265, 582407836705, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 582407497300, 0, 728116573780, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23211909921, 27181685297, 32652022817, 36946990113,
  40926265905, 45507564577, 0, 0, 15729124674, 18630681362, 23211909906, 0, 32373957954,
  36400489794, 0, 0, 0, 0, 0, 18625300899, 22588918179, 27181681059,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 32651683412, 36946650708, 40921806420, 45507555620, 0, 0, 0, 0,
  0, 27810533957, 32373936709, 36899590725, 40926122565, 45489525317, 0, 0, 0,
  0, 0, 0, 32651682902, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946990119, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41396028024, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1114085937, 0, 0, 0,
  2306233377, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2306224420, 0, 2843095332, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2741322360
]⟩

private def group14_seed16 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17918738913815, group14_pathWords16, 3, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group14_pathWords16.checked 17918738913815 = true from checked_of_cells (cells := group14_pathCells16) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells17 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, some w182, some w59, some w1424, none, some w11, none, none,
  none, some w2, some w136, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w97, none, some w790, none, none, none, none, none, some w4, some w211, some w1176,
  none, some w18, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w369, some w2883, none, none, some w188,
  none, some w41, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w553, none, none, some w10228, none, some w165, none, none, none, none,
  none, none, none, some w1691, none, some w1950, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w37,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w9972,
  some w2280, none, none, some w1089, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w4964, none, none, some w4752, none, some w4760,
  none, none, none, none, none, none, none, some w2429, none, some w7829, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w4551
]
private def group14_pathWords17 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 434906896945, 517983327265, 582407836705, 0,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 0, 728116573780, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 591146415685, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630681377, 22657213217, 0, 0, 36946990113,
  0, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23212994852,
  0, 0, 36895274580, 0, 45507555620, 0, 0, 0, 0,
  0, 0, 0, 36899590725, 0, 45489525317, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1182376737, 1450812193, 0, 0,
  2306233377, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450812196, 0, 0, 2306224420, 0, 2843095332, 0, 0, 0,
  0, 0, 0, 0, 2271416901, 0, 2843095621, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2741322360
]⟩

private def group14_seed17 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17918738919959, group14_pathWords17, 2, [0, 3, 4, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group14_pathWords17.checked 17918738919959 = true from checked_of_cells (cells := group14_pathCells17) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells18 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, none, some w107, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w72, some w1510, none, some w705, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w173, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w14, none, none, some w1586,
  some w418, some w41, none, none, some w17, some w377, some w15, none, none, some w246, none, none,
  none, none, none, some w1994, some w319, none, none, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, some w352, some w1388, some w1239, some w2993, none, none, none, none,
  none, some w146, some w21, some w649, none, some w189, none, none, none, none, none, none,
  some w159, some w3666, some w181, some w1003, none, none, none, none, none, none, none, some w200,
  some w35, none, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w6836,
  none, none, none, some w1089, none, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w2162, none, some w642,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1581
]
private def group14_pathWords18 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 0, 591152960545, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  517982987860, 582407497300, 0, 728117618260, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23211909921, 0, 0, 36947060001,
  41397146657, 45507564577, 0, 0, 15729124674, 18630681362, 23211909906, 0, 0,
  36947060034, 0, 0, 0, 0, 0, 18562386339, 22588918179, 0,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 32373936724, 36947060004, 40922850900, 45507351124, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36400468549, 0, 45507351109, 0, 0, 0,
  0, 0, 0, 32373936726, 36400468566, 40922850390, 45507351126, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1114085937, 0, 0, 0,
  2306233377, 0, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2275029284, 0, 2844209444, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2735887992
]⟩

private def group14_seed18 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17918738975383, group14_pathWords18, 3, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group14_pathWords18.checked 17918738975383 = true from checked_of_cells (cells := group14_pathCells18) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells19 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w59, some w1424, none, some w1046, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  none, none, none, some w801, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, some w173, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w14, none, some w2390, some w7920,
  some w1483, some w8628, none, none, some w17, some w377, some w15, none, some w254, some w2757, none, some w1695,
  none, none, none, some w522, none, none, none, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, some w1541, some w12999, some w2214, some w165, none, none, none, none,
  none, some w146, some w21, some w1691, some w160, some w897, none, none, none, none, none, none,
  some w159, some w3666, some w181, some w1003, none, none, none, none, none, none, none, some w200,
  some w35, none, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w4964, some w6050, none, none, none, some w4760,
  none, none, none, none, none, some w11094, none, none, none, some w14833, none, none,
  none, none, none, none, none, none, none, some w17917
]
private def group14_pathWords19 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 517983327265, 582407836705, 0,
  728117957665, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 0, 0, 728120889940, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23211909921, 0, 32652022817, 36896658465,
  40923190305, 45486593057, 0, 0, 15729124674, 18630681362, 23211909906, 0, 32373957954,
  36400489794, 0, 45507372354, 0, 0, 0, 17807411619, 0, 0,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 32373957924, 36400489764, 40926122580, 45507555620, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36899590725, 40926122565, 45507555621, 0, 0, 0,
  0, 0, 0, 32373936726, 36400468566, 40922850390, 45507351126, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450812196, 1738158372, 0, 0, 0, 2843095332, 0, 0, 0,
  0, 0, 1738158373, 0, 0, 0, 2843095333, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2842890838
]⟩

private def group14_seed19 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17918738977431, group14_pathWords19, 3, [3, 4, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group14_pathWords19.checked 17918738977431 = true from checked_of_cells (cells := group14_pathCells19) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells20 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, some w59, some w1424, none, some w1046, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, some w1510, none, some w705, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, some w173, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w14, none, some w2390, some w7920,
  some w1483, some w8628, none, none, some w17, some w377, some w15, none, some w254, some w2757, none, some w1695,
  none, none, none, none, some w319, none, none, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, some w2675, some w7919, some w1239, some w165, none, none, none, none,
  none, some w638, some w21, some w1691, some w160, some w1950, none, none, none, none, none, none,
  some w693, some w2295, some w181, some w2350, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w6836,
  none, none, none, some w6059, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w4752, none, some w4760,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group14_pathWords20 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 517983327265, 582407836705, 0,
  728117957665, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 582407497300, 0, 728117618260, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23211909921, 0, 32652022817, 36896658465,
  40923190305, 45486593057, 0, 0, 15729124674, 18630681362, 23211909906, 0, 32373957954,
  36400489794, 0, 45507372354, 0, 0, 0, 0, 22588918179, 0,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 32651683412, 36896319060, 40922850900, 45507555620, 0, 0, 0, 0,
  0, 27810533957, 32373936709, 36899590725, 40926122565, 45489525317, 0, 0, 0,
  0, 0, 0, 32651682902, 36896318550, 40922850390, 45486253142, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1114085937, 0, 0, 0,
  2268484641, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2306224420, 0, 2843095332, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group14_seed20 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17918738979351, group14_pathWords20, 3, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group14_pathWords20.checked 17918738979351 = true from checked_of_cells (cells := group14_pathCells20) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells21 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, none, some w107, none, some w11, none, none,
  some w26, some w2, some w136, none, none, some w473, none, some w50, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, some w833, some w9455,
  none, some w5634, none, none, none, none, none, none, some w34, some w1058, none, some w457,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w1291, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w535, none, none, some w2883, none, none, some w2814,
  none, some w41, none, none, none, none, some w3825, none, none, some w11449, none, some w88,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1978, none, some w739, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w114,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w9088, none, none,
  some w2280, none, none, some w1089, none, some w545, none, none, none, none, some w4309, none,
  none, some w2587, none, some w1418, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w17565, none, some w17919, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w10063
]
private def group14_pathWords21 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 0, 591152960545, 0,
  728121033265, 0, 0, 251665994770, 298089816850, 362514326290, 0, 0, 591152960530,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 517983048805, 582407558245, 0, 728117679205, 0, 0, 0, 0,
  0, 0, 517983048790, 582407558230, 0, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 700637865880, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 0, 0, 22657213217, 0, 0, 36947059745,
  0, 45507564577, 0, 0, 0, 0, 22657213202, 0, 0,
  36947059730, 0, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 36400472389, 0, 45507354949, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 610769457, 0, 0, 1450812193, 0, 0,
  2306233377, 0, 2742440993, 0, 0, 0, 0, 1450812178, 0,
  0, 2306233362, 0, 2742440978, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2306023749, 0, 2842894661, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2736866936
]⟩

private def group14_seed21 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17918738981407, group14_pathWords21, 2, [0, 1, 4, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group14_pathWords21.checked 17918738981407 = true from checked_of_cells (cells := group14_pathCells21) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells22 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, none, some w107, none, some w11, none, none,
  none, some w2, some w136, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, some w1510, none, some w705, none, none, none, none, none, some w4, some w1244, some w8698,
  none, some w7514, none, none, none, none, none, none, some w5, some w173, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w369, some w2883, none, none, some w2814,
  none, some w41, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w553, none, none, some w7919, none, some w8627, none, none, none, none,
  none, none, none, some w649, none, some w189, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w37,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w9972,
  some w2280, none, none, some w1089, none, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w4964, none, none, some w2162, none, some w642,
  none, none, none, none, none, none, none, some w7796, none, some w9181, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2589
]
private def group14_pathWords22 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 0, 591152960545, 0,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 582407497300, 0, 728117618260, 0, 0, 0, 0, 0,
  444690797125, 517982987845, 582407497285, 0, 728117618245, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630681377, 22657213217, 0, 0, 36947059745,
  0, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23212994852,
  0, 0, 36896319060, 0, 45486253652, 0, 0, 0, 0,
  0, 0, 0, 36400468549, 0, 45507351109, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1182376737, 1450812193, 0, 0,
  2306233377, 0, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450812196, 0, 0, 2275029284, 0, 2844209444, 0, 0, 0,
  0, 0, 0, 0, 2306019909, 0, 2842890821, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2735883896
]⟩

private def group14_seed22 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17918738983447, group14_pathWords22, 2, [0, 3, 4, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group14_pathWords22.checked 17918738983447 = true from checked_of_cells (cells := group14_pathCells22) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells23 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, some w59, some w1424, none, some w1046, none, none,
  none, some w2, some w136, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w211, some w2695,
  none, some w18, none, none, none, none, none, none, some w5, some w173, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w2883, none, some w2390, some w7920,
  some w1483, some w8628, none, none, some w17, some w377, some w3825, none, some w254, some w2757, none, some w1695,
  none, none, none, none, none, none, none, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, none, none, none, some w165, none, none, none, none,
  none, some w638, some w21, some w1691, some w160, some w1950, none, none, none, none, none, none,
  some w321, some w4593, some w181, some w1487, none, none, none, none, none, none, none, some w376,
  some w35, none, none, none, none, none, none, none, none, none, some w509, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w2280, none, none, some w6059, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2429, none, some w9181, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2589
]
private def group14_pathWords23 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 517983327265, 582407836705, 0,
  728117957665, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 582407496805, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 22657213217, 0, 32652022817, 36896658465,
  40923190305, 45486593057, 0, 0, 15729124674, 18630681362, 22657213202, 0, 32373957954,
  36400489794, 0, 45507372354, 0, 0, 0, 0, 0, 0,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 0, 0, 0, 45507555620, 0, 0, 0, 0,
  0, 27810533957, 32373936709, 36899590725, 40926122565, 45489525317, 0, 0, 0,
  0, 0, 0, 32373936710, 36400468550, 40922850390, 45507351110, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450812193, 0, 0,
  2268484641, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2271416901, 0, 2842890821, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2735883896
]⟩

private def group14_seed23 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17918738985495, group14_pathWords23, 3, [0, 4, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group14_pathWords23.checked 17918738985495 = true from checked_of_cells (cells := group14_pathCells23) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells24 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w182, none, some w107, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  none, some w97, none, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w173, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w14, some w4146, none, some w1586,
  some w418, some w41, none, none, some w17, some w377, some w15, none, none, some w246, none, none,
  none, none, none, some w522, none, some w277, none, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, some w352, some w1388, some w343, some w2993, none, none, none, none,
  none, some w146, some w21, some w649, none, some w189, none, none, none, none, none, none,
  some w159, some w3666, some w181, some w1003, none, none, none, none, none, none, none, some w200,
  some w35, none, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w17252,
  none, some w149, none, some w1089, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w6050, none, some w2162, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w17564
]
private def group14_pathWords24 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434906896945, 0, 591152960545, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 591146415700, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23211909921, 27181685297, 0, 36947060001,
  41397146657, 45507564577, 0, 0, 15729124674, 18630681362, 23211909906, 0, 0,
  36947060034, 0, 0, 0, 0, 0, 17807411619, 0, 27181681059,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 32373936724, 36947060004, 41390601812, 45507351124, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36400468549, 0, 45507351109, 0, 0, 0,
  0, 0, 0, 32373936726, 36400468566, 40922850390, 45507351126, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1160223281, 0, 1737073441, 0,
  2306233377, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1738158372, 0, 2275029284, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2306019926
]⟩

private def group14_seed24 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17918739038871, group14_pathWords24, 3, [0, 3, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group14_pathWords24.checked 17918739038871 = true from checked_of_cells (cells := group14_pathCells24) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells25 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w182, none, some w107, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, some w1510, none, some w705, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w173, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w14, some w4146, none, some w1366,
  some w418, some w41, none, none, some w17, some w377, some w15, none, none, some w246, none, none,
  none, none, none, some w1967, some w319, some w277, none, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, some w2675, some w7919, some w1239, some w8627, none, none, none, none,
  none, some w638, some w21, some w649, none, some w189, none, none, none, none, none, none,
  some w693, some w2295, some w181, some w2350, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w6836,
  none, none, none, some w1089, none, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w2162, none, some w642,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group14_pathWords25 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 434906896945, 0, 591152960545, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 582407497300, 0, 728117618260, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23211909921, 27181685297, 0, 36899734065,
  41397146657, 45507564577, 0, 0, 15729124674, 18630681362, 23211909906, 0, 0,
  36947060034, 0, 0, 0, 0, 0, 18625300899, 22588918179, 27181681059,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 32651683412, 36896319060, 40922850900, 45486253652, 0, 0, 0, 0,
  0, 27810533957, 32373936709, 36400468549, 0, 45507351109, 0, 0, 0,
  0, 0, 0, 32651682902, 36896318550, 40922850390, 45486253142, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1114085937, 0, 0, 0,
  2306233377, 0, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2275029284, 0, 2844209444, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group14_seed25 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17918739040791, group14_pathWords25, 3, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group14_pathWords25.checked 17918739040791 = true from checked_of_cells (cells := group14_pathCells25) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells26 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w182, some w59, some w1424, none, some w1046, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w97, none, some w790, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, some w173, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w14, some w4146, some w2390, some w7920,
  some w1483, some w8628, none, none, some w17, some w377, some w15, none, some w254, some w2757, none, some w1695,
  none, none, none, none, none, some w277, none, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, none, some w10228, some w1403, some w165, none, none, none, none,
  none, some w638, some w21, some w1691, some w160, some w1950, none, none, none, none, none, none,
  some w693, some w2295, some w181, some w2350, none, none, none, none, none, none, none, some w1355,
  some w35, none, none, none, none, none, none, none, none, none, some w1449, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, none, some w6059, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1372, none, some w2329, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w4551
]
private def group14_pathWords26 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434906896945, 517983327265, 582407836705, 0,
  728117957665, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 0, 728116573780, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23211909921, 27181685297, 32652022817, 36896658465,
  40923190305, 45486593057, 0, 0, 15729124674, 18630681362, 23211909906, 0, 32373957954,
  36400489794, 0, 45507372354, 0, 0, 0, 0, 0, 27181681059,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 0, 36895274580, 40921806420, 45507555620, 0, 0, 0, 0,
  0, 27810533957, 32373936709, 36899590725, 40926122565, 45489525317, 0, 0, 0,
  0, 0, 0, 32651682902, 36896318550, 40922850390, 45486253142, 0, 0,
  0, 0, 0, 0, 0, 36946990119, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41396028024, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 0,
  2268484641, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2268144726, 0, 2844205366, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2741322360
]⟩

private def group14_seed26 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17918739042839, group14_pathWords26, 3, [0, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group14_pathWords26.checked 17918739042839 = true from checked_of_cells (cells := group14_pathCells26) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells27 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, some w182, none, some w107, none, some w11, none, none,
  none, some w2, some w136, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w97, none, none, none, none, none, none, none, some w4, some w211, some w1176,
  none, some w1913, none, none, none, none, none, none, some w5, some w173, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w2883, some w4146, none, some w2814,
  none, some w41, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w638, none, some w649, none, some w189, none, none, none, none, none, none,
  none, some w4593, none, some w1487, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w37,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w2280, some w149, none, some w1089, none, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w5487, none, some w7796, none, some w9181, none, none,
  none, none, none, none, none, some w14655, none, some w14832, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2589
]
private def group14_pathWords27 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 434906896945, 0, 591152960545, 0,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 591146415685, 0, 728117617765, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 22657213217, 27181685297, 0, 36947059745,
  0, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27810533957, 0, 36400468549, 0, 45507351109, 0, 0, 0,
  0, 0, 0, 0, 36400468550, 0, 45507351110, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450812193, 1737073441, 0,
  2306233377, 0, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1738158661, 0, 2306019909, 0, 2842890821, 0, 0,
  0, 0, 0, 0, 0, 2306019910, 0, 2842890822, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2735883896
]⟩

private def group14_seed27 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17918739046935, group14_pathWords27, 2, [0, 4, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group14_pathWords27.checked 17918739046935 = true from checked_of_cells (cells := group14_pathCells27) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells28 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w84, none, some w721, none, some w13, none, none,
  none, some w2, none, some w83, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w97, none, none, none, none, none, none, none, some w4, none, some w127,
  none, none, none, none, none, none, none, none, some w5, some w173, none, some w758,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w202, some w2442, none, some w914,
  some w80, some w982, none, none, some w17, some w377, some w203, some w2494, none, some w988, some w85, some w1015,
  none, none, none, none, none, some w277, none, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, none, some w407, some w343, none, none, none, none, none,
  none, some w638, some w21, some w649, some w896, some w1100, none, none, none, none, none, none,
  some w693, some w23, some w1175, some w7990, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, none, some w250, none, some w1944, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1140, none, some w2206, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group14_pathWords28 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 434991899425, 0, 591149754145, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 728116573270, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 22675039009, 27187061537, 0, 36899734305,
  40926266145, 45489668897, 0, 0, 15729124674, 18630681362, 22675038994, 27187061522, 0,
  36899734290, 40926266130, 45489668882, 0, 0, 0, 0, 0, 27181681059,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 0, 36946736724, 41390601812, 0, 0, 0, 0, 0,
  0, 27810533957, 32373936709, 36400468549, 41390589797, 45507285829, 0, 0, 0,
  0, 0, 0, 32651682902, 36946650198, 40921805910, 45485208662, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 0,
  2271560481, 0, 2844214049, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309170262, 0, 2844206166, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group14_seed28 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17918739169847, group14_pathWords28, 3, [0, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group14_pathWords28.checked 17918739169847 = true from checked_of_cells (cells := group14_pathCells28) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells29 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, some w84, none, some w107, none, some w11, none, none,
  some w26, some w2, some w285, some w83, none, some w473, none, some w50, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, none, some w694,
  none, none, none, none, none, none, none, none, some w34, some w1058, none, some w457,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w1291, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w535, none, none, none, some w2442, none, some w1366,
  none, some w41, none, none, none, none, none, some w2494, none, some w2501, none, some w88,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w15216, none, some w15472, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w114,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1813, none, none,
  none, some w149, none, some w1089, none, some w545, none, none, none, none, none, some w312,
  none, some w2587, none, some w1418, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w3261, none, some w17918, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1141
]
private def group14_pathWords29 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 434991899425, 0, 591152960545, 0,
  728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 434991899410, 0, 591152960530,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 591147386725, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 582407558230, 0, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 700637865880, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 0, 0, 0, 27187061537, 0, 36899734065,
  0, 45507564577, 0, 0, 0, 0, 0, 27187061522, 0,
  36899733810, 0, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 36896379990, 0, 45486314582, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 611883569, 0, 0, 0, 1737073441, 0,
  2306233377, 0, 2742440993, 0, 0, 0, 0, 0, 1737073426,
  0, 2306233362, 0, 2742440978, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2268206166, 0, 2842891350, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2736019064
]⟩

private def group14_seed29 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17918739235359, group14_pathWords29, 2, [0, 1, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group14_pathWords29.checked 17918739235359 = true from checked_of_cells (cells := group14_pathCells29) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells30 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w84, none, some w107, none, some w13, none, none,
  none, some w2, none, some w83, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, some w127,
  none, none, none, none, none, none, none, none, some w5, some w173, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w202, some w2442, none, some w914,
  some w80, some w982, none, none, some w17, some w377, some w203, some w2494, none, some w988, some w85, some w1015,
  none, none, none, none, none, none, none, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, none, none, none, none, none, none, none, none,
  none, some w638, some w21, some w649, some w896, some w189, none, none, none, none, none, none,
  some w693, some w2295, some w181, some w2350, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w7773, some w149, none, some w250, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w5487, none, some w7796, none, none, none, none,
  none, none, none, none, none, some w1372
]
private def group14_pathWords30 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 434991899425, 0, 591152960545, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 22675039009, 27187061537, 0, 36899734305,
  40926266145, 45489668897, 0, 0, 15729124674, 18630681362, 22675038994, 27187061522, 0,
  36899734290, 40926266130, 45489668882, 0, 0, 0, 0, 0, 0,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27810533957, 32373936709, 36400468549, 41390589797, 45507351109, 0, 0, 0,
  0, 0, 0, 32651682902, 36896318550, 40922850390, 45486253142, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1417257761, 1737073441, 0,
  2271560481, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1738158661, 0, 2306019909, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2268144726
]⟩

private def group14_seed30 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17918739235383, group14_pathWords30, 3, [0, 4, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group14_pathWords30.checked 17918739235383 = true from checked_of_cells (cells := group14_pathCells30) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells31 : List (Option (WordWitness 10)) := [
  none, some w658, some w1, some w3, some w1207, some w84, none, some w107, none, some w11, none, none,
  none, some w2, none, some w83, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, some w1510, none, some w705, none, none, none, none, none, some w4, none, some w252,
  none, none, none, none, none, none, none, none, some w5, some w173, none, some w91,
  none, none, none, none, none, none, none, some w186, none, none, none, none,
  none, none, none, none, none, none, some w429, some w9495, none, none, none, none,
  none, none, none, none, none, some w530, none, none, none, none, none, none,
  none, none, none, none, none, some w12758, some w488, some w369, some w202, some w2442, none, some w1366,
  some w418, some w41, none, none, some w17, some w377, some w203, some w2494, none, some w246, none, none,
  none, none, none, none, some w3056, none, none, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, some w2675, some w7919, some w1239, some w8627, none, none, none, none,
  none, some w638, some w21, some w649, some w3679, some w189, none, none, none, none, none, none,
  some w693, some w2295, some w181, some w2350, none, none, none, none, none, none, none, some w2502,
  some w2024, none, none, none, none, none, none, none, none, none, some w2546, some w1769,
  none, none, none, none, none, none, none, none, none, some w13166, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, none, some w1089, none, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w12573, none, some w2874, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w11189
]
private def group14_pathWords31 : PathTable 10 := ⟨#[
  0, 164625947185, 251665994785, 298089816865, 369979071025, 434991899425, 0, 591152960545, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 582407497300, 0, 728117618260, 0, 0, 0, 0, 0,
  444690797125, 0, 591146411845, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146411335, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249559160, 700388296600, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700388296585,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10289125937, 15728006177, 18630681377, 22675039009, 27187061537, 0, 36899734065,
  41397146657, 45507564577, 0, 0, 15729124674, 18630681362, 22675038994, 27187061522, 0,
  36947060034, 0, 0, 0, 0, 0, 0, 23123691939, 0,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 32651683412, 36896319060, 40922850900, 45486253652, 0, 0, 0, 0,
  0, 27810533957, 32373936709, 36400468549, 41390597957, 45507351109, 0, 0, 0,
  0, 0, 0, 32651682902, 36896318550, 40922850390, 45486253142, 0, 0,
  0, 0, 0, 0, 0, 36946732359, 41390597447, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391903864, 43774268536,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774268537, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 0,
  2306233377, 0, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2275029286, 0, 2844209446, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737198200
]⟩

private def group14_seed31 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17918739237399, group14_pathWords31, 3, [0, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group14_pathWords31.checked 17918739237399 = true from checked_of_cells (cells := group14_pathCells31) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells32 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1362, some w84, none, some w107, none, some w11, none, none,
  none, some w2, some w1361, some w83, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w211, some w2695,
  none, some w1913, none, none, none, none, none, none, some w5, some w173, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w18192, some w2442, none, some w2814,
  none, some w41, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w638, none, some w649, none, some w189, none, none, none, none, none, none,
  none, some w4593, none, some w1487, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w37,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w7773, some w23814, none, some w1089, none, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w5487, none, some w7796, none, some w9181, none, none,
  none, none, none, none, none, some w14655, none, some w14832, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2589
]
private def group14_pathWords32 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 370567389985, 434991899425, 0, 591152960545, 0,
  728121033265, 0, 0, 0, 298089816850, 370567389970, 434991899410, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 582407496805, 0, 728117617765, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 23160529697, 27187061537, 0, 36947059745,
  0, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27810533957, 0, 36400468549, 0, 45507351109, 0, 0, 0,
  0, 0, 0, 0, 36400468550, 0, 45507351110, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1417257761, 1685693217, 0,
  2306233377, 0, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1738158661, 0, 2306019909, 0, 2842890821, 0, 0,
  0, 0, 0, 0, 0, 2306019910, 0, 2842890822, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2735883896
]⟩

private def group14_seed32 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17918739243543, group14_pathWords32, 2, [0, 4, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group14_pathWords32.checked 17918739243543 = true from checked_of_cells (cells := group14_pathCells32) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells33 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w84, none, some w107, none, some w11, none, none,
  none, some w2, none, some w83, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w97, none, none, none, none, none, none, none, some w4, none, some w127,
  none, none, none, none, none, none, none, none, some w5, some w173, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w202, some w2442, none, some w1366,
  some w418, some w41, none, none, some w17, some w377, some w203, some w2494, none, some w246, none, none,
  none, none, none, none, none, some w277, none, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, none, some w407, some w343, none, none, none, none, none,
  none, some w638, some w21, some w649, some w896, some w189, none, none, none, none, none, none,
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
private def group14_pathWords33 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434991899425, 0, 591152960545, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 22675039009, 27187061537, 0, 36899734065,
  41397146657, 45507564577, 0, 0, 15729124674, 18630681362, 22675038994, 27187061522, 0,
  36947060034, 0, 0, 0, 0, 0, 0, 0, 27181681059,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 0, 36946736724, 41390601812, 0, 0, 0, 0, 0,
  0, 27810533957, 32373936709, 36400468549, 41390589797, 45507351109, 0, 0, 0,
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

private def group14_seed33 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17918739300887, group14_pathWords33, 3, [0, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group14_pathWords33.checked 17918739300887 = true from checked_of_cells (cells := group14_pathCells33) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells34 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w1606, none, none, none, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, none, none, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w14, some w302, some w281, some w914,
  some w80, some w982, none, none, some w17, some w377, some w15, some w303, none, some w988, some w85, some w1015,
  none, none, none, none, none, none, none, some w362, some w16, some w381, none, none,
  none, none, some w553, some w7868, none, some w2500, some w162, some w2507, none, none, none, none,
  none, some w638, some w21, some w649, none, none, none, none, none, none, none, none,
  some w693, some w23, some w1250, none, none, none, none, none, none, none, none, some w286,
  some w35, none, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w9096,
  some w2280, some w8393, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w14530, some w6050, none, none, none, none,
  none, none, none, none, none, some w5487
]
private def group14_pathWords34 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 435815068705, 0, 0, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23211909921, 27238441761, 32373953569, 36899734305,
  40926266145, 45489668897, 0, 0, 15729124674, 18630681362, 23211909906, 27238441746, 0,
  36899734290, 40926266130, 45489668882, 0, 0, 0, 0, 0, 0,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27239526692, 0, 36899729700, 40926261540, 45489664292, 0, 0, 0, 0,
  0, 27810533957, 32373936709, 36400468549, 0, 0, 0, 0, 0,
  0, 0, 0, 32651682902, 36946650198, 41390589302, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1165599521, 1450812193, 1702470433, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1469722916, 1738158372, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1738158661
]⟩

private def group14_seed34 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17918739366711, group14_pathWords34, 3, [0, 3, 4, 5]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group14_pathWords34.checked 17918739366711 = true from checked_of_cells (cells := group14_pathCells34) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells35 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w182, none, some w107, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, some w97, none, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w173, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w14, some w302, none, some w2212,
  some w418, some w41, none, none, some w17, some w377, some w15, some w303, none, some w246, none, none,
  none, none, none, none, none, some w277, none, some w362, some w16, some w381, none, none,
  none, none, some w553, some w7868, none, some w407, some w343, none, none, none, none, none,
  none, some w638, some w21, some w649, none, some w189, none, none, none, none, none, none,
  some w693, some w2295, some w181, some w2350, none, none, none, none, none, none, none, some w286,
  some w35, none, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w8393, none, some w1089, none, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1372, none, some w6083, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2018
]
private def group14_pathWords35 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434906896945, 0, 591152960545, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 591146415700, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23211909921, 27238441761, 0, 36947055649,
  41397146657, 45507564577, 0, 0, 15729124674, 18630681362, 23211909906, 27238441746, 0,
  36947060034, 0, 0, 0, 0, 0, 0, 0, 27181681059,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27239526692, 0, 36946736724, 41390601812, 0, 0, 0, 0, 0,
  0, 27810533957, 32373936709, 36400468549, 0, 45507351109, 0, 0, 0,
  0, 0, 0, 32651682902, 36896318550, 40922850390, 45486253142, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1702470433, 0,
  2306233377, 0, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2268144726, 0, 2842895446, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2735883640
]⟩

private def group14_seed35 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17918739563031, group14_pathWords35, 3, [0, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group14_pathWords35.checked 17918739563031 = true from checked_of_cells (cells := group14_pathCells35) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells36 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, none, some w5896, some w38, some w6225, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w173, none, some w5633,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w5379, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w6435, some w6438, some w5237, some w14, some w26912, some w281, some w5269,
  some w79, some w141, none, none, some w17, some w5798, some w15, some w373, none, some w8528, some w267, some w142,
  none, none, none, none, none, none, none, some w362, some w16, some w381, none, none,
  none, none, some w6899, some w22, none, some w2500, some w162, some w2507, none, none, none, none,
  none, some w6910, some w21, some w649, none, some w6530, none, none, none, none, none, none,
  some w6925, some w23, some w6489, some w192, none, none, none, none, none, none, none, some w115,
  some w170, some w619, none, none, none, none, none, none, none, none, some w5563, some w6966,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w4315, some w772, some w3134, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w7273, some w427, none, none, none, none, none, none, none, none,
  none, some w2382
]
private def group14_pathWords36 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 0, 565483820065, 662372242465,
  702385902625, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 727865959510, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 727834698040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754351665, 15191135265, 18630673185, 23211909921, 27808453665, 32373953569, 36400485409,
  40926265905, 45507564321, 0, 0, 15729124674, 18630673170, 23211909906, 27793175874, 0,
  35342738754, 41398265154, 45507564306, 0, 0, 0, 0, 0, 0,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212863780,
  27793174820, 0, 36899729700, 40926261540, 45489664292, 0, 0, 0, 0,
  0, 27808436805, 32373936709, 36400468549, 0, 45491622469, 0, 0, 0,
  0, 0, 0, 32618128470, 36946650198, 40671192150, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 40639930680, 45489668664,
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
  0, 0, 0, 0, 0, 0, 0, 0, 2539995704,
  2737067640, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737067641
]⟩

private def group14_seed36 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17918747230999, group14_pathWords36, 3, [0, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 37
  validPaths := (show group14_pathWords36.checked 17918747230999 = true from checked_of_cells (cells := group14_pathCells36) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells37 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, none, some w5896, some w38, some w6225, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, some w1510, none, some w32885, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w173, none, some w5633,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w5379, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w6435, some w6438, some w5237, some w14, none, none, some w1366,
  some w79, some w283, none, none, some w17, some w5798, some w15, none, none, some w8528, some w267, some w9389,
  none, none, none, none, some w319, none, none, some w362, some w16, some w381, none, none,
  none, none, some w6899, some w22, some w27449, some w266, some w28436, some w2220, none, none, none, none,
  none, some w6910, some w21, some w649, some w1577, some w6530, none, none, none, none, none, none,
  some w6925, some w23, some w6489, some w192, none, none, none, none, none, none, none, some w115,
  some w170, some w619, none, none, none, none, none, none, none, none, some w5563, some w6966,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1089, some w193, some w1181, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w7273, some w25653, none, none, none, none, none, none, none, none,
  none, some w2382
]
private def group14_pathWords37 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 0, 565483820065, 662372242465,
  702385902625, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 582407497300, 0, 727865960020, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 727865959510, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 727834698040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754351665, 15191135265, 18630673185, 23211909921, 0, 0, 36899734065,
  40926265905, 43896951841, 0, 0, 15729124674, 18630673170, 23211909906, 0, 0,
  35342738754, 41398265154, 43899118914, 0, 0, 0, 0, 22588918179, 0,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212863780,
  27793174820, 32618128980, 36946650708, 40671192660, 45503030868, 0, 0, 0, 0,
  0, 27808436805, 32373936709, 36400468549, 41398264389, 45491622469, 0, 0, 0,
  0, 0, 0, 32618128470, 36946650198, 40671192150, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 40639930680, 45489668664,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2306233377, 2557891617, 2843104289, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2539995704,
  2843091256, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737067641
]⟩

private def group14_seed37 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17918747232791, group14_pathWords37, 3, [0, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group14_pathWords37.checked 17918747232791 = true from checked_of_cells (cells := group14_pathCells37) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells38 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w59, some w1424, some w38, some w32886, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, some w173, none, some w5633,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w5379, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w6435, some w6438, some w5237, some w14, none, some w27450, some w188,
  some w28437, some w1404, none, none, some w17, some w5798, some w15, none, some w254, some w2757, some w267, some w29904,
  none, none, none, none, none, none, none, some w362, some w16, some w381, none, none,
  none, none, some w6899, some w22, none, none, none, some w165, none, none, none, none,
  none, some w6910, some w21, some w1691, some w160, some w1950, none, none, none, none, none, none,
  some w6925, some w23, some w6489, some w192, none, none, none, none, none, none, none, some w115,
  some w170, some w619, none, none, none, none, none, none, none, none, some w5563, some w6966,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1089, some w2528, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w7273, some w427, none, none, none, none, none, none, none, none,
  none, some w2382
]
private def group14_pathWords38 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 517983327265, 582407836705, 662372242465,
  727866299425, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 727865959510, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 727834698040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754351665, 15191135265, 18630673185, 23211909921, 0, 32618468385, 36946990113,
  40671532065, 45503370273, 0, 0, 15729124674, 18630673170, 23211909906, 0, 32373957954,
  36400489794, 41398265154, 45491643714, 0, 0, 0, 0, 0, 0,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212863780,
  27793174820, 0, 0, 0, 45507555620, 0, 0, 0, 0,
  0, 27808436805, 32373936709, 36899590725, 40926122565, 45489525317, 0, 0, 0,
  0, 0, 0, 32618128470, 36946650198, 40671192150, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 40639930680, 45489668664,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2306233377, 2553697313, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2539995704,
  2737067640, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737067641
]⟩

private def group14_seed38 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17918747234839, group14_pathWords38, 3, [0, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group14_pathWords38.checked 17918747234839 = true from checked_of_cells (cells := group14_pathCells38) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells39 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, none, some w5896, some w38, some w6225, none, none,
  none, some w2, some w136, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w211, some w2695,
  none, some w32884, none, none, none, none, none, none, some w5, some w173, none, some w5633,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w5379, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w6910, some w21, some w649, none, some w6530, none, none, none, none, none, none,
  some w321, some w4593, none, some w29902, none, none, none, none, none, none, none, some w376,
  none, some w2000, none, none, none, none, none, none, none, none, none, some w29890,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2141, some w24181, some w631, none, some w1194, none, none,
  none, none, none, none, some w24182, some w4974, none, some w10092, none, none, none, none,
  none, none, none, some w4119, none, some w6432, none, none, none, none, none, none,
  none, none, none, some w25656
]
private def group14_pathWords39 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 0, 565483820065, 662372242465,
  702385902625, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 582407496805, 0, 727865959525, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 727865959510, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 727834698040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27808436805, 32373936709, 36400468549, 0, 45491622469, 0, 0, 0,
  0, 0, 0, 32373936710, 36400468550, 0, 45491622470, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 0, 45503030375, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 45489594680,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1736643141, 2038633029, 2309165637, 0, 2843939397, 0, 0,
  0, 0, 0, 0, 2038633030, 2309165638, 0, 2843939398, 0,
  0, 0, 0, 0, 0, 0, 2309170279, 0, 2843944039,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2843099704
]⟩

private def group14_seed39 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17918747238935, group14_pathWords39, 2, [4, 5, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group14_pathWords39.checked 17918747238935 = true from checked_of_cells (cells := group14_pathCells39) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells40 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w182, none, some w5896, some w38, some w6225, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w97, none, some w814, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w173, none, some w5633,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w5379, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w6435, some w6438, some w5237, some w14, some w26697, none, some w1366,
  some w79, some w283, none, none, some w17, some w5798, some w15, none, none, some w8528, some w267, some w9389,
  none, none, none, none, none, some w277, none, some w362, some w16, some w381, none, none,
  none, none, some w6899, some w22, none, some w407, some w1766, some w1951, none, none, none, none,
  none, some w6910, some w21, some w649, none, some w6530, none, none, none, none, none, none,
  some w6925, some w23, some w6489, some w192, none, none, none, none, none, none, none, some w115,
  some w170, some w619, none, none, none, none, none, none, none, none, some w5563, some w6966,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1089, some w193, some w1181, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w7273, some w427, none, none, none, none, none, none, none, none,
  none, some w2382
]
private def group14_pathWords40 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434906896945, 0, 565483820065, 662372242465,
  702385902625, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 0, 728048498260, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 727865959510, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 727834698040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754351665, 15191135265, 18630673185, 23211909921, 27181684785, 0, 36899734065,
  40926265905, 43896951841, 0, 0, 15729124674, 18630673170, 23211909906, 0, 0,
  35342738754, 41398265154, 43899118914, 0, 0, 0, 0, 0, 27181681059,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212863780,
  27793174820, 0, 36946736724, 40853730900, 45503116884, 0, 0, 0, 0,
  0, 27808436805, 32373936709, 36400468549, 0, 45491622469, 0, 0, 0,
  0, 0, 0, 32618128470, 36946650198, 40671192150, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 40639930680, 45489668664,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2306233377, 2557891617, 2843104289, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2539995704,
  2737067640, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737067641
]⟩

private def group14_seed40 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17918747296279, group14_pathWords40, 3, [0, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group14_pathWords40.checked 17918747296279 = true from checked_of_cells (cells := group14_pathCells40) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells41 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, none, none, some w5896, some w38, some w6225, none, none,
  some w26, some w2, some w285, none, none, some w15616, some w354, some w15725, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w1058, none, some w15761,
  none, none, none, none, none, none, none, some w39, none, some w408, none, none,
  none, none, none, none, none, none, some w47, some w5379, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w6435, none, none, none, none, none, some w1366,
  some w79, some w283, none, none, none, none, none, none, none, some w2501, some w124, some w771,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w5563, some w15474,
  none, none, none, none, none, none, none, none, none, some w1647, none, none,
  none, none, none, none, none, none, none, none, none, some w1812, none, none,
  none, none, none, some w1089, some w193, some w1181, none, none, none, none, none, none,
  none, some w2587, some w398, some w2436, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w17634, some w1141, none, none, none, none, none, none, none, none,
  none, some w10062
]
private def group14_pathWords41 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 0, 0, 565483820065, 662372242465,
  702385902625, 0, 0, 251665994770, 298089816850, 371390558530, 0, 0, 565483820050,
  662372242450, 702385902610, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 582407558230, 0, 727866020950, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 727834698040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754351665, 0, 0, 0, 0, 0, 36899734065,
  40926265905, 43896951841, 0, 0, 0, 0, 0, 0, 0,
  36899733810, 40926265650, 43896951826, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 40639930680, 45489668408,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866617, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609646641, 0, 0, 0, 0, 0,
  2306233377, 2557891617, 2843104289, 0, 0, 0, 0, 0, 0,
  0, 2306233362, 2557891602, 2843104274, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2539995448,
  2736019064, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736019065
]⟩

private def group14_seed41 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17918747230751, group14_pathWords41, 2, [0, 1, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group14_pathWords41.checked 17918747230751 = true from checked_of_cells (cells := group14_pathCells41) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells42 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, none, some w5896, some w38, some w6225, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  none, none, none, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w173, none, some w5633,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w5379, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w6435, some w6438, some w5237, some w14, none, none, some w27558,
  some w1727, some w283, none, none, some w17, some w5798, some w15, none, none, some w8528, some w267, some w9389,
  none, none, none, some w522, none, none, none, some w362, some w16, some w381, none, none,
  none, none, some w6899, some w22, some w352, some w27559, some w1555, some w29372, none, none, none, none,
  none, some w146, some w21, some w649, none, some w6530, none, none, none, none, none, none,
  some w159, some w3666, some w6489, some w29903, none, none, none, none, none, none, none, some w200,
  some w170, some w1184, none, none, none, none, none, none, none, none, some w5563, some w29893,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1089, some w193, some w1181, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w24623, some w25660, none, none, none, none, none, none, none, none,
  none, some w10059
]
private def group14_pathWords42 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 0, 565483820065, 662372242465,
  702385902625, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 727865959510, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 727834698040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754351665, 15191135265, 18630673185, 23211909921, 0, 0, 35342738721,
  41398265121, 43896951841, 0, 0, 15729124674, 18630673170, 23211909906, 0, 0,
  35342738754, 41398265154, 43899118914, 0, 0, 0, 17807411619, 0, 0,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212863780,
  27793174820, 32373936724, 35342738724, 41398265124, 43899118884, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36400468549, 0, 45491622469, 0, 0, 0,
  0, 0, 0, 32373936726, 36400468566, 40671192150, 45491622486, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 40853718375, 45503030631, 0,
  0, 0, 0, 0, 0, 0, 0, 40639930680, 45489660216,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2306233377, 2557891617, 2843104289, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2539987256,
  2843103800, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735887993
]⟩

private def group14_seed42 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17918747230871, group14_pathWords42, 3, [0, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group14_pathWords42.checked 17918747230871 = true from checked_of_cells (cells := group14_pathCells42) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells43 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w84, none, some w5896, some w38, some w6225, none, none,
  none, some w2, none, some w83, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, some w127,
  none, some w568, none, none, none, none, none, none, some w5, some w173, none, some w5633,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w5379, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w6435, some w6438, some w5237, some w202, some w26727, none, some w1366,
  some w79, some w283, none, none, some w17, some w5798, some w203, some w26726, none, some w8528, some w267, some w9389,
  none, none, none, none, none, none, none, some w362, some w16, some w381, none, none,
  none, none, some w6899, some w22, none, none, none, none, none, none, none, none,
  none, some w6910, some w21, some w649, some w2392, some w6530, none, none, none, none, none, none,
  some w6925, some w23, some w6489, some w192, none, none, none, none, none, none, none, some w115,
  some w170, some w619, none, none, none, none, none, none, none, none, some w5563, some w6966,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1703, none, some w1089, none, some w1181, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1140, none, some w1308, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w25642
]
private def group14_pathWords43 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434991899425, 0, 565483820065, 662372242465,
  702385902625, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 728048486245, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 727865959510, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 727834698040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754351665, 15191135265, 18630673185, 22675039009, 27187053345, 0, 36899734065,
  40926265905, 43896951841, 0, 0, 15729124674, 18630673170, 22675038994, 27187053330, 0,
  35342738754, 41398265154, 43899118914, 0, 0, 0, 0, 0, 0,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212863780,
  27793174820, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27808436805, 32373936709, 36400468549, 40853718885, 45491622469, 0, 0, 0,
  0, 0, 0, 32618128470, 36946650198, 40671192150, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 40639930680, 45489668664,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1699185441, 0,
  2306233377, 0, 2843104289, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309170262, 0, 2843944022, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2842960184
]⟩

private def group14_seed43 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17918747492887, group14_pathWords43, 3, [0, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group14_pathWords43.checked 17918747492887 = true from checked_of_cells (cells := group14_pathCells43) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells44 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w1606, none, some w5896, some w38, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, none, none, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w173, none, some w5633,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w5379, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w6435, some w6438, some w5237, some w14, some w302, none, some w914,
  some w80, some w982, none, none, some w17, some w5798, some w15, some w303, none, some w988, some w85, some w1015,
  none, none, none, none, none, none, none, some w362, some w16, some w381, none, none,
  none, none, some w6899, some w26768, none, none, none, none, none, none, none, none,
  none, some w6910, some w21, some w649, none, some w6530, none, none, none, none, none, none,
  some w6925, some w23, some w6489, some w192, none, none, none, none, none, none, none, some w286,
  some w170, some w1486, none, none, none, none, none, none, none, none, some w5563, some w29888,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w23839, none, some w250, none, some w8456, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1140, none, some w1308, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w25649
]
private def group14_pathWords44 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 435815068705, 0, 565483820065, 662372242465,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 727865959510, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 727834698040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754351665, 15191135265, 18630673185, 23211909921, 27238441761, 0, 36899734305,
  40926266145, 45489668897, 0, 0, 15729124674, 18630673170, 23211909906, 27238441746, 0,
  36899734290, 40926266130, 45489668882, 0, 0, 0, 0, 0, 0,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212863780,
  27239395620, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27808436805, 32373936709, 36400468549, 0, 45491622469, 0, 0, 0,
  0, 0, 0, 32618128470, 36946650198, 40671192150, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 40853718375, 45503030359, 0,
  0, 0, 0, 0, 0, 0, 0, 40639930680, 45488546104,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1702462241, 0,
  2271560481, 0, 2843034401, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309170262, 0, 2843944022, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2843034168
]⟩

private def group14_seed44 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17918747755063, group14_pathWords44, 3, [0, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group14_pathWords44.checked 17918747755063 = true from checked_of_cells (cells := group14_pathCells44) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells45 : List (Option (WordWitness 10)) := [
  none, some w2351, some w1, some w2086, some w13305, none, some w59, some w1424, none, some w11, none, none,
  some w26, some w2085, some w13304, none, some w422, some w8699, none, some w50, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w6978, none,
  none, none, none, none, none, none, none, none, none, some w6987, some w944, some w6996,
  none, some w374, none, none, none, none, none, none, some w34, some w1058, none, none,
  none, none, none, none, none, none, none, some w39, some w1102, some w7012, none, none,
  none, none, none, none, none, none, some w47, some w1291, none, none, none, none,
  none, none, none, none, none, some w6583, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w4142, some w12889, some w2390, some w188,
  some w79, some w41, none, none, some w1740, some w377, some w4141, some w12888, some w12959, some w607, some w124, some w88,
  none, none, none, none, none, none, some w4156, some w362, some w16, some w381, none, none,
  none, none, some w1900, some w10160, some w1672, some w11402, none, some w546, none, none, none, none,
  none, some w2019, some w27455, some w7921, some w564, some w7991, none, none, none, none, none, none,
  some w2121, some w90, none, none, none, none, none, none, none, none, none, some w268,
  some w113, some w2452, none, none, none, none, none, none, none, none, some w1576, some w114,
  none, none, none, none, none, none, none, none, none, some w1647, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w12563, none, some w806, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w9156
]
private def group14_pathWords45 : PathTable 10 := ⟨#[
  0, 156070550065, 251665994785, 298105545505, 371642217025, 0, 517983327265, 582407836705, 0,
  728121033265, 0, 0, 251665994770, 298105545490, 371642216770, 0, 517983327250, 582407836690,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371642216980, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  448717332805, 509115310405, 577566351685, 0, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 582407558230, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662265157255, 700637866135, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 700637865880, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637866105,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23227638561, 28044833345, 32652022817, 36946990113,
  40926265905, 45507564577, 0, 0, 15728006162, 18630681362, 23227638546, 28044833090, 32652022802,
  36946990098, 40926265650, 45507564562, 0, 0, 0, 0, 0, 0,
  32621543955, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212995092,
  28044833300, 31819706900, 36097896980, 0, 45507555860, 0, 0, 0, 0,
  0, 27810537797, 32621404485, 36899594565, 40926126405, 45489529157, 0, 0, 0,
  0, 0, 0, 32651744342, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 43789866631, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572328, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866617, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2256118546, 0, 2844222226, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2736866664
]⟩

private def group14_seed45 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17918805955103, group14_pathWords45, 3, [1, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group14_pathWords45.checked 17918805955103 = true from checked_of_cells (cells := group14_pathCells45) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells46 : List (Option (WordWitness 10)) := [
  none, some w2351, some w1, some w2086, some w19427, none, none, none, none, some w13, none, none,
  none, some w2085, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w2609, none,
  none, none, none, none, none, none, none, none, none, some w2610, some w198, some w2773,
  none, none, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, some w247, some w3324, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w2566, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w4142, some w18374, some w15134, some w914,
  some w80, some w982, none, none, some w17, some w377, some w4141, none, some w18529, some w988, some w85, some w1015,
  none, none, none, none, none, none, some w4156, some w362, some w16, some w381, none, none,
  none, none, some w553, some w4999, some w484, some w6475, none, none, none, none, none, none,
  none, some w638, some w21, some w649, none, none, none, none, none, none, none, none,
  some w693, some w23, none, none, none, none, none, none, none, none, none, some w115,
  some w35, some w1054, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w3958, some w1307, some w351, none, none, none, none, none, none,
  none, none, some w5222, some w2245, none, none, none, none, none, none, none, none,
  none, some w2382
]
private def group14_pathWords46 : PathTable 10 := ⟨#[
  0, 156070550065, 251665994785, 298105545505, 371642217505, 0, 0, 0, 0,
  728121033505, 0, 0, 0, 298105545490, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371642216740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  448717328965, 509115306565, 577566347845, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 700386207895, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23227638561, 28044833825, 32621544225, 36899734305,
  40926266145, 45489668897, 0, 0, 15729124674, 18630681362, 23227638546, 0, 32621544210,
  36899734290, 40926266130, 45489668882, 0, 0, 0, 0, 0, 0,
  32621543955, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  28044833060, 31819706660, 36097896740, 0, 0, 0, 0, 0, 0,
  0, 27810533957, 32373936709, 36400468549, 0, 0, 0, 0, 0,
  0, 0, 0, 32651682902, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774137991, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309178727, 2586985831, 2735883623,
  0, 0, 0, 0, 0, 0, 0, 0, 2586985832,
  2735883624, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737067641
]⟩

private def group14_seed46 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17918805951031, group14_pathWords46, 3, [6, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group14_pathWords46.checked 17918805951031 = true from checked_of_cells (cells := group14_pathCells46) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells47 : List (Option (WordWitness 10)) := [
  none, some w2351, some w1, some w2086, some w19381, none, some w59, some w1424, none, some w11, none, none,
  none, some w2085, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w2609, none,
  some w72, some w1510, none, none, none, none, none, none, none, some w2610, some w198, some w2773,
  none, some w18, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, some w247, some w3324, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w2566, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w4142, none, some w2390, some w188,
  none, some w41, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w11394, some w1691, none, some w1950, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w115,
  none, some w1054, none, none, none, none, none, none, none, none, none, some w37,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w2280, none, some w850, some w8410, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w3377, some w2429, none, some w7829, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1230, none, some w351, none, none, none, none, none, none,
  none, none, none, some w2245
]
private def group14_pathWords47 : PathTable 10 := ⟨#[
  0, 156070550065, 251665994785, 298105545505, 361423673905, 0, 517983327265, 582407836705, 0,
  728121033265, 0, 0, 0, 298105545490, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371642216740, 0,
  517982987860, 582407497300, 0, 0, 0, 0, 0, 0, 0,
  448717328965, 509115306565, 577566347845, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 700386207895, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 23227638561, 0, 32652022817, 36946990113,
  0, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 32621400645, 36899590725, 0, 45489525317, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 0, 43774137991, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450812193, 0, 1988731681,
  2256118561, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2019758661, 2271416901, 0, 2843095621, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309165671, 0, 2735883623,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2735883624
]⟩

private def group14_seed47 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17918805957143, group14_pathWords47, 2, [0, 4, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group14_pathWords47.checked 17918805957143 = true from checked_of_cells (cells := group14_pathCells47) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells48 : List (Option (WordWitness 10)) := [
  none, some w2351, some w1, some w2086, some w9417, none, none, none, none, some w11, none, none,
  some w26, some w2085, some w9416, none, none, none, none, some w50, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w6978, none,
  none, none, none, none, none, none, none, none, none, some w6987, some w944, some w6996,
  none, none, none, none, none, none, none, none, some w34, some w1058, none, none,
  none, none, none, none, none, none, none, some w39, some w1102, some w7012, none, none,
  none, none, none, none, none, none, some w47, some w1291, none, none, none, none,
  none, none, none, none, none, some w6583, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w2883, some w12889, some w7897, some w1366,
  some w79, some w41, none, none, some w1740, some w377, some w3825, some w12888, some w15133, some w2501, some w124, some w88,
  none, none, none, none, none, none, some w4156, some w362, some w16, some w381, none, none,
  none, none, some w1900, some w10160, some w1672, some w11402, none, none, none, none, none, none,
  none, some w2019, some w86, some w1978, none, none, none, none, none, none, none, none,
  some w1420, some w27834, none, none, none, none, none, none, none, none, none, some w1645,
  some w113, some w2452, none, none, none, none, none, none, none, none, some w1576, some w114,
  none, none, none, none, none, none, none, none, none, some w1647, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w17571, some w10050, some w936, none, none, none, none, none, none,
  none, none, some w24802, some w9156, none, none, none, none, none, none, none, none,
  none, some w17777
]
private def group14_pathWords48 : PathTable 10 := ⟨#[
  0, 156070550065, 251665994785, 298105545505, 362530054945, 0, 0, 0, 0,
  728121033265, 0, 0, 251665994770, 298105545490, 362530054930, 0, 0, 0,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371642216980, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  448717332805, 509115310405, 577566351685, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 582407558230, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662265157255, 700637866135, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 700637865880, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637866105,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 22657213217, 28044833345, 32621543985, 36899734065,
  40926265905, 45507564577, 0, 0, 15728006162, 18630681362, 22657213202, 28044833090, 32621543730,
  36899733810, 40926265650, 45507564562, 0, 0, 0, 0, 0, 0,
  32621543955, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212995092,
  28044833300, 31819706900, 36097896980, 0, 0, 0, 0, 0, 0,
  0, 27810537797, 32373940549, 36400472389, 0, 0, 0, 0, 0,
  0, 0, 0, 32373940550, 36400472390, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946711655, 41391572327, 43789866631, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572328, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866617, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309166183, 2586973287, 2736866663,
  0, 0, 0, 0, 0, 0, 0, 0, 2586973288,
  2736866664, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736866937
]⟩

private def group14_seed48 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17918805959199, group14_pathWords48, 3, [6, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group14_pathWords48.checked 17918805959199 = true from checked_of_cells (cells := group14_pathCells48) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells49 : List (Option (WordWitness 10)) := [
  none, some w2351, some w1, some w2086, some w9417, none, some w59, some w1424, none, some w11, none, none,
  none, some w2085, some w9416, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w2609, none,
  none, none, none, none, none, none, none, none, none, some w2610, some w198, some w2773,
  none, some w18, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, some w247, some w3324, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w2566, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w2883, none, some w2390, some w188,
  none, some w41, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w11394, some w1691, none, some w1950, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w376,
  none, some w1054, none, none, none, none, none, none, none, none, none, some w37,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w2280, none, some w850, some w8410, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w3377, some w2429, none, some w7829, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w4119, none, some w351, none, none, none, none, none, none,
  none, none, none, some w2245
]
private def group14_pathWords49 : PathTable 10 := ⟨#[
  0, 156070550065, 251665994785, 298105545505, 362530054945, 0, 517983327265, 582407836705, 0,
  728121033265, 0, 0, 0, 298105545490, 362530054930, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371642216740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  448717328965, 509115306565, 577566347845, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 700386207895, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 22657213217, 0, 32652022817, 36946990113,
  0, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 32621400645, 36899590725, 0, 45489525317, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 0, 43774137991, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450812193, 0, 1988731681,
  2256118561, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2019758661, 2271416901, 0, 2843095621, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309170279, 0, 2735883623,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2735883624
]⟩

private def group14_seed49 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17918805963287, group14_pathWords49, 2, [0, 4, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group14_pathWords49.checked 17918805963287 = true from checked_of_cells (cells := group14_pathCells49) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells50 : List (Option (WordWitness 10)) := [
  none, some w2351, some w1, some w2086, some w4187, some w182, some w5065, some w19624, none, some w11, none, none,
  none, some w2085, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w2609, none,
  some w3869, some w97, some w3568, some w19858, none, none, none, none, none, some w2610, some w198, some w2773,
  none, none, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, some w247, some w3324, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w2566, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w4142, some w4146, some w7897, some w1366,
  some w79, some w41, none, none, some w17, some w377, some w4141, none, none, none, none, none,
  none, none, none, some w18097, some w6446, some w277, some w4156, some w362, some w16, some w381, none, none,
  none, none, some w553, some w4999, some w484, some w6475, some w343, some w7416, none, none, none, none,
  none, some w638, some w21, some w649, some w7402, some w19068, none, none, none, none, none, none,
  some w693, some w23, none, none, none, none, none, none, none, none, none, some w115,
  some w35, some w1054, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w2280, none, none, some w8410, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w631
]
private def group14_pathWords50 : PathTable 10 := ⟨#[
  0, 156070550065, 251665994785, 298105545505, 361438419505, 434906896945, 490790754865, 576937499185, 0,
  728121033265, 0, 0, 0, 298105545490, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371642216740, 0,
  489956148820, 591146415700, 662249637460, 700389623380, 0, 0, 0, 0, 0,
  448717328965, 509115306565, 577566347845, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 700386207895, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23227638561, 27181685297, 32621543985, 36899734065,
  40926265905, 45507564577, 0, 0, 15729124674, 18630681362, 23227638546, 0, 0,
  0, 0, 0, 0, 0, 0, 18631717395, 22589901219, 27181681059,
  32621543955, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  28044833060, 31819706660, 36097896740, 41390601812, 43774346836, 0, 0, 0, 0,
  0, 27810533957, 32373936709, 36400468549, 41390602341, 43774351461, 0, 0, 0,
  0, 0, 0, 32651682902, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774137991, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450812193, 0, 0,
  2256118561, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309165637
]⟩

private def group14_seed50 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17918806016535, group14_pathWords50, 3, [0, 4, 7]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group14_pathWords50.checked 17918806016535 = true from checked_of_cells (cells := group14_pathCells50) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells51 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, none, some w464, none, none,
  some w26, some w2, some w730, none, none, some w453, none, some w50, none, none, none, none,
  none, none, none, some w279, none, some w56, none, none, none, none, some w27, none,
  some w401, some w9456, none, some w135, none, none, none, none, none, some w31, none, none,
  none, some w2775, none, none, none, none, none, none, some w34, some w1058, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w3384, some w691, some w369, some w14, none, none, none,
  none, some w8608, none, none, some w1740, some w377, some w15, none, some w1312, some w2501, some w124, some w88,
  none, none, none, some w134, some w2666, none, some w1166, some w2758, some w123, some w93, none, none,
  none, none, some w1900, some w82, some w15138, some w1109, none, some w4382, none, none, none, none,
  none, some w2019, some w86, some w1978, none, some w29272, none, none, none, none, none, none,
  some w2121, some w90, none, none, none, none, none, none, none, none, none, some w904,
  some w113, some w838, none, none, none, none, none, none, none, none, some w1002, some w114,
  none, none, none, none, none, none, none, none, none, some w1647, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w23489, none, none,
  none, some w2587, none, some w2436, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w6060, none, some w25142,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w4555
]
private def group14_pathWords51 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 361154255410, 0, 0, 581519358610,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517983049300, 582407558740, 0, 700391650900, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 700776407365, 0, 0, 0, 0,
  0, 0, 517983048790, 582407558230, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9572934977, 13581641025, 18630681377, 23211909921, 0, 0, 0,
  0, 43798455617, 0, 0, 15728006162, 18630681362, 23211909906, 0, 31763544722,
  36899733810, 40926265650, 45507564562, 0, 0, 0, 18630611475, 22572140835, 0,
  31763540387, 36899733795, 40926265635, 45507564563, 0, 0, 0, 0, 23212995092,
  27793175060, 32651744852, 36946712148, 0, 43798525460, 0, 0, 0, 0,
  0, 27810537797, 32373940549, 36400472389, 0, 43798454597, 0, 0, 0,
  0, 0, 0, 32651744342, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36812440935, 41391572327, 45402375527, 0,
  0, 0, 0, 0, 0, 0, 0, 39243241080, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866617, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1097308722, 0, 0,
  0, 2306233362, 0, 2843104274, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2275029524, 0, 2737403412, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2837649016
]⟩

private def group14_seed51 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17919275714063, group14_pathWords51, 3, [1, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group14_pathWords51.checked 17919275714063 = true from checked_of_cells (cells := group14_pathCells51) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells52 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w100, none, some w148, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, some w1510, none, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w14, some w4336, some w281, some w5269,
  some w79, some w141, none, none, some w17, some w377, some w15, some w373, none, none, none, some w142,
  none, none, none, some w134, some w319, none, none, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, some w1620, some w2500, some w162, some w2507, none, none, none, none,
  none, some w638, some w21, some w649, none, some w919, none, none, none, none, none, none,
  some w1283, some w12998, none, some w3414, none, none, none, none, none, none, none, some w1468,
  some w35, none, none, none, none, none, none, none, none, none, some w1711, some w1485,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w786,
  none, none, none, some w4315, none, some w3134, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1476, none, some w8457,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w12672
]
private def group14_pathWords52 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 444690813985, 0, 581519448625, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 582407497300, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23211909921, 27810550817, 32373953569, 36400485409,
  40926265905, 45507564321, 0, 0, 15729124674, 18630681362, 23211909906, 27793175874, 0,
  0, 0, 45507564306, 0, 0, 0, 18630611475, 22588918179, 0,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 32373954084, 36899729700, 40926261540, 45489664292, 0, 0, 0, 0,
  0, 27810533957, 32373936709, 36400468549, 0, 45507551541, 0, 0, 0,
  0, 0, 0, 32373953574, 36400485414, 0, 43843229814, 0, 0,
  0, 0, 0, 0, 0, 36946920039, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41394906744, 45400413816,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164413217, 0, 0, 0,
  2306233121, 0, 2843104033, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271555876, 0, 2843104036, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2740201080
]⟩

private def group14_seed52 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17919275715351, group14_pathWords52, 3, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group14_pathWords52.checked 17919275715351 = true from checked_of_cells (cells := group14_pathCells52) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells53 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, some w59, some w1424, none, some w542, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w67, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w14, some w4336, some w281, some w9307,
  some w1448, some w141, none, none, some w17, some w377, some w15, some w373, some w254, some w2757, none, some w142,
  none, none, none, some w134, none, none, none, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, some w1643, some w2500, some w162, some w2507, none, none, none, none,
  none, some w638, some w21, some w1691, some w160, some w1950, none, none, none, none, none, none,
  some w693, some w23, none, some w3414, none, none, none, none, none, none, none, some w115,
  some w35, some w3293, none, none, none, none, none, none, none, none, some w140, some w8617,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, some w17485, some w4315, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w14597, some w24320, none, none, none, none, none, none,
  none, none, none, some w14646
]
private def group14_pathWords53 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 517983327265, 582407836705, 0,
  728120906785, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23211909921, 27810550817, 32373953569, 36899607585,
  40926139425, 45507564321, 0, 0, 15729124674, 18630681362, 23211909906, 27793175874, 32373957954,
  36400489794, 0, 45507564306, 0, 0, 0, 18630611475, 0, 0,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 32365426260, 36899729700, 40926261540, 45489664292, 0, 0, 0, 0,
  0, 27810533957, 32373936709, 36899590725, 40926122565, 45489525317, 0, 0, 0,
  0, 0, 0, 32651682902, 36946650198, 0, 43843229814, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43861158279, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 45403682424,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 2040747041,
  2306233121, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2022851894, 2274510134, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2300859239
]⟩

private def group14_seed53 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17919275717399, group14_pathWords53, 3, [0, 5, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group14_pathWords53.checked 17919275717399 = true from checked_of_cells (cells := group14_pathCells53) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells54 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, some w59, some w1424, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, some w1510, none, some w135, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w14, none, some w2390, some w188,
  some w79, some w41, none, none, some w17, some w377, some w15, none, some w254, some w2757, none, none,
  none, none, none, some w134, some w319, none, none, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, some w2675, some w266, none, some w165, none, none, none, none,
  none, some w638, some w21, some w1691, some w160, some w1950, none, none, none, none, none, none,
  some w693, some w23, none, none, none, none, none, none, none, none, none, some w115,
  some w35, some w3293, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w786,
  none, none, some w6400, some w1089, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w515, some w4752, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1230
]
private def group14_pathWords54 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 517983327265, 582407836705, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 582407497300, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23211909921, 0, 32652022817, 36946990113,
  40926265905, 45507564577, 0, 0, 15729124674, 18630681362, 23211909906, 0, 32373957954,
  36400489794, 0, 0, 0, 0, 0, 18630611475, 22588918179, 0,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 32651683412, 36946650708, 0, 45507555620, 0, 0, 0, 0,
  0, 27810533957, 32373936709, 36899590725, 40926122565, 45489525317, 0, 0, 0,
  0, 0, 0, 32651682902, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43861158279, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164413217, 0, 0, 2023372321,
  2306233377, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2023371044, 2306224420, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309165671
]⟩

private def group14_seed54 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17919275719191, group14_pathWords54, 3, [0, 3, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group14_pathWords54.checked 17919275719191 = true from checked_of_cells (cells := group14_pathCells54) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells55 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, none, some w148, none, some w11, none, none,
  none, some w2, some w136, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, some w1510, none, some w135, none, none, none, none, none, some w4, some w1244, some w8698,
  none, some w1680, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w369, some w2883, none, none, some w1366,
  none, some w41, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w553, none, none, some w266, none, some w474, none, none, none, none,
  none, none, none, some w649, none, some w3069, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w37,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w9972,
  some w2280, none, none, some w1089, none, some w1181, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w4964, none, none, some w2162, none, some w7818,
  none, none, none, none, none, none, none, some w631, none, some w1896, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2589
]
private def group14_pathWords55 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 0, 581519448625, 0,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 582407497300, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 517982987845, 582407497285, 0, 700391650885, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630681377, 22657213217, 0, 0, 36899734065,
  0, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23212994852,
  0, 0, 36946650708, 0, 43798525524, 0, 0, 0, 0,
  0, 0, 0, 36400468549, 0, 43798525509, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1182376737, 1450812193, 0, 0,
  2306233377, 0, 2843104289, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450812196, 0, 0, 2275029284, 0, 2737403476, 0, 0, 0,
  0, 0, 0, 0, 2309165637, 0, 2844222021, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2735883896
]⟩

private def group14_seed55 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17919275723287, group14_pathWords55, 2, [0, 3, 4, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group14_pathWords55.checked 17919275723287 = true from checked_of_cells (cells := group14_pathCells55) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells56 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, some w59, some w1424, none, some w11, none, none,
  none, some w2, some w136, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w135, none, none, none, none, none, some w4, some w211, some w2695,
  none, some w18, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w2883, none, some w2390, some w188,
  some w79, some w41, none, none, some w17, some w377, some w3825, none, some w254, some w2757, none, none,
  none, none, none, some w134, some w2330, none, none, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, some w1643, some w15190, none, some w165, none, none, none, none,
  none, some w638, some w21, some w1691, some w160, some w1950, none, none, none, none, none, none,
  some w321, some w4593, none, none, none, none, none, none, none, none, none, some w376,
  some w35, some w3293, none, none, none, none, none, none, none, none, some w509, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w6058, some w2429, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w4119
]
private def group14_pathWords56 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 517983327265, 582407836705, 0,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 582407496805, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 22657213217, 0, 32652022817, 36946990113,
  40926265905, 45507564577, 0, 0, 15729124674, 18630681362, 22657213202, 0, 32373957954,
  36400489794, 0, 0, 0, 0, 0, 18630611475, 22657143315, 0,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 32365426260, 36391958100, 0, 45507555620, 0, 0, 0, 0,
  0, 27810533957, 32373936709, 36899590725, 40926122565, 45489525317, 0, 0, 0,
  0, 0, 0, 32373936710, 36400468550, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 43861158279, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2040730181, 2271416901, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309170279
]⟩

private def group14_seed56 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17919275725335, group14_pathWords56, 3, [4, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group14_pathWords56.checked 17919275725335 = true from checked_of_cells (cells := group14_pathCells56) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells57 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w182, none, some w148, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  none, some w97, none, some w135, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w14, some w4146, some w820, some w1366,
  some w79, some w41, none, none, some w17, some w377, some w15, none, none, none, none, none,
  none, none, none, some w134, none, some w277, none, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, some w352, some w10223, some w343, some w474, none, none, none, none,
  none, some w146, some w21, some w649, none, some w588, none, none, none, none, none, none,
  some w159, some w3666, none, none, none, none, none, none, none, none, none, some w200,
  some w35, none, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w786,
  none, none, none, some w1089, none, some w1181, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w2162, none, some w1198,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1581
]
private def group14_pathWords57 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434906896945, 0, 581519448625, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 591146415700, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23211909921, 27181685297, 31763634737, 36899734065,
  40926265905, 45507564577, 0, 0, 15729124674, 18630681362, 23211909906, 0, 0,
  0, 0, 0, 0, 0, 0, 18630611475, 0, 27181681059,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 32373936724, 36400468564, 41390601812, 43798525524, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36400468549, 0, 43774478181, 0, 0, 0,
  0, 0, 0, 32373936726, 36400468566, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164413217, 0, 0, 0,
  2306233377, 0, 2843104289, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2275029284, 0, 2844222756, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2735887992
]⟩

private def group14_seed57 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17919275778711, group14_pathWords57, 3, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group14_pathWords57.checked 17919275778711 = true from checked_of_cells (cells := group14_pathCells57) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells58 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, none, some w148, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w97, none, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w14, some w4336, some w281, some w5269,
  some w79, some w141, none, none, some w17, some w377, some w15, some w373, none, none, none, some w142,
  none, none, none, some w134, none, some w277, none, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, none, some w2500, some w162, some w2507, none, none, none, none,
  none, some w638, some w21, some w649, none, some w588, none, none, none, none, none, none,
  some w693, some w23, none, some w1195, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w1485,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w17254,
  none, none, none, some w4315, none, some w3134, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1476, none, some w8457,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w5790
]
private def group14_pathWords58 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 0, 581519448625, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23211909921, 27810550817, 32373953569, 36400485409,
  40926265905, 45507564321, 0, 0, 15729124674, 18630681362, 23211909906, 27793175874, 0,
  0, 0, 45507564306, 0, 0, 0, 18630611475, 0, 27181681059,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 0, 36899729700, 40926261540, 45489664292, 0, 0, 0, 0,
  0, 27810533957, 32373936709, 36400468549, 0, 43774478181, 0, 0, 0,
  0, 0, 0, 32651682902, 36946650198, 0, 45507285846, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 45400413816,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1161467681, 0, 0, 0,
  2306233121, 0, 2843104033, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271555876, 0, 2843104036, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2837665400
]⟩

private def group14_seed58 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17919275778839, group14_pathWords58, 3, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group14_pathWords58.checked 17919275778839 = true from checked_of_cells (cells := group14_pathCells58) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells59 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w182, none, some w148, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, some w1510, none, some w135, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w14, some w4146, some w820, some w1366,
  some w79, some w41, none, none, some w17, some w377, some w15, none, none, none, none, none,
  none, none, none, some w134, some w319, some w277, none, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, some w2675, some w266, some w343, some w474, none, none, none, none,
  none, some w638, some w21, some w649, none, some w588, none, none, none, none, none, none,
  some w693, some w23, none, none, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w786,
  none, none, none, some w1089, none, some w1181, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w2162, none, some w17954,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group14_pathWords59 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 434906896945, 0, 581519448625, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 582407497300, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23211909921, 27181685297, 31763634737, 36899734065,
  40926265905, 45507564577, 0, 0, 15729124674, 18630681362, 23211909906, 0, 0,
  0, 0, 0, 0, 0, 0, 18630611475, 22588918179, 27181681059,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 32651683412, 36946650708, 41390601812, 43798525524, 0, 0, 0, 0,
  0, 27810533957, 32373936709, 36400468549, 0, 43774478181, 0, 0, 0,
  0, 0, 0, 32651682902, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164413217, 0, 0, 0,
  2306233377, 0, 2843104289, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2275029284, 0, 2844206676, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group14_seed59 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17919275780631, group14_pathWords59, 3, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group14_pathWords59.checked 17919275780631 = true from checked_of_cells (cells := group14_pathCells59) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells60 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w182, some w59, some w1424, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w97, none, some w790, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w14, some w4146, some w2390, some w188,
  some w79, some w41, none, none, some w17, some w377, some w15, none, some w254, some w2757, none, none,
  none, none, none, some w134, none, some w277, none, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, some w1643, some w10228, some w1403, some w165, none, none, none, none,
  none, some w638, some w21, some w1691, some w160, some w1950, none, none, none, none, none, none,
  some w693, some w23, none, none, none, none, none, none, none, none, none, some w1355,
  some w35, some w3293, none, none, none, none, none, none, none, none, some w1449, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w786,
  none, none, none, some w1089, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w4752, none, some w4760,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w4551
]
private def group14_pathWords60 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434906896945, 517983327265, 582407836705, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 0, 728116573780, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23211909921, 27181685297, 32652022817, 36946990113,
  40926265905, 45507564577, 0, 0, 15729124674, 18630681362, 23211909906, 0, 32373957954,
  36400489794, 0, 0, 0, 0, 0, 18630611475, 0, 27181681059,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 32365426260, 36895274580, 40921806420, 45507555620, 0, 0, 0, 0,
  0, 27810533957, 32373936709, 36899590725, 40926122565, 45489525317, 0, 0, 0,
  0, 0, 0, 32651682902, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946990119, 41390589287, 43861158279, 0,
  0, 0, 0, 0, 0, 0, 0, 41396028024, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164413217, 0, 0, 0,
  2306233377, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2306224420, 0, 2843095332, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2741322360
]⟩

private def group14_seed60 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17919275782679, group14_pathWords60, 3, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group14_pathWords60.checked 17919275782679 = true from checked_of_cells (cells := group14_pathCells60) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells61 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, none, some w107, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, some w1510, none, some w705, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w173, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w14, some w2145, some w820, some w1366,
  some w418, some w41, none, none, some w17, some w377, some w15, none, none, some w246, none, none,
  none, none, none, some w134, some w319, none, none, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, some w2675, some w7919, some w1239, some w8627, none, none, none, none,
  none, some w638, some w21, some w649, none, some w189, none, none, none, none, none, none,
  some w693, some w2295, some w181, some w2350, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w786,
  none, none, none, some w1089, none, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w2162, none, some w642,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group14_pathWords61 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 0, 591152960545, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 582407497300, 0, 728117618260, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23211909921, 27181811505, 31763634737, 36899734065,
  41397146657, 45507564577, 0, 0, 15729124674, 18630681362, 23211909906, 0, 0,
  36947060034, 0, 0, 0, 0, 0, 18630611475, 22588918179, 0,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 32651683412, 36896319060, 40922850900, 45486253652, 0, 0, 0, 0,
  0, 27810533957, 32373936709, 36400468549, 0, 45507351109, 0, 0, 0,
  0, 0, 0, 32651682902, 36896318550, 40922850390, 45486253142, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164413217, 0, 0, 0,
  2306233377, 0, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2275029284, 0, 2844209444, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group14_seed61 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17919275846167, group14_pathWords61, 3, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group14_pathWords61.checked 17919275846167 = true from checked_of_cells (cells := group14_pathCells61) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells62 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w59, some w1424, none, some w1046, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w135, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, some w173, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w14, some w2145, some w2390, some w7920,
  some w1483, some w8628, none, none, some w17, some w377, some w15, none, some w254, some w2757, none, some w1695,
  none, none, none, some w134, none, none, none, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, some w1643, some w15190, none, some w165, none, none, none, none,
  none, some w638, some w21, some w1691, some w160, some w1950, none, none, none, none, none, none,
  some w693, some w2295, some w181, some w2350, none, none, none, none, none, none, none, some w115,
  some w35, some w3293, none, none, none, none, none, none, none, none, some w140, some w5868,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w6059, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2961
]
private def group14_pathWords62 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 517983327265, 582407836705, 0,
  728117957665, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23211909921, 27181811505, 32652022817, 36896658465,
  40923190305, 45486593057, 0, 0, 15729124674, 18630681362, 23211909906, 0, 32373957954,
  36400489794, 0, 45507372354, 0, 0, 0, 18630611475, 0, 0,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 32365426260, 36391958100, 0, 45507555620, 0, 0, 0, 0,
  0, 27810533957, 32373936709, 36899590725, 40926122565, 45489525317, 0, 0, 0,
  0, 0, 0, 32651682902, 36896318550, 40922850390, 45486253142, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43861158279, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 45403693944,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2268484641, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2837526136
]⟩

private def group14_seed62 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17919275848215, group14_pathWords62, 3, [0, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group14_pathWords62.checked 17919275848215 = true from checked_of_cells (cells := group14_pathCells62) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells63 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w182, none, some w107, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w97, none, some w135, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w173, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w14, some w2145, some w820, some w1366,
  some w418, some w41, none, none, some w17, some w377, some w15, none, none, some w246, none, none,
  none, none, none, some w134, none, some w277, none, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, none, some w407, some w343, some w2083, none, none, none, none,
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
private def group14_pathWords63 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434906896945, 0, 591152960545, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23211909921, 27181811505, 31763634737, 36899734065,
  41397146657, 45507564577, 0, 0, 15729124674, 18630681362, 23211909906, 0, 0,
  36947060034, 0, 0, 0, 0, 0, 18630611475, 0, 27181681059,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 0, 36946736724, 41390601812, 45400421972, 0, 0, 0, 0,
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

private def group14_seed63 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17919275909655, group14_pathWords63, 3, [0, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group14_pathWords63.checked 17919275909655 = true from checked_of_cells (cells := group14_pathCells63) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

def batch62 : Array (CliqueBoxSeed 10 3 7 8 (by decide)) :=
  #[group14_seed0, group14_seed1, group14_seed2, group14_seed3, group14_seed4, group14_seed5, group14_seed6, group14_seed7, group14_seed8, group14_seed9, group14_seed10, group14_seed11, group14_seed12, group14_seed13, group14_seed14, group14_seed15, group14_seed16, group14_seed17, group14_seed18, group14_seed19, group14_seed20, group14_seed21, group14_seed22, group14_seed23, group14_seed24, group14_seed25, group14_seed26, group14_seed27, group14_seed28, group14_seed29, group14_seed30, group14_seed31, group14_seed32, group14_seed33, group14_seed34, group14_seed35, group14_seed36, group14_seed37, group14_seed38, group14_seed39, group14_seed40, group14_seed41, group14_seed42, group14_seed43, group14_seed44, group14_seed45, group14_seed46, group14_seed47, group14_seed48, group14_seed49, group14_seed50, group14_seed51, group14_seed52, group14_seed53, group14_seed54, group14_seed55, group14_seed56, group14_seed57, group14_seed58, group14_seed59, group14_seed60, group14_seed61, group14_seed62, group14_seed63]

end RamseyC11.CliqueProfiles.Ear3Length8
end
