module
import Lean
import all RamseyC11.CliqueEarChecking

import all RamseyC11.EightEdgeEars.Part01Segment008


section
namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 8192
set_option maxHeartbeats 0

open ExactPathReplay TrianglePathBank

private def group54_pathCells0 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w884, none, none, some w38, some w11, none, none,
  none, some w2, none, some w661, none, none, none, none, none, none, none, some w1360,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w344,
  some w2182, none, some w3884, some w667, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w1955, none, none, none,
  none, none, none, none, none, none, none, some w1957, none, some w10476, none, none,
  none, none, none, none, none, none, some w1958, none, none, none, none, none,
  none, none, none, none, none, some w1959, none, none, none, none, none, none,
  none, none, none, none, none, some w971, none, some w1310, some w14, none, some w1690, none,
  some w79, some w283, none, none, some w436, some w51, some w15, none, some w1413, none, some w2817, some w1132,
  none, none, none, none, some w2073, none, none, none, some w16, some w1251, none, none,
  none, none, some w73, some w22, some w895, some w4163, some w1225, some w4178, none, none, none, none,
  none, some w400, some w21, none, some w7408, some w2304, none, none, none, none, none, none,
  some w479, some w3995, none, some w10356, none, none, none, none, none, none, none, some w662,
  some w10265, some w3175, none, none, none, none, none, none, none, none, some w711, some w4010,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, none, none, some w193, some w1815, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w2431, some w7831,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1231
]
private def group54_pathWords0 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 444690801745, 0, 0, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 444690797890, 0, 0,
  0, 0, 0, 0, 0, 296661518755, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690800980,
  517983000100, 0, 662372241700, 728121021220, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982999590, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146599015, 0, 728048681575, 0, 0,
  0, 0, 0, 0, 0, 0, 662252562040, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700436342665,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004881, 0, 17825307185, 23211909921, 0, 32373941329, 0,
  40926265905, 43896951841, 0, 0, 15729124626, 18630613554, 23211909906, 0, 32373937474,
  0, 41398265106, 45507563826, 0, 0, 0, 0, 21783611811, 0,
  0, 0, 40926265875, 45507563811, 0, 0, 0, 0, 23211909924,
  27793174820, 32373940564, 36946662948, 40926253860, 43896951076, 0, 0, 0, 0,
  0, 27793175061, 32373936709, 0, 41398264341, 45507552021, 0, 0, 0,
  0, 0, 0, 32373940566, 36946662438, 0, 45503042598, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 40853914215, 45503092071, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 43777271416,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 0,
  0, 2557891617, 2844222001, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2557890852, 2843943252, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735892361
]⟩

private def group54_seed0 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901567363671, group54_pathWords0, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group54_pathWords0.checked 17901567363671 = true from checked_of_cells (cells := group54_pathCells0) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group54_pathCells1 : List (Option (WordWitness 10)) := [
  none, some w65, some w3862, some w3, none, some w529, some w634, none, some w32197, none, none, none,
  some w26, some w2, some w698, some w600, some w793, none, some w354, some w50, none, none, none, some w476,
  some w609, none, none, none, none, some w3890, none, none, none, none, some w27, some w109,
  some w72, none, some w2842, some w580, none, none, none, none, none, some w31, none, none,
  some w3091, some w800, none, none, none, none, none, none, some w4642, none, none, none,
  none, none, none, none, none, none, none, some w5081, none, some w32926, none, none,
  none, none, none, none, none, none, some w5085, none, none, none, none, none,
  none, none, none, none, none, some w5091, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w139, some w14, none, some w1572, some w1067,
  some w1727, some w1037, none, none, none, some w51, some w15, none, some w1270, some w1273, some w124, some w771,
  none, none, none, some w1173, none, none, none, none, some w4368, some w176, none, none,
  none, none, some w201, some w82, some w352, some w266, some w4818, some w3294, none, none, none, none,
  none, some w146, some w86, none, some w1288, some w5042, none, none, none, none, none, none,
  some w159, some w5837, none, some w29941, none, none, none, none, none, none, none, some w200,
  some w28471, some w1184, none, none, none, none, none, none, none, none, some w234, some w6513,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w829, none,
  none, none, some w398, some w7298, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w24856, some w2069, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1231
]
private def group54_pathWords1 : PathTable 10 := ⟨#[
  0, 153168078145, 251665982785, 298089816865, 0, 444690801985, 517983069505, 0, 662372230465,
  0, 0, 0, 251665994770, 298089816850, 361107130210, 444690797650, 517982995810, 0,
  662372242450, 728121033010, 0, 0, 0, 279800416675, 361086028195, 0, 0,
  0, 0, 728120841235, 0, 0, 0, 0, 371390558740, 444690797140,
  517982987860, 0, 662372241940, 728121025300, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 662372229445, 728120832325, 0, 0, 0, 0,
  0, 0, 517982995750, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146537575, 0, 728048620135, 0, 0,
  0, 0, 0, 0, 0, 0, 662251579000, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700420614025,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630613553, 23211909921, 0, 32373941569, 36946732353,
  41398265121, 45507564081, 0, 0, 0, 18630613554, 23211909906, 0, 32373937234,
  36946658658, 40926265650, 43896951826, 0, 0, 0, 17488644515, 0, 0,
  0, 0, 40926073875, 45507564051, 0, 0, 0, 0, 23211909908,
  27793175060, 32373936724, 36946650708, 41398264340, 43896951316, 0, 0, 0, 0,
  0, 27793174821, 32373940549, 0, 40926064965, 43896938821, 0, 0, 0,
  0, 0, 0, 32373936726, 36946658598, 0, 45503038758, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 40853852775, 45503030631, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43776288376,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1450744370, 0,
  0, 0, 2557891602, 2843939922, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2587391525, 2843943237, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735892361
]⟩

private def group54_seed1 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901567363727, group54_pathWords1, 3, [1, 4, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group54_pathWords1.checked 17901567363727 = true from checked_of_cells (cells := group54_pathCells1) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group54_pathCells2 : List (Option (WordWitness 10)) := [
  none, some w2905, none, some w3, none, none, some w634, none, none, some w3205, none, none,
  some w26, some w2, some w698, some w477, some w793, none, some w354, some w50, none, none, none, none,
  some w609, none, none, none, none, some w56, none, none, none, none, some w27, none,
  some w2909, none, none, some w397, none, none, none, none, none, some w31, none, none,
  some w3091, some w800, none, none, none, none, none, none, some w2772, none, none, none,
  none, none, none, none, none, none, none, some w2915, none, some w11779, none, none,
  none, none, none, none, none, none, some w2922, none, none, none, none, none,
  none, none, none, none, none, some w2925, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w14, some w2252, some w2751, some w1067,
  some w4603, some w141, none, none, none, some w51, some w15, none, some w851, some w1273, some w124, some w142,
  none, none, none, some w1173, none, none, none, none, some w123, some w93, none, none,
  none, none, some w201, some w82, some w582, some w4165, some w684, some w13248, none, none, none, none,
  none, some w239, some w86, none, some w1288, some w919, none, none, none, none, none, none,
  some w232, some w3843, none, some w11616, none, none, none, none, none, none, none, some w268,
  some w11473, some w1357, none, none, none, none, none, none, none, none, some w337, some w3685,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1498, none, none,
  some w11115, none, none, some w4978, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w1685, none, none, some w17811,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2285
]
private def group54_pathWords2 : PathTable 10 := ⟨#[
  0, 165232129345, 0, 298089816865, 0, 0, 517983069505, 0, 0,
  728120833345, 0, 0, 251665994770, 298089816850, 361107130210, 444690813970, 517982995810, 0,
  662372242450, 728121033010, 0, 0, 0, 0, 361086028195, 0, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517983265300, 0, 0, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 662372229445, 728120832325, 0, 0, 0, 0,
  0, 0, 517983256870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591150715495, 0, 728052798055, 0, 0,
  0, 0, 0, 0, 0, 0, 662318425720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 701490161545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211909921, 27793175873, 32373954081, 36946732353,
  40926065985, 45507564321, 0, 0, 0, 18630613554, 23211909906, 0, 32373953554,
  36946658658, 40926265650, 45507564306, 0, 0, 0, 17488644515, 0, 0,
  0, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 32373941844, 36946928148, 40926261780, 45503308308, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 0, 40926064965, 45507551541, 0, 0, 0,
  0, 0, 0, 32373937238, 36946919718, 0, 45503299878, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 40858030695, 45503038823, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43843135096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1164411666, 0, 0,
  2023372130, 0, 0, 2843956242, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2023371284, 0, 0, 2743558676, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2843939431
]⟩

private def group54_seed2 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901567363855, group54_pathWords2, 3, [1, 3, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group54_pathWords2.checked 17901567363855 = true from checked_of_cells (cells := group54_pathCells2) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group54_pathCells3 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, some w1558, none, some w38, some w11, none, none,
  none, some w2, none, none, some w1117, none, none, none, none, none, none, none,
  some w1252, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w401, none, none, none, none, none, none, none, none, some w4, some w3561, none,
  some w8076, some w1177, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1310, some w14, none, none, some w2123,
  some w79, some w283, none, none, some w17, some w51, some w15, none, none, some w1693, some w267, some w13243,
  none, none, none, some w2741, some w319, none, none, none, some w16, some w92, none, none,
  none, none, some w73, some w22, some w3985, some w1109, some w9361, some w1506, none, none, none, none,
  none, some w87, some w21, some w4794, some w1709, some w13191, none, none, none, none, none, none,
  some w96, some w23, none, some w192, none, none, none, none, none, none, none, some w115,
  some w170, some w619, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w9976, none, none, none, some w193, some w1815, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w4317, some w1194, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2486
]
private def group54_pathWords3 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 517983061345, 0, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 517983003970, 0,
  0, 0, 0, 0, 0, 0, 361337686435, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517983049300, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517983003205, 0, 662372225605, 728120767045, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 17825307185, 23211909921, 0, 0, 36946724193,
  40926265905, 43896951841, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  36946666818, 41398265154, 45503046978, 0, 0, 0, 17740302755, 22588918179, 0,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32373937700, 36946712148, 41398264100, 45507547940, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946666053, 40925999685, 43896934981, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1411807281, 0, 0,
  0, 2557891617, 2844222001, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2557874757, 2843939397, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736875401
]⟩

private def group54_seed3 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901567364631, group54_pathWords3, 3, [0, 4, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group54_pathWords3.checked 17901567364631 = true from checked_of_cells (cells := group54_pathCells3) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group54_pathCells4 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w529, none, none, none, some w3333, none, none,
  some w26, some w2, none, some w600, some w422, none, some w354, some w50, none, none, none, some w476,
  none, none, none, none, none, some w56, none, none, none, none, some w27, some w109,
  some w2692, none, some w2842, some w580, none, none, none, none, none, some w31, none, none,
  none, some w374, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w408, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w139, some w14, none, some w1673, none,
  some w1727, some w1037, none, none, none, some w51, some w15, none, some w1270, some w607, some w124, some w3072,
  none, none, none, none, none, none, none, none, some w123, some w176, none, none,
  none, none, some w201, some w82, some w352, some w3996, some w1116, some w546, none, none, none, none,
  none, some w146, some w86, none, some w564, some w897, none, none, none, none, none, none,
  some w159, some w90, none, some w679, none, none, none, none, none, none, none, some w200,
  some w657, some w1184, none, none, none, none, none, none, none, none, some w234, some w114,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1498, none, none,
  none, none, some w5779, some w806, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w8431, some w4762,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2284
]
private def group54_pathWords4 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 444690801985, 0, 0, 0,
  728120894785, 0, 0, 251665994770, 298089816850, 0, 444690797650, 517983327250, 0,
  662372242450, 728121033010, 0, 0, 0, 279800416675, 0, 0, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690797140,
  517983326740, 0, 662372241940, 728121025300, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630613553, 23211909921, 0, 32373957921, 0,
  41398265121, 45507564081, 0, 0, 0, 18630613554, 23211909906, 0, 32373937234,
  36946990098, 40926265650, 45503370258, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265635, 45507564051, 0, 0, 0, 0, 23211909908,
  27793175060, 32373936724, 36946989588, 40926257940, 45507555860, 0, 0, 0, 0,
  0, 27793174821, 32373940549, 0, 40926126405, 45507555621, 0, 0, 0,
  0, 0, 0, 32373936726, 36946711638, 0, 45503091798, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 40854701415, 45503030631, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1164411666, 0, 0,
  0, 0, 2553697298, 2844222226, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2557882900, 2844222228, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737137545
]⟩

private def group54_seed4 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901567365775, group54_pathWords4, 3, [1, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 36
  validPaths := (show group54_pathWords4.checked 17901567365775 = true from checked_of_cells (cells := group54_pathCells4) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group54_pathCells5 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, some w634, none, none, none, none, none,
  some w26, some w2, some w698, none, some w422, none, some w354, some w50, none, none, none, none,
  some w609, none, none, none, none, some w56, none, none, none, none, some w27, none,
  some w72, none, none, none, none, none, none, none, none, some w31, some w2835, none,
  some w3091, some w374, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w408, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w14, none, some w1503, some w1067,
  some w2344, some w5875, none, none, none, some w51, some w15, none, none, some w607, some w124, some w3072,
  none, none, none, some w1173, none, none, none, none, some w123, some w93, none, none,
  none, none, some w201, some w82, some w3401, some w266, some w4818, some w546, none, none, none, none,
  none, some w239, some w86, some w3540, some w564, some w19286, none, none, none, none, none, none,
  some w232, some w90, none, some w679, none, none, none, none, none, none, none, some w268,
  some w657, some w1357, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w829, none,
  none, none, some w5779, some w806, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w17644, some w2069, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1231
]
private def group54_pathWords5 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 517983069505, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 361107130210, 0, 517983327250, 0,
  662372242450, 728121033010, 0, 0, 0, 0, 361086028195, 0, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517982987860, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 517983314245, 0, 662372229445, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211909921, 0, 32373957953, 36946732353,
  41398265153, 45503112513, 0, 0, 0, 18630613554, 23211909906, 0, 0,
  36946990098, 40926265650, 45503370258, 0, 0, 0, 17488644515, 0, 0,
  0, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 32373957140, 36946650708, 41398264340, 45507555860, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36946977093, 40926126405, 45503357253, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 0, 45503091798, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 40854701415, 45503038823, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1450744370, 0,
  0, 0, 2553697298, 2844222226, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2553684293, 2843943237, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735892361
]⟩

private def group54_seed5 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901567367695, group54_pathWords5, 3, [1, 4, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group54_pathWords5.checked 17901567367695 = true from checked_of_cells (cells := group54_pathCells5) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group54_pathCells6 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, none, none, some w38, some w11, none, none,
  some w26, some w2, some w136, none, none, none, some w354, some w50, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, some w833, none,
  none, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w408, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w617, some w599, some w340, some w14, some w1249, none, none,
  some w3681, some w283, none, none, some w1478, some w359, some w15, some w1035, none, none, some w11531, some w771,
  none, none, none, none, none, none, none, none, some w16, some w445, none, none,
  none, none, some w201, some w82, none, none, none, none, none, none, none, none,
  none, some w239, some w86, some w2339, none, some w13244, none, none, none, none, none, none,
  some w1420, some w90, none, some w679, none, none, none, none, none, none, none, some w1645,
  some w657, some w10357, none, none, none, none, none, none, none, none, some w1768, some w114,
  none, none, none, none, none, none, none, none, none, some w1624, none, none,
  none, none, none, none, none, none, none, none, none, some w1812, none, none,
  none, none, none, none, some w193, some w4552, none, none, none, none, none, none,
  none, none, some w398, some w10073, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w7814
]
private def group54_pathWords6 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 0, 0, 662372242465,
  728121033265, 0, 0, 251665994770, 298089816850, 362514326290, 0, 0, 0,
  662372242450, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 517983048805, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 15729124385, 18916942625, 23211909921, 27793175105, 0, 0,
  41398264865, 43896951841, 0, 0, 15729124370, 18916942610, 23211909906, 27793174850, 0,
  0, 41398264850, 43896951826, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45507559955, 0, 0, 0, 0, 23211909908,
  27793175060, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36946711653, 0, 45503091813, 0, 0, 0,
  0, 0, 0, 32373940550, 36946711638, 0, 45503091798, 0, 0,
  0, 0, 0, 0, 0, 36946711655, 40854701415, 45503091815, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572600, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789870985, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609646641, 0, 0, 0, 0, 0,
  0, 2557891617, 2743559201, 0, 0, 0, 0, 0, 0,
  0, 0, 2557891602, 2743559186, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736023433
]⟩

private def group54_seed6 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901567369759, group54_pathWords6, 3, [0, 1, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group54_pathWords6.checked 17901567369759 = true from checked_of_cells (cells := group54_pathCells6) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group54_pathCells7 : List (Option (WordWitness 10)) := [
  none, some w1452, some w4628, some w3, some w137, some w529, some w8040, none, some w32199, some w5635, none, none,
  some w26, some w2, some w136, some w600, some w6992, none, some w354, some w50, none, none, none, some w476,
  some w6974, none, none, none, none, some w4664, none, none, none, none, some w27, some w109,
  some w1699, none, some w2842, some w580, none, none, none, none, none, some w31, some w833, none,
  some w32198, some w7027, none, none, none, none, none, none, some w1454, none, none, none,
  none, none, none, none, none, none, none, some w1529, none, some w9505, none, none,
  none, none, none, none, none, none, some w1512, none, none, none, none, none,
  none, none, none, none, none, some w1532, none, none, none, none, none, none,
  none, none, none, none, none, some w226, none, some w340, some w14, none, none, none,
  none, none, none, none, none, some w359, some w15, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w201, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w17197, none, some w295,
  some w2203, none, none, none, none, none, none, none, none, some w1498, some w5481, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w5485
]
private def group54_pathWords7 : PathTable 10 := ⟨#[
  0, 160096098865, 251665990945, 298089816865, 362514326305, 444690801985, 517983065665, 0, 662372238625,
  728120971825, 0, 0, 251665994770, 298089816850, 362514326290, 444690797650, 517982996050, 0,
  662372242450, 728121033010, 0, 0, 0, 279800416675, 352529648035, 0, 0,
  0, 0, 728120971795, 0, 0, 0, 0, 371390558740, 444690797140,
  517982987620, 0, 662372241940, 728121025300, 0, 0, 0, 0, 0,
  444690800965, 517983048805, 0, 662372237605, 728120955685, 0, 0, 0, 0,
  0, 0, 517982987590, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146407015, 0, 728048489575, 0, 0,
  0, 0, 0, 0, 0, 0, 662249490040, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700387190665,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 0, 18916942625, 23211909921, 0, 0, 0,
  0, 0, 0, 0, 0, 18916942610, 23211909906, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211909908,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 625375281, 0, 1164411681, 1416069921, 0, 0,
  0, 0, 0, 0, 0, 0, 1164411666, 1416069906, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450717716
]⟩

private def group54_seed7 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901567369871, group54_pathWords7, 2, [0, 1, 3, 4]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group54_pathWords7.checked 17901567369871 = true from checked_of_cells (cells := group54_pathCells7) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group54_pathCells8 : List (Option (WordWitness 10)) := [
  none, some w1452, some w1, some w3, some w137, none, none, none, some w38, some w11, none, none,
  none, some w2, some w136, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w1699, none, none, none, none, none, none, none, none, some w4, some w211, none,
  none, none, none, none, none, none, none, none, some w1454, none, none, none,
  none, none, none, none, none, none, none, some w1529, none, some w9505, none, none,
  none, none, none, none, none, none, some w1512, none, none, none, none, none,
  none, none, none, none, none, some w1532, none, none, none, none, none, none,
  none, none, none, none, none, some w617, some w599, some w340, some w14, none, none, none,
  some w3681, some w283, none, none, some w17, some w359, some w15, none, none, none, some w267, none,
  none, none, none, some w522, some w5241, none, none, none, some w16, some w445, none, none,
  none, none, some w73, some w22, some w352, some w4599, some w1555, some w29937, none, none, none, none,
  none, some w146, some w21, some w871, some w13145, some w7430, none, none, none, none, none, none,
  some w321, some w2759, none, some w13242, none, none, none, none, none, none, none, some w376,
  some w13089, some w2000, none, none, none, none, none, none, none, none, some w509, some w3292,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1990, some w472, some w515, none, none, none,
  none, none, none, none, none, some w1787, some w2282, none, none, none, none, none,
  none, none, none, none, some w4968
]
private def group54_pathWords8 : PathTable 10 := ⟨#[
  0, 160096098865, 251665994785, 298089816865, 362514326305, 0, 0, 0, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  517982987620, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987590, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146407015, 0, 728048489575, 0, 0,
  0, 0, 0, 0, 0, 0, 662249490040, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700387190665,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 15729124385, 18916942625, 23211909921, 0, 0, 0,
  41398264865, 43896951841, 0, 0, 15729124674, 18916942610, 23211909906, 0, 0,
  0, 41398265154, 0, 0, 0, 0, 17807411619, 22085601699, 0,
  0, 0, 40926265875, 45507559955, 0, 0, 0, 0, 23211909924,
  27793174820, 32373936724, 36946650468, 41398265124, 45503030628, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36946650213, 41398264869, 45503030373, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650438, 0, 45503030598, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 40853722215, 45503030375, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 43774199416,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450717476, 1737073444, 2023371044, 0, 0, 0, 0, 0, 0,
  0, 0, 1737073445, 2023371045, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023371334
]⟩

private def group54_seed8 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901567369879, group54_pathWords8, 3, [3, 4, 5, 6]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group54_pathWords8.checked 17901567369879 = true from checked_of_cells (cells := group54_pathCells8) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group54_pathCells9 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, some w100, some w3873, none, some w38, some w2624, none, none,
  none, some w2, some w136, none, none, none, none, some w2623, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w67, none, none, none, none, none, some w4, some w211, none,
  none, some w3012, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w617, some w599, some w340, some w14, none, some w281, some w7379,
  some w5032, some w141, none, none, some w17, some w359, some w15, some w373, some w6922, none, some w4807, some w142,
  none, none, none, none, none, none, none, none, some w16, some w445, none, none,
  none, none, some w73, some w22, none, none, some w162, some w365, none, none, none, none,
  none, some w87, some w21, some w871, some w5031, some w4388, none, none, none, none, none, none,
  some w321, some w23, none, some w192, none, none, none, none, none, none, none, some w376,
  some w170, some w2000, none, none, none, none, none, none, none, none, some w509, some w37,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w2203, none, some w24088, none, none, some w2070, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1139, none, none, some w1194, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w6432
]
private def group54_pathWords9 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 444690813985, 517983265825, 0, 662372242465,
  728120972065, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 728120972050, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 0, 0, 728120959285, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 15729124385, 18916942625, 23211909921, 0, 32373953569, 36946928673,
  40926204705, 45507564321, 0, 0, 15729124674, 18916942610, 23211909906, 27793175874, 32373954114,
  0, 40926204690, 45507564306, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45507559955, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650213, 40926191925, 45507559989, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 0, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 40853718375, 45503030375, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1416069921, 0, 2016764961,
  0, 0, 2843956257, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2023371333, 0, 0, 2843939397, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2843944039
]⟩

private def group54_seed9 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901567370007, group54_pathWords9, 3, [0, 4, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group54_pathWords9.checked 17901567370007 = true from checked_of_cells (cells := group54_pathCells9) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group54_pathCells10 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, some w137, none, some w634, none, none, none, none, none,
  some w26, some w2, some w136, none, some w793, none, some w354, some w50, none, none, none, none,
  some w609, none, none, none, none, some w56, none, none, none, none, some w27, none,
  some w72, none, none, none, none, none, none, none, none, some w31, some w1244, none,
  some w3091, some w800, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w408, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w2876, none, some w340, some w14, none, some w8520, none,
  none, none, none, none, none, some w359, some w15, none, some w9273, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w201, none, some w582, none, none, none, none, none, none, none,
  none, none, some w86, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w3051, none, some w295,
  some w2203, none, some w24087, none, none, none, none, none, none, some w1498, some w5481, none,
  some w24085, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w5485, none, some w1685, none, none, none,
  none, none, none, none, none, none, some w2204
]
private def group54_pathWords10 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 362514326305, 0, 517983069505, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 362514326290, 0, 517982995810, 0,
  662372242450, 728121033010, 0, 0, 0, 0, 361086028195, 0, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517982987860, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 517982987845, 0, 662372229445, 728120832325, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004865, 0, 18916942625, 23211909921, 0, 32373941825, 0,
  0, 0, 0, 0, 0, 18916942610, 23211909906, 0, 32373937250,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211909908,
  0, 32373941844, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 32373940549, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 645438001, 0, 1164411681, 1416069921, 0, 2016568641,
  0, 0, 0, 0, 0, 0, 1164411666, 1416069906, 0,
  2016494946, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450717716, 0, 2023371284, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2023371077
]⟩

private def group54_seed10 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901567371791, group54_pathWords10, 2, [0, 1, 3, 4, 6]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group54_pathWords10.checked 17901567371791 = true from checked_of_cells (cells := group54_pathCells10) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group54_pathCells11 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, some w182, none, some w499, some w38, some w11, none, none,
  some w26, some w2, some w285, some w636, none, some w549, some w354, some w50, none, none, none, none,
  none, some w458, none, none, none, some w0, none, none, none, none, some w27, none,
  none, some w97, none, some w814, none, none, none, none, none, some w31, none, some w4414,
  none, some w32925, none, none, none, none, none, none, some w34, none, some w2185, some w506,
  none, none, none, none, none, none, none, some w39, none, some w408, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w14, some w1249, none, none,
  some w79, some w283, none, none, some w17, some w51, some w15, some w1035, none, none, some w124, some w771,
  none, none, none, none, some w767, some w277, none, none, some w16, some w93, none, none,
  none, none, some w201, some w82, none, some w407, some w1766, some w1951, none, none, none, none,
  none, some w239, some w86, some w284, some w3289, some w929, none, none, none, none, none, none,
  some w232, some w90, some w774, some w679, none, none, none, none, none, none, none, some w268,
  some w657, some w1357, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w3515, some w3966, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w17769
]
private def group54_pathWords11 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 434906896945, 0, 591147787585, 662372242465,
  728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 434886056050, 0, 591146538610,
  662372242450, 728121033010, 0, 0, 0, 0, 0, 434884807075, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 591146415700, 0, 728048498260, 0, 0, 0, 0, 0,
  444690800965, 0, 591146526565, 0, 728048609125, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662371963990, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211909921, 27793175105, 0, 0,
  40926265905, 43896951841, 0, 0, 15729124674, 18630613554, 23211909906, 27793174850, 0,
  0, 40926265650, 43896951826, 0, 0, 0, 0, 22567946659, 27181681059,
  0, 0, 40926265875, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 0, 36946736724, 40853730900, 45503116884, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36946650981, 41398247749, 45507293509, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 40921928790, 45503091798, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 40854701415, 45503038823, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2553418838, 2843939926, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736007049
]⟩

private def group54_seed11 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901567427103, group54_pathWords11, 3, [5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 32
  validPaths := (show group54_pathWords11.checked 17901567427103 = true from checked_of_cells (cells := group54_pathCells11) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group54_pathCells12 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w797, none, some w721, none, some w13, none, none,
  some w26, some w2, some w824, some w636, none, some w549, some w354, some w12, none, none, none, none,
  none, some w458, none, none, none, some w56, none, none, none, none, some w27, none,
  none, some w97, none, some w814, none, none, none, none, none, some w31, none, some w4649,
  none, some w15769, none, none, none, none, none, none, some w34, none, some w2185, some w506,
  none, none, none, none, none, none, none, some w39, none, some w408, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w14, none, none, none,
  some w80, some w449, none, none, none, some w51, some w15, some w1845, none, some w1199, some w85, some w771,
  none, none, none, none, some w767, none, none, none, some w123, some w93, none, none,
  none, none, some w201, some w82, none, some w407, some w1766, some w1951, none, none, none, none,
  none, some w239, some w86, some w284, some w3289, some w929, none, none, none, none, none, none,
  some w232, some w90, some w774, some w679, none, none, none, none, none, none, none, some w268,
  some w657, some w1357, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w312,
  none, none, some w398, some w3648, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w3515, some w3966, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w10066
]
private def group54_pathWords12 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 434926880545, 0, 591149754145, 0,
  728121033505, 0, 0, 251665994770, 298089816850, 371390559250, 434886056050, 0, 591146538610,
  662372242450, 728121033490, 0, 0, 0, 0, 0, 434884807075, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 591146415700, 0, 728048498260, 0, 0, 0, 0, 0,
  444690800965, 0, 591149475685, 0, 728051558245, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662371963990, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211909921, 0, 0, 0,
  40926266145, 45507564593, 0, 0, 0, 18630613554, 23211909906, 27793175570, 0,
  36946859634, 40926266130, 43896951826, 0, 0, 0, 0, 22567946659, 0,
  0, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 0, 36946736724, 40853730900, 45503116884, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36946650981, 41398247749, 45507293509, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 40921928790, 45503091798, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 40854701415, 45503038823, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1737073426,
  0, 0, 2557891602, 2736019058, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2553418838, 2843939926, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2738956169
]⟩

private def group54_seed12 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901567427119, group54_pathWords12, 3, [1, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group54_pathWords12.checked 17901567427119 = true from checked_of_cells (cells := group54_pathCells12) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group54_pathCells13 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, some w499, none, some w3097, none, none,
  some w26, some w2, none, some w636, none, some w549, some w354, some w50, none, none, none, none,
  none, some w458, none, none, none, some w56, none, none, none, none, some w27, some w344,
  none, some w3311, none, some w32932, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, some w2185, some w506,
  none, none, none, none, none, none, none, some w39, none, some w408, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w971, some w130, some w139, some w14, none, none, some w4359,
  some w5024, some w29950, none, none, some w436, some w51, some w15, some w4145, none, some w3842, some w2817, some w771,
  none, none, none, some w2742, some w767, some w2885, none, none, some w123, some w93, none, none,
  none, none, some w201, some w82, some w895, some w407, some w28473, some w9409, none, none, none, none,
  none, some w400, some w86, some w284, some w3289, some w929, none, none, none, none, none, none,
  some w479, some w90, some w11529, some w2903, none, none, none, none, none, none, none, some w662,
  some w657, some w3175, none, none, none, none, none, none, none, none, some w711, some w114,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1498, none, some w312,
  none, none, none, some w6871, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1569, none, none, none, some w3054,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w6878
]
private def group54_pathWords13 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 591147787585, 0,
  728049870145, 0, 0, 251665994770, 298089816850, 0, 434886056050, 0, 591146538610,
  662372242450, 728121033010, 0, 0, 0, 0, 0, 434884807075, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690800980,
  0, 591147787540, 0, 728049870100, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662371963990, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004881, 15729124673, 18630613553, 23211909921, 0, 0, 36946736721,
  40855102785, 45503116881, 0, 0, 15729124626, 18630613554, 23211909906, 27132598386, 0,
  36946663026, 41398265106, 43896951826, 0, 0, 0, 18541414819, 22567946659, 27131349411,
  0, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 32373940564, 36946736724, 40855102740, 45507293524, 0, 0, 0, 0,
  0, 27793175061, 32373940549, 36946650981, 41398247749, 45507293509, 0, 0, 0,
  0, 0, 0, 32373940566, 36946711638, 41398247766, 45507293526, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 40854701415, 45503092071, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1164411666, 0, 1737073426,
  0, 0, 0, 2743559442, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073428, 0, 0, 0, 2844205844, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2843943254
]⟩

private def group54_seed13 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901567427151, group54_pathWords13, 3, [1, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group54_pathWords13.checked 17901567427151 = true from checked_of_cells (cells := group54_pathCells13) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group54_pathCells14 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w182, none, none, some w38, some w11, none, none,
  none, some w2, none, some w661, none, none, none, none, none, none, none, some w1026,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w6191,
  none, some w6207, some w3884, some w667, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w5619, none, some w32928,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w971, some w6887, some w139, some w14, none, some w1690, some w4359,
  some w79, some w283, none, none, some w436, some w51, some w15, some w4145, some w1413, some w3842, some w2817, some w1132,
  none, none, none, some w2742, none, some w2885, none, none, some w16, some w6531, none, none,
  none, none, some w73, some w22, some w895, some w407, some w1225, some w4178, none, none, none, none,
  none, some w400, some w21, some w284, none, some w2127, none, none, none, none, none, none,
  some w479, some w23, some w11529, some w2903, none, none, none, none, none, none, none, some w6138,
  some w170, some w29943, none, none, none, none, none, none, none, none, some w6500, some w37,
  none, none, none, none, none, none, none, none, none, some w6514, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, none, none, some w193, some w10093, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w2431, some w11185,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w3961
]
private def group54_pathWords14 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434906896945, 0, 0, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 444690797890, 0, 0,
  0, 0, 0, 0, 0, 283826948515, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 434121574180,
  0, 591146608420, 662372241700, 728121021220, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146599030, 0, 728048681590, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004881, 15729108049, 18630613553, 23211909921, 0, 32373941329, 36946736721,
  40926265905, 43896951841, 0, 0, 15729124626, 18630613554, 23211909906, 27132598386, 32373937474,
  36946663026, 41398265106, 45507563826, 0, 0, 0, 18541414819, 0, 27131349411,
  0, 0, 40926265875, 45507298579, 0, 0, 0, 0, 23211909924,
  27793174820, 32373940564, 36946736724, 40926253860, 43896951076, 0, 0, 0, 0,
  0, 27793175061, 32373936709, 36946650981, 0, 45503031141, 0, 0, 0,
  0, 0, 0, 32373940566, 36946650198, 41398247766, 45507293526, 0, 0,
  0, 0, 0, 0, 0, 36946662439, 40853718375, 45503042599, 0,
  0, 0, 0, 0, 0, 0, 0, 41390785144, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43777271689, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 0,
  0, 2557891617, 2843944017, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2557890852, 2736088868, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736088969
]⟩

private def group54_seed14 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901567427159, group54_pathWords14, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 41
  validPaths := (show group54_pathWords14.checked 17901567427159 = true from checked_of_cells (cells := group54_pathCells14) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group54_pathCells15 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w529, none, some w499, none, some w3097, none, none,
  some w26, some w2, none, some w600, none, some w549, some w354, some w50, none, none, none, some w476,
  none, some w458, none, none, none, some w56, none, none, none, none, some w27, some w4404,
  none, some w97, some w2842, some w580, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w4647, some w2185, some w506,
  none, none, none, none, none, none, none, some w39, none, some w408, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w2533, some w14, some w2493, some w1572, none,
  some w1727, some w1037, none, none, none, some w51, some w15, none, some w1270, none, some w124, some w771,
  none, none, none, none, some w767, none, none, none, some w123, some w176, none, none,
  none, none, some w5802, some w82, some w352, some w407, some w1116, some w3294, none, none, none, none,
  none, some w146, some w86, some w284, some w3289, some w929, none, none, none, none, none, none,
  some w159, some w90, some w774, some w679, none, none, none, none, none, none, none, some w5557,
  some w657, some w19282, none, none, none, none, none, none, none, none, some w6154, some w114,
  none, none, none, none, none, none, none, none, none, some w6957, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w23819, none, none, some w3132, some w3054,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w24854, some w3136, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2284
]
private def group54_pathWords15 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 444690801985, 0, 591147787585, 0,
  728049870145, 0, 0, 251665994770, 298089816850, 0, 444690797650, 0, 591146538610,
  662372242450, 728121033010, 0, 0, 0, 279800416675, 0, 434884807075, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 434455028500,
  0, 591146415700, 662372241940, 728121025300, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591146537590, 662371963990, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18563504689, 23211909921, 27153439281, 32373941569, 0,
  41398265121, 45507564081, 0, 0, 0, 18630613554, 23211909906, 0, 32373937234,
  0, 40926265650, 43896951826, 0, 0, 0, 0, 22567946659, 0,
  0, 0, 40926265635, 45507564051, 0, 0, 0, 0, 22138168084,
  27793175060, 32373936724, 36946736724, 40926257940, 43896951316, 0, 0, 0, 0,
  0, 27793174821, 32373940549, 36946650981, 41398247749, 45507293509, 0, 0, 0,
  0, 0, 0, 32373936726, 36946711638, 40921928790, 45503091798, 0, 0,
  0, 0, 0, 0, 0, 36946658599, 40854701415, 45503038759, 0,
  0, 0, 0, 0, 0, 0, 0, 41390723704, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776288649, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1697088276, 0, 0, 2557891092, 2844205844, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2587390550, 2843939414, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737137545
]⟩

private def group54_seed15 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901567427215, group54_pathWords15, 3, [3, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 46
  validPaths := (show group54_pathWords15.checked 17901567427215 = true from checked_of_cells (cells := group54_pathCells15) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group54_pathCells16 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, some w499, none, some w3097, none, none,
  some w26, some w2, none, some w477, none, some w549, some w354, some w50, none, none, none, none,
  none, some w458, none, none, none, some w56, none, none, none, none, some w27, some w2831,
  none, some w2774, none, some w397, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w3877, some w2185, some w506,
  none, none, none, none, none, none, none, some w39, none, some w408, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w3522, some w130, some w1443, some w14, some w1688, none, some w1575,
  some w5024, some w141, none, none, none, some w51, some w15, none, some w851, none, some w124, some w142,
  none, none, none, none, some w767, none, none, none, some w123, some w93, none, none,
  none, none, some w3652, some w82, none, some w407, some w684, some w1276, none, none, none, none,
  none, some w239, some w86, some w284, some w3289, some w929, none, none, none, none, none, none,
  some w232, some w90, some w774, some w1195, none, none, none, none, none, none, none, some w3539,
  some w657, some w13247, none, none, none, none, none, none, none, none, some w3851, some w114,
  none, none, none, none, none, none, none, none, none, some w4383, none, none,
  none, none, none, none, none, none, none, none, none, some w6831, none, some w295,
  none, none, none, none, none, some w2437, none, none, none, some w1498, none, none,
  none, none, none, some w4978, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w6075
]
private def group54_pathWords16 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 591147787585, 0,
  728049870145, 0, 0, 251665994770, 298089816850, 0, 444690813970, 0, 591146538610,
  662372242450, 728121033010, 0, 0, 0, 0, 0, 434884807075, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 434774766100,
  0, 591150871060, 0, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591150715510, 662371963990, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10613306689, 15729124673, 18583488289, 23211909921, 27173422881, 0, 36946929441,
  40855102785, 45507564321, 0, 0, 0, 18630613554, 23211909906, 0, 32373953554,
  0, 40926265650, 45507564306, 0, 0, 0, 0, 22567946659, 0,
  0, 0, 40926265635, 45507564563, 0, 0, 0, 0, 22457905684,
  27793175060, 0, 36946736724, 40926261780, 45507564308, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36946650981, 41398247749, 45507293509, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 40921928790, 45507285846, 0, 0,
  0, 0, 0, 0, 0, 36946919719, 40854701415, 45503299879, 0,
  0, 0, 0, 0, 0, 0, 0, 41394901624, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43843135369, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 596075841, 0, 1164411681, 0, 0, 0,
  0, 0, 2844222769, 0, 0, 0, 1164411666, 0, 0,
  0, 0, 0, 2843956242, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2740351508
]⟩

private def group54_seed16 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901567427343, group54_pathWords16, 3, [0, 1, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group54_pathWords16.checked 17901567427343 = true from checked_of_cells (cells := group54_pathCells16) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group54_pathCells17 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, some w499, none, some w3097, none, none,
  some w26, some w2, some w730, some w636, none, some w549, some w354, some w50, none, none, none, some w1952,
  none, some w458, none, none, none, some w56, none, none, none, none, some w27, none,
  some w401, some w97, some w10453, some w2570, none, none, none, none, none, some w31, none, some w3436,
  none, some w15767, none, none, none, none, none, none, some w34, none, some w2185, some w506,
  none, none, none, none, none, none, none, some w39, none, some w408, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w14, none, none, none,
  some w5024, none, none, none, none, some w1540, some w15, none, none, none, some w124, some w771,
  none, none, none, none, some w767, none, none, none, some w123, some w93, none, none,
  none, none, some w201, some w82, some w2291, some w5276, some w3544, some w15483, none, none, none, none,
  none, some w239, some w86, some w284, some w3289, some w929, none, none, none, none, none, none,
  some w232, some w90, some w774, some w679, none, none, none, none, none, none, none, some w268,
  some w657, some w1357, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1498, none, none,
  none, none, some w398, some w2963, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w14717, some w3054,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2486
]
private def group54_pathWords17 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 591147787585, 0,
  728049870145, 0, 0, 251665994770, 298089816850, 361154255410, 434886056050, 0, 591146538610,
  662372242450, 728121033010, 0, 0, 0, 297982724515, 0, 434884807075, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517983049300, 591146415700, 662371964500, 728116696660, 0, 0, 0, 0, 0,
  444690800965, 0, 591147786565, 0, 728049869125, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662371963990, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211909921, 0, 0, 0,
  40855102785, 0, 0, 0, 0, 17556871730, 23211909906, 0, 0,
  0, 40926265650, 43896951826, 0, 0, 0, 0, 22567946659, 0,
  0, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 32373937748, 36946736660, 40921929300, 45503116820, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36946650981, 41398247749, 45507293509, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 40921928790, 45503091798, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 40854701415, 45503038823, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1164411666, 0, 0,
  0, 0, 2557891602, 2844221746, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2587390484, 2844205844, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736875401
]⟩

private def group54_seed17 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901567428111, group54_pathWords17, 3, [1, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group54_pathWords17.checked 17901567428111 = true from checked_of_cells (cells := group54_pathCells17) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group54_pathCells18 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1629, some w182, some w1558, none, some w38, some w11, none, none,
  none, some w2, none, none, some w1117, none, none, none, none, none, none, some w1952,
  some w1252, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w401, some w97, some w10453, some w2570, none, none, none, none, none, some w4, none, some w5082,
  some w8076, some w1177, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w4202, none, some w32929, none, none,
  none, none, none, none, none, none, some w4430, none, none, none, none, none,
  none, none, none, none, none, some w4434, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w139, some w14, none, none, none,
  some w79, some w283, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w73, none, none, none, some w9361, some w1506, none, none, none, none,
  none, none, none, none, some w1709, some w13191, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  some w1410, none, none, none, some w193, some w25688, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1990, none, none, none, some w8428, some w12679,
  none, none, none, none, none, none, none, none, some w4317, some w1194, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2486
]
private def group54_pathWords18 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361375565665, 434906896945, 517983061345, 0, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 517983003970, 0,
  0, 0, 0, 0, 0, 297982724515, 361337686435, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517983049300, 591146415700, 662371964500, 728116696660, 0, 0, 0, 0, 0,
  444690797125, 0, 591146676805, 662372225605, 728120767045, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146669095, 0, 728048751655, 0, 0,
  0, 0, 0, 0, 0, 0, 662253683320, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700454283145,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 23211909921, 0, 0, 0,
  40926265905, 43896951841, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211909924,
  0, 0, 0, 41398264100, 45507547940, 0, 0, 0, 0,
  0, 0, 0, 0, 40925999685, 43896934981, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 1450744369, 0, 0,
  0, 2557891617, 2843944801, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450717476, 0, 0, 0, 2557874980, 2743558436, 0, 0, 0,
  0, 0, 0, 0, 0, 2557874757, 2843939397, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736875401
]⟩

private def group54_seed18 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901567428119, group54_pathWords18, 2, [0, 3, 4, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group54_pathWords18.checked 17901567428119 = true from checked_of_cells (cells := group54_pathCells18) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group54_pathCells19 : List (Option (WordWitness 10)) := [
  none, some w65, some w8001, some w3, none, none, some w634, some w499, some w32195, some w3097, none, none,
  some w26, some w2, some w698, some w636, some w793, some w549, some w354, some w50, none, none, none, none,
  some w609, some w458, none, none, none, some w8092, none, none, none, none, some w27, none,
  some w72, some w97, none, some w814, none, none, none, none, none, some w31, none, none,
  some w3091, some w800, none, none, none, none, none, none, some w34, none, some w2185, some w506,
  none, none, none, none, none, none, none, some w6562, none, some w32927, none, none,
  none, none, none, none, none, none, some w7006, none, none, none, none, none,
  none, none, none, none, none, some w7011, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w15, none, none, none, some w124, some w771,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w3289, some w5042, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w829, none,
  none, none, some w398, some w3648, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w4545, some w2069, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1231
]
private def group54_pathWords19 : PathTable 10 := ⟨#[
  0, 153168078145, 251665737025, 298089816865, 0, 0, 517983069505, 591147787585, 662371984705,
  728049870145, 0, 0, 251665994770, 298089816850, 361107130210, 434886056050, 517982995810, 591146538610,
  662372242450, 728121033010, 0, 0, 0, 0, 361086028195, 434884807075, 0,
  0, 0, 728116909075, 0, 0, 0, 0, 371390558740, 0,
  517982987860, 591146415700, 0, 728048498260, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 662372229445, 728120832325, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662371963990, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591146538535, 0, 728048621095, 0, 0,
  0, 0, 0, 0, 0, 0, 662251594360, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700420859785,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 23211909906, 0, 0,
  0, 40926265650, 43896951826, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 41398247749, 43896938821, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1450744370, 0,
  0, 0, 2557891602, 2736019058, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2557878597, 2843943237, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735892361
]⟩

private def group54_seed19 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901567429135, group54_pathWords19, 2, [1, 4, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group54_pathWords19.checked 17901567429135 = true from checked_of_cells (cells := group54_pathCells19) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group54_pathCells20 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, some w137, none, none, some w499, none, some w3097, none, none,
  some w26, some w2, some w136, some w636, none, some w549, some w354, some w50, none, none, none, none,
  some w4397, some w458, none, none, none, some w56, none, none, none, none, some w27, none,
  none, some w97, none, some w814, none, none, none, none, none, some w31, some w833, some w1176,
  some w32194, some w8090, none, none, none, none, none, none, some w34, none, some w2185, some w506,
  none, none, none, none, none, none, none, some w39, none, some w408, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w15, some w6455, none, none, none, some w771,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w239, none, none, none, some w929, none, none, none, none, none, none,
  none, none, none, some w5051, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w5481, some w312,
  none, none, none, some w10073, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w7261, none, none, none, some w2069, none, none,
  none, none, none, none, none, none, none, some w17937
]
private def group54_pathWords20 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 362514326305, 0, 0, 591147787585, 0,
  728049870145, 0, 0, 251665994770, 298089816850, 362514326290, 434886056050, 0, 591146538610,
  662372242450, 728121033010, 0, 0, 0, 0, 370460297635, 434884807075, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 591146415700, 0, 728048498260, 0, 0, 0, 0, 0,
  444690800965, 517983048805, 591146415685, 662371964005, 728048498245, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662371963990, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 23211909906, 26864162930, 0,
  0, 0, 43896951826, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793174853, 0, 0, 0, 45507293509, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 45507293510, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1416069906, 1737073426,
  0, 0, 0, 2743559186, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1736646981, 0, 0, 0, 2843943237, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2843943238
]⟩

private def group54_seed20 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901567435279, group54_pathWords20, 2, [1, 4, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group54_pathWords20.checked 17901567435279 = true from checked_of_cells (cells := group54_pathCells20) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group54_pathCells21 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, some w182, none, none, some w38, some w11, none, none,
  none, some w2, some w136, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w97, none, some w814, none, none, none, none, none, some w4, some w211, some w1176,
  none, some w8090, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w617, some w599, some w340, some w14, some w4144, none, none,
  some w3681, some w283, none, none, some w17, some w359, some w15, none, none, none, some w267, none,
  none, none, none, none, some w3388, some w277, none, none, some w16, some w445, none, none,
  none, none, some w73, some w22, none, some w407, some w1766, some w1951, none, none, none, none,
  none, some w87, some w21, some w2677, some w11472, some w13245, none, none, none, none, none, none,
  some w321, some w23, some w1423, some w192, none, none, none, none, none, none, none, some w376,
  some w170, some w2000, none, none, none, none, none, none, none, none, some w509, some w37,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  some w2203, none, none, none, none, some w4552, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1990, none, none, none, none, some w3813,
  none, none, none, none, none, none, none, none, none, some w1194
]
private def group54_pathWords21 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 434906896945, 0, 0, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 0, 728048498260, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 591146415685, 0, 728048498245, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 15729124385, 18916942625, 23211909921, 26885003825, 0, 0,
  41398264865, 43896951841, 0, 0, 15729124674, 18916942610, 23211909906, 0, 0,
  0, 41398265154, 0, 0, 0, 0, 0, 23155149219, 27181681059,
  0, 0, 40926265875, 45507559955, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36946736724, 40853730900, 45503116884, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946736709, 40853730885, 45503116869, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 41398248534, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 40853718375, 45503030375, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 1416069921, 0, 0,
  0, 0, 2743559201, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450717476, 0, 0, 0, 0, 2735896148, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2843939397
]⟩

private def group54_seed21 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901567435287, group54_pathWords21, 3, [0, 3, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group54_pathWords21.checked 17901567435287 = true from checked_of_cells (cells := group54_pathCells21) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group54_pathCells22 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w529, none, none, none, none, none, none,
  some w26, some w2, none, some w600, none, some w473, some w354, some w3451, none, none, none, some w476,
  none, none, none, none, none, some w56, none, none, none, none, some w27, some w109,
  none, some w2459, some w2842, some w15771, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, none, some w457,
  none, none, none, none, none, none, none, some w39, none, some w408, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w139, some w14, none, some w1572, some w1586,
  some w1727, some w29962, none, none, none, some w51, some w15, none, some w1270, none, some w4601, some w771,
  none, none, none, none, none, none, none, none, some w123, some w176, none, none,
  none, none, some w201, some w82, some w352, none, some w15284, some w3294, none, none, none, none,
  none, some w146, some w86, none, none, some w739, none, none, none, none, none, none,
  some w159, some w90, some w761, some w1003, none, none, none, none, none, none, none, some w200,
  some w657, some w1184, none, none, none, none, none, none, none, none, some w234, some w114,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1498, none, none,
  none, none, some w398, some w1418, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w3132, some w3138,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2284
]
private def group54_pathWords22 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 444690801985, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 444690797650, 0, 591152960530,
  662372242450, 728055043090, 0, 0, 0, 279800416675, 0, 0, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690797140,
  0, 591152960020, 662372241940, 728055042580, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630613553, 23211909921, 0, 32373941569, 36947060001,
  41398265121, 45503440161, 0, 0, 0, 18630613554, 23211909906, 0, 32373937234,
  0, 40860275730, 43896951826, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265635, 45507564051, 0, 0, 0, 0, 23211909908,
  27793175060, 32373936724, 0, 40860275220, 43896951316, 0, 0, 0, 0,
  0, 27793174821, 32373940549, 0, 0, 45507354949, 0, 0, 0,
  0, 0, 0, 32373936726, 36946711638, 40922911830, 45507351126, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 40854701415, 45503030631, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1164411666, 0, 0,
  0, 0, 2557891602, 2742440978, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2557891092, 2844209684, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737137545
]⟩

private def group54_seed22 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901567492751, group54_pathWords22, 3, [1, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group54_pathWords22.checked 17901567492751 = true from checked_of_cells (cells := group54_pathCells22) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group54_pathCells23 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, some w634, none, none, some w4441, none, none,
  some w26, some w2, some w698, none, some w793, some w473, some w354, some w3451, none, none, none, none,
  some w609, none, none, none, none, some w56, none, none, none, none, some w27, none,
  some w72, none, none, some w705, none, none, none, none, none, some w31, none, some w3313,
  some w3091, some w32942, none, none, none, none, none, none, some w34, none, none, some w457,
  none, none, none, none, none, none, none, some w39, none, some w408, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w14, none, none, some w1067,
  some w6146, some w5875, none, none, none, some w51, some w15, none, none, some w1273, some w4601, some w771,
  none, none, none, some w1173, none, none, none, none, some w123, some w93, none, none,
  none, none, some w201, some w82, some w582, some w5020, some w4818, some w29959, none, none, none, none,
  none, some w239, some w86, none, some w28481, some w739, none, none, none, none, none, none,
  some w232, some w90, some w761, some w679, none, none, none, none, none, none, none, some w268,
  some w657, some w1357, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w829, none,
  none, none, some w398, some w1418, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w5780, some w2069, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1231
]
private def group54_pathWords23 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 517983069505, 0, 0,
  728117699905, 0, 0, 251665994770, 298089816850, 361107130210, 0, 517982995810, 591152960530,
  662372242450, 728055043090, 0, 0, 0, 0, 361086028195, 0, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517982987860, 0, 0, 728117618260, 0, 0, 0, 0, 0,
  444690800965, 0, 591152947525, 662372229445, 728055030085, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211909921, 0, 0, 36946732353,
  40922932545, 45503112513, 0, 0, 0, 18630613554, 23211909906, 0, 0,
  36946658658, 40860275730, 43896951826, 0, 0, 0, 17488644515, 0, 0,
  0, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 32373941844, 36947059220, 41398264340, 45503439380, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 0, 40860262725, 45507354949, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 40922911830, 45503091798, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 40854701415, 45503038823, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1450744370, 0,
  0, 0, 2557891602, 2742440978, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2557681989, 2843943237, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735892361
]⟩

private def group54_seed23 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901567494671, group54_pathWords23, 3, [1, 4, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group54_pathWords23.checked 17901567494671 = true from checked_of_cells (cells := group54_pathCells23) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group54_pathCells24 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w84, none, none, some w38, some w11, none, none,
  none, some w2, none, some w83, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  none, some w4032, none, some w32923, none, none, none, none, none, some w4, none, some w127,
  none, some w568, none, none, none, none, none, none, some w5, some w4201, none, some w32922,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w5231, some w6440, some w139, some w202, some w2075, none, none,
  some w28818, some w283, none, none, some w17, some w51, some w203, some w692, none, none, some w267, none,
  none, none, none, some w522, none, some w8486, none, none, some w16, some w6188, none, none,
  none, none, some w73, some w22, some w352, some w7378, some w1555, some w29946, none, none, none, none,
  none, some w146, some w21, some w1066, some w2392, some w5874, none, none, none, none, none, none,
  some w159, some w23, some w28817, some w192, none, none, none, none, none, none, none, some w5275,
  some w170, some w29936, none, none, none, none, none, none, none, none, some w5281, some w37,
  none, none, none, none, none, none, none, none, none, some w6510, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1990, some w472, none, none, none, some w2662,
  none, none, none, none, none, some w1787, none, none, none, some w1194, none, none,
  none, none, none, none, none, none, none, some w3136
]
private def group54_pathWords24 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434991899425, 0, 0, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 591146407540, 0, 728048490100, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 728048486245, 0, 0, 0, 0,
  0, 0, 517982987350, 591146407030, 0, 728048489590, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10007124529, 15729116449, 18630613553, 22675039009, 27186993713, 0, 0,
  41398256929, 43896951841, 0, 0, 15729124674, 18630613554, 22675038994, 27186993714, 0,
  0, 41398265154, 0, 0, 0, 0, 17807411619, 0, 27150223779,
  0, 0, 40926265875, 45507432979, 0, 0, 0, 0, 23211909924,
  27793174820, 32373936724, 36946728564, 41398265124, 45503108724, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36946724709, 40853718885, 45503104869, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 41398256214, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946650439, 40853718375, 45503030599, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593144, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774199689, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450717476, 1737073444, 0, 0, 0, 2743559460, 0, 0, 0,
  0, 0, 1737073445, 0, 0, 0, 2843939397, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2843939414
]⟩

private def group54_seed24 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901567623831, group54_pathWords24, 3, [3, 4, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group54_pathWords24.checked 17901567623831 = true from checked_of_cells (cells := group54_pathCells24) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group54_pathCells25 : List (Option (WordWitness 10)) := [
  none, some w658, some w740, some w3, some w11647, some w84, some w634, none, some w2467, some w4867, none, none,
  some w26, some w2, some w698, some w83, some w793, none, some w354, some w50, none, none, none, none,
  some w8007, none, none, none, none, some w741, none, none, none, none, some w27, none,
  some w72, none, none, none, none, none, none, none, none, some w31, none, some w252,
  some w3091, some w800, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w186, none, some w459, none, none,
  none, none, none, none, none, none, some w429, none, none, none, none, none,
  none, none, none, none, none, some w530, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w202, some w2075, none, some w1067,
  some w6147, some w15405, none, none, some w3142, some w51, some w203, some w692, none, some w1273, some w124, some w771,
  none, none, none, some w1173, none, some w8483, none, none, some w2895, some w93, none, none,
  none, none, some w201, some w82, some w582, some w266, some w4818, some w1451, none, none, none, none,
  none, some w239, some w86, some w4358, some w1288, some w5042, none, none, none, none, none, none,
  some w232, some w90, some w28816, some w9411, none, none, none, none, none, none, none, some w2502,
  some w4600, some w8633, none, none, none, none, none, none, none, none, some w2546, some w1769,
  none, none, none, none, none, none, none, none, none, some w2300, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w2380, none,
  none, none, none, some w4325, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w2069
]
private def group54_pathWords25 : PathTable 10 := ⟨#[
  0, 164625947185, 251665864225, 298089816865, 369965500225, 434991899425, 517983069505, 0, 662372111905,
  728118944305, 0, 0, 251665994770, 298089816850, 361107130210, 434991899410, 517982995810, 0,
  662372242450, 728121033010, 0, 0, 0, 0, 369925523875, 0, 0,
  0, 0, 728118944275, 0, 0, 0, 0, 371390558740, 0,
  517982987860, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 591146411845, 662372229445, 728120832325, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146411335, 0, 728048493895, 0, 0,
  0, 0, 0, 0, 0, 0, 662249559160, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700388296585,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 22675039009, 27186993713, 0, 36946732353,
  40924176945, 43896821281, 0, 0, 15729116514, 18630613554, 22675038994, 27186993714, 0,
  36946658658, 40926265650, 43896951826, 0, 0, 0, 17488644515, 0, 26328140195,
  0, 0, 40924176915, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 32373941844, 36946650708, 41398264340, 45507552020, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36946732869, 40926064965, 43896938821, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 41398255910, 45507416870, 0, 0,
  0, 0, 0, 0, 0, 36946732359, 40853726535, 45503112519, 0,
  0, 0, 0, 0, 0, 0, 0, 41391903864, 43774268536,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43795171209, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1417189938, 0,
  0, 0, 0, 2844213554, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2843943237
]⟩

private def group54_seed25 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901567625743, group54_pathWords25, 3, [1, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group54_pathWords25.checked 17901567625743 = true from checked_of_cells (cells := group54_pathCells25) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group54_pathCells26 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w84, none, some w499, none, some w3097, none, none,
  some w26, some w2, none, some w83, none, some w549, some w354, some w50, none, none, none, none,
  none, some w458, none, none, none, some w56, none, none, none, none, some w27, none,
  none, some w97, none, some w814, none, none, none, none, none, some w31, none, some w694,
  none, some w4439, none, none, none, none, none, none, some w34, some w905, some w2185, some w506,
  none, none, none, none, none, none, none, some w39, none, some w408, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w202, some w2075, none, none,
  some w5024, none, none, none, none, some w51, some w203, some w692, none, none, some w124, some w771,
  none, none, none, none, some w767, none, none, none, some w123, some w93, none, none,
  none, none, some w201, some w82, none, some w407, some w1766, some w1951, none, none, none, none,
  none, some w239, some w86, some w1692, some w3289, some w929, none, none, none, none, none, none,
  some w232, some w90, some w774, some w679, none, none, none, none, none, none, none, some w268,
  some w657, some w1357, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w6390,
  none, none, some w398, some w4325, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w3515, some w3966, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w3517
]
private def group54_pathWords26 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 434991899425, 0, 591147787585, 0,
  728049870145, 0, 0, 251665994770, 298089816850, 0, 434991899410, 0, 591146538610,
  662372242450, 728121033010, 0, 0, 0, 0, 0, 434884807075, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 591146415700, 0, 728048498260, 0, 0, 0, 0, 0,
  444690800965, 0, 591147386725, 0, 728049469285, 0, 0, 0, 0,
  0, 0, 517983048790, 591146415190, 662371963990, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 22675039009, 27186993713, 0, 0,
  40855102785, 0, 0, 0, 0, 18630613554, 22675038994, 27186993714, 0,
  0, 40926265650, 43896951826, 0, 0, 0, 0, 22567946659, 0,
  0, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 0, 36946736724, 40853730900, 45503116884, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36946650949, 41398247749, 45507293509, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 40921928790, 45503091798, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 40854701415, 45503038823, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1699185426,
  0, 0, 2557891602, 2844213554, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2553418838, 2843939926, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736867209
]⟩

private def group54_seed26 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901567689231, group54_pathWords26, 3, [1, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group54_pathWords26.checked 17901567689231 = true from checked_of_cells (cells := group54_pathCells26) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group54_pathCells27 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, some w6544, none, none, some w38, some w11, none, none,
  some w26, some w2, some w285, some w5886, none, none, some w354, some w50, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w27, some w782,
  none, none, none, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w906, none, some w10477,
  none, none, none, none, none, none, none, some w39, none, some w408, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w482, none, some w274, some w14, some w302, none, none,
  none, none, none, none, none, some w273, some w15, some w303, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1582, some w82, none, none, none, none, none, none, none, none,
  none, some w239, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1812, none, some w295,
  some w3806, some w149, none, none, none, none, none, none, none, some w1498, some w7778, some w312,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w5485, some w14542, none, none, none, none,
  none, none, none, none, none, some w7261
]
private def group54_pathWords27 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 435815068225, 0, 0, 662372242465,
  728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 435815067970, 0, 0,
  662372242450, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 435815068180,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591147386230, 0, 728049468790, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 0, 18648507169, 23211909921, 27238441761, 0, 0,
  0, 0, 0, 0, 0, 18648507154, 23211909906, 27238441746, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23498207764,
  27793175060, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793174853, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609646641, 0, 1164411681, 1468637985, 1737073441, 0,
  0, 0, 0, 0, 0, 0, 1164411666, 1468637970, 1737073426,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450717716, 1702375956, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1736646981
]⟩

private def group54_seed27 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901567885855, group54_pathWords27, 2, [0, 1, 3, 4, 5]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group54_pathWords27.checked 17901567885855 = true from checked_of_cells (cells := group54_pathCells27) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group54_pathCells28 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w529, none, none, none, none, none, none,
  some w26, some w2, none, some w600, none, none, some w354, some w50, none, none, none, some w476,
  none, none, none, none, none, some w56, none, none, none, none, some w27, some w782,
  none, none, some w2842, some w580, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w906, none, some w10477,
  none, none, none, none, none, none, none, some w39, none, some w408, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w274, some w14, some w302, some w1572, none,
  some w1727, some w1037, none, none, some w1477, some w273, some w15, some w303, some w1270, none, some w11530, some w771,
  none, none, none, some w11258, none, none, none, none, some w123, some w176, none, none,
  none, none, some w1582, some w82, some w352, none, some w18983, some w3294, none, none, none, none,
  none, some w146, some w86, none, none, none, none, none, none, none, none, none,
  some w159, some w90, some w15282, some w679, none, none, none, none, none, none, none, some w1552,
  some w657, some w11615, none, none, none, none, none, none, none, none, some w1745, some w114,
  none, none, none, none, none, none, none, none, none, some w1602, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1498, none, some w312,
  none, none, none, some w10072, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w14542, none, none, none, some w14778,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3136
]
private def group54_pathWords28 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 444690801985, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 444690797650, 0, 0,
  662372242450, 728121033010, 0, 0, 0, 279800416675, 0, 0, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 435815068180,
  0, 0, 662372241940, 728121025300, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591147386230, 0, 728049468790, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18648507169, 23211909921, 27238441761, 32373941569, 0,
  41398265121, 45507564081, 0, 0, 15729120274, 18648507154, 23211909906, 27238441746, 32373937234,
  0, 41398260754, 43896951826, 0, 0, 0, 17487595939, 0, 0,
  0, 0, 40926265635, 45507564051, 0, 0, 0, 0, 23498207764,
  27793175060, 32373936724, 0, 41398260244, 43896951316, 0, 0, 0, 0,
  0, 27793174821, 32373940549, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36946711638, 40854701430, 45503091798, 0, 0,
  0, 0, 0, 0, 0, 36946711639, 40854701415, 45503091799, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572344, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866889, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1164411666, 0, 1737073426,
  0, 0, 0, 2743555090, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1702375956, 0, 0, 0, 2743554580, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2843939414
]⟩

private def group54_seed28 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901567885967, group54_pathWords28, 3, [1, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group54_pathWords28.checked 17901567885967 = true from checked_of_cells (cells := group54_pathCells28) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group54_pathCells29 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w6980, none, none, some w38, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  some w72, some w5080, none, some w32924, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, none, some w1474,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w14, some w302, none, none,
  some w2343, some w283, none, none, some w17, some w273, some w15, some w303, none, none, some w267, none,
  none, none, none, some w10115, some w319, some w8484, none, none, some w16, some w333, none, none,
  none, none, some w432, some w22, some w582, some w266, some w28820, some w2220, none, none, none, none,
  none, some w87, some w21, some w6483, some w1577, some w29938, none, none, none, none, none, none,
  some w96, some w23, some w28819, some w192, none, none, none, none, none, none, none, some w286,
  some w170, some w1486, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2801, some w515, none, none, some w25212,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2326, none, none, some w25211, none, none, none, none,
  none, none, none, none, none, some w5510
]
private def group54_pathWords29 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 422072326705, 0, 0, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  517982987860, 591146411860, 0, 728048494420, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 0, 728048485750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23211909921, 27238441761, 0, 0,
  41398260769, 43896951841, 0, 0, 15729124674, 18648507154, 23211909906, 27238441746, 0,
  0, 41398265154, 0, 0, 0, 0, 17823140259, 22588918179, 26379520419,
  0, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 32373941844, 36946650708, 41398261284, 45503030868, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650741, 41398264389, 45503030901, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41398260774, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 40853718375, 45503030359, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1702375716, 2023371044, 0, 0, 2743555620, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023371046, 0, 0, 2743555110, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2843944023
]⟩

private def group54_seed29 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901567887895, group54_pathWords29, 3, [3, 5, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group54_pathWords29.checked 17901567887895 = true from checked_of_cells (cells := group54_pathCells29) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group54_pathCells30 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w5606, some w59, some w4650, some w38, some w32940, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, none, none, some w4663, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, some w185, none, some w4442,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w14, some w302, none, some w188,
  some w28479, some w4185, none, none, some w17, some w273, some w15, some w303, some w254, some w6934, some w267, some w4627,
  none, none, none, none, none, none, none, none, some w16, some w333, none, none,
  none, none, some w432, some w22, none, none, some w6148, some w165, none, none, none, none,
  none, some w87, some w21, none, some w160, some w475, none, none, none, none, none, none,
  some w96, some w23, some w5565, some w5301, none, none, none, none, none, none, none, some w286,
  some w170, some w1486, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, some w149, none, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2801, none, none, none, some w1051,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1308
]
private def group54_pathWords30 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 428045980705, 517983327265, 591151977505, 662372242465,
  728054060065, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 0, 728120045860, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 0, 728119910710, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23211909921, 27238441761, 0, 36946990113,
  40859292705, 45507502881, 0, 0, 15729124674, 18648507154, 23211909906, 27238441746, 32373957954,
  36946998594, 41398265154, 45507502866, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 0, 0, 40925278500, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40925143350, 45507494454, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 40853718375, 45503030359, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 1737073441, 0,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1702375716, 0, 0, 0, 2844222244, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2843944022
]⟩

private def group54_seed30 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901567889943, group54_pathWords30, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group54_pathWords30.checked 17901567889943 = true from checked_of_cells (cells := group54_pathCells30) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group54_pathCells31 : List (Option (WordWitness 10)) := [
  none, some w2352, some w1, some w1798, some w137, some w2033, none, none, some w38, some w11, none, none,
  none, some w1797, some w136, some w2032, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, none, none, none, none, none, none, none, none, some w4, some w211, some w2913,
  none, some w32921, none, none, none, none, none, none, some w5, some w185, none, some w1474,
  none, none, none, none, none, none, none, some w2457, none, some w32920, none, none,
  none, none, none, none, none, none, some w2563, none, none, none, none, none,
  none, none, none, none, none, some w2567, none, none, none, none, none, none,
  none, none, none, none, none, some w482, none, some w274, some w14, some w302, none, none,
  none, none, none, none, none, some w273, some w15, some w303, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w432, some w22, none, none, none, none, none, none, none, none,
  none, some w87, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w23327, none, some w23570,
  some w2203, some w23807, none, none, none, none, none, none, none, some w23569, some w5481, some w23806,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1990, some w2801, none, none, none, none,
  none, none, none, none, none, some w2141
]
private def group54_pathWords31 : PathTable 10 := ⟨#[
  0, 156321225265, 251665994785, 302116348705, 362514326305, 430965367585, 0, 0, 662372242465,
  728121033265, 0, 0, 0, 302116348690, 362514326290, 430965367570, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 591146403445, 0, 728048486005, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 0, 728048485750, 0, 0, 0,
  0, 0, 0, 0, 591146403415, 0, 728048485975, 0, 0,
  0, 0, 0, 0, 0, 0, 662249432440, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386269065,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 0, 18648507169, 23211909921, 27238441761, 0, 0,
  0, 0, 0, 0, 0, 18648507154, 23211909906, 27238441746, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23498207524,
  27793174820, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793175109, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 610629681, 0, 1180140321, 1416069921, 1683456801, 0,
  0, 0, 0, 0, 0, 0, 1180140306, 1416069906, 1683456786,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450717476, 1702375716, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1736643141
]⟩

private def group54_seed31 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901567894039, group54_pathWords31, 2, [0, 1, 3, 4, 5]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group54_pathWords31.checked 17901567894039 = true from checked_of_cells (cells := group54_pathCells31) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group54_pathCells32 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, some w499, none, some w3097, none, none,
  some w26, some w2, none, some w636, none, some w549, some w354, some w50, none, none, none, none,
  none, some w458, none, none, none, some w56, none, none, none, none, some w27, some w782,
  none, some w97, none, some w814, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w906, some w2185, some w506,
  none, none, none, none, none, none, none, some w39, none, some w408, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w4763, some w130, some w274, some w14, some w302, none, some w6932,
  some w5024, some w29949, none, none, some w1477, some w273, some w15, some w303, none, some w5558, some w11530, some w771,
  none, none, none, none, some w767, none, none, none, some w123, some w93, none, none,
  none, none, some w1582, some w82, none, some w407, some w1766, some w1951, none, none, none, none,
  none, some w239, some w86, some w284, some w3289, some w929, none, none, none, none, none, none,
  some w232, some w90, some w774, some w679, none, none, none, none, none, none, none, some w1552,
  some w657, some w11615, none, none, none, none, none, none, none, none, some w1745, some w114,
  none, none, none, none, none, none, none, none, none, some w1602, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w312,
  none, none, some w398, some w10072, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w3515, some w3966, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w6074
]
private def group54_pathWords32 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 591147787585, 0,
  728049870145, 0, 0, 251665994770, 298089816850, 0, 434886056050, 0, 591146538610,
  662372242450, 728121033010, 0, 0, 0, 0, 0, 434884807075, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 435815068180,
  0, 591146415700, 0, 728048498260, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591147386230, 662371963990, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004609, 15729124673, 18648507169, 23211909921, 27238441761, 0, 36946736449,
  40855102785, 45503116609, 0, 0, 15729120274, 18648507154, 23211909906, 27238441746, 0,
  36946658674, 41398260754, 43896951826, 0, 0, 0, 0, 22567946659, 0,
  0, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23498207764,
  27793175060, 0, 36946736724, 40853730900, 45503116884, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36946650981, 41398247749, 45507293509, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 40921928790, 45503091798, 0, 0,
  0, 0, 0, 0, 0, 36946711639, 40854701415, 45503091799, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572344, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866889, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1737073426,
  0, 0, 2557891602, 2743555090, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2553418838, 2843939926, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736019337
]⟩

private def group54_seed32 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901567951375, group54_pathWords32, 3, [1, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 39
  validPaths := (show group54_pathWords32.checked 17901567951375 = true from checked_of_cells (cells := group54_pathCells32) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group54_pathCells33 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w182, none, none, some w38, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, some w97, none, some w814, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, none, some w1474,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w14, some w302, none, none,
  some w2343, some w283, none, none, some w17, some w273, some w15, some w303, none, none, some w267, none,
  none, none, none, none, none, some w277, none, none, some w16, some w333, none, none,
  none, none, some w432, some w22, none, some w407, some w1766, some w1951, none, none, none, none,
  none, some w87, some w21, some w284, none, some w2127, none, none, none, none, none, none,
  some w96, some w23, some w1423, some w192, none, none, none, none, none, none, none, some w286,
  some w170, some w1486, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, some w149, none, none, none, some w2487, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2801, none, none, none, some w3813,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1308
]
private def group54_pathWords33 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434906896945, 0, 0, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 591146415700, 0, 728048498260, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 0, 728048485750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23211909921, 27238441761, 0, 0,
  41398260769, 43896951841, 0, 0, 15729124674, 18648507154, 23211909906, 27238441746, 0,
  0, 41398265154, 0, 0, 0, 0, 0, 0, 27181681059,
  0, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 0, 36946736724, 40853730900, 45503116884, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650981, 0, 45503031141, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41398248534, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 40853718375, 45503030359, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 1737073441, 0,
  0, 0, 2743555105, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1702375716, 0, 0, 0, 2735896148, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2843944022
]⟩

private def group54_seed33 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901567951383, group54_pathWords33, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group54_pathWords33.checked 17901567951383 = true from checked_of_cells (cells := group54_pathCells33) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group54_pathCells34 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, some w627, none, some w485, some w13, none, none,
  some w26, some w2, some w824, none, some w624, none, some w354, some w12, none, none, none, none,
  none, none, some w417, none, none, some w56, none, none, none, none, some w27, none,
  none, none, some w62, none, none, none, none, none, none, some w31, none, none,
  some w5086, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w2564, some w408, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w14, some w2668, none, none,
  some w80, some w2764, none, none, none, some w51, some w15, some w1845, some w1619, none, some w85, some w771,
  none, none, none, none, none, some w755, none, none, some w123, some w93, none, none,
  none, none, some w201, some w82, none, none, some w584, some w326, none, none, none, none,
  none, some w239, some w86, none, some w282, some w8609, none, none, none, none, none, none,
  some w232, some w90, some w2987, some w679, none, none, none, none, none, none, none, some w268,
  some w657, some w5862, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w6399, none, some w398, some w10067, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2112, some w936, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1549
]
private def group54_pathWords34 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 508219267105, 0, 662303045665,
  728121033505, 0, 0, 251665994770, 298089816850, 371390559250, 0, 508216715650, 0,
  662372242450, 728121033490, 0, 0, 0, 0, 0, 0, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 662298593125, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662366668135, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211909921, 27182929953, 0, 0,
  40926266145, 43827755041, 0, 0, 0, 18630613554, 23211909906, 27793175570, 31763704194,
  0, 40926266130, 43896951826, 0, 0, 0, 0, 0, 27180304803,
  0, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 0, 0, 41392043604, 43774408276, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 0, 41390606181, 43823302501, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 41397916758, 45503091798, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 40854701415, 43891377511, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2023371794, 0, 2557891602, 2739234690, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2552317287, 2736866663,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2739234697
]⟩

private def group54_seed34 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901571555887, group54_pathWords34, 3, [1, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group54_pathWords34.checked 17901571555887 = true from checked_of_cells (cells := group54_pathCells34) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group54_pathCells35 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, some w443, none, none, none,
  some w26, some w2, none, none, some w624, none, some w354, some w50, none, none, none, none,
  none, none, some w417, none, none, some w56, none, none, none, none, some w27, some w344,
  none, none, some w3006, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w2564, some w408, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w971, some w130, some w139, some w14, none, none, none,
  some w2344, some w1204, none, none, some w436, some w51, some w15, some w1224, some w6913, none, some w2817, some w771,
  none, none, none, some w4985, none, some w755, some w2255, none, some w123, some w93, none, none,
  none, none, some w201, some w82, some w895, none, some w15345, some w4822, none, none, none, none,
  none, some w400, some w86, none, some w282, none, none, none, none, none, none, none,
  some w479, some w90, some w2987, some w679, none, none, none, none, none, none, none, some w662,
  some w10302, some w3175, none, none, none, none, none, none, none, none, some w711, some w114,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w5772, none, some w398, some w6871, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w9148, some w14776, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w3961
]
private def group54_pathWords35 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 662272697665,
  0, 0, 0, 251665994770, 298089816850, 0, 0, 508216715650, 0,
  662372242450, 728121033010, 0, 0, 0, 0, 0, 0, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690800980,
  0, 0, 662272697620, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662366668135, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004881, 15729124673, 18630613553, 23211909921, 0, 0, 0,
  41398265153, 43797407041, 0, 0, 15729124626, 18630613554, 23211909906, 27180378498, 31760558466,
  0, 41398265106, 43896951826, 0, 0, 0, 17538976163, 0, 27180304803,
  31760484771, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 32373940564, 0, 41398265108, 43797406996, 0, 0, 0, 0,
  0, 27793175061, 32373940549, 0, 41390606181, 0, 0, 0, 0,
  0, 0, 0, 32373940566, 36946711638, 41397916758, 45503091798, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 41397917031, 45503092071, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1985221506, 0, 2557891602, 2743559442, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2553419111, 2743211367,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736088969
]⟩

private def group54_seed35 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901571555919, group54_pathWords35, 3, [1, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group54_pathWords35.checked 17901571555919 = true from checked_of_cells (cells := group54_pathCells35) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group54_pathCells36 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w884, none, none, some w38, some w11, none, none,
  none, some w2, none, some w661, none, none, none, none, none, none, none, some w1026,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w344,
  none, none, some w3884, some w667, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w971, none, some w139, some w14, none, some w1690, none,
  some w79, some w283, none, none, some w436, some w51, some w15, none, some w1413, none, some w2817, some w1132,
  none, none, none, none, none, none, none, none, some w16, some w1251, none, none,
  none, none, some w73, some w22, some w895, none, some w1225, some w4178, none, none, none, none,
  none, some w400, some w21, none, none, none, none, none, none, none, none, none,
  some w479, some w23, none, some w192, none, none, none, none, none, none, none, some w662,
  some w170, some w3175, none, none, none, none, none, none, none, none, some w711, some w37,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, none, none, some w193, some w10093, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w2431, some w7831,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w3961
]
private def group54_pathWords36 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690801745, 0, 0, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 444690797890, 0, 0,
  0, 0, 0, 0, 0, 283826948515, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690800980,
  0, 0, 662372241700, 728121021220, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004881, 0, 18630613553, 23211909921, 0, 32373941329, 0,
  40926265905, 43896951841, 0, 0, 15729124626, 18630613554, 23211909906, 0, 32373937474,
  0, 41398265106, 45507563826, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45507563811, 0, 0, 0, 0, 23211909924,
  27793174820, 32373940564, 0, 40926253860, 43896951076, 0, 0, 0, 0,
  0, 27793175061, 32373936709, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373940566, 36946650198, 0, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 40853718375, 45503092071, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 0,
  0, 2557891617, 2843944017, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2557890852, 2843943252, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736088969
]⟩

private def group54_seed36 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901567361623, group54_pathWords36, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group54_pathWords36.checked 17901567361623 = true from checked_of_cells (cells := group54_pathCells36) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group54_pathCells37 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w529, none, none, some w443, none, none, none,
  some w26, some w2, none, some w600, some w624, none, some w354, some w50, none, none, none, some w476,
  none, none, some w417, none, none, some w56, none, none, none, none, some w27, some w109,
  some w4846, none, some w2842, some w580, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, some w5353, none,
  none, none, none, none, none, none, none, some w39, some w2564, some w408, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w139, some w14, none, some w2598, none,
  some w1727, some w1037, none, none, none, some w51, some w15, some w1224, some w1270, none, some w124, some w771,
  none, none, none, none, none, some w755, none, none, some w123, some w176, none, none,
  none, none, some w201, some w82, some w352, none, some w1116, some w3294, none, none, none, none,
  none, some w146, some w86, none, some w282, none, none, none, none, none, none, none,
  some w159, some w90, some w2987, some w679, none, none, none, none, none, none, none, some w200,
  some w657, some w1184, none, none, none, none, none, none, none, none, some w234, some w114,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w5772, none, some w398, some w7298, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w7801, some w7832, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w5785
]
private def group54_pathWords37 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 444690801985, 0, 0, 662272697665,
  0, 0, 0, 251665994770, 298089816850, 0, 444690797650, 508216715650, 0,
  662372242450, 728121033010, 0, 0, 0, 279800416675, 0, 0, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690797140,
  508190892820, 0, 662372241940, 728121025300, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662251579510, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662366668135, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630613553, 23211909921, 0, 31761930801, 0,
  41398265121, 45507564081, 0, 0, 0, 18630613554, 23211909906, 27180378498, 32373937234,
  0, 40926265650, 43896951826, 0, 0, 0, 0, 0, 27180304803,
  0, 0, 40926265635, 45507564051, 0, 0, 0, 0, 23211909908,
  27793175060, 32373936724, 0, 40926257940, 43896951316, 0, 0, 0, 0,
  0, 27793174821, 32373940549, 0, 41390606181, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36946711638, 41397916758, 45503091798, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 40854701415, 45503030631, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1985221506, 0, 2557891602, 2843939922, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2553357671, 2843944295,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736018057
]⟩

private def group54_seed37 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901571555983, group54_pathWords37, 3, [1, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group54_pathWords37.checked 17901571555983 = true from checked_of_cells (cells := group54_pathCells37) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group54_pathCells38 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, some w443, none, none, none,
  some w26, some w2, none, some w477, some w624, none, some w354, some w50, none, none, none, none,
  none, none, some w417, none, none, some w56, none, none, none, none, some w27, none,
  some w3708, none, some w3724, some w397, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, some w4036, none,
  none, none, none, none, none, none, none, some w39, some w2564, some w408, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w14, some w2252, some w4341, none,
  some w1905, some w141, none, none, none, some w51, some w15, some w1224, some w851, none, some w124, some w142,
  none, none, none, none, none, some w755, none, none, some w123, some w93, none, none,
  none, none, some w201, some w82, none, none, some w684, some w4824, none, none, none, none,
  none, some w239, some w86, none, some w282, none, none, none, none, none, none, none,
  some w232, some w90, some w2987, some w679, none, none, none, none, none, none, none, some w268,
  some w657, some w1389, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w312,
  some w5772, none, some w1615, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w5773, none, some w3515, none, none, none, none, none,
  none, none, none, none, some w5496
]
private def group54_pathWords38 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 662272697665,
  0, 0, 0, 251665994770, 298089816850, 0, 444690813970, 508216715650, 0,
  662372242450, 728121033010, 0, 0, 0, 0, 0, 0, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  508209758740, 0, 662320939540, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662318426230, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662366668135, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211909921, 27793175873, 31763109921, 0,
  41395058721, 45507564321, 0, 0, 0, 18630613554, 23211909906, 27180378498, 32373953554,
  0, 40926265650, 45507564306, 0, 0, 0, 0, 0, 27180304803,
  0, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 0, 0, 40926261780, 43845648916, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 0, 41390606181, 0, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 41397916758, 45503091798, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 40854701415, 45501986151, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1737073426,
  1985221506, 0, 2557891346, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2016547926, 0, 2553418838, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2552313191
]⟩

private def group54_seed38 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901571556111, group54_pathWords38, 3, [1, 5, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group54_pathWords38.checked 17901571556111 = true from checked_of_cells (cells := group54_pathCells38) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group54_pathCells39 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, some w443, none, none, none,
  some w26, some w2, some w730, none, some w624, none, some w354, some w50, none, none, none, none,
  none, none, some w417, none, none, some w56, none, none, none, none, some w27, none,
  some w401, none, some w62, none, none, none, none, none, none, some w31, none, none,
  some w3005, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w2564, some w408, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w14, none, none, none,
  some w2344, some w1204, none, none, none, some w1540, some w15, some w1224, none, none, some w124, some w771,
  none, none, none, some w2534, some w5242, some w755, none, none, some w123, some w93, none, none,
  none, none, some w201, some w82, some w2291, some w1109, some w4816, some w8632, none, none, none, none,
  none, some w239, some w86, none, some w7960, some w5290, none, none, none, none, none, none,
  some w232, some w90, some w2987, some w679, none, none, none, none, none, none, none, some w268,
  some w657, some w5862, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1498, some w14510, none,
  none, none, some w398, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w5485, none, none, none, some w17718, none,
  none, none, none, none, none, none, none, none, some w12631
]
private def group54_pathWords39 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 662272697665,
  0, 0, 0, 251665994770, 298089816850, 361154255410, 0, 508216715650, 0,
  662372242450, 728121033010, 0, 0, 0, 0, 0, 0, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517983049300, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 662272696645, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662366668135, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211909921, 0, 0, 0,
  41398265153, 43797407041, 0, 0, 0, 17556871730, 23211909906, 27180378498, 0,
  0, 40926265650, 43896951826, 0, 0, 0, 18623924643, 22572140963, 27180304803,
  0, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 32373937748, 36946712148, 41392043540, 45503092308, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 0, 41398264133, 43797406021, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 41397916758, 45503091798, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 40854701415, 43891377511, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1164411666, 1410758706, 0,
  0, 0, 2557891602, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450717716, 0, 0, 0, 2587391508, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2587369797
]⟩

private def group54_seed39 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901571556879, group54_pathWords39, 3, [1, 3, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group54_pathWords39.checked 17901571556879 = true from checked_of_cells (cells := group54_pathCells39) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group54_pathCells40 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1629, none, some w143, none, some w38, some w11, none, none,
  none, some w2, none, none, some w1117, none, none, none, none, none, none, none,
  some w1252, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w401, none, some w62, none, none, none, none, none, none, some w4, some w4405, none,
  some w8076, some w1177, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w3569, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, some w6886, some w139, some w14, some w483, none, some w2123,
  some w79, some w283, none, none, some w17, some w51, some w15, none, none, some w1693, some w267, some w13243,
  none, none, none, some w2534, none, none, some w248, none, some w16, some w6967, none, none,
  none, none, some w73, some w22, some w5815, some w1109, some w9361, some w1506, none, none, none, none,
  none, some w87, some w21, none, some w1709, some w13191, none, none, none, none, none, none,
  some w96, some w23, none, some w192, none, none, none, none, none, none, none, some w115,
  some w170, some w619, none, none, none, none, none, none, none, none, some w5282, some w37,
  none, none, none, none, none, none, none, none, none, some w4011, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1139, none, some w4317, some w1194, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w12632, some w6431, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2486
]
private def group54_pathWords40 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361375565665, 0, 508218087985, 0, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 517983003970, 0,
  0, 0, 0, 0, 0, 0, 361337686435, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517983049300, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690797125, 507136016965, 0, 662372225605, 728120767045, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662253683335, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15728788833, 18630613553, 23211909921, 27181750833, 0, 36946724193,
  40926265905, 43896951841, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  36946666818, 41398265154, 45503046978, 0, 0, 0, 18623924643, 0, 0,
  31763630499, 0, 40926265875, 45502191123, 0, 0, 0, 0, 23211909924,
  27793174820, 31696001060, 36946712148, 41398264100, 45507547940, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 40925999685, 43896934981, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 41390855208, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43778392713, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2023371333, 0, 2557874757, 2843939397, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2587369831, 2843943271,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736875401
]⟩

private def group54_seed40 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901571556887, group54_pathWords40, 3, [4, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 36
  validPaths := (show group54_pathWords40.checked 17901571556887 = true from checked_of_cells (cells := group54_pathCells40) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group54_pathCells41 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, some w634, none, some w443, none, none, none,
  some w26, some w2, some w698, none, some w793, none, some w354, some w50, none, none, none, none,
  some w609, none, some w417, none, none, some w56, none, none, none, none, some w27, none,
  some w72, none, some w62, none, none, none, none, none, none, some w31, some w4638, none,
  some w3091, some w800, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w2564, some w408, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w6092, some w2803, some w14, none, none, some w1067,
  some w28802, some w5875, none, none, none, some w51, some w15, some w1224, none, some w1273, some w124, some w771,
  none, none, none, some w1173, none, some w755, none, none, some w123, some w5872, none, none,
  none, none, some w6101, some w82, some w5538, some w266, some w4818, some w1451, none, none, none, none,
  none, some w6900, some w86, none, some w1288, some w5042, none, none, none, none, none, none,
  some w232, some w90, some w2987, some w679, none, none, none, none, none, none, none, some w268,
  some w657, some w5862, none, none, none, none, none, none, none, none, some w5849, some w114,
  none, none, none, none, none, none, none, none, none, some w5287, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w23994, none, some w4545, some w2069, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2112, some w2285, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1231
]
private def group54_pathWords41 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 517983069505, 0, 662272697665,
  0, 0, 0, 251665994770, 298089816850, 361107130210, 0, 517982995810, 0,
  662372242450, 728121033010, 0, 0, 0, 0, 361086028195, 0, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517982987860, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690800965, 507487334725, 0, 662372229445, 728120832325, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662366668135, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15728796993, 18625370673, 23211909921, 0, 0, 36946732353,
  41397937473, 45503112513, 0, 0, 0, 18630613554, 23211909906, 27180378498, 0,
  36946658658, 40926265650, 43896951826, 0, 0, 0, 17488644515, 0, 27180304803,
  0, 0, 40926265635, 45502321683, 0, 0, 0, 0, 23128023828,
  27793175060, 31717958420, 36946650708, 41398264340, 45507552020, 0, 0, 0, 0,
  0, 26450997573, 32373940549, 0, 40926064965, 43896938821, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 41397916758, 45503091798, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 40854701415, 43891377511, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724648, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776303753, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 1982345541, 0, 2557878597, 2843943237, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2552317287, 2843939431,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735892361
]⟩

private def group54_seed41 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901571557903, group54_pathWords41, 3, [4, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 38
  validPaths := (show group54_pathWords41.checked 17901571557903 = true from checked_of_cells (cells := group54_pathCells41) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group54_pathCells42 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, some w443, none, none, none,
  some w26, some w2, none, none, some w422, none, some w354, some w50, none, none, none, none,
  none, none, some w417, none, none, some w56, none, none, none, none, some w27, none,
  none, none, some w62, none, none, none, none, none, none, some w31, some w3304, none,
  some w3199, some w374, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w2564, some w408, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w4134, some w130, some w1519, some w14, none, some w1503, none,
  some w2344, some w5594, none, none, none, some w51, some w15, some w1224, none, some w607, some w124, some w3072,
  none, none, none, none, none, some w755, none, none, some w123, some w93, none, none,
  none, none, some w5244, some w82, some w4340, none, some w4375, some w546, none, none, none, none,
  none, some w6107, some w86, none, some w564, some w5584, none, none, none, none, none, none,
  some w232, some w90, some w2987, some w679, none, none, none, none, none, none, none, some w268,
  some w657, some w5862, none, none, none, none, none, none, none, none, some w4374, some w114,
  none, none, none, none, none, none, none, none, none, some w3856, none, none,
  none, none, none, none, none, none, none, none, none, some w6831, none, some w295,
  none, none, none, none, some w7809, none, none, none, none, some w1498, none, none,
  none, none, some w5779, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w8431
]
private def group54_pathWords42 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 662272697665,
  0, 0, 0, 251665994770, 298089816850, 0, 0, 517983327250, 0,
  662372242450, 728121033010, 0, 0, 0, 0, 0, 0, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690800965, 507789189445, 0, 662338806085, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662366668135, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10899121473, 15729124673, 18626549793, 23211909921, 0, 32373957953, 0,
  41398265153, 45502129473, 0, 0, 0, 18630613554, 23211909906, 27180378498, 0,
  36946990098, 40926265650, 45503370258, 0, 0, 0, 0, 0, 27180304803,
  0, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23146889748,
  27793175060, 31736824340, 0, 41396175380, 45507555860, 0, 0, 0, 0,
  0, 26752852293, 32373940549, 0, 40926126405, 43863515461, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 41397916758, 45503091798, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 40854701415, 43891377511, 0,
  0, 0, 0, 0, 0, 0, 0, 41396027688, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43861152393, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 596075841, 0, 1164411681, 0, 0, 0,
  0, 2587260961, 0, 0, 0, 0, 1164411666, 0, 0,
  0, 0, 2553697298, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2557882900
]⟩

private def group54_seed42 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901571559951, group54_pathWords42, 3, [0, 1, 3, 8]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group54_pathWords42.checked 17901571559951 = true from checked_of_cells (cells := group54_pathCells42) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group54_pathCells43 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, some w137, none, none, none, some w443, none, none, none,
  some w26, some w2, some w136, none, some w624, none, some w354, some w50, none, none, none, none,
  none, none, some w417, none, none, some w56, none, none, none, none, some w27, none,
  none, none, some w62, none, none, none, none, none, none, some w31, some w833, none,
  some w1101, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w2564, some w408, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w2876, none, some w340, some w14, none, none, none,
  some w2344, none, none, none, none, some w359, some w15, none, none, none, some w11531, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w201, none, none, none, some w584, none, none, none, none, none,
  none, none, none, none, some w2547, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w6831, none, some w295,
  some w2203, none, none, none, some w24857, none, none, none, none, some w1498, some w5481, none,
  none, none, some w398, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w5485, none, none, none, some w3133, none,
  none, none, none, none, none, none, none, none, some w12631
]
private def group54_pathWords43 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 362514326305, 0, 0, 0, 662272697665,
  0, 0, 0, 251665994770, 298089816850, 362514326290, 0, 508216715650, 0,
  662372242450, 728121033010, 0, 0, 0, 0, 0, 0, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690800965, 517983048805, 0, 662249698885, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662366668135, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004865, 0, 18916942625, 23211909921, 0, 0, 0,
  41398265153, 0, 0, 0, 0, 18916942610, 23211909906, 0, 0,
  0, 41398264850, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211909908,
  0, 0, 0, 41392043604, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 41392043589, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 596075841, 0, 1164411681, 1416069921, 0, 0,
  0, 2587391553, 0, 0, 0, 0, 1164411666, 1416069906, 0,
  0, 0, 2557891602, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450717716, 0, 0, 0, 2587391572, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2587369797
]⟩

private def group54_seed43 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901571564047, group54_pathWords43, 2, [0, 1, 3, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group54_pathWords43.checked 17901571564047 = true from checked_of_cells (cells := group54_pathCells43) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group54_pathCells44 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, some w443, none, none, none,
  some w26, some w2, none, some w845, some w624, none, some w354, some w50, none, none, none, some w1369,
  none, none, some w417, none, none, some w56, none, none, none, none, some w27, none,
  none, some w311, some w8075, some w2622, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, some w3004, none,
  none, none, none, none, none, none, none, some w39, some w2564, some w408, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w14, none, none, none,
  some w2344, some w1204, none, none, none, some w51, some w15, some w1224, none, none, some w124, some w771,
  none, none, none, none, some w2209, some w755, none, none, some w123, some w93, none, none,
  none, none, some w201, some w82, none, some w1820, some w3999, some w15404, none, none, none, none,
  none, some w239, some w86, some w958, some w4177, some w10358, none, none, none, none, none, none,
  some w232, some w90, some w2987, some w679, none, none, none, none, none, none, none, some w268,
  some w657, some w5862, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w5773, none, some w3515, none, none, none, none, none,
  none, none, none, none, some w2112
]
private def group54_pathWords44 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 662272697665,
  0, 0, 0, 251665994770, 298089816850, 0, 434890119730, 508216715650, 0,
  662372242450, 728121033010, 0, 0, 0, 298082011555, 0, 0, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 591147398740, 662366680660, 728049481300, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662272676950, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662366668135, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211909921, 0, 0, 0,
  41398265153, 43797407041, 0, 0, 0, 18630613554, 23211909906, 27180378498, 0,
  0, 40926265650, 43896951826, 0, 0, 0, 0, 23204104611, 27180304803,
  0, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 0, 36946671188, 40854713940, 43891390036, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36946712421, 41392042309, 45503092581, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 41397916758, 45503091798, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 40854701415, 43891377511, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2016547926, 0, 2553418838, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2552317287
]⟩

private def group54_seed44 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901571588623, group54_pathWords44, 3, [5, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group54_pathWords44.checked 17901571588623 = true from checked_of_cells (cells := group54_pathCells44) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group54_pathCells45 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w84, none, none, some w443, none, none, none,
  some w26, some w2, some w5880, some w83, some w624, none, some w354, some w50, none, none, none, none,
  some w4398, none, some w417, none, none, some w56, none, none, none, none, some w27, none,
  none, none, some w62, none, none, none, none, none, none, some w31, none, some w694,
  some w32185, some w4439, none, none, none, none, none, none, some w34, none, some w260, none,
  none, none, none, none, none, none, none, some w39, some w2564, some w408, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w202, some w2075, none, none,
  some w2344, some w1204, none, none, none, some w51, some w203, some w692, none, none, some w124, some w771,
  none, none, none, none, none, some w755, none, none, some w123, some w93, none, none,
  none, none, some w201, some w82, none, none, some w584, some w326, none, none, none, none,
  none, some w239, some w86, some w2601, some w1922, some w29359, none, none, none, none, none, none,
  some w232, some w90, some w2987, some w679, none, none, none, none, none, none, none, some w268,
  some w657, some w5862, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w12631, some w2069, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w3517
]
private def group54_pathWords45 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 434991899425, 0, 0, 662272697665,
  0, 0, 0, 251665994770, 298089816850, 371314633090, 434991899410, 508216715650, 0,
  662372242450, 728121033010, 0, 0, 0, 0, 371314559395, 0, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 591147386725, 662366668645, 728049469285, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662249698390, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662366668135, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 22675039009, 27186993713, 0, 0,
  41398265153, 43797407041, 0, 0, 0, 18630613554, 22675038994, 27186993714, 0,
  0, 40926265650, 43896951826, 0, 0, 0, 0, 0, 27180304803,
  0, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 0, 0, 41392043604, 43774408276, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36946659173, 41390606149, 43891378021, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 41397916758, 45503091798, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 40854701415, 43891377511, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2587369797, 2843943237, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736867209
]⟩

private def group54_seed45 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901571817999, group54_pathWords45, 3, [4, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group54_pathWords45.checked 17901571817999 = true from checked_of_cells (cells := group54_pathCells45) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group54_pathCells46 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, some w443, none, none, none,
  some w26, some w2, none, some w8018, some w624, none, some w354, some w50, none, none, none, none,
  none, some w4633, some w417, none, none, some w56, none, none, none, none, some w27, some w782,
  none, none, some w62, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w906, some w32184, some w10477,
  none, none, none, none, none, none, none, some w39, some w2564, some w408, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w303, some w10162, none, some w11530, some w771,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w232, none, some w2987, some w679, none, none, none, none, none, none, none, none,
  some w28801, some w11615, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1602, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w312,
  some w5772, none, some w398, some w10072, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w5773, none, some w3515, some w25205, none, none, none, none,
  none, none, none, none, some w17643, some w25206, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w6074
]
private def group54_pathWords46 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 662272697665,
  0, 0, 0, 251665994770, 298089816850, 0, 443792206210, 508216715650, 0,
  662372242450, 728121033010, 0, 0, 0, 0, 0, 443792132515, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 435815068180,
  0, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591147386230, 662366668150, 728049468790, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662366668135, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 27238441746, 31475345794,
  0, 41398260754, 43896951826, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373937238, 0, 41397916758, 45503091798, 0, 0,
  0, 0, 0, 0, 0, 0, 41397916759, 45503091799, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866889, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1737073426,
  1985221506, 0, 2557891602, 2743555090, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2016547926, 0, 2553418838, 2743211094, 0,
  0, 0, 0, 0, 0, 0, 0, 2553418839, 2743211095,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736019337
]⟩

private def group54_seed46 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901572080143, group54_pathWords46, 2, [1, 5, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group54_pathWords46.checked 17901572080143 = true from checked_of_cells (cells := group54_pathCells46) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group54_pathCells47 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w2156, some w143, none, some w38, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, none, some w62, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, none, some w1474,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w14, some w302, some w4339, none,
  some w2343, some w283, none, none, some w17, some w273, some w15, some w303, none, none, some w267, none,
  none, none, none, none, none, some w1869, some w248, none, some w16, some w333, none, none,
  none, none, some w432, some w22, none, none, some w584, some w326, none, none, none, none,
  none, some w87, some w21, none, some w282, none, none, none, none, none, none, none,
  some w96, some w23, some w2025, some w192, none, none, none, none, none, none, none, some w286,
  some w170, some w1486, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, some w9117, none, none, some w2487, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2657, none, none, some w1308, none, none, none, none,
  none, none, none, none, none, some w5510
]
private def group54_pathWords47 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 443793578545, 508218087985, 0, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 0, 728048485750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23211909921, 27238441761, 31476718129, 0,
  41398260769, 43896951841, 0, 0, 15729124674, 18648507154, 23211909906, 27238441746, 0,
  0, 41398265154, 0, 0, 0, 0, 0, 0, 27737098659,
  31763630499, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 0, 0, 41392043604, 43774408276, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 41390606181, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390606166, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 40853718375, 45503030359, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 1985226801,
  0, 0, 2743555105, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2016486486, 0, 0, 2843944022, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2843944023
]⟩

private def group54_seed47 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901572080151, group54_pathWords47, 3, [0, 5, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group54_pathWords47.checked 17901572080151 = true from checked_of_cells (cells := group54_pathCells47) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group54_pathCells48 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w989, some w132, none, some w32143, some w13, none, none,
  none, some w2, none, none, some w131, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w3186, none, some w3439, some w1113, none, none, none, none, none, some w4, none, none,
  some w196, none, none, none, none, none, none, none, some w5, none, some w3198, none,
  none, none, none, none, none, none, none, some w6, none, some w32946, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w139, some w14, some w245, none, none,
  some w80, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w73, some w22, none, none, some w1554, none, none, none, none, none,
  none, some w146, none, none, some w1484, none, none, none, none, none, none, none,
  none, none, some w882, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w14499,
  some w2325, some w149, none, none, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1724, some w472, none, none, some w6411, none,
  none, none, none, none, none, some w23890, none, none, some w8438, none, none, none,
  none, none, none, none, none, none, some w24668
]
private def group54_pathWords48 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 444690810145, 508224447265, 0, 662306252065,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  508183161220, 0, 662249498500, 728121024820, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249490550, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728067286375, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 23211909921, 27188110113, 0, 0,
  40926266145, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 40926257460, 0, 0, 0, 0, 0,
  0, 27793174821, 0, 0, 41391785829, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 41390590070, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1215713841, 1450722081, 1737073441, 0,
  0, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450744372, 1737073444, 0, 0, 2557891124, 0, 0, 0, 0,
  0, 0, 1736716581, 0, 0, 2587133797, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2554532438
]⟩

private def group54_seed48 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901575750327, group54_pathWords48, 2, [0, 3, 4, 5, 8]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group54_pathWords48.checked 17901575750327 = true from checked_of_cells (cells := group54_pathCells48) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group54_pathCells49 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w884, some w132, none, some w19799, some w11, none, none,
  none, some w2, none, some w661, some w131, none, some w15685, none, none, none, none, some w1026,
  none, none, some w15573, none, none, some w0, none, none, none, none, some w7, some w344,
  some w10408, none, some w10450, some w667, none, none, none, none, none, some w4, none, none,
  some w196, none, none, none, none, none, none, none, some w5, none, some w8728, none,
  none, none, none, none, none, none, none, some w6, none, some w19964, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w971, none, some w139, some w14, some w245, some w1344, none,
  some w79, some w41, none, none, some w436, some w51, some w15, some w258, some w708, none, none, some w1132,
  none, none, none, none, none, some w26658, none, none, some w16, some w1251, none, none,
  none, none, some w73, some w22, some w895, none, some w1225, some w1131, none, none, none, none,
  none, some w400, some w21, none, some w1484, some w734, none, none, none, none, none, none,
  some w479, some w23, some w882, some w29968, none, none, none, none, none, none, none, some w662,
  some w18857, some w29967, none, none, none, none, none, none, none, none, some w711, some w37,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472, none, none, some w2431, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w17646
]
private def group54_pathWords49 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690801745, 508224447265, 0, 662268573265,
  728121033265, 0, 0, 0, 298089816850, 0, 444690797890, 508224447250, 0,
  662252714050, 0, 0, 0, 0, 283826948515, 0, 0, 508167489955,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690800980,
  508167432580, 0, 662265227140, 728121021220, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662265219190, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728066364775, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004881, 0, 18630613553, 23211909921, 27188110113, 31764027953, 0,
  40926265905, 45507564577, 0, 0, 15729124626, 18630613554, 23211909906, 27188110098, 31764027954,
  0, 0, 45507563826, 0, 0, 0, 0, 0, 27131152803,
  0, 0, 40926265875, 45507563811, 0, 0, 0, 0, 23211909924,
  27793174820, 32373940564, 0, 40926253860, 45507563812, 0, 0, 0, 0,
  0, 27793175061, 32373936709, 0, 41391785829, 43774150501, 0, 0, 0,
  0, 0, 0, 32373940566, 36946650198, 41390590070, 45504147798, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 40871597415, 45504140647, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073444, 0, 0, 2557890852, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2554474838
]⟩

private def group54_seed49 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901575750231, group54_pathWords49, 3, [3, 5, 8]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group54_pathWords49.checked 17901575750231 = true from checked_of_cells (cells := group54_pathCells49) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group54_pathCells50 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, some w132, none, some w2466, some w11, none, none,
  none, some w2, none, none, some w131, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w3186, none, some w3439, some w67, none, none, none, none, none, some w4, none, none,
  some w196, none, none, none, none, none, none, none, some w5, none, some w3198, none,
  none, none, none, none, none, none, none, some w6, none, some w1833, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w139, some w14, some w245, some w281, none,
  some w79, some w141, none, none, some w17, some w51, some w15, some w258, some w708, none, some w6947, some w142,
  none, none, none, some w522, none, none, some w7338, none, some w16, some w176, none, none,
  none, none, some w73, some w22, some w352, none, some w162, some w365, none, none, none, none,
  none, some w146, some w21, none, some w1484, some w734, none, none, none, none, none, none,
  some w159, some w23, some w882, some w3297, none, none, none, none, none, none, none, some w200,
  some w2984, some w4626, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w9974,
  none, none, none, none, some w772, some w3053, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w2432, some w1198,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w7813
]
private def group54_pathWords50 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 508224447265, 0, 662320940065,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  508183161220, 0, 662249498500, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249490550, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728066241895, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630613553, 23211909921, 27188110113, 32373953569, 0,
  40926265905, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27188110098, 31764027954,
  0, 41395058754, 45507564306, 0, 0, 0, 17807411619, 0, 0,
  31761664419, 0, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32373936724, 0, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 41391785829, 43774150501, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 41390590070, 45504140118, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 40871474535, 45504148839, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1215714081, 0, 0, 0,
  0, 2557891361, 2844021537, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2557891364, 2844222756, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735887497
]⟩

private def group54_seed50 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901575750551, group54_pathWords50, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group54_pathWords50.checked 17901575750551 = true from checked_of_cells (cells := group54_pathCells50) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group54_pathCells51 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, none, some w132, none, none, some w13, none, none,
  none, some w2, none, none, some w131, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, none, none, none, none, none, none, none, none, some w4, some w2455, none,
  some w2226, some w154, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w2464, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w2966, some w3386, some w1501, some w14, some w245, some w8504, some w1286,
  some w80, some w41, none, none, some w17, some w51, some w15, some w258, some w708, none, some w85, some w204,
  none, none, none, none, some w319, none, none, none, some w16, some w3298, none, none,
  none, none, some w73, some w22, some w582, some w266, some w4609, some w1196, none, none, none, none,
  none, some w87, some w21, none, some w1182, some w2128, none, none, none, none, none, none,
  some w96, some w23, some w882, none, none, none, none, none, none, none, none, some w115,
  some w35, some w13251, none, none, none, none, none, none, none, none, some w3165, some w37,
  none, none, none, none, none, none, none, none, none, some w3171, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w2325, none, none, none, none, some w12727, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1896
]
private def group54_pathWords51 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 0, 508224447265, 0, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 507363629125, 0, 662249568325, 728120824645, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249559175, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10289191473, 15728924193, 18162939425, 23211909921, 27188110113, 31713696305, 36946859553,
  40926266145, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27188110098, 31764027954,
  0, 40926266130, 45507564594, 0, 0, 0, 0, 22588918179, 0,
  0, 0, 40926265875, 45504356883, 0, 0, 0, 0, 23211909924,
  27793174820, 32373941844, 36946650708, 41390598020, 45507551540, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 40926057285, 45507552069, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390590070, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 45504205415, 0,
  0, 0, 0, 0, 0, 0, 0, 41390597448, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774268553, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450722081, 0, 0,
  0, 0, 2844022305, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844222021
]⟩

private def group54_seed51 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901575752247, group54_pathWords51, 3, [0, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 14
  validPaths := (show group54_pathWords51.checked 17901575752247 = true from checked_of_cells (cells := group54_pathCells51) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group54_pathCells52 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, some w132, none, some w32108, none, none, none,
  some w26, some w2, some w698, none, some w131, none, some w32077, some w50, none, none, none, some w1360,
  some w609, none, some w30869, none, none, some w56, none, none, none, none, some w27, some w344,
  some w4026, none, some w10450, some w5382, none, none, none, none, none, some w31, some w30871, none,
  some w32107, some w800, none, none, none, none, none, none, some w34, none, some w8728, none,
  none, none, none, none, none, none, none, some w39, some w32105, some w32948, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w201, none, some w895, none, some w11484, none, none, none, none, none,
  none, none, some w86, none, some w1288, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w28493, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w23634, none, some w1685, none, some w14695, none,
  none, none, none, none, none, none, some w6851, none, some w14696, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w24671
]
private def group54_pathWords52 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 508224447265, 0, 662270608465,
  0, 0, 0, 251665994770, 298089816850, 361107130210, 0, 508224447250, 0,
  662252586850, 728121033010, 0, 0, 0, 296661518755, 361086028195, 0, 507365329315,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690800980,
  517983069460, 0, 662265227140, 728120832340, 0, 0, 0, 0, 0,
  444690800965, 507404452885, 0, 662270608405, 728120832325, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662265219190, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662270448775, 728069386855, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211909908,
  0, 32373940564, 0, 40926064980, 0, 0, 0, 0, 0,
  0, 0, 32373940549, 0, 40926064965, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 40874619495, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1362257796, 0, 2023371284, 0, 2557879060, 0, 0, 0, 0,
  0, 0, 0, 2023371285, 0, 2557879061, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2554663527
]⟩

private def group54_seed52 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901575752271, group54_pathWords52, 2, [3, 4, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group54_pathWords52.checked 17901575752271 = true from checked_of_cells (cells := group54_pathCells52) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group54_pathCells53 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, some w132, none, none, some w11, none, none,
  none, some w2, none, none, some w131, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w72, none, some w3439, none, none, none, none, none, none, some w4, some w2455, none,
  some w2226, none, none, none, none, none, none, none, some w5, none, some w3198, none,
  none, none, none, none, none, none, none, some w6, some w2464, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w2966, some w213, some w1310, some w14, some w245, some w8504, none,
  some w79, some w41, none, none, some w17, some w51, some w15, some w258, some w708, none, none, none,
  none, none, none, some w1994, some w319, none, some w7338, none, some w16, some w176, none, none,
  none, none, some w73, some w22, some w352, some w266, some w4609, some w7415, none, none, none, none,
  none, some w146, some w21, none, some w5850, some w4820, none, none, none, none, none, none,
  some w159, some w23, some w882, some w8596, none, none, none, none, none, none, none, some w200,
  some w35, some w7970, none, none, none, none, none, none, none, none, some w3165, some w37,
  none, none, none, none, none, none, none, none, none, some w3171, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w515, none, some w3381, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w3263
]
private def group54_pathWords53 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 508224447265, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  517982987860, 0, 662249498500, 0, 0, 0, 0, 0, 0,
  444690797125, 507363629125, 0, 662249568325, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249490550, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249559175, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10289191473, 15729124641, 17825307185, 23211909921, 27188110113, 31713696305, 0,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27188110098, 31764027954,
  0, 0, 0, 0, 0, 0, 18562386339, 22588918179, 0,
  31761664419, 0, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32373936724, 36946650708, 41390598020, 43774207876, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 41391913029, 43774277701, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 41390590070, 43774199926, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 43774268551, 0,
  0, 0, 0, 0, 0, 0, 0, 41390597448, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774268553, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2023371044, 0, 2586912340, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586912103
]⟩

private def group54_seed53 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901575752343, group54_pathWords53, 3, [3, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group54_pathWords53.checked 17901575752343 = true from checked_of_cells (cells := group54_pathCells53) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group54_pathCells54 : List (Option (WordWitness 10)) := [
  none, some w2905, none, some w3, none, none, some w132, none, some w32148, some w3205, none, none,
  some w26, some w2, some w698, some w477, some w131, none, some w7010, some w50, none, none, none, none,
  some w609, none, none, none, none, some w56, none, none, none, none, some w27, none,
  some w2909, none, none, some w397, none, none, none, none, none, some w31, some w30868, none,
  some w2226, some w800, none, none, none, none, none, none, some w2772, none, none, none,
  none, none, none, none, none, none, none, some w2915, some w32150, some w19967, none, none,
  none, none, none, none, none, none, some w2922, none, none, none, none, none,
  none, none, none, none, none, some w2925, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w15, none, some w851, none, some w124, some w142,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w86, none, some w1288, some w919, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w18860, some w9405, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w29312, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w2065, none,
  some w24094, none, some w1615, some w6879, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w2204, none, some w8430, some w25696, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w10029, some w12671, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w9157
]
private def group54_pathWords54 : PathTable 10 := ⟨#[
  0, 165232129345, 0, 298089816865, 0, 0, 508224447265, 0, 662318904865,
  728120833345, 0, 0, 251665994770, 298089816850, 361107130210, 444690813970, 508224447250, 0,
  662320940050, 728121033010, 0, 0, 0, 0, 361086028195, 0, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517983265300, 0, 0, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 507364547125, 0, 662249568325, 728120832325, 0, 0, 0, 0,
  0, 0, 517983256870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591150715495, 662320583815, 728069509735, 0, 0,
  0, 0, 0, 0, 0, 0, 662318425720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 701490161545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 23211909906, 0, 32373953554,
  0, 40926265650, 45507564306, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 32373940549, 0, 40926064965, 45507551541, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 40874742375, 45504082535, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43845293193, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1418306322, 0,
  2017539426, 0, 2557891346, 2844021522, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2023371077, 0, 2557878581, 2844004917, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2554409575, 2740195943,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737198217
]⟩

private def group54_seed54 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901575752463, group54_pathWords54, 2, [1, 4, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group54_pathWords54.checked 17901575752463 = true from checked_of_cells (cells := group54_pathCells54) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group54_pathCells55 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w100, some w132, none, some w2466, some w11, none, none,
  none, some w2, none, none, some w131, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, none, none, some w67, none, none, none, none, none, some w4, some w2455, none,
  some w2226, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w2464, some w19967, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w2966, some w3386, some w26276, some w14, some w245, some w281, none,
  some w79, some w141, none, none, some w17, some w51, some w15, some w258, some w708, none, some w6947, some w142,
  none, none, none, none, some w319, none, none, none, some w16, some w3298, none, none,
  none, none, some w73, some w22, some w1620, some w266, some w162, some w365, none, none, none, none,
  none, some w87, some w27161, none, some w5850, some w919, none, none, none, none, none, none,
  some w1283, some w23, some w882, some w29973, none, none, none, none, none, none, none, some w1468,
  some w18860, some w29974, none, none, none, none, none, none, none, none, some w3165, some w37,
  none, none, none, none, none, none, none, none, none, some w3171, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w9124, none, some w772, some w3053, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w24672, some w351, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w25163
]
private def group54_pathWords55 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 444690813985, 508224447265, 0, 662320940065,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 507363629125, 0, 662249568325, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249559175, 728069509735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10289191473, 15728924193, 19489052193, 23211909921, 27188110113, 32373953569, 0,
  40926265905, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27188110098, 31764027954,
  0, 41395058754, 45507564306, 0, 0, 0, 0, 22588918179, 0,
  0, 0, 40926265875, 45504356883, 0, 0, 0, 0, 23211909924,
  27793174820, 32373954084, 36946650708, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793175109, 31713696309, 0, 41391913029, 45507551541, 0, 0, 0,
  0, 0, 0, 32373953574, 36946650198, 41390590070, 45504344358, 0, 0,
  0, 0, 0, 0, 0, 36946920039, 40874742375, 45504344679, 0,
  0, 0, 0, 0, 0, 0, 0, 41390597448, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774268553, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2017813041,
  0, 2557891361, 2844021537, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2554671719, 2735883623,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2740331657
]⟩

private def group54_seed55 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901575752471, group54_pathWords55, 3, [0, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group54_pathWords55.checked 17901575752471 = true from checked_of_cells (cells := group54_pathCells55) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group54_pathCells56 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, some w132, none, none, some w11, none, none,
  none, some w2, none, none, some w131, none, none, none, none, none, none, none,
  some w1252, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w401, none, none, none, none, none, none, none, none, some w4, some w3561, none,
  some w11747, some w1177, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w10451, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w2966, some w3386, some w1310, some w14, some w245, some w8504, some w2123,
  some w79, some w41, none, none, some w10110, some w51, some w15, some w258, some w708, some w1693, some w18950, some w15486,
  none, none, none, some w2741, some w18186, none, some w27142, none, some w16, some w3298, none, none,
  none, none, some w73, some w22, some w3985, some w1109, some w28726, some w1506, none, none, none, none,
  none, some w87, some w21, some w4794, some w1709, some w1676, none, none, none, none, none, none,
  some w96, some w23, some w882, none, none, none, none, none, none, none, none, some w115,
  some w35, some w15485, none, none, none, none, none, none, none, none, some w15331, some w37,
  none, none, none, none, none, none, none, none, none, some w15392, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1139, none, some w4317, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w17647
]
private def group54_pathWords56 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 508224447265, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  0, 0, 0, 0, 0, 0, 361337686435, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517983049300, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517983003205, 0, 662265296965, 728120767045, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662265287815, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10289191473, 15728924193, 17825307185, 23211909921, 27188110113, 31713696305, 36946724193,
  40926265905, 45507564577, 0, 0, 15728924178, 18630613554, 23211909906, 27188110098, 31764027954,
  36946666818, 41390864450, 45504356658, 0, 0, 0, 17740302755, 23104620963, 0,
  31694555555, 0, 40926265875, 45504356883, 0, 0, 0, 0, 23211909924,
  27793174820, 32373937700, 36946712148, 41391581060, 45507547940, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946666053, 40925999685, 45507547717, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390590070, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 45504147815, 0,
  0, 0, 0, 0, 0, 0, 0, 41391580488, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789997193, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2023371333, 0, 2557874757, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2554474855
]⟩

private def group54_seed56 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901575753239, group54_pathWords56, 3, [4, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group54_pathWords56.checked 17901575753239 = true from checked_of_cells (cells := group54_pathCells56) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group54_pathCells57 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w132, none, some w19816, some w11, none, none,
  none, some w2, none, none, some w131, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w3186, none, some w3439, some w801, none, none, none, none, none, some w4, none, none,
  some w196, some w18, none, none, none, none, none, none, some w5, none, some w3198, none,
  none, none, none, none, none, none, none, some w6, none, some w19966, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w26277, some w14, some w245, some w4150, some w188,
  some w4615, some w1750, none, none, some w17, some w51, some w15, some w258, some w708, none, some w28788, some w1749,
  none, none, none, some w522, none, none, some w7338, none, some w16, some w176, none, none,
  none, none, some w73, some w22, some w1541, none, some w2214, some w165, none, none, none, none,
  none, some w146, some w27172, none, some w28787, some w897, none, none, none, none, none, none,
  some w159, some w23, some w882, some w29971, none, none, none, none, none, none, none, some w200,
  some w18859, some w1796, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w4544, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w25179
]
private def group54_pathWords57 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 508224447265, 0, 662338815265,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  508183161220, 0, 662249498500, 728120889940, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249490550, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728069444455, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 19489056033, 23211909921, 27188110113, 31736824865, 36946990113,
  41396175905, 45504357153, 0, 0, 15729124674, 18630613554, 23211909906, 27188110098, 31764027954,
  0, 41396175954, 45504357138, 0, 0, 0, 17807411619, 0, 0,
  31761664419, 0, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32373957924, 0, 40926122580, 45507555620, 0, 0, 0, 0,
  0, 27793174821, 31736824869, 0, 41396175909, 45507555621, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 41390590070, 45504340278, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 40874677095, 45504140135, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2554684193, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2741314697
]⟩

private def group54_seed57 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901575754391, group54_pathWords57, 3, [0, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group54_pathWords57.checked 17901575754391 = true from checked_of_cells (cells := group54_pathCells57) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group54_pathCells58 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, some w132, none, none, none, none, none,
  some w26, some w2, some w698, none, some w131, none, none, some w50, none, none, none, none,
  some w609, none, none, none, none, some w56, none, none, none, none, some w27, none,
  some w72, none, none, none, none, none, none, none, none, some w31, some w2835, none,
  some w2226, some w374, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w2464, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w2966, some w3386, some w139, some w14, some w245, some w1344, some w1067,
  some w11519, some w1750, none, none, none, some w51, some w15, some w258, some w7337, some w607, some w9359, some w1749,
  none, none, none, some w1173, some w12817, none, some w11350, none, some w123, some w3298, none, none,
  none, none, some w201, some w82, some w3401, some w266, some w4609, some w546, none, none, none, none,
  none, some w239, some w86, some w3540, some w564, some w1359, none, none, none, none, none, none,
  some w232, some w90, some w1873, none, none, none, none, none, none, none, none, some w268,
  some w113, some w9405, none, none, none, none, none, none, none, none, some w3165, some w114,
  none, none, none, none, none, none, none, none, none, some w3171, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w2204, none, some w14715, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w10029
]
private def group54_pathWords58 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 508224447265, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 361107130210, 0, 508224447250, 0,
  0, 728121033010, 0, 0, 0, 0, 361086028195, 0, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517982987860, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 517983314245, 0, 662249568325, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662249559175, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10289191473, 15728924193, 18630613553, 23211909921, 27188110113, 31764027953, 36946732353,
  41391913025, 45504357153, 0, 0, 0, 18630613554, 23211909906, 27188110098, 31736824850,
  36946990098, 41396175890, 45504357138, 0, 0, 0, 17488644515, 23120349603, 0,
  31710284195, 0, 40926265635, 45504356883, 0, 0, 0, 0, 23211909908,
  27793175060, 32373957140, 36946650708, 41390598020, 45507555860, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36946977093, 40926126405, 45507551557, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 41391573110, 0, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 45504082535, 0,
  0, 0, 0, 0, 0, 0, 0, 41390597448, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774268553, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2023371077, 0, 2587238725, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2554409575
]⟩

private def group54_seed58 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901575756303, group54_pathWords58, 3, [4, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group54_pathWords58.checked 17901575756303 = true from checked_of_cells (cells := group54_pathCells58) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group54_pathCells59 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, some w132, none, none, some w11, none, none,
  none, some w2, none, none, some w131, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, none, none, none, none, none, none, none, none, some w4, some w2455, none,
  some w2226, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w2464, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w2966, some w3386, some w1310, some w14, some w245, some w4150, some w188,
  some w4615, some w1750, none, none, some w17, some w51, some w15, some w258, some w708, none, none, some w1749,
  none, none, none, none, some w319, none, none, none, some w16, some w3298, none, none,
  none, none, some w73, some w22, some w582, some w266, some w4609, some w165, none, none, none, none,
  none, some w87, some w21, none, some w160, some w475, none, none, none, none, none, none,
  some w96, some w23, some w882, none, none, none, none, none, none, none, none, some w115,
  some w35, some w1796, none, none, none, none, none, none, none, none, some w3165, some w37,
  none, none, none, none, none, none, none, none, none, some w3171, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w23589,
  some w3952, none, some w3955, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w9979, none, some w515, none, none, none,
  none, none, none, none, none, none, some w1139
]
private def group54_pathWords59 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 508224447265, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 507363629125, 0, 662249568325, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249559175, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10289191473, 15728924193, 17825307185, 23211909921, 27188110113, 31736824865, 36946990113,
  41396175905, 45504357153, 0, 0, 15729124674, 18630613554, 23211909906, 27188110098, 31764027954,
  0, 0, 45504357138, 0, 0, 0, 0, 22588918179, 0,
  0, 0, 40926265875, 45504356883, 0, 0, 0, 0, 23211909924,
  27793174820, 32373941844, 36946650708, 41390598020, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390590070, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 45504140135, 0,
  0, 0, 0, 0, 0, 0, 0, 41390597448, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774268553, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1218065953, 1418158881, 0, 2017813281,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1445177732, 0, 2023371044, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2023371333
]⟩

private def group54_seed59 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901575756311, group54_pathWords59, 3, [0, 3, 4, 6]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group54_pathWords59.checked 17901575756311 = true from checked_of_cells (cells := group54_pathCells59) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group54_pathCells60 : List (Option (WordWitness 10)) := [
  none, some w1452, some w4628, some w3, some w137, none, some w132, none, none, some w5635, none, none,
  none, some w2, some w136, none, some w131, none, none, none, none, none, none, none,
  none, none, none, none, none, some w4664, none, none, none, none, some w10380, some w109,
  some w1699, none, some w3439, none, none, none, none, none, none, none, some w30894, none,
  none, none, none, none, none, none, none, none, some w1454, none, some w3198, none,
  none, none, none, none, none, none, none, some w1529, some w32051, none, none, none,
  none, none, none, none, none, none, some w1512, none, none, none, none, none,
  none, none, none, none, none, some w1532, none, none, none, none, none, none,
  none, none, none, none, none, some w25822, none, some w340, some w2440, none, some w2670, none,
  none, none, none, none, none, some w359, some w2536, none, some w2669, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w11287, none, some w352, none, none, none, none, none, none, none,
  none, none, some w27182, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w14451, none, some w14499,
  some w1702, none, some w24104, none, none, none, none, none, none, some w3257, some w2065, none,
  some w11099, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w17289, none, some w12555, none, none, none,
  none, none, none, none, none, none, some w2282
]
private def group54_pathWords60 : PathTable 10 := ⟨#[
  0, 160096098865, 251665990945, 298089816865, 362514326305, 0, 508224447265, 0, 0,
  728120971825, 0, 0, 0, 298089816850, 362514326290, 0, 508224447250, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728120971795, 0, 0, 0, 0, 352517195620, 444690797140,
  517982987620, 0, 662249498500, 0, 0, 0, 0, 0, 0,
  0, 508024205605, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987590, 0, 662249490550, 0, 0, 0, 0,
  0, 0, 0, 0, 591146407015, 662249497735, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249490040, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700387190665,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10037533233, 0, 18916942625, 23161578273, 0, 31751512865, 0,
  0, 0, 0, 0, 0, 18916942610, 23161578258, 0, 31751512850,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 22073149284,
  0, 32373936724, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 31751512869, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 625515057, 0, 1215713841, 1418306337, 0, 2017874481,
  0, 0, 0, 0, 0, 0, 1182308914, 1418306322, 0,
  1984469554, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1377020292, 0, 2023371348, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2023371045
]⟩

private def group54_seed60 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901575758471, group54_pathWords60, 2, [0, 1, 3, 4, 6]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group54_pathWords60.checked 17901575758471 = true from checked_of_cells (cells := group54_pathCells60) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group54_pathCells61 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, some w100, some w132, none, some w2466, some w2624, none, none,
  none, some w2, some w136, none, some w131, none, none, some w2623, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w67, none, none, none, none, none, some w4, some w211, none,
  some w196, some w3012, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w1833, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w617, none, none, some w2440, none, some w2670, none,
  none, some w29979, none, none, none, none, some w2536, none, some w2669, none, none, some w29978,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w21, none, none, some w4388, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4626, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w11035, none, none,
  some w1702, none, some w24106, none, none, some w3053, none, none, none, none, some w2065, none,
  some w24105, none, none, some w6879, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w24004, none, none, some w7299, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w351
]
private def group54_pathWords61 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 444690813985, 508224447265, 0, 662320940065,
  728120972065, 0, 0, 0, 298089816850, 362514326290, 0, 508224447250, 0,
  0, 728120972050, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 0, 662249441125, 728120959285, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728066241895, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 0, 0, 23161578273, 0, 31751512865, 0,
  0, 45504418593, 0, 0, 0, 0, 23161578258, 0, 31751512850,
  0, 0, 45504418578, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 32373936709, 0, 0, 45507559989, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 45504148839, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 612853041, 0, 0, 1418306337, 0, 2017874721,
  0, 0, 2844021537, 0, 0, 0, 0, 1418306322, 0,
  2017874706, 0, 0, 2844021522, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 1984469557, 0, 0, 2844008757, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2735883623
]⟩

private def group54_seed61 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901575758615, group54_pathWords61, 2, [0, 1, 4, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group54_pathWords61.checked 17901575758615 = true from checked_of_cells (cells := group54_pathCells61) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group54_pathCells62 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, some w137, none, some w132, none, none, none, none, none,
  some w26, some w2, some w136, none, some w131, none, none, some w50, none, none, none, none,
  some w609, none, none, none, none, some w56, none, none, none, none, some w27, none,
  some w72, none, none, none, none, none, none, none, none, some w31, some w1244, none,
  some w2226, some w800, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w2464, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w2966, none, some w340, some w2440, none, some w2670, none,
  none, none, none, none, none, some w359, some w2536, none, some w2669, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w201, none, some w582, none, none, none, none, none, none, none,
  none, none, some w86, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w17201, none, some w6386,
  some w1702, none, some w9124, none, none, none, none, none, none, some w3257, some w2065, none,
  some w11099, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w9979, none, some w1685, none, none, none,
  none, none, none, none, none, none, some w2204
]
private def group54_pathWords62 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 362514326305, 0, 508224447265, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 362514326290, 0, 508224447250, 0,
  0, 728121033010, 0, 0, 0, 0, 361086028195, 0, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517982987860, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 517982987845, 0, 662249568325, 728120832325, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662249559175, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10289191473, 0, 18916942625, 23161578273, 0, 31751512865, 0,
  0, 0, 0, 0, 0, 18916942610, 23161578258, 0, 31751512850,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211909908,
  0, 32373941844, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 32373940549, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 642292273, 0, 1182308913, 1418306337, 0, 2017813041,
  0, 0, 0, 0, 0, 0, 1182308914, 1418306322, 0,
  1984469554, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1445177732, 0, 2023371284, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2023371077
]⟩

private def group54_seed62 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901575760399, group54_pathWords62, 2, [0, 1, 3, 4, 6]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group54_pathWords62.checked 17901575760399 = true from checked_of_cells (cells := group54_pathCells62) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group54_pathCells63 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, some w132, none, none, some w11, none, none,
  none, some w2, some w136, none, some w131, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, none, none, none, none, none, none, none, none, some w4, some w1244, none,
  some w2226, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w2464, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w2966, none, some w340, some w2440, none, some w2670, none,
  none, none, none, none, none, some w359, some w2536, none, some w2669, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w73, none, some w582, none, none, none, none, none, none, none,
  none, none, some w21, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w17201, none, some w6386,
  some w1702, none, some w9124, none, none, none, none, none, none, some w3257, some w2065, none,
  some w11099, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w9979, none, some w515, none, none, none,
  none, none, none, none, none, none, some w1139
]
private def group54_pathWords63 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 508224447265, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 508224447250, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987845, 0, 662249568325, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249559175, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10289191473, 0, 18916942625, 23161578273, 0, 31751512865, 0,
  0, 0, 0, 0, 0, 18916942610, 23161578258, 0, 31751512850,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211909924,
  0, 32373941844, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 32373936709, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 642292273, 0, 1182308913, 1418306337, 0, 2017813041,
  0, 0, 0, 0, 0, 0, 1182308914, 1418306322, 0,
  1984469554, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1445177732, 0, 2023371044, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2023371333
]⟩

private def group54_seed63 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901575760407, group54_pathWords63, 2, [0, 1, 3, 4, 6]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group54_pathWords63.checked 17901575760407 = true from checked_of_cells (cells := group54_pathCells63) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

def batch6 : Array (CliqueBoxSeed 10 3 7 8 (by decide)) :=
  #[group54_seed0, group54_seed1, group54_seed2, group54_seed3, group54_seed4, group54_seed5, group54_seed6, group54_seed7, group54_seed8, group54_seed9, group54_seed10, group54_seed11, group54_seed12, group54_seed13, group54_seed14, group54_seed15, group54_seed16, group54_seed17, group54_seed18, group54_seed19, group54_seed20, group54_seed21, group54_seed22, group54_seed23, group54_seed24, group54_seed25, group54_seed26, group54_seed27, group54_seed28, group54_seed29, group54_seed30, group54_seed31, group54_seed32, group54_seed33, group54_seed34, group54_seed35, group54_seed36, group54_seed37, group54_seed38, group54_seed39, group54_seed40, group54_seed41, group54_seed42, group54_seed43, group54_seed44, group54_seed45, group54_seed46, group54_seed47, group54_seed48, group54_seed49, group54_seed50, group54_seed51, group54_seed52, group54_seed53, group54_seed54, group54_seed55, group54_seed56, group54_seed57, group54_seed58, group54_seed59, group54_seed60, group54_seed61, group54_seed62, group54_seed63]

end RamseyC11.CliqueProfiles.Ear3Length8
end

section
namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 8192
set_option maxHeartbeats 0

open ExactPathReplay TrianglePathBank

private def group55_pathCells0 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, some w132, none, none, some w11, none, none,
  none, some w2, some w136, none, some w131, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w211, none,
  some w196, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w617, some w599, some w340, some w2440, some w245, some w2670, some w188,
  some w4615, some w1750, none, none, some w17, some w359, some w2536, some w258, some w2669, none, none, some w1749,
  none, none, none, none, none, none, none, none, some w16, some w445, none, none,
  none, none, some w73, some w22, none, none, none, some w165, none, none, none, none,
  none, some w87, some w21, some w871, some w160, some w475, none, none, none, none, none, none,
  some w321, some w23, some w882, none, none, none, none, none, none, none, none, some w376,
  some w35, some w1796, none, none, none, none, none, none, none, none, some w509, some w37,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w3952, none, none, none, none, some w10096, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w12726
]
private def group55_pathWords0 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 508224447265, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 508224447250, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 0, 662249441125, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 15729124385, 18916942625, 23161578273, 27188110113, 31751512865, 36946990113,
  41396175905, 45504357153, 0, 0, 15729124674, 18916942610, 23161578258, 27188110098, 31751512850,
  0, 0, 45504357138, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45507559955, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 0, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650213, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 41390590070, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 45504140135, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1418158881, 0, 0,
  0, 0, 2844025633, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844009317
]⟩

private def group55_seed0 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901575762455, group55_pathWords0, 3, [0, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group55_pathWords0.checked 17901575762455 = true from checked_of_cells (cells := group55_pathCells0) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group55_pathCells1 : List (Option (WordWitness 10)) := [
  none, some w1489, some w1, some w3, some w3701, some w182, some w132, some w499, none, some w11, none, none,
  some w26, some w2, some w285, some w636, some w131, some w549, none, some w50, none, none, none, none,
  some w5056, some w458, none, none, none, some w0, none, none, none, none, some w27, none,
  none, some w97, none, none, none, none, none, none, none, some w31, none, some w4414,
  some w650, some w6231, none, none, none, none, none, none, some w34, none, some w1513, some w506,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w1494, none, none, none, none, none,
  none, none, none, none, none, some w1562, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w14, some w245, some w1344, none,
  some w79, some w41, none, none, some w17, some w51, some w15, some w258, some w708, none, some w124, some w88,
  none, none, none, none, some w3057, some w7324, none, none, some w16, some w93, none, none,
  none, none, some w201, some w82, none, some w407, some w343, none, none, none, none, none,
  none, some w239, some w86, some w284, some w2080, some w929, none, none, none, none, none, none,
  some w232, some w90, some w774, some w943, none, none, none, none, none, none, none, some w268,
  some w113, none, none, none, none, none, none, none, none, none, some w2395, some w1794,
  none, none, none, none, none, none, none, none, none, some w2027, none, none,
  none, none, none, none, none, none, none, none, none, none, some w23476, none,
  none, some w149, none, none, none, some w9158, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w12513, none, none,
  none, some w11236, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2206
]
private def group55_pathWords1 : PathTable 10 := ⟨#[
  0, 169202981425, 251665994785, 298089816865, 371284548145, 434906896945, 508224447265, 591147787585, 0,
  728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 434886056050, 508224447250, 591146538610,
  0, 728121033010, 0, 0, 0, 0, 371281136035, 434884807075, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 591146415700, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 591146526565, 662265169765, 728065320805, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662249636950, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249629000, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700389414025,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211909921, 27188110113, 31764027953, 0,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27188110098, 31764027954,
  0, 40926265650, 45507564562, 0, 0, 0, 0, 23205284259, 27683752355,
  0, 0, 40926265875, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 0, 36946736724, 41390601812, 0, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36946650981, 41390602309, 45507293509, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 40921928790, 45507286102, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391973704, 43774338376,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43796288649, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 983069249, 0, 0, 1737073441, 0,
  0, 0, 2737268033, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1699246611, 0, 0, 0, 2844206099, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844206166
]⟩

private def group55_seed1 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901575815711, group55_pathWords1, 3, [0, 2, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group55_pathWords1.checked 17901575815711 = true from checked_of_cells (cells := group55_pathCells1) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group55_pathCells2 : List (Option (WordWitness 10)) := [
  none, some w1489, some w3300, some w3, some w6537, some w797, some w132, some w721, none, some w13, none, none,
  some w26, some w2, some w824, some w636, some w131, some w549, none, some w12, none, none, none, none,
  some w5056, some w458, none, none, none, some w3330, none, none, none, none, some w27, none,
  none, some w97, none, none, none, none, none, none, none, some w31, none, some w4649,
  some w650, some w8758, none, none, none, none, none, none, some w34, none, some w1513, some w506,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w1494, none, none, none, none, none,
  none, none, none, none, none, some w1562, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w14, some w245, some w1344, none,
  some w80, some w4830, none, none, some w6093, some w51, some w15, some w258, some w708, some w1199, some w85, some w88,
  none, none, none, none, some w767, some w7324, none, none, some w5025, some w93, none, none,
  none, none, some w201, some w82, none, some w407, some w343, none, none, none, none, none,
  none, some w239, some w86, some w284, some w2080, some w929, none, none, none, none, none, none,
  some w232, some w90, some w774, some w943, none, none, none, none, none, none, none, some w268,
  some w113, none, none, none, none, none, none, none, none, none, some w2395, some w1794,
  none, none, none, none, none, none, none, none, none, some w2027, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1614, none, none, some w12613, none, none, none,
  none, none, none, none, none, none, some w1165
]
private def group55_pathWords2 : PathTable 10 := ⟨#[
  0, 169202981425, 251662788385, 298089816865, 371283630145, 434926880545, 508224447265, 591149754145, 0,
  728121033505, 0, 0, 251665994770, 298089816850, 371390559250, 434886056050, 508224447250, 591146538610,
  0, 728121033490, 0, 0, 0, 0, 371281136035, 434884807075, 0,
  0, 0, 728069730835, 0, 0, 0, 0, 371390558740, 0,
  0, 591146415700, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 591149475685, 662265169765, 728067286885, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662249636950, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249629000, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700389414025,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211909921, 27188110113, 31764027953, 0,
  40926266145, 45504358177, 0, 0, 15728924274, 18630613554, 23211909906, 27188110098, 31764027954,
  36946859634, 40926266130, 45507564562, 0, 0, 0, 0, 22567946659, 27683752355,
  0, 0, 40874963475, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 0, 36946736724, 41390601812, 0, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36946650981, 41390602309, 45507293509, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 40921928790, 45507286102, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391973704, 43774338376,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43796288649, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737073477, 0, 0, 2557620549, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2586973270
]⟩

private def group55_seed2 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901575815727, group55_pathWords2, 3, [4, 5, 8]⟩
  ears := ⟨#[

]⟩
  edges := 32
  validPaths := (show group55_pathWords2.checked 17901575815727 = true from checked_of_cells (cells := group55_pathCells2) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group55_pathCells3 : List (Option (WordWitness 10)) := [
  none, some w1489, some w1, some w3, some w78, some w797, some w132, some w721, none, some w13, none, none,
  none, some w2, none, none, some w131, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w97, none, none, none, none, none, none, none, some w4, none, none,
  some w196, some w8758, none, none, none, none, none, none, some w5, none, some w1513, some w758,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w1494, none, none, none, none, none,
  none, none, none, none, none, some w1562, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w139, some w14, some w245, some w1344, none,
  some w80, some w41, none, none, some w17, some w51, some w15, some w258, some w708, some w1199, some w85, some w204,
  none, none, none, none, some w3057, some w277, none, none, some w16, some w92, none, none,
  none, none, some w73, some w22, none, some w407, some w343, none, none, none, none, none,
  none, some w87, some w21, some w284, some w2080, some w1100, none, none, none, none, none, none,
  some w96, some w23, some w1175, some w1875, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w2395, some w1794,
  none, none, none, none, none, none, none, none, none, some w2027, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1614, none, none, some w11153, some w7301, none, none,
  none, none, none, none, none, none, some w612, some w2206, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1549
]
private def group55_pathWords3 : PathTable 10 := ⟨#[
  0, 169202981425, 251665994785, 298089816865, 371390559265, 434926880545, 508224447265, 591149754145, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 728067286885, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249636950, 728116573270, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249629000, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700389414025,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 23211909921, 27188110113, 31764027953, 0,
  40926266145, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27188110098, 31764027954,
  36946859634, 40926266130, 45507564594, 0, 0, 0, 0, 23205284259, 27181681059,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36946736724, 41390601812, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650981, 41390602309, 45507285829, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40921805910, 45507294294, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391973704, 43774338376,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43796288649, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737073477, 0, 0, 2557612869, 2844205893, 0, 0,
  0, 0, 0, 0, 0, 0, 2586911830, 2844206166, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2739234697
]⟩

private def group55_seed3 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901575815735, group55_pathWords3, 3, [4, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group55_pathWords3.checked 17901575815735 = true from checked_of_cells (cells := group55_pathCells3) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group55_pathCells4 : List (Option (WordWitness 10)) := [
  none, some w1489, some w3300, some w3, some w6537, some w30651, some w132, some w499, none, some w4440, none, none,
  some w26, some w2, none, some w636, some w131, some w549, none, some w50, none, none, none, none,
  some w5056, some w30648, none, none, none, some w3330, none, none, none, none, some w27, some w344,
  some w10408, some w3311, some w10450, none, none, none, none, none, none, some w30650, none, none,
  some w650, some w6231, none, none, none, none, none, none, some w30819, none, some w32115, some w506,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w32111, none, none, none, none, none,
  none, none, none, none, none, some w32537, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w14, some w245, none, none,
  none, some w4830, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w400, none, none, none, some w929, none, none, none, none, none, none,
  none, none, none, some w2903, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w1702, some w149, none, none, none, some w9158, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w5212, none, none, none, some w12737, none, none,
  none, none, none, none, none, none, none, some w6084
]
private def group55_pathWords4 : PathTable 10 := ⟨#[
  0, 169202981425, 251662788385, 298089816865, 371283630145, 442979943505, 508224447265, 591147787585, 0,
  728069730865, 0, 0, 251665994770, 298089816850, 0, 434886056050, 508224447250, 591146538610,
  0, 728121033010, 0, 0, 0, 0, 371281136035, 442940819875, 0,
  0, 0, 728069730835, 0, 0, 0, 0, 371390558740, 444690800980,
  508167432580, 591147787540, 662265227140, 0, 0, 0, 0, 0, 0,
  442979943445, 0, 0, 662265169765, 728065320805, 0, 0, 0, 0,
  0, 0, 490609328470, 0, 662271705430, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662271578440, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700740605065,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 23211909921, 27188110113, 0, 0,
  0, 45504358177, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793175061, 0, 0, 0, 45507293509, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 45507293526, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1418306337, 1737073441, 0,
  0, 0, 2737268033, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737073429, 0, 0, 0, 2844205845, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844205398
]⟩

private def group55_seed4 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901575815759, group55_pathWords4, 2, [0, 4, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group55_pathWords4.checked 17901575815759 = true from checked_of_cells (cells := group55_pathCells4) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group55_pathCells5 : List (Option (WordWitness 10)) := [
  none, some w1489, some w1, some w3, some w3701, some w19483, some w132, none, none, some w11, none, none,
  none, some w2, none, none, some w131, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w3186, some w97, some w3439, none, none, none, none, none, none, some w4, none, none,
  some w196, none, none, none, none, none, none, none, some w5, none, some w1513, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w1494, none, none, none, none, none,
  none, none, none, none, none, some w1562, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w2533, some w14, some w245, some w27064, none,
  some w79, some w41, none, none, some w17, some w51, some w15, some w258, some w708, none, none, none,
  none, none, none, some w522, some w3057, some w18314, some w7338, none, some w16, some w176, none, none,
  none, none, some w73, some w22, some w352, some w407, some w343, some w7415, none, none, none, none,
  none, some w146, some w21, some w284, some w2080, some w734, none, none, none, none, none, none,
  some w159, some w23, some w5571, some w3547, none, none, none, none, none, none, none, some w200,
  some w35, none, none, none, none, none, none, none, none, none, some w2395, some w1794,
  none, none, none, none, none, none, none, none, none, some w2027, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w17289, some w472, none, none, none, none,
  none, none, none, none, none, some w1787
]
private def group55_pathWords5 : PathTable 10 := ⟨#[
  0, 169202981425, 251665994785, 298089816865, 371284548145, 443007146545, 508224447265, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  508183161220, 591146415700, 662249498500, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249636950, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249629000, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700389414025,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18563504689, 23211909921, 27188110113, 30690286129, 0,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27188110098, 31764027954,
  0, 0, 0, 0, 0, 0, 17807411619, 23205284259, 27687946659,
  31761664419, 0, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32373936724, 36946736724, 41390601812, 43774207876, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36946650981, 41390602309, 43774150501, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 41391981654, 43774346326, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391973704, 43774338376,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43796288649, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1377020292, 1737073444, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737073445
]⟩

private def group55_seed5 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901575815831, group55_pathWords5, 3, [3, 4, 5]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group55_pathWords5.checked 17901575815831 = true from checked_of_cells (cells := group55_pathCells5) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group55_pathCells6 : List (Option (WordWitness 10)) := [
  none, some w1489, some w3300, some w3, some w6537, none, some w132, some w499, none, some w4440, none, none,
  some w26, some w2, none, some w477, some w131, some w549, some w7010, some w50, none, none, none, none,
  some w5056, some w458, none, none, none, some w3330, none, none, none, none, some w27, some w2831,
  none, some w2774, none, some w397, none, none, none, none, none, some w30647, none, none,
  some w650, some w6231, none, none, none, none, none, none, some w30816, some w3877, some w1513, some w506,
  none, none, none, none, none, none, none, some w39, none, some w11780, none, none,
  none, none, none, none, none, none, some w32152, none, none, none, none, none,
  none, none, none, none, none, some w32581, none, none, none, none, none, none,
  none, none, none, none, none, some w3522, some w130, some w1443, some w14, some w245, some w1344, some w1575,
  some w18971, some w141, none, none, some w6093, some w51, some w15, some w258, some w851, none, some w124, some w142,
  none, none, none, none, some w767, some w7324, none, none, some w5025, some w93, none, none,
  none, none, some w3652, some w82, none, some w407, some w684, some w1276, none, none, none, none,
  none, some w239, some w27056, some w284, some w2080, some w929, none, none, none, none, none, none,
  some w232, some w90, some w774, some w1195, none, none, none, none, none, none, none, some w3539,
  some w11474, some w19288, none, none, none, none, none, none, none, none, some w2395, some w29315,
  none, none, none, none, none, none, none, none, none, some w2027, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w23889, none, none, none, some w5512, none, none,
  none, none, none, none, none, none, none, some w14840
]
private def group55_pathWords6 : PathTable 10 := ⟨#[
  0, 169202981425, 251662788385, 298089816865, 371283630145, 0, 508224447265, 591147787585, 0,
  728069730865, 0, 0, 251665994770, 298089816850, 0, 444690813970, 508224447250, 591146538610,
  662320940050, 728121033010, 0, 0, 0, 0, 371281136035, 434884807075, 0,
  0, 0, 728069730835, 0, 0, 0, 0, 371390558740, 434774766100,
  0, 591150871060, 0, 728121029140, 0, 0, 0, 0, 0,
  442940037685, 0, 0, 662265169765, 728065320805, 0, 0, 0, 0,
  0, 0, 489970836310, 591150715510, 662249636950, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728065258855, 0, 0,
  0, 0, 0, 0, 0, 0, 662320914760, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 701529986185,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10613306689, 15729124673, 18583488289, 23211909921, 27188110113, 31764027953, 36946929441,
  41394931489, 45507564321, 0, 0, 15728924274, 18630613554, 23211909906, 27188110098, 32373953554,
  0, 40926265650, 45507564306, 0, 0, 0, 0, 22567946659, 27683752355,
  0, 0, 40874963475, 45507564563, 0, 0, 0, 0, 22457905684,
  27793175060, 0, 36946736724, 40926261780, 45507564308, 0, 0, 0, 0,
  0, 27793174853, 30623177269, 36946650981, 41390602309, 45507293509, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 40921928790, 45507285846, 0, 0,
  0, 0, 0, 0, 0, 36946919719, 40870491495, 45504344359, 0,
  0, 0, 0, 0, 0, 0, 0, 41391973704, 43845624136,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43796288649, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1736708661, 0, 0, 0, 2844205365, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844005206
]⟩

private def group55_seed6 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901575815951, group55_pathWords6, 3, [4, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 39
  validPaths := (show group55_pathWords6.checked 17901575815951 = true from checked_of_cells (cells := group55_pathCells6) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group55_pathCells7 : List (Option (WordWitness 10)) := [
  none, some w1489, some w1, some w3, some w3701, some w100, some w132, none, some w2466, some w11, none, none,
  none, some w2, none, none, some w131, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w97, none, some w67, none, none, none, none, none, some w4, none, none,
  some w196, none, none, none, none, none, none, none, some w5, none, some w1513, some w32949,
  none, none, none, none, none, none, none, some w6, none, some w1833, none, none,
  none, none, none, none, none, none, some w1494, none, none, none, none, none,
  none, none, none, none, none, some w1562, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1443, some w14, some w245, some w281, some w1575,
  some w18971, some w141, none, none, some w17, some w51, some w15, some w258, some w708, none, some w6947, some w142,
  none, none, none, none, some w3057, some w277, none, none, some w16, some w92, none, none,
  none, none, some w73, some w22, none, some w1585, some w162, some w365, none, none, none, none,
  none, some w26801, some w21, some w284, some w2080, some w734, none, none, none, none, none, none,
  some w27063, some w23, some w5571, some w3297, none, none, none, none, none, none, none, some w115,
  some w2984, some w19288, none, none, none, none, none, none, none, none, some w28771, some w1794,
  none, none, none, none, none, none, none, none, none, some w29316, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w11090, none, none, some w772, some w3053, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w14687, some w10095, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w11191
]
private def group55_pathWords7 : PathTable 10 := ⟨#[
  0, 169202981425, 251665994785, 298089816865, 371284548145, 444690813985, 508224447265, 0, 662320940065,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249636950, 728069509750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728066241895, 0, 0,
  0, 0, 0, 0, 0, 0, 662249629000, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700389414025,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18583488289, 23211909921, 27188110113, 32373953569, 36946929441,
  41394931489, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27188110098, 31764027954,
  0, 41395058754, 45507564306, 0, 0, 0, 0, 23205284259, 27181681059,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36946929444, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27687164469, 32373936709, 36946650981, 41390602309, 43774150501, 0, 0, 0,
  0, 0, 0, 30677771094, 36946650198, 41391981654, 45504140118, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40871474535, 45504344359, 0,
  0, 0, 0, 0, 0, 0, 0, 41395057224, 43774338376,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43845624969, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1736725281, 0,
  0, 2557891361, 2844021537, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2554467158, 2844009302, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2740201353
]⟩

private def group55_seed7 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901575815959, group55_pathWords7, 3, [0, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 34
  validPaths := (show group55_pathWords7.checked 17901575815959 = true from checked_of_cells (cells := group55_pathCells7) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group55_pathCells8 : List (Option (WordWitness 10)) := [
  none, some w1489, some w3300, some w3, some w30352, none, some w132, none, some w32116, some w4440, none, none,
  none, some w2, some w30351, none, some w131, none, some w32082, none, none, none, none, some w1952,
  none, none, some w30818, none, none, some w3330, none, none, none, none, some w8008, none,
  some w401, some w97, none, some w2570, none, none, none, none, none, some w8016, some w13335, none,
  some w11747, none, none, none, none, none, none, none, some w8027, none, some w1513, none,
  none, none, none, none, none, none, none, none, some w10451, some w32950, none, none,
  none, none, none, none, none, none, some w1494, none, none, none, none, none,
  none, none, none, none, none, some w1562, none, none, none, none, none, none,
  none, none, none, none, none, some w12748, none, some w139, some w14, some w245, some w1344, none,
  some w6145, some w4830, none, none, some w10110, some w51, some w15, some w258, some w708, none, none, some w15486,
  none, none, none, none, some w6100, none, none, none, some w5025, some w29975, none, none,
  none, none, some w26436, some w11329, some w2291, some w1109, some w3544, some w7433, none, none, none, none,
  none, some w26602, some w9245, some w284, some w2080, some w29211, none, none, none, none, none, none,
  some w11343, none, some w5571, some w3547, none, none, none, none, none, none, none, none,
  some w28494, some w29976, none, none, none, none, none, none, none, none, some w15331, some w1794,
  none, none, none, none, none, none, none, none, none, some w15392, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w23950, none, some w11165, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w24673
]
private def group55_pathWords8 : PathTable 10 := ⟨#[
  0, 169202981425, 251662788385, 298089816865, 363086423905, 0, 508224447265, 0, 662271706465,
  728069730865, 0, 0, 0, 298089816850, 363086419570, 0, 508224447250, 0,
  662253684850, 0, 0, 0, 0, 297982724515, 0, 0, 490000910755,
  0, 0, 728069730835, 0, 0, 0, 0, 371281078660, 0,
  517983049300, 591146415700, 0, 728116696660, 0, 0, 0, 0, 0,
  442939119685, 507111970885, 0, 662265296965, 0, 0, 0, 0, 0,
  0, 0, 489956148310, 0, 662249636950, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 662265287815, 728069706535, 0, 0,
  0, 0, 0, 0, 0, 0, 662249629000, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700389414025,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9572992353, 0, 18630613553, 23211909921, 27188110113, 31764027953, 0,
  40874963505, 45504358177, 0, 0, 15728924178, 18630613554, 23211909906, 27188110098, 31764027954,
  0, 0, 45504356658, 0, 0, 0, 0, 23104817571, 0,
  0, 0, 40874963475, 45504356643, 0, 0, 0, 0, 23104563588,
  27683694980, 32373937748, 36946712148, 40921929300, 45507286612, 0, 0, 0, 0,
  0, 26075633733, 30622259269, 36946650981, 41390602309, 43790006341, 0, 0, 0,
  0, 0, 0, 30663083094, 0, 41391981654, 43774346326, 0, 0,
  0, 0, 0, 0, 0, 0, 40874939175, 45504356647, 0,
  0, 0, 0, 0, 0, 0, 0, 41391580488, 43774338376,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789997193, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 1916442693, 0, 2586998853, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2554683687
]⟩

private def group55_seed8 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901575816711, group55_pathWords8, 3, [4, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group55_pathWords8.checked 17901575816711 = true from checked_of_cells (cells := group55_pathCells8) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group55_pathCells9 : List (Option (WordWitness 10)) := [
  none, some w1489, some w1, some w3, some w3701, some w182, some w132, none, none, some w11, none, none,
  none, some w2, none, none, some w131, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, some w97, none, none, none, none, none, none, none, some w4, some w2455, none,
  some w2226, none, none, none, none, none, none, none, some w5, none, some w1513, none,
  none, none, none, none, none, none, none, some w6, some w2464, none, none, none,
  none, none, none, none, none, none, some w1494, none, none, none, none, none,
  none, none, none, none, none, some w1562, none, none, none, none, none, none,
  none, none, none, none, none, some w2966, some w3386, some w1310, some w14, some w245, some w8504, none,
  some w79, some w41, none, none, some w17, some w51, some w15, some w258, some w708, none, none, none,
  none, none, none, some w1967, some w3057, some w277, some w15064, none, some w16, some w3298, none, none,
  none, none, some w73, some w22, some w582, some w266, some w343, none, none, none, none, none,
  none, some w87, some w21, some w284, some w2080, some w4820, none, none, none, none, none, none,
  some w96, some w23, some w5571, some w3547, none, none, none, none, none, none, none, some w115,
  some w35, some w7970, none, none, none, none, none, none, none, none, some w3165, some w1794,
  none, none, none, none, none, none, none, none, none, some w3171, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w17342, some w1139, none, none, none, none, none,
  none, none, none, none, some w2326
]
private def group55_pathWords9 : PathTable 10 := ⟨#[
  0, 169202981425, 251665994785, 298089816865, 371284548145, 434906896945, 508224447265, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 591146415700, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 507363629125, 0, 662249568325, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249636950, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249559175, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249629000, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700389414025,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10289191473, 15728924193, 17825307185, 23211909921, 27188110113, 31713696305, 0,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27188110098, 31764027954,
  0, 0, 0, 0, 0, 0, 18625300899, 23205284259, 27181681059,
  30707845539, 0, 40926265875, 45504356883, 0, 0, 0, 0, 23211909924,
  27793174820, 32373941844, 36946650708, 41390601812, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650981, 41390602309, 43774277701, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41391981654, 43774346326, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774268551, 0,
  0, 0, 0, 0, 0, 0, 0, 41390597448, 43774338376,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774268553, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1648007237, 2023371333, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023371046
]⟩

private def group55_seed9 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901575817751, group55_pathWords9, 3, [4, 5, 6]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group55_pathWords9.checked 17901575817751 = true from checked_of_cells (cells := group55_pathCells9) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group55_pathCells10 : List (Option (WordWitness 10)) := [
  none, some w1489, some w3300, some w3, some w19396, none, some w132, some w499, some w19815, some w4440, none, none,
  some w26, some w2, none, some w636, some w131, some w549, none, some w50, none, none, none, none,
  some w5056, some w458, none, none, none, some w3330, none, none, none, none, some w27, none,
  none, some w97, none, some w790, none, none, none, none, none, some w31, some w30817, some w2264,
  some w650, some w374, none, none, none, none, none, none, some w34, none, some w1513, some w506,
  none, none, none, none, none, none, none, some w2094, none, some w19970, none, none,
  none, none, none, none, none, none, some w1494, none, none, none, none, none,
  none, none, none, none, none, some w1562, none, none, none, none, none, none,
  none, none, none, none, none, some w25841, some w130, some w18149, some w14, some w245, some w1344, none,
  some w6145, some w1750, none, none, some w6093, some w51, some w15, some w258, some w7337, some w607, some w9359, some w1749,
  none, none, none, none, some w767, some w7324, none, none, some w5025, some w93, none, none,
  none, none, some w201, some w82, none, some w3163, some w1403, some w546, none, none, none, none,
  none, some w239, some w86, some w284, some w564, some w929, none, none, none, none, none, none,
  some w27057, some w90, some w774, some w943, none, none, none, none, none, none, none, some w268,
  some w18861, some w19291, none, none, none, none, none, none, none, none, some w28784, some w1794,
  none, none, none, none, none, none, none, none, none, some w29332, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w23798, none, none, none, some w9162, none, none,
  none, none, none, none, none, none, none, some w2329
]
private def group55_pathWords10 : PathTable 10 := ⟨#[
  0, 169202981425, 251662788385, 298089816865, 363086440225, 0, 508224447265, 591147787585, 662336472865,
  728069730865, 0, 0, 251665994770, 298089816850, 0, 434886056050, 508224447250, 591146538610,
  0, 728121033010, 0, 0, 0, 0, 371281136035, 434884807075, 0,
  0, 0, 728069730835, 0, 0, 0, 0, 371390558740, 0,
  0, 591146415700, 0, 728116573780, 0, 0, 0, 0, 0,
  444690800965, 489970836325, 591151964485, 662265169765, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662249636950, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591151841575, 0, 728069714215, 0, 0,
  0, 0, 0, 0, 0, 0, 662249629000, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700389414025,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10573486145, 15729124673, 19489056545, 23211909921, 27188110113, 31764027953, 0,
  40874963505, 45504357153, 0, 0, 15728924274, 18630613554, 23211909906, 27188110098, 31736824850,
  36946990098, 41396175890, 45504357138, 0, 0, 0, 0, 22567946659, 27683752355,
  0, 0, 40874963475, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 0, 36946997780, 40921806420, 45507555860, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36946650981, 40926126405, 45507293509, 0, 0, 0,
  0, 0, 0, 30623177270, 36946711638, 40921928790, 45507286102, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 40874946855, 45504357159, 0,
  0, 0, 0, 0, 0, 0, 0, 41396150600, 43774338376,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43863118985, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1662154821, 0, 0, 0, 2741444933, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844205366
]⟩

private def group55_seed10 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901575819791, group55_pathWords10, 3, [4, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 39
  validPaths := (show group55_pathWords10.checked 17901575819791 = true from checked_of_cells (cells := group55_pathCells10) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group55_pathCells11 : List (Option (WordWitness 10)) := [
  none, some w1489, some w1, some w3, some w19396, some w182, some w132, none, some w19815, some w11, none, none,
  none, some w2, none, none, some w131, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w97, none, some w790, none, none, none, none, none, some w4, none, none,
  some w196, some w18, none, none, none, none, none, none, some w5, none, some w1513, none,
  none, none, none, none, none, none, none, some w6, none, some w19970, none, none,
  none, none, none, none, none, none, some w1494, none, none, none, none, none,
  none, none, none, none, none, some w1562, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w18149, some w14, some w245, some w4150, some w188,
  some w4615, some w1750, none, none, some w17, some w51, some w15, some w258, some w708, none, some w28779, some w1749,
  none, none, none, none, some w3057, some w277, none, none, some w16, some w92, none, none,
  none, none, some w73, some w22, none, some w407, some w1403, some w165, none, none, none, none,
  none, some w87, some w21, some w1553, some w160, some w475, none, none, none, none, none, none,
  some w96, some w23, some w5571, some w3547, none, none, none, none, none, none, none, some w1355,
  some w18861, some w19291, none, none, none, none, none, none, none, none, some w2395, some w1794,
  none, none, none, none, none, none, none, none, none, some w2027, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w3952, none, none, none, some w4544, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w4121, some w11179, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w25185
]
private def group55_pathWords11 : PathTable 10 := ⟨#[
  0, 169202981425, 251665994785, 298089816865, 363086440225, 434906896945, 508224447265, 0, 662336472865,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 0, 728116573780, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249636950, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728069714215, 0, 0,
  0, 0, 0, 0, 0, 0, 662249629000, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700389414025,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 19489056545, 23211909921, 27188110113, 31736824865, 36946990113,
  41396175905, 45504357153, 0, 0, 15729124674, 18630613554, 23211909906, 27188110098, 31764027954,
  0, 41396029554, 45504357138, 0, 0, 0, 0, 23205284259, 27181681059,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36946736724, 40921806420, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946997829, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41391981654, 43774346326, 0, 0,
  0, 0, 0, 0, 0, 36946990119, 40874946855, 45504357159, 0,
  0, 0, 0, 0, 0, 0, 0, 41391973704, 43774338376,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43796288649, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1418158881, 0, 0,
  0, 2554684193, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2557882949, 2735896645, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2741445769
]⟩

private def group55_seed11 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901575819799, group55_pathWords11, 3, [0, 4, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 34
  validPaths := (show group55_pathWords11.checked 17901575819799 = true from checked_of_cells (cells := group55_pathCells11) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group55_pathCells12 : List (Option (WordWitness 10)) := [
  none, some w1489, some w3300, some w3, some w137, none, some w132, some w499, none, some w4440, none, none,
  some w26, some w2, some w136, some w636, some w131, some w549, none, some w50, none, none, none, none,
  some w5056, some w458, none, none, none, some w3330, none, none, none, none, some w27, none,
  none, some w97, none, none, none, none, none, none, none, some w31, some w833, some w1176,
  some w10449, some w7513, none, none, none, none, none, none, some w34, none, some w1513, some w506,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w1494, none, none, none, none, none,
  none, none, none, none, none, some w1562, none, none, none, none, none, none,
  none, none, none, none, none, some w12761, some w26098, some w340, some w2440, some w245, some w2670, some w9317,
  some w6145, some w4830, none, none, some w1478, some w359, some w2536, some w258, some w2669, some w10235, some w124, some w88,
  none, none, none, none, some w767, some w7324, none, none, some w5025, some w29980, none, none,
  none, none, some w201, some w82, none, some w407, some w343, none, none, none, none, none,
  none, some w239, some w86, some w2677, some w2545, some w929, none, none, none, none, none, none,
  some w1420, some w90, some w11512, some w5051, none, none, none, none, none, none, none, some w1645,
  some w113, none, none, none, none, none, none, none, none, none, some w2395, some w1794,
  none, none, none, none, none, none, none, none, none, some w2027, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w2065, none,
  none, some w894, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1686
]
private def group55_pathWords12 : PathTable 10 := ⟨#[
  0, 169202981425, 251662788385, 298089816865, 362514326305, 0, 508224447265, 591147787585, 0,
  728069730865, 0, 0, 251665994770, 298089816850, 362514326290, 434886056050, 508224447250, 591146538610,
  0, 728121033010, 0, 0, 0, 0, 371281136035, 434884807075, 0,
  0, 0, 728069730835, 0, 0, 0, 0, 371390558740, 0,
  0, 591146415700, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 517983048805, 591146415685, 662249636965, 728116696165, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662249636950, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249629000, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700389414025,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10574404145, 15728928545, 18916942625, 23161578273, 27188110113, 31751512865, 36946736705,
  40874963505, 45504358177, 0, 0, 15729124370, 18916942610, 23161578258, 27188110098, 31751512850,
  36946658930, 40926265650, 45507564562, 0, 0, 0, 0, 22567946659, 27683752355,
  0, 0, 40874963475, 45504426515, 0, 0, 0, 0, 23211909908,
  27793175060, 0, 36946736724, 41390601812, 0, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36946736709, 41390601797, 45507293509, 0, 0, 0,
  0, 0, 0, 32373940550, 36946711638, 41390602310, 45507293510, 0, 0,
  0, 0, 0, 0, 0, 36946711655, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391973704, 43774338376,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43796288649, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1418306322, 0,
  0, 2271559986, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309169477
]⟩

private def group55_seed12 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901575823887, group55_pathWords12, 3, [1, 4, 7]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group55_pathWords12.checked 17901575823887 = true from checked_of_cells (cells := group55_pathCells12) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group55_pathCells13 : List (Option (WordWitness 10)) := [
  none, some w1489, some w1, some w3, some w3701, some w182, some w132, some w1125, none, some w11, none, none,
  some w6534, some w2, some w15530, some w19470, some w131, some w745, none, some w7022, none, none, none, none,
  some w13297, some w859, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w311, none, none, none, none, none, none, none, some w4, none, none,
  some w196, some w15773, none, none, none, none, none, none, some w5, some w2263, some w5909, some w789,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w5358, none, none, none, none, none,
  none, none, none, none, none, some w5369, none, none, none, none, none, none,
  none, none, none, none, none, none, some w12776, some w139, some w14, some w245, some w1344, none,
  some w79, some w41, none, none, some w17, some w51, some w15, some w258, some w708, none, some w9338, some w9406,
  none, none, none, none, some w3057, some w18309, none, none, some w16, some w11619, none, none,
  none, none, some w73, some w22, none, some w1820, some w928, none, none, none, none, none,
  none, some w87, some w21, some w3669, some w7956, some w1241, none, none, none, none, none, none,
  some w96, some w23, some w1200, some w1390, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w11514, some w5861,
  none, none, none, none, none, none, none, none, none, some w9378, none, none,
  none, none, none, none, none, none, none, none, none, none, some w23468, none,
  none, some w149, none, none, none, some w5225, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w12513, none, none,
  none, some w25701, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w11187
]
private def group55_pathWords13 : PathTable 10 := ⟨#[
  0, 169202981425, 251665994785, 298089816865, 371284548145, 434906896945, 508224447265, 591147587185, 0,
  728121033265, 0, 0, 251662788370, 298089816850, 371266852930, 435009761650, 508224447250, 591146739010,
  0, 728069730610, 0, 0, 0, 0, 371265407395, 434900535715, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591147398740, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 728066365285, 0, 0, 0, 0,
  0, 0, 517982987350, 591146722390, 662265365590, 728115651670, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265357640, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700641072265,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15728924273, 18630613553, 23211909921, 27188110113, 31764027953, 0,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27188110098, 31764027954,
  0, 40874963250, 45504358162, 0, 0, 0, 0, 23205284259, 27668023715,
  0, 0, 40926265875, 45504358163, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36946671188, 41391584852, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946670149, 41391585349, 45507228229, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40920884310, 45507224662, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390925128, 43790067016,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43779511433, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 983057009, 0, 0, 1737073441, 0,
  0, 0, 2737067633, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1699246611, 0, 0, 0, 2844010259, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2736202838
]⟩

private def group55_seed13 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901575848471, group55_pathWords13, 3, [0, 2, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group55_pathWords13.checked 17901575848471 = true from checked_of_cells (cells := group55_pathCells13) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group55_pathCells14 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w2306, some w19485, some w132, some w107, none, some w1516, none, none,
  none, some w2, none, none, some w131, none, none, some w1515, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w3186, none, some w3439, none, none, none, none, none, none, some w4, none, none,
  some w196, some w1937, none, none, none, none, none, none, some w5, none, some w3198, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w139, some w14, some w245, some w27085, some w1586,
  some w2023, some w41, none, none, some w17, some w51, some w15, some w258, some w708, some w246, some w2298, some w5876,
  none, none, none, some w522, none, none, some w7338, none, some w16, some w176, none, none,
  none, none, some w73, some w22, some w352, some w1388, some w8584, some w2993, none, none, none, none,
  none, some w146, some w21, none, some w3408, some w189, none, none, none, none, none, none,
  some w159, some w23, some w28798, some w1003, none, none, none, none, none, none, none, some w200,
  some w35, some w29972, none, none, none, none, none, none, none, none, some w28795, some w37,
  none, none, none, none, none, none, none, none, none, some w29344, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4966, none, none, none, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2144
]
private def group55_pathWords14 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371307676705, 443364689185, 508224447265, 591152960545, 0,
  728069731105, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  0, 728069731090, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  508183161220, 0, 662249498500, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 728066242405, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249490550, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630613553, 23211909921, 27188110113, 31047828769, 36947060001,
  40874963745, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27188110098, 31764027954,
  36947060034, 40874963730, 45504358194, 0, 0, 0, 17807411619, 0, 0,
  31761664419, 0, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32373936724, 36947060004, 41391843204, 45507351124, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 40871475045, 45507351109, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 41397273174, 45507351126, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 45504340279, 0,
  0, 0, 0, 0, 0, 0, 0, 41397146184, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43879048329, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1699246881, 0,
  0, 0, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844209750
]⟩

private def group55_seed14 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901575881367, group55_pathWords14, 3, [0, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group55_pathWords14.checked 17901575881367 = true from checked_of_cells (cells := group55_pathCells14) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group55_pathCells15 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w2306, some w100, some w132, some w107, some w2466, some w1516, none, none,
  none, some w2, none, none, some w131, none, none, some w1515, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w67, none, none, none, none, none, some w4, none, none,
  some w196, some w1937, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, some w1833, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w139, some w14, some w245, some w281, none,
  some w2023, some w141, none, none, some w17, some w51, some w15, some w258, some w708, some w246, some w2298, some w142,
  none, none, none, none, none, none, none, none, some w16, some w92, none, none,
  none, none, some w73, some w22, none, none, some w162, some w365, none, none, none, none,
  none, some w87, some w21, none, some w3408, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w3297, none, none, none, none, none, none, none, some w115,
  some w2984, some w4626, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w1702, none, none, none, some w772, some w3053, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w2068, some w7299, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4128
]
private def group55_pathWords15 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371307676705, 444690813985, 508224447265, 591152960545, 662320940065,
  728069731105, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  0, 728069731090, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 728066242405, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728066241895, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 23211909921, 27188110113, 32373953569, 0,
  40874963745, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27188110098, 31764027954,
  36947060034, 40874963730, 45507564306, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 40871475045, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45504140118, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40871474535, 45504148839, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1418306337, 0, 0,
  0, 2557891361, 2844021537, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2557678149, 2844008757, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2742441097
]⟩

private def group55_seed15 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901575881495, group55_pathWords15, 3, [0, 4, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group55_pathWords15.checked 17901575881495 = true from checked_of_cells (cells := group55_pathCells15) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group55_pathCells16 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, some w30353, none, some w132, none, some w19819, some w1516, none, none,
  some w26, some w2, some w6190, none, some w131, some w473, none, some w1515, none, none, none, none,
  some w609, none, none, none, none, some w56, none, none, none, none, some w27, none,
  some w72, none, none, some w705, none, none, none, none, none, some w31, some w2455, some w3313,
  some w2226, some w800, none, none, none, none, none, none, some w34, none, none, some w457,
  none, none, none, none, none, none, none, some w39, some w2464, some w19968, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w15, none, some w708, none, none, some w88,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w86, none, none, some w739, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w19290, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w2065, none,
  some w17397, none, none, some w1418, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w2204, none, none, some w11195, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w17938
]
private def group55_pathWords16 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 363086444065, 0, 508224447265, 0, 662356383265,
  728069731105, 0, 0, 251665994770, 298089816850, 371307676690, 0, 508224447250, 591152960530,
  0, 728069731090, 0, 0, 0, 0, 361086028195, 0, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517982987860, 0, 0, 728117618260, 0, 0, 0, 0, 0,
  444690800965, 507363629125, 591152947525, 662249568325, 728120832325, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662249559175, 728069710135, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 23211909906, 0, 31764027954,
  0, 0, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 32373940549, 0, 0, 45507354949, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 45504356919, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1418306322, 0,
  1940489234, 0, 0, 2742440978, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2023371077, 0, 0, 2742427973, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2844004919
]⟩

private def group55_seed16 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901575883279, group55_pathWords16, 2, [1, 4, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group55_pathWords16.checked 17901575883279 = true from checked_of_cells (cells := group55_pathCells16) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group55_pathCells17 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w2306, none, some w132, some w107, some w19819, some w1516, none, none,
  none, some w2, none, none, some w131, none, none, some w1515, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, none, none, some w705, none, none, none, none, none, some w4, some w2455, none,
  some w2226, some w1937, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, some w2464, some w19968, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w14, none, some w8504, none,
  some w2023, some w41, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w21, none, some w5850, some w189, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w28495, some w19290, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w3171, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w1702, none, some w14567, none, some w193, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1139, none, some w2068, some w1539, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w24675, some w10094, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w25197
]
private def group55_pathWords17 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371307676705, 0, 508224447265, 591152960545, 662356383265,
  728069731105, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  0, 728069731090, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 0, 728117618260, 0, 0, 0, 0, 0,
  444690797125, 507363629125, 0, 662249568325, 728066242405, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249559175, 728069710135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 23211909921, 0, 31713696305, 0,
  40874963745, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 32373936709, 0, 41391913029, 45507351109, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 40874942775, 45504356919, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774268553, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1418306337, 0, 1940489249,
  0, 2557891617, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2023371333, 0, 2557678149, 2844209733, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2554683959, 2844008759,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2742428809
]⟩

private def group55_seed17 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901575883287, group55_pathWords17, 2, [0, 4, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group55_pathWords17.checked 17901575883287 = true from checked_of_cells (cells := group55_pathCells17) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group55_pathCells18 : List (Option (WordWitness 10)) := [
  none, some w1489, some w3300, some w3, some w6537, some w11667, some w132, some w499, none, some w1516, none, none,
  some w26, some w2, some w6190, some w636, some w131, some w473, none, some w1515, none, none, none, none,
  some w5056, some w458, none, none, none, some w3330, none, none, none, none, some w27, none,
  none, some w97, none, none, none, none, none, none, none, some w31, none, none,
  some w650, some w6231, none, none, none, none, none, none, some w34, some w2698, some w1513, some w457,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w1494, none, none, none, none, none,
  none, none, none, none, none, some w1562, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w14, some w245, some w1344, some w1902,
  some w2023, some w4830, none, none, some w6093, some w51, some w15, some w258, some w708, none, some w2298, some w88,
  none, none, none, none, some w767, some w7324, none, none, some w5025, some w93, none, none,
  none, none, some w201, some w82, none, some w407, some w343, none, none, none, none, none,
  none, some w239, some w86, some w4166, some w2080, some w739, none, none, none, none, none, none,
  some w232, some w90, some w761, some w943, none, none, none, none, none, none, none, some w268,
  some w113, none, none, none, none, none, none, none, none, none, some w2395, some w1794,
  none, none, none, none, none, none, none, none, none, some w2027, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w6048, none, none, some w5780, none, none, none,
  none, none, none, none, none, none, some w1165
]
private def group55_pathWords18 : PathTable 10 := ⟨#[
  0, 169202981425, 251662788385, 298089816865, 371283630145, 435009763105, 508224447265, 591147787585, 0,
  728069731105, 0, 0, 251665994770, 298089816850, 371307676690, 434886056050, 508224447250, 591152960530,
  0, 728069731090, 0, 0, 0, 0, 371281136035, 434884807075, 0,
  0, 0, 728069730835, 0, 0, 0, 0, 371390558740, 0,
  0, 591146415700, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 662265169765, 728065320805, 0, 0, 0, 0,
  0, 0, 517983048790, 591152682070, 662249636950, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249629000, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700389414025,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211909921, 27188110113, 31764027953, 36947060033,
  40874963745, 45504358177, 0, 0, 15728924274, 18630613554, 23211909906, 27188110098, 31764027954,
  0, 40874963730, 45507564562, 0, 0, 0, 0, 22567946659, 27683752355,
  0, 0, 40874963475, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 0, 36946736724, 41390601812, 0, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36947042629, 41390602309, 45507354949, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 40922911830, 45507286102, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391973704, 43774338376,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43796288649, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1731893317, 0, 0, 2557681989, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2586973270
]⟩

private def group55_seed18 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901575946767, group55_pathWords18, 3, [4, 5, 8]⟩
  ears := ⟨#[

]⟩
  edges := 32
  validPaths := (show group55_pathWords18.checked 17901575946767 = true from checked_of_cells (cells := group55_pathCells18) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group55_pathCells19 : List (Option (WordWitness 10)) := [
  none, some w1489, some w1, some w3, some w2306, some w11667, some w132, some w107, none, some w1516, none, none,
  none, some w2, none, none, some w131, none, none, some w1515, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w97, none, none, none, none, none, none, none, some w4, none, none,
  some w196, some w1937, none, none, none, none, none, none, some w5, none, some w1513, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w1494, none, none, none, none, none,
  none, none, none, none, none, some w1562, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w139, some w14, some w245, some w1344, none,
  some w2023, some w41, none, none, some w17, some w51, some w15, some w258, some w708, some w246, some w2298, some w5876,
  none, none, none, none, some w3057, some w277, none, none, some w16, some w92, none, none,
  none, none, some w73, some w22, none, some w407, some w343, none, none, none, none, none,
  none, some w87, some w21, some w284, some w2080, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w523, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w2395, some w1794,
  none, none, none, none, none, none, none, none, none, some w2027, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w6048, none, none, some w2068, some w1539, none, none,
  none, none, none, none, none, none, some w612, some w2206, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4128
]
private def group55_pathWords19 : PathTable 10 := ⟨#[
  0, 169202981425, 251665994785, 298089816865, 371307676705, 435009763105, 508224447265, 591152960545, 0,
  728069731105, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  0, 728069731090, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 728066242405, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249636950, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249629000, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700389414025,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 23211909921, 27188110113, 31764027953, 0,
  40874963745, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27188110098, 31764027954,
  36947060034, 40874963730, 45504358194, 0, 0, 0, 0, 23205284259, 27181681059,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36946736724, 41390601812, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650981, 41390602309, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391973704, 43774338376,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43796288649, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1731893317, 0, 0, 2557678149, 2844209733, 0, 0,
  0, 0, 0, 0, 0, 0, 2586911830, 2844206166, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2742441097
]⟩

private def group55_seed19 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901575946775, group55_pathWords19, 3, [4, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group55_pathWords19.checked 17901575946775 = true from checked_of_cells (cells := group55_pathCells19) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group55_pathCells20 : List (Option (WordWitness 10)) := [
  none, some w30087, some w30174, some w3, some w1301, some w84, some w132, none, none, some w32958, none, none,
  none, some w2, some w1300, some w83, some w131, none, none, none, none, none, none, none,
  none, none, none, none, none, some w32957, none, none, none, none, none, some w109,
  some w3186, some w4032, some w3439, none, none, none, none, none, none, some w30665, none, none,
  none, none, none, none, none, none, none, none, some w30849, some w4201, some w3198, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w32052, none, none, none, none, none,
  none, none, none, none, none, some w32441, none, none, none, none, none, none,
  none, none, none, none, none, some w5231, none, some w139, none, some w245, some w1344, none,
  none, none, none, none, none, some w51, none, some w258, some w708, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w9240, some w352, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w159, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w14451, none, some w2110,
  none, some w149, some w8400, none, none, none, none, none, none, some w3375, none, some w312,
  some w8399, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w17348, some w12555, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1865
]
private def group55_pathWords20 : PathTable 10 := ⟨#[
  0, 160646601265, 251662918945, 298089816865, 371322364705, 434991899425, 508224447265, 0, 0,
  728071819825, 0, 0, 0, 298089816850, 371322364690, 434991899410, 508224447250, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728071819795, 0, 0, 0, 0, 0, 444690797140,
  508183161220, 591146407540, 662249498500, 0, 0, 0, 0, 0, 0,
  443599696165, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 500525371990, 591146407030, 662249490550, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249498440, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700387325065,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10007124529, 0, 18630613553, 0, 27188110113, 31764027953, 0,
  0, 0, 0, 0, 0, 18630613554, 0, 27188110098, 31764027954,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  27793175124, 32373936724, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 625515057, 0, 1200202529, 0, 1737073441, 1955177249,
  0, 0, 0, 0, 0, 0, 1200202514, 0, 1737073426,
  1955177234, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1696835972, 2023371348, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023371350
]⟩

private def group55_seed20 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901576012423, group55_pathWords20, 2, [0, 1, 3, 5, 6]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group55_pathWords20.checked 17901576012423 = true from checked_of_cells (cells := group55_pathCells20) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group55_pathCells21 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1301, some w84, some w132, some w1189, some w2466, some w13491, none, none,
  none, some w2, some w1300, some w83, some w131, none, none, some w13490, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w67, none, none, none, none, none, some w4, none, some w127,
  some w196, none, none, none, none, none, none, none, some w5, none, none, some w700,
  none, none, none, none, none, none, none, some w6, none, some w1833, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w139, some w202, some w245, some w281, none,
  some w13095, some w1335, none, none, some w17, some w51, some w203, some w258, some w708, some w2340, some w13094, some w1348,
  none, none, none, none, none, none, none, none, some w16, some w92, none, none,
  none, none, some w73, some w22, none, none, some w162, some w365, none, none, none, none,
  none, some w87, some w21, some w1066, some w896, some w1675, none, none, none, none, none, none,
  some w96, some w23, some w1708, some w3297, none, none, none, none, none, none, none, some w115,
  some w2984, some w4626, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w14552,
  some w8399, none, none, some w6879, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w12545, none, none, some w10095, none, none, none, none,
  none, none, none, none, none, some w351
]
private def group55_pathWords21 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371322364705, 434991899425, 508224447265, 591150871585, 662320940065,
  728071820065, 0, 0, 0, 298089816850, 371322364690, 434991899410, 508224447250, 0,
  0, 728071820050, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 662249441125, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728118727510, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728066241895, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 22675039009, 27188110113, 32373953569, 0,
  40877052705, 45507433249, 0, 0, 15729124674, 18630613554, 22675038994, 27188110098, 31764027954,
  36946929474, 40877052690, 45507433234, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946724709, 41390589797, 45507420469, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40923960150, 45504140118, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40871474535, 45504148839, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1736725266,
  1955177234, 0, 0, 2844021522, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2017596246, 0, 0, 2844009302, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2735883623
]⟩

private def group55_seed21 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901576012567, group55_pathWords21, 3, [1, 5, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group55_pathWords21.checked 17901576012567 = true from checked_of_cells (cells := group55_pathCells21) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group55_pathCells22 : List (Option (WordWitness 10)) := [
  none, some w658, some w740, some w3, some w1301, some w84, some w132, none, none, some w4867, none, none,
  none, some w2, some w1300, some w83, some w131, none, none, none, none, none, none, none,
  none, none, none, none, none, some w741, none, none, none, none, some w4189, none,
  some w72, none, none, none, none, none, none, none, none, some w3705, some w2455, some w252,
  some w2226, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w186, some w2464, none, none, none,
  none, none, none, none, none, none, some w429, none, none, none, none, none,
  none, none, none, none, none, some w530, none, none, none, none, none, none,
  none, none, none, none, none, some w2966, none, some w139, some w202, none, some w1344, none,
  none, none, none, none, none, some w51, some w203, none, some w708, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w7313, none, some w582, none, none, none, none, none, none, none,
  none, none, some w27159, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w3051, none, some w2110,
  some w1702, none, some w8400, none, none, none, none, none, none, some w3375, some w2065, none,
  some w8399, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w9979, none, some w17407, none, none, none,
  none, none, none, none, none, none, some w17472
]
private def group55_pathWords22 : PathTable 10 := ⟨#[
  0, 164625947185, 251665864225, 298089816865, 371322364705, 434991899425, 508224447265, 0, 0,
  728118944305, 0, 0, 0, 298089816850, 371322364690, 434991899410, 508224447250, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728118944275, 0, 0, 0, 0, 369924675700, 0,
  517982987860, 0, 0, 0, 0, 0, 0, 0, 0,
  421236672325, 507363629125, 591146411845, 662249568325, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146411335, 662249559175, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249559160, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700388296585,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10289191473, 0, 18630613553, 22675039009, 0, 31764027953, 0,
  0, 0, 0, 0, 0, 18630613554, 22675038994, 0, 31764027954,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23122843764,
  0, 32373941844, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 31712778309, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 645438001, 0, 1200202529, 1418306337, 0, 1955177249,
  0, 0, 0, 0, 0, 0, 1200202514, 1418306322, 0,
  1955177234, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1445177732, 0, 1982048644, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2023371365
]⟩

private def group55_seed22 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901576014343, group55_pathWords22, 2, [0, 1, 3, 4, 6]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group55_pathWords22.checked 17901576014343 = true from checked_of_cells (cells := group55_pathCells22) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group55_pathCells23 : List (Option (WordWitness 10)) := [
  none, some w1489, some w3300, some w3, some w1301, some w84, some w132, some w499, none, some w4440, none, none,
  some w26, some w2, some w1300, some w83, some w131, some w549, none, some w50, none, none, none, none,
  some w5056, some w458, none, none, none, some w3330, none, none, none, none, some w27, none,
  none, some w97, none, none, none, none, none, none, none, some w31, none, some w694,
  some w650, some w6231, none, none, none, none, none, none, some w34, some w905, some w1513, some w506,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w1494, none, none, none, none, none,
  none, none, none, none, none, some w1562, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w202, some w245, some w1344, none,
  some w6145, some w4830, none, none, some w6093, some w51, some w203, some w258, some w708, none, some w124, some w88,
  none, none, none, none, some w767, some w7324, none, none, some w5025, some w93, none, none,
  none, none, some w201, some w82, none, some w407, some w343, none, none, none, none, none,
  none, some w239, some w86, some w1692, some w2080, some w929, none, none, none, none, none, none,
  some w232, some w90, some w774, some w943, none, none, none, none, none, none, none, some w268,
  some w113, none, none, none, none, none, none, none, none, none, some w2395, some w1794,
  none, none, none, none, none, none, none, none, none, some w2027, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w4532, none, none, some w312,
  none, none, none, some w4325, none, none, none, none, none, some w12513, none, none,
  none, some w25709, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w11178
]
private def group55_pathWords23 : PathTable 10 := ⟨#[
  0, 169202981425, 251662788385, 298089816865, 371322364705, 434991899425, 508224447265, 591147787585, 0,
  728069730865, 0, 0, 251665994770, 298089816850, 371322364690, 434991899410, 508224447250, 591146538610,
  0, 728121033010, 0, 0, 0, 0, 371281136035, 434884807075, 0,
  0, 0, 728069730835, 0, 0, 0, 0, 371390558740, 0,
  0, 591146415700, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 591147386725, 662265169765, 728065320805, 0, 0, 0, 0,
  0, 0, 517983048790, 591146415190, 662249636950, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249629000, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700389414025,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 22675039009, 27188110113, 31764027953, 0,
  40874963505, 45504358177, 0, 0, 15728924274, 18630613554, 22675038994, 27188110098, 31764027954,
  0, 40926265650, 45507564562, 0, 0, 0, 0, 22567946659, 27683752355,
  0, 0, 40874963475, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 0, 36946736724, 41390601812, 0, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36946650949, 41390602309, 45507293509, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 40921928790, 45507286102, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391973704, 43774338376,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43796288649, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 983069714, 0, 0, 1737073426,
  0, 0, 0, 2844213554, 0, 0, 0, 0, 0,
  1699246611, 0, 0, 0, 2844029459, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2735895638
]⟩

private def group55_seed23 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901576077839, group55_pathWords23, 3, [1, 2, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group55_pathWords23.checked 17901576077839 = true from checked_of_cells (cells := group55_pathCells23) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group55_pathCells24 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1301, some w84, some w132, some w107, none, some w1516, none, none,
  none, some w2, some w1300, some w83, some w131, none, none, some w1515, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, some w127,
  some w196, some w1937, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w139, some w202, some w245, some w1344, none,
  some w2023, some w41, none, none, some w17, some w51, some w203, some w258, some w708, some w246, some w2298, some w5876,
  none, none, none, none, none, none, none, none, some w16, some w92, none, none,
  none, none, some w73, some w22, none, none, none, none, none, none, none, none,
  none, some w87, some w21, some w1066, some w3408, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w523, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w2065, some w6842,
  none, none, none, some w8459, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w6048, none, none, none, some w1539, none, none,
  none, none, none, none, none, none, none, some w25700
]
private def group55_pathWords24 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371322364705, 434991899425, 508224447265, 591152960545, 0,
  728069731105, 0, 0, 0, 298089816850, 371322364690, 434991899410, 508224447250, 0,
  0, 728069731090, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 662249441125, 728066242405, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 22675039009, 27188110113, 31764027953, 0,
  40874963745, 45507564577, 0, 0, 15729124674, 18630613554, 22675038994, 27188110098, 31764027954,
  36947060034, 40874963730, 45504358194, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946724709, 40871475045, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1418306322, 1699246866,
  0, 0, 0, 2844029714, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1731893317, 0, 0, 0, 2844209733, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844009334
]⟩

private def group55_seed24 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901576143383, group55_pathWords24, 3, [1, 4, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group55_pathWords24.checked 17901576143383 = true from checked_of_cells (cells := group55_pathCells24) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group55_pathCells25 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w1591, some w132, none, none, some w11, none, none,
  none, some w2, none, some w1590, some w131, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  some w3186, none, some w3439, none, none, none, none, none, none, some w4, none, none,
  some w196, none, none, none, none, none, none, none, some w5, some w185, some w1986, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, none, some w274, none, some w245, some w2750, none,
  none, none, none, none, none, some w273, none, some w258, some w3158, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w22, some w352, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w159, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w14451, none, some w14499,
  none, some w149, some w23983, none, none, none, none, none, none, some w2242, none, some w312,
  some w14570, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472, some w515, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1865
]
private def group55_pathWords25 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 443799937825, 508224447265, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 443799937810, 508224447250, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  508183161220, 0, 662249498500, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 662249441110, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 0, 18648507169, 0, 27188110113, 31483077409, 0,
  0, 0, 0, 0, 0, 18648507154, 0, 27188110098, 31483077394,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  27793174820, 32373936724, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 625515057, 0, 1215713841, 0, 1737073441, 1967692337,
  0, 0, 0, 0, 0, 0, 1165531698, 0, 1737073426,
  1967692338, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073444, 2023371044, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023371350
]⟩

private def group55_seed25 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901576274583, group55_pathWords25, 2, [0, 1, 3, 5, 6]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group55_pathWords25.checked 17901576274583 = true from checked_of_cells (cells := group55_pathCells25) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group55_pathCells26 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w1591, some w132, none, some w2466, some w11, none, none,
  none, some w2, none, some w1590, some w131, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, none, none, some w67, none, none, none, none, none, some w4, none, none,
  some w196, none, none, none, none, none, none, none, some w5, some w185, some w1986, some w32944,
  none, none, none, none, none, none, none, some w6, none, some w1833, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w14, some w245, some w2750, none,
  some w28775, some w141, none, none, some w17, some w273, some w15, some w258, some w3158, none, some w6947, some w142,
  none, none, none, none, none, none, none, none, some w16, some w333, none, none,
  none, none, some w432, some w22, none, none, some w162, some w1626, none, none, none, none,
  none, some w87, some w21, none, some w1484, some w734, none, none, none, none, none, none,
  some w96, some w23, some w6156, some w3297, none, none, none, none, none, none, none, some w286,
  some w2984, some w29966, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w11090, none, none, some w772, some w3053, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w14687, some w10095, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4125
]
private def group55_pathWords26 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 443799937825, 508224447265, 0, 662320940065,
  728121033265, 0, 0, 0, 298089816850, 0, 443799937810, 508224447250, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 662249441110, 728066241910, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728066241895, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23211909921, 27188110113, 31483077409, 0,
  41395127329, 45507564321, 0, 0, 15729124674, 18648507154, 23211909906, 27188110098, 31483077394,
  0, 41395058754, 45507564306, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 0, 0, 40926261540, 45507490084, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 41391785829, 43774150501, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41391785814, 45504140118, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 40871474535, 45504140119, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1736725281, 0,
  0, 2557891361, 2844021537, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2554467158, 2844009302, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737067913
]⟩

private def group55_seed26 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901576274711, group55_pathWords26, 3, [0, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group55_pathWords26.checked 17901576274711 = true from checked_of_cells (cells := group55_pathCells26) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group55_pathCells27 : List (Option (WordWitness 10)) := [
  none, some w30093, some w30173, some w3, none, some w1591, some w132, none, none, some w32952, none, none,
  none, some w2, none, some w1590, some w131, none, none, none, none, none, none, none,
  none, none, none, none, none, some w32951, none, none, none, none, some w30462, some w30501,
  some w72, some w5080, some w32054, none, none, none, none, none, none, none, some w2455, none,
  some w2226, none, none, none, none, none, none, none, some w30854, none, none, none,
  none, none, none, none, none, none, none, none, some w2464, none, none, none,
  none, none, none, none, none, none, some w32055, none, none, none, none, none,
  none, none, none, none, none, some w32451, none, none, none, none, none, none,
  none, none, none, none, none, some w2966, none, some w274, none, some w245, some w2750, none,
  none, none, none, none, none, some w273, none, some w258, some w3158, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w26614, some w582, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w27119, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w3051, none, some w23582,
  none, some w149, some w9124, none, none, none, none, none, none, some w2242, none, some w312,
  some w14570, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w23794, some w17407, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2326
]
private def group55_pathWords27 : PathTable 10 := ⟨#[
  0, 165176449585, 251662792225, 298089816865, 0, 443799937825, 508224447265, 0, 0,
  728069792305, 0, 0, 0, 298089816850, 0, 443799937810, 508224447250, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728069792275, 0, 0, 0, 0, 375307610500, 421236672340,
  517982987860, 591146411860, 662249559940, 0, 0, 0, 0, 0, 0,
  0, 507363629125, 0, 662249568325, 0, 0, 0, 0, 0,
  0, 0, 503729238310, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 662249559175, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249567560, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700388430985,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10289191473, 0, 18648507169, 0, 27188110113, 31483077409, 0,
  0, 0, 0, 0, 0, 18648507154, 0, 27188110098, 31483077394,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  26368116564, 32373941844, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 31483077414, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 645438001, 0, 1215652401, 0, 1737073441, 2017813041,
  0, 0, 0, 0, 0, 0, 1165531698, 0, 1737073426,
  1967692338, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1645455748, 1982048644, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023371046
]⟩

private def group55_seed27 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901576276487, group55_pathWords27, 2, [0, 1, 3, 5, 6]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group55_pathWords27.checked 17901576276487 = true from checked_of_cells (cells := group55_pathCells27) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group55_pathCells28 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w30463, some w1591, some w132, some w4650, some w32162, some w32954, none, none,
  none, some w2, none, some w1590, some w131, none, none, some w32953, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, none, none, some w4663, none, none, none, none, none, some w4, none, none,
  some w196, some w18, none, none, none, none, none, none, some w5, some w185, some w1986, some w4442,
  none, none, none, none, none, none, none, some w6, none, some w32945, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w14, some w245, none, none,
  some w28499, some w1750, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w87, none, none, some w160, some w475, none, none, none, none, none, none,
  none, none, some w5565, some w5301, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w3952, some w149, none, none, some w4544, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w23797, none, none, some w4121, some w12726, none, none,
  none, none, none, none, none, none, some w24716, some w14842, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w25187
]
private def group55_pathWords28 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 375334208545, 443799937825, 508224447265, 591151977505, 662336668705,
  728069792545, 0, 0, 0, 298089816850, 0, 443799937810, 508224447250, 0,
  0, 728069792530, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 0, 728120045860, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 662249441110, 728119910710, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728066242135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 23211909921, 27188110113, 0, 0,
  40875025185, 45504357153, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793175109, 0, 0, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 0, 0, 40925143350, 45507494454, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1418158881, 1737073441, 0,
  0, 2554684193, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1662142581, 0, 0, 2557882949, 2844009317, 0, 0,
  0, 0, 0, 0, 0, 0, 2557821494, 2844008758, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2741458057
]⟩

private def group55_seed28 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901576278551, group55_pathWords28, 2, [0, 4, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group55_pathWords28.checked 17901576278551 = true from checked_of_cells (cells := group55_pathCells28) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group55_pathCells29 : List (Option (WordWitness 10)) := [
  none, some w1489, some w3300, some w3, some w6537, some w1591, some w132, some w499, none, some w4440, none, none,
  some w26, some w2, none, some w1590, some w131, some w549, none, some w50, none, none, none, none,
  some w5056, some w30592, none, none, none, some w3330, none, none, none, none, some w27, some w782,
  none, some w97, none, none, none, none, none, none, none, some w31, none, none,
  some w650, some w6231, none, none, none, none, none, none, some w34, some w906, some w1513, some w506,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w1494, none, none, none, none, none,
  none, none, none, none, none, some w1562, none, none, none, none, none, none,
  none, none, none, none, none, some w11245, some w26097, some w274, some w14, some w245, some w2750, some w6932,
  some w6145, some w4830, none, none, some w1477, some w273, some w15, some w258, some w3158, some w5558, some w124, some w88,
  none, none, none, none, some w26530, some w7324, none, none, some w5025, some w29977, none, none,
  none, none, some w1582, some w82, none, some w407, some w343, none, none, none, none, none,
  none, some w239, some w86, some w284, some w2080, some w929, none, none, none, none, none, none,
  some w232, some w90, some w774, some w943, none, none, none, none, none, none, none, some w1552,
  some w113, none, none, none, none, none, none, none, none, none, some w2395, some w1794,
  none, none, none, none, none, none, none, none, none, some w2027, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w312,
  none, some w894, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1866
]
private def group55_pathWords29 : PathTable 10 := ⟨#[
  0, 169202981425, 251662788385, 298089816865, 371283630145, 443799937825, 508224447265, 591147787585, 0,
  728069730865, 0, 0, 251665994770, 298089816850, 0, 443799937810, 508224447250, 591146538610,
  0, 728121033010, 0, 0, 0, 0, 371281136035, 435705645475, 0,
  0, 0, 728069730835, 0, 0, 0, 0, 371390558740, 435815068180,
  0, 591146415700, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 662265169765, 728065320805, 0, 0, 0, 0,
  0, 0, 517983048790, 591147386230, 662249636950, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249629000, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700389414025,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10557626929, 15728924449, 18648507169, 23211909921, 27188110113, 31483077409, 36946736449,
  40874963505, 45504358177, 0, 0, 15729120274, 18648507154, 23211909906, 27188110098, 31483077394,
  36946658674, 40926265650, 45507564562, 0, 0, 0, 0, 23388785059, 27683752355,
  0, 0, 40874963475, 45504360979, 0, 0, 0, 0, 23498207764,
  27793175060, 0, 36946736724, 41390601812, 0, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36946650981, 41390602309, 45507293509, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 40921928790, 45507286102, 0, 0,
  0, 0, 0, 0, 0, 36946711639, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391973704, 43774338376,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43796288649, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1737073426,
  0, 2271559986, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2267223126
]⟩

private def group55_seed29 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901576339983, group55_pathWords29, 3, [1, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group55_pathWords29.checked 17901576339983 = true from checked_of_cells (cells := group55_pathCells29) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group55_pathCells30 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w2306, some w1591, some w132, some w107, none, some w1516, none, none,
  none, some w2, none, some w1590, some w131, none, none, some w1515, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, none, none, none, none, none, none, none, none, some w4, none, none,
  some w196, some w1937, none, none, none, none, none, none, some w5, some w185, some w1986, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w14, some w245, some w2750, some w2212,
  some w2023, some w10360, none, none, some w17, some w273, some w15, some w258, some w3158, some w246, some w2298, some w11620,
  none, none, none, none, none, none, none, none, some w16, some w333, none, none,
  none, none, some w432, some w22, none, none, none, none, none, none, none, none,
  none, some w87, some w21, none, some w3408, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w523, none, none, none, none, none, none, none, some w286,
  some w35, none, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w1702, some w4966, none, none, none, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w6048, none, none, none, some w1539, none, none,
  none, none, none, none, none, none, none, some w12660
]
private def group55_pathWords30 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371307676705, 443799937825, 508224447265, 591152960545, 0,
  728069731105, 0, 0, 0, 298089816850, 0, 443799937810, 508224447250, 0,
  0, 728069731090, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 728066242405, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 662249441110, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23211909921, 27188110113, 31483077409, 36947055649,
  40874963745, 45504361249, 0, 0, 15729124674, 18648507154, 23211909906, 27188110098, 31483077394,
  36947060034, 40874963730, 45504361234, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 40871475045, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1418306337, 1699246881, 0,
  0, 0, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1731893317, 0, 0, 0, 2844209733, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2737080150
]⟩

private def group55_seed30 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901576405527, group55_pathWords30, 3, [0, 4, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group55_pathWords30.checked 17901576405527 = true from checked_of_cells (cells := group55_pathCells30) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group55_pathCells31 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, none, some w132, none, some w443, some w11, none, none,
  some w26, some w2, some w285, none, some w131, none, some w527, some w50, none, none, none, none,
  none, none, some w417, none, none, some w0, none, none, none, none, some w27, none,
  none, none, some w62, none, none, none, none, none, none, some w31, none, none,
  some w4205, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w1163, some w604, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w14, some w245, some w1344, none,
  some w79, some w41, none, none, some w17, some w51, some w15, some w258, some w708, none, some w124, some w88,
  none, none, none, none, none, some w755, some w248, none, some w16, some w93, none, none,
  none, none, some w201, some w82, none, none, some w584, some w326, none, none, none, none,
  none, some w239, some w86, none, some w282, some w8597, none, none, none, none, none, none,
  some w232, some w90, some w1623, some w1055, none, none, none, none, none, none, none, some w268,
  some w113, some w1144, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w5490, none, some w398, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2112
]
private def group55_pathWords31 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 0, 508224447265, 0, 662272697665,
  728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 0, 508224447250, 0,
  662251595650, 728121033010, 0, 0, 0, 0, 0, 0, 508216641955,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 662251407205, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662249686375, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211909921, 27188110113, 31764027953, 0,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27188110098, 31764027954,
  0, 40926265650, 45507564562, 0, 0, 0, 0, 0, 27180304803,
  31763630499, 0, 40926265875, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 0, 0, 41392043604, 43774408276, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 0, 41390606181, 43776116581, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 41390605398, 45502108758, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 45501990247, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2023371074, 0, 2557891602, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2552317287
]⟩

private def group55_seed31 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901579944479, group55_pathWords31, 3, [1, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group55_pathWords31.checked 17901579944479 = true from checked_of_cells (cells := group55_pathCells31) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group55_pathCells32 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, some w132, none, some w485, some w13, none, none,
  some w26, some w2, some w824, none, some w131, none, some w527, some w12, none, none, none, none,
  none, none, some w417, none, none, some w56, none, none, none, none, some w27, none,
  none, none, some w62, none, none, none, none, none, none, some w31, none, none,
  some w5086, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w1163, some w604, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w14, some w245, some w1344, none,
  some w80, some w2764, none, none, none, some w51, some w15, some w258, some w708, none, some w85, some w88,
  none, none, none, none, none, some w755, none, none, some w123, some w93, none, none,
  none, none, some w201, some w82, none, none, some w584, some w326, none, none, none, none,
  none, some w239, some w86, none, some w282, some w8609, none, none, none, none, none, none,
  some w232, some w90, some w1623, some w1055, none, none, none, none, none, none, none, some w268,
  some w113, some w1144, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w6399, none, some w398, some w10067, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2112, some w936, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1549
]
private def group55_pathWords32 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 508224447265, 0, 662303045665,
  728121033505, 0, 0, 251665994770, 298089816850, 371390559250, 0, 508224447250, 0,
  662251595650, 728121033490, 0, 0, 0, 0, 0, 0, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 662298593125, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662249686375, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211909921, 27188110113, 31764027953, 0,
  40926266145, 43827755041, 0, 0, 0, 18630613554, 23211909906, 27188110098, 31764027954,
  0, 40926266130, 45507564562, 0, 0, 0, 0, 0, 27180304803,
  0, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 0, 0, 41392043604, 43774408276, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 0, 41390606181, 43823302501, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 41390605398, 45502108758, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 45501990247, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2023371794, 0, 2557891602, 2739234690, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2552317287, 2736866663,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2739234697
]⟩

private def group55_seed32 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901579944495, group55_pathWords32, 3, [1, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group55_pathWords32.checked 17901579944495 = true from checked_of_cells (cells := group55_pathCells32) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group55_pathCells33 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, none, some w132, none, some w485, some w13, none, none,
  none, some w2, none, none, some w131, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, some w62, none, none, none, none, none, none, some w4, none, none,
  some w196, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w1163, some w325, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w139, some w14, some w245, some w1344, none,
  some w80, some w41, none, none, some w17, some w51, some w15, some w258, some w708, none, some w85, some w204,
  none, none, none, none, none, none, some w248, none, some w16, some w92, none, none,
  none, none, some w73, some w22, none, none, some w584, some w326, none, none, none, none,
  none, some w87, some w21, none, some w282, some w734, none, none, none, none, none, none,
  some w96, some w23, some w1623, some w1356, none, none, none, none, none, none, none, some w115,
  some w35, some w2028, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1307, some w351, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1549
]
private def group55_pathWords33 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 0, 508224447265, 0, 662303045665,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249686375, 728031774055, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 23211909921, 27188110113, 31764027953, 0,
  40926266145, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27188110098, 31764027954,
  0, 40926266130, 45507564594, 0, 0, 0, 0, 0, 0,
  31763630499, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 41392043604, 43774408276, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 41390606181, 43774150501, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390605398, 45501985878, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 45502121319, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586985831, 2735883623,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2739234697
]⟩

private def group55_seed33 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901579944503, group55_pathWords33, 3, [6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 14
  validPaths := (show group55_pathWords33.checked 17901579944503 = true from checked_of_cells (cells := group55_pathCells33) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group55_pathCells34 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, some w132, none, some w443, none, none, none,
  some w26, some w2, none, none, some w131, none, some w527, some w50, none, none, none, none,
  none, none, some w417, none, none, some w56, none, none, none, none, some w27, some w344,
  some w10408, none, some w3006, none, none, none, none, none, none, some w31, none, none,
  some w650, none, none, none, none, none, none, none, some w34, none, some w8728, none,
  none, none, none, none, none, none, none, some w39, some w32121, some w604, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w971, some w130, some w139, some w14, some w245, some w1344, none,
  some w8586, some w1204, none, none, some w436, some w51, some w15, some w258, some w708, none, some w124, some w88,
  none, none, none, some w4985, none, some w755, some w2255, none, some w123, some w93, none, none,
  none, none, some w201, some w82, some w895, none, some w584, some w4822, none, none, none, none,
  none, some w400, some w86, none, some w282, some w1542, none, none, none, none, none, none,
  some w479, some w90, some w28746, some w1055, none, none, none, none, none, none, none, some w662,
  some w113, some w2605, none, none, none, none, none, none, none, none, some w711, some w114,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w6071, some w9183, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w12656
]
private def group55_pathWords34 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 508224447265, 0, 662272697665,
  0, 0, 0, 251665994770, 298089816850, 0, 0, 508224447250, 0,
  662251595650, 728121033010, 0, 0, 0, 0, 0, 0, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690800980,
  508167432580, 0, 662272697620, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 662265169765, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662265219190, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662272480615, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004881, 15729124673, 18630613553, 23211909921, 27188110113, 31764027953, 0,
  41392043601, 43797407041, 0, 0, 15729124626, 18630613554, 23211909906, 27188110098, 31764027954,
  0, 40926265650, 45507564562, 0, 0, 0, 17538976163, 0, 27180304803,
  31760484771, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 32373940564, 0, 41392043604, 43797406996, 0, 0, 0, 0,
  0, 27793175061, 32373940549, 0, 41390606181, 43789879141, 0, 0, 0,
  0, 0, 0, 32373940566, 36946711638, 41392030038, 45502108758, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 41391572327, 45502109031, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586973543, 2843874663,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736870537
]⟩

private def group55_seed34 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901579944527, group55_pathWords34, 3, [6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 32
  validPaths := (show group55_pathWords34.checked 17901579944527 = true from checked_of_cells (cells := group55_pathCells34) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group55_pathCells35 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w132, none, none, some w11, none, none,
  none, some w2, none, none, some w131, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w3186, none, some w62, none, none, none, none, none, none, some w4, none, none,
  some w196, none, none, none, none, none, none, none, some w5, none, some w3198, none,
  none, none, none, none, none, none, none, some w6, some w1163, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w139, some w14, some w245, some w2598, none,
  some w79, some w41, none, none, some w17, some w51, some w15, some w258, some w708, none, none, none,
  none, none, none, some w522, none, none, some w248, none, some w16, some w176, none, none,
  none, none, some w73, some w22, some w352, none, some w584, some w326, none, none, none, none,
  none, some w146, some w21, none, some w282, some w734, none, none, none, none, none, none,
  some w159, some w23, some w1623, some w8596, none, none, none, none, none, none, none, some w200,
  some w35, some w4379, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1865, none, some w612, none, none, none, none, none,
  none, none, none, none, some w3263
]
private def group55_pathWords35 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 508224447265, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  508183161220, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249490550, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249686375, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630613553, 23211909921, 27188110113, 31761930801, 0,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27188110098, 31764027954,
  0, 0, 0, 0, 0, 0, 17807411619, 0, 0,
  31763630499, 0, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32373936724, 0, 41392043604, 43774408276, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 41390606181, 43774150501, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 41390605398, 43774199926, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 43774395751, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023371350, 0, 2586911830, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586912103
]⟩

private def group55_seed35 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901579944599, group55_pathWords35, 3, [5, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group55_pathWords35.checked 17901579944599 = true from checked_of_cells (cells := group55_pathCells35) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group55_pathCells36 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, some w132, none, some w443, none, none, none,
  some w26, some w2, none, some w477, some w131, none, some w7010, some w50, none, none, none, none,
  none, none, some w417, none, none, some w56, none, none, none, none, some w27, none,
  some w3708, none, some w3724, some w397, none, none, none, none, none, some w31, none, none,
  some w650, none, none, none, none, none, none, none, some w34, none, some w4036, none,
  none, none, none, none, none, none, none, some w39, some w1163, some w11780, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w14, some w245, some w4341, none,
  some w1905, some w141, none, none, none, some w51, some w15, some w258, some w851, none, some w124, some w142,
  none, none, none, none, none, some w755, none, none, some w123, some w93, none, none,
  none, none, some w201, some w82, none, none, some w684, some w4824, none, none, none, none,
  none, some w239, some w86, none, some w282, some w1542, none, none, none, none, none, none,
  some w232, some w90, some w1623, some w13249, none, none, none, none, none, none, none, some w268,
  some w11474, some w1389, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w24014, none, some w1615, some w6879, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w5496, some w7297, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4127
]
private def group55_pathWords36 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 508224447265, 0, 662272697665,
  0, 0, 0, 251665994770, 298089816850, 0, 444690813970, 508224447250, 0,
  662320940050, 728121033010, 0, 0, 0, 0, 0, 0, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  508209758740, 0, 662320939540, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 662265169765, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662318426230, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662249686375, 728065258855, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211909921, 27188110113, 31763109921, 0,
  41395058721, 45507564321, 0, 0, 0, 18630613554, 23211909906, 27188110098, 32373953554,
  0, 40926265650, 45507564306, 0, 0, 0, 0, 0, 27180304803,
  0, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 0, 0, 40926261780, 43845648916, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 0, 41390606181, 43789879141, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 41390605398, 45504078678, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 40870491495, 45501986151, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1985156226, 0, 2557891346, 2844021522, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2552313191, 2843882855,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2740195977
]⟩

private def group55_seed36 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901579944719, group55_pathWords36, 3, [1, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group55_pathWords36.checked 17901579944719 = true from checked_of_cells (cells := group55_pathCells36) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group55_pathCells37 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, some w132, none, some w443, none, none, none,
  some w26, some w2, some w730, none, some w131, none, some w527, some w50, none, none, none, none,
  none, none, some w417, none, none, some w56, none, none, none, none, some w27, none,
  some w401, none, some w62, none, none, none, none, none, none, some w31, some w13335, none,
  some w3005, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w1163, some w604, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w12748, some w130, some w139, some w14, some w245, some w1344, none,
  some w28748, some w1204, none, none, some w10110, some w1540, some w15, some w258, some w15072, none, some w124, some w88,
  none, none, none, some w2534, some w5242, some w755, none, none, some w123, some w93, none, none,
  none, none, some w201, some w82, some w2291, some w1109, some w4816, some w11611, none, none, none, none,
  none, some w239, some w86, none, some w28711, some w5290, none, none, none, none, none, none,
  some w232, some w90, some w1623, some w1055, none, none, none, none, none, none, none, some w268,
  some w28747, some w1144, none, none, none, none, none, none, none, none, some w15331, some w114,
  none, none, none, none, none, none, none, none, none, some w15392, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2112, some w5229, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w25063
]
private def group55_pathWords37 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 508224447265, 0, 662272697665,
  0, 0, 0, 251665994770, 298089816850, 361154255410, 0, 508224447250, 0,
  662251595650, 728121033010, 0, 0, 0, 0, 0, 0, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517983049300, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690800965, 507111970885, 0, 662272696645, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662249686375, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9572992353, 15729124673, 18630613553, 23211909921, 27188110113, 31764027953, 0,
  41392031073, 43797407041, 0, 0, 15728924178, 17556871730, 23211909906, 27188110098, 31696919090,
  0, 40926265650, 45507564562, 0, 0, 0, 18623924643, 22572140963, 27180304803,
  0, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 32373937748, 36946712148, 41392043540, 45502109268, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 0, 41390864453, 43797406021, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 41390605398, 45502108758, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41392030055, 45501990247, 0,
  0, 0, 0, 0, 0, 0, 0, 41391580488, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789997193, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2552317287, 2843881831,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736149641
]⟩

private def group55_seed37 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901579945487, group55_pathWords37, 3, [6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group55_pathWords37.checked 17901579945487 = true from checked_of_cells (cells := group55_pathCells37) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group55_pathCells38 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1629, none, some w132, none, none, some w11, none, none,
  none, some w2, none, none, some w131, none, none, none, none, none, none, none,
  some w1252, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w401, none, some w62, none, none, none, none, none, none, some w4, some w4405, none,
  some w3723, some w1177, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w1163, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w12748, some w6886, some w139, some w14, some w245, some w1344, some w2123,
  some w79, some w41, none, none, some w10110, some w51, some w15, some w258, some w708, some w1693, some w18950, some w15486,
  none, none, none, some w2534, some w18186, none, some w248, none, some w16, some w6967, none, none,
  none, none, some w73, some w22, some w5815, some w1109, some w5569, some w1506, none, none, none, none,
  none, some w87, some w21, none, some w1709, some w1676, none, none, none, none, none, none,
  some w96, some w23, some w1623, none, none, none, none, none, none, none, none, some w115,
  some w35, some w15485, none, none, none, none, none, none, none, none, some w5282, some w37,
  none, none, none, none, none, none, none, none, none, some w4011, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w515, none, some w8428, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w17647
]
private def group55_pathWords38 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361375565665, 0, 508224447265, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  0, 0, 0, 0, 0, 0, 361337686435, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517983049300, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690797125, 507136016965, 0, 662253830725, 728120767045, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249686375, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9572992353, 15728788833, 18630613553, 23211909921, 27188110113, 31764027953, 36946724193,
  40926265905, 45507564577, 0, 0, 15728924178, 18630613554, 23211909906, 27188110098, 31764027954,
  36946666818, 41390864450, 45504356658, 0, 0, 0, 18623924643, 23104620963, 0,
  31763630499, 0, 40926265875, 45502191123, 0, 0, 0, 0, 23211909924,
  27793174820, 31696001060, 36946712148, 41390864420, 45507547940, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 40925999685, 45507547717, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390605398, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 45504147815, 0,
  0, 0, 0, 0, 0, 0, 0, 41390855208, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43778392713, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2023371044, 0, 2557874980, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2554474855
]⟩

private def group55_seed38 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901579945495, group55_pathWords38, 3, [3, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group55_pathWords38.checked 17901579945495 = true from checked_of_cells (cells := group55_pathCells38) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group55_pathCells39 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, some w132, none, some w443, none, none, none,
  some w26, some w2, some w698, none, some w131, none, some w527, some w50, none, none, none, none,
  some w609, none, some w417, none, none, some w56, none, none, none, none, some w27, none,
  some w72, none, some w62, none, none, none, none, none, none, some w31, some w4638, none,
  some w2226, some w800, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w1163, some w604, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w2966, some w3386, some w2803, some w14, some w245, some w1344, some w1067,
  some w11519, some w10359, none, none, none, some w51, some w15, some w258, some w708, some w1273, some w124, some w88,
  none, none, none, some w1173, some w12817, some w755, some w11350, none, some w123, some w3298, none, none,
  none, none, some w6101, some w82, some w5538, some w266, some w584, some w1451, none, none, none, none,
  none, some w6900, some w86, none, some w1288, some w1359, none, none, none, none, none, none,
  some w232, some w90, some w1623, some w1055, none, none, none, none, none, none, none, some w268,
  some w28701, some w9405, none, none, none, none, none, none, none, none, some w5849, some w114,
  none, none, none, none, none, none, none, none, none, some w5287, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w10029, some w12725, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w9157
]
private def group55_pathWords39 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 508224447265, 0, 662272697665,
  0, 0, 0, 251665994770, 298089816850, 361107130210, 0, 508224447250, 0,
  662251595650, 728121033010, 0, 0, 0, 0, 361086028195, 0, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517982987860, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690800965, 507487334725, 0, 662249568325, 728120832325, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662249686375, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10289191473, 15728924193, 18625370673, 23211909921, 27188110113, 31764027953, 36946732353,
  41391913025, 45504356913, 0, 0, 0, 18630613554, 23211909906, 27188110098, 31764027954,
  36946658658, 40926265650, 45507564562, 0, 0, 0, 17488644515, 23120349603, 27180304803,
  31710284195, 0, 40926265635, 45504356883, 0, 0, 0, 0, 23128023828,
  27793175060, 31717958420, 36946650708, 41392043604, 45507552020, 0, 0, 0, 0,
  0, 26450997573, 32373940549, 0, 40926064965, 45507551557, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 41390605398, 45502108758, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41390735975, 45504082535, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724648, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776303753, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2554409575, 2844004967,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737198217
]⟩

private def group55_seed39 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901579946511, group55_pathWords39, 3, [6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group55_pathWords39.checked 17901579946511 = true from checked_of_cells (cells := group55_pathCells39) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group55_pathCells40 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, some w132, none, none, some w11, none, none,
  none, some w2, none, none, some w131, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, none, some w62, none, none, none, none, none, none, some w4, some w2455, none,
  some w2226, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w1163, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w2966, some w3386, some w2803, some w14, some w245, some w8504, none,
  some w79, some w41, none, none, some w17, some w51, some w15, some w258, some w708, none, none, none,
  none, none, none, none, some w319, none, some w248, none, some w16, some w3298, none, none,
  none, none, some w73, some w22, some w582, some w266, some w584, some w326, none, none, none, none,
  none, some w87, some w21, none, some w5850, some w4820, none, none, none, none, none, none,
  some w96, some w23, some w1623, none, none, none, none, none, none, none, none, some w115,
  some w35, some w4379, none, none, none, none, none, none, none, none, some w3165, some w37,
  none, none, none, none, none, none, none, none, none, some w3171, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w9979, none, some w515, none, some w3381, none,
  none, none, none, none, none, none, some w1139, none, some w7808, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1307
]
private def group55_pathWords40 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 508224447265, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690797125, 507363629125, 0, 662249568325, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249686375, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10289191473, 15728924193, 18625370673, 23211909921, 27188110113, 31713696305, 0,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27188110098, 31764027954,
  0, 0, 0, 0, 0, 0, 0, 22588918179, 0,
  31763630499, 0, 40926265875, 45504356883, 0, 0, 0, 0, 23211909924,
  27793174820, 32373941844, 36946650708, 41392043604, 43774408276, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 41391913029, 43774277701, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390605398, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774395751, 0,
  0, 0, 0, 0, 0, 0, 0, 41390597448, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774268553, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1445177732, 0, 2023371044, 0, 2586912340, 0, 0, 0, 0,
  0, 0, 0, 2023371333, 0, 2586912837, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586985831
]⟩

private def group55_seed40 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901579946519, group55_pathWords40, 3, [3, 4, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group55_pathWords40.checked 17901579946519 = true from checked_of_cells (cells := group55_pathCells40) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group55_pathCells41 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, some w132, none, some w443, none, none, none,
  some w26, some w2, none, none, some w131, none, some w527, some w50, none, none, none, none,
  none, none, some w417, none, none, some w56, none, none, none, none, some w27, none,
  none, none, some w62, none, none, none, none, none, none, some w31, some w3304, none,
  some w3199, some w374, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w1163, some w604, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w4134, some w130, some w1519, some w14, some w245, some w1344, none,
  some w18977, some w1750, none, none, none, some w51, some w15, some w258, some w7337, some w607, some w9359, some w1749,
  none, none, none, none, none, some w755, none, none, some w123, some w93, none, none,
  none, none, some w5244, some w82, some w4340, none, some w4375, some w546, none, none, none, none,
  none, some w6107, some w86, none, some w564, some w5584, none, none, none, none, none, none,
  some w232, some w90, some w1623, some w1055, none, none, none, none, none, none, none, some w268,
  some w113, some w11618, none, none, none, none, none, none, none, none, some w4374, some w114,
  none, none, none, none, none, none, none, none, none, some w3856, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w8404, none, some w12605, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w12604
]
private def group55_pathWords41 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 508224447265, 0, 662272697665,
  0, 0, 0, 251665994770, 298089816850, 0, 0, 508224447250, 0,
  662251595650, 728121033010, 0, 0, 0, 0, 0, 0, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690800965, 507789189445, 0, 662338806085, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662249686375, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10899121473, 15729124673, 18626549793, 23211909921, 27188110113, 31764027953, 0,
  41396029473, 45504357153, 0, 0, 0, 18630613554, 23211909906, 27188110098, 31736824850,
  36946990098, 41396175890, 45504357138, 0, 0, 0, 0, 0, 27180304803,
  0, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23146889748,
  27793175060, 31736824340, 0, 41396175380, 45507555860, 0, 0, 0, 0,
  0, 26752852293, 32373940549, 0, 40926126405, 43863515461, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 41390605398, 45502108758, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 45504078695, 0,
  0, 0, 0, 0, 0, 0, 0, 41396027688, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43861152393, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2017813266, 0, 2554684178, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2554405735
]⟩

private def group55_seed41 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901579948559, group55_pathWords41, 3, [1, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group55_pathWords41.checked 17901579948559 = true from checked_of_cells (cells := group55_pathCells41) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group55_pathCells42 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, some w137, none, some w132, none, some w443, none, none, none,
  some w26, some w2, some w136, none, some w131, none, some w527, some w50, none, none, none, none,
  none, none, some w417, none, none, some w56, none, none, none, none, some w27, none,
  none, none, some w62, none, none, none, none, none, none, some w31, some w833, none,
  some w1101, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w1163, some w604, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w2876, some w130, some w340, some w2440, some w245, some w2670, none,
  some w9357, some w1204, none, none, some w1478, some w359, some w2536, some w258, some w2669, none, some w124, some w88,
  none, none, none, none, some w12818, some w755, some w12901, none, some w123, some w93, none, none,
  none, none, some w201, some w82, none, none, some w584, some w326, none, none, none, none,
  none, some w239, some w86, some w2339, some w2547, some w2126, none, none, none, none, none, none,
  some w1420, some w90, some w1623, some w1055, none, none, none, none, none, none, none, some w1645,
  some w9350, some w10355, none, none, none, none, none, none, none, none, some w1768, some w114,
  none, none, none, none, none, none, none, none, none, some w1624, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w11099, none, some w398, some w2964, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w10050, some w14834, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w7814
]
private def group55_pathWords42 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 362514326305, 0, 508224447265, 0, 662272697665,
  0, 0, 0, 251665994770, 298089816850, 362514326290, 0, 508224447250, 0,
  662251595650, 728121033010, 0, 0, 0, 0, 0, 0, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690800965, 517983048805, 0, 662249698885, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662249686375, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004865, 15729124673, 18916942625, 23161578273, 27188110113, 31751512865, 0,
  41392043585, 43797407041, 0, 0, 15729124370, 18916942610, 23161578258, 27188110098, 31751512850,
  0, 40926265650, 45507564562, 0, 0, 0, 0, 23153772963, 27180304803,
  31743707555, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 0, 0, 41392043604, 43774408276, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36946711653, 41392043589, 43774408261, 0, 0, 0,
  0, 0, 0, 32373940550, 36946711638, 41390605398, 45502108758, 0, 0,
  0, 0, 0, 0, 0, 36946711655, 41390605415, 45502108775, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572600, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789870985, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1984469554, 0, 2557891602, 2844222482, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586973287, 2843874407,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736023433
]⟩

private def group55_seed42 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901579952655, group55_pathWords42, 3, [1, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group55_pathWords42.checked 17901579952655 = true from checked_of_cells (cells := group55_pathCells42) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group55_pathCells43 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, some w132, none, some w443, none, none, none,
  some w26, some w2, some w10384, some w845, some w131, none, some w15687, some w50, none, none, none, some w1369,
  none, none, some w417, none, none, some w56, none, none, none, none, some w27, none,
  none, some w311, some w62, some w2134, none, none, none, none, none, some w31, none, none,
  some w19804, none, none, none, none, none, none, none, some w34, none, some w3004, none,
  none, none, none, none, none, none, none, some w39, some w1163, some w604, none, none,
  none, none, none, none, none, none, some w5358, none, none, none, none, none,
  none, none, none, none, none, some w5369, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w14, some w245, some w1344, none,
  none, some w1204, none, none, none, some w51, some w15, some w258, some w708, none, some w124, some w88,
  none, none, none, none, some w2209, some w755, none, none, some w123, some w93, none, none,
  none, none, some w201, some w82, none, some w1820, some w928, some w3549, none, none, none, none,
  none, some w239, some w86, some w958, some w4177, some w8631, none, none, none, none, none, none,
  some w232, some w90, some w1623, some w1055, none, none, none, none, none, none, none, some w268,
  some w113, some w1144, none, none, none, none, none, none, none, none, some w11514, some w5861,
  none, none, none, none, none, none, none, none, none, some w9378, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w11089, none, none, some w7808, none, none, none,
  none, none, none, none, none, none, some w1165
]
private def group55_pathWords43 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 508224447265, 0, 662272697665,
  0, 0, 0, 251665994770, 298089816850, 371267770930, 434890119730, 508224447250, 0,
  662254802050, 728121033010, 0, 0, 0, 298082011555, 0, 0, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 591147398740, 662249698900, 728033752660, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 662272481125, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662272676950, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662249686375, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662265357640, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700641072265,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211909921, 27188110113, 31764027953, 0,
  0, 43797407041, 0, 0, 0, 18630613554, 23211909906, 27188110098, 31764027954,
  0, 40926265650, 45507564562, 0, 0, 0, 0, 23204104611, 27180304803,
  0, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 0, 36946671188, 41391584852, 45502002772, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36946712421, 41392042309, 45502109541, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 41390605398, 45502108758, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 45501990247, 0,
  0, 0, 0, 0, 0, 0, 0, 41390925128, 43790067016,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43779511433, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1736585541, 0, 0, 2586912837, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2586973270
]⟩

private def group55_seed43 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901579977231, group55_pathWords43, 3, [4, 5, 8]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group55_pathWords43.checked 17901579977231 = true from checked_of_cells (cells := group55_pathCells43) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group55_pathCells44 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w1370, some w132, some w1125, some w32122, some w11, none, none,
  some w6534, some w2, some w15530, none, some w131, some w745, some w15687, some w7022, none, none, none, some w1369,
  some w13297, some w859, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w311, some w62, some w2134, none, none, none, none, none, some w4, none, none,
  some w196, some w15773, none, none, none, none, none, none, some w5, none, some w2132, some w789,
  none, none, none, none, none, none, none, some w6, some w1163, none, none, none,
  none, none, none, none, none, none, some w1987, none, none, none, none, none,
  none, none, none, none, none, some w2053, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w245, some w1344, none,
  some w79, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w96, none, some w1200, none, none, none, none, none, none, none, none, none,
  some w35, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, some w12538, none, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w23940, none, some w612, none, none, none, none, none,
  none, none, none, none, some w1307
]
private def group55_pathWords44 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434902833265, 508224447265, 591147587185, 662272497265,
  728121033265, 0, 0, 251662788370, 298089816850, 371266852930, 0, 508224447250, 591146739010,
  662254802050, 728069730610, 0, 0, 0, 298082011555, 371265407395, 434900535715, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591147398740, 662249698900, 728033752660, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 728066365285, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662254920790, 728115651670, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249686375, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662254801960, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700472181385,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 27188110113, 31764027953, 0,
  40926265905, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 0, 40920884310, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 1985249841,
  0, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 1899136086, 0, 2586911830, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586985831
]⟩

private def group55_seed44 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901579977239, group55_pathWords44, 2, [0, 5, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group55_pathWords44.checked 17901579977239 = true from checked_of_cells (cells := group55_pathCells44) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group55_pathCells45 : List (Option (WordWitness 10)) := [
  none, some w3861, none, some w3, none, none, some w132, none, some w19817, some w1516, none, none,
  some w26, some w2, some w6190, none, some w131, some w473, some w527, some w1515, none, none, none, none,
  none, none, some w417, none, none, some w56, none, none, none, none, some w27, none,
  none, none, some w62, some w1191, none, none, none, none, none, some w31, none, none,
  some w650, some w13489, none, none, none, none, none, none, some w34, none, some w3441, some w457,
  none, none, none, none, none, none, none, some w39, some w1163, some w604, none, none,
  none, none, none, none, none, none, some w3440, none, none, none, none, none,
  none, none, none, none, none, some w3887, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w708, none, some w2298, some w88,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w113, some w1144, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w17397, none, some w398, some w1418, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2112, some w17938, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4128
]
private def group55_pathWords45 : PathTable 10 := ⟨#[
  0, 174386013505, 0, 298089816865, 0, 0, 508224447265, 0, 662354348065,
  728069731105, 0, 0, 251665994770, 298089816850, 371307676690, 0, 508224447250, 591152960530,
  662251595650, 728069731090, 0, 0, 0, 0, 0, 0, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 662249698900, 728031786580, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 662265169765, 728065259365, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662356235350, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662249686375, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662354346280, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 702064890505,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 31764027954,
  0, 40874963730, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 41391572327, 45501990247, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1940489234, 0, 2557891602, 2742440978, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2552317287, 2844004919,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2742441097
]⟩

private def group55_seed45 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901580075535, group55_pathWords45, 2, [1, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group55_pathWords45.checked 17901580075535 = true from checked_of_cells (cells := group55_pathCells45) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group55_pathCells46 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w2306, none, some w132, some w107, some w19817, some w1516, none, none,
  none, some w2, none, none, some w131, none, none, some w1515, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, some w62, some w1191, none, none, none, none, none, some w4, none, none,
  some w196, some w1937, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, some w1163, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w139, some w14, none, none, none,
  some w2023, some w41, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w73, none, none, none, some w1921, some w2399, none, none, none, none,
  none, none, none, none, some w3408, some w189, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1450, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1281,
  some w1702, none, none, none, some w193, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w23719, none, none, none, some w9144, some w642,
  none, none, none, none, none, none, none, none, some w2068, some w1539, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4128
]
private def group55_pathWords46 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371307676705, 0, 508224447265, 591152960545, 662354348065,
  728069731105, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  0, 728069731090, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 662249698900, 728031786580, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 728066242405, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249686375, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 23211909921, 0, 0, 0,
  40874963745, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211909924,
  0, 0, 0, 40837019220, 45502133844, 0, 0, 0, 0,
  0, 0, 0, 0, 40871475045, 45507351109, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43879056009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411441, 1418306337, 0, 0,
  0, 2557891617, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450381956, 0, 0, 0, 2552460884, 2844209444, 0, 0, 0,
  0, 0, 0, 0, 0, 2557678149, 2844209733, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2742441097
]⟩

private def group55_seed46 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901580075543, group55_pathWords46, 2, [0, 3, 4, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group55_pathWords46.checked 17901580075543 = true from checked_of_cells (cells := group55_pathCells46) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group55_pathCells47 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, some w1301, some w84, some w132, none, some w443, none, none, none,
  some w26, some w2, some w1300, some w83, some w131, none, some w527, some w50, none, none, none, none,
  some w4398, none, some w417, none, none, some w56, none, none, none, none, some w27, none,
  none, none, some w62, none, none, none, none, none, none, some w31, none, some w694,
  some w7491, some w5381, none, none, none, none, none, none, some w34, none, some w260, none,
  none, none, none, none, none, none, none, some w39, some w1163, some w604, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w202, some w245, some w1344, none,
  none, some w1204, none, none, none, some w51, some w203, some w258, some w708, none, some w124, some w88,
  none, none, none, none, none, some w755, none, none, some w123, some w93, none, none,
  none, none, some w201, some w82, none, none, some w584, some w326, none, none, none, none,
  none, some w239, some w86, some w2601, some w1922, some w11610, none, none, none, none, none, none,
  some w232, some w90, some w3288, some w1055, none, none, none, none, none, none, none, some w268,
  some w113, some w1144, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w9152, some w4130, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w3517
]
private def group55_pathWords47 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 371322364705, 434991899425, 508224447265, 0, 662272697665,
  0, 0, 0, 251665994770, 298089816850, 371322364690, 434991899410, 508224447250, 0,
  662251595650, 728121033010, 0, 0, 0, 0, 371314559395, 0, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 591147386725, 662249686885, 728033740645, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662249698390, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662249686375, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 22675039009, 27188110113, 31764027953, 0,
  0, 43797407041, 0, 0, 0, 18630613554, 22675038994, 27188110098, 31764027954,
  0, 40926265650, 45507564562, 0, 0, 0, 0, 0, 27180304803,
  0, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 0, 0, 41392043604, 43774408276, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36946659173, 41390606149, 45501990757, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 41392043094, 45502108758, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 45501990247, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2587002693, 2843881797, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736867209
]⟩

private def group55_seed47 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901580206607, group55_pathWords47, 3, [4, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group55_pathWords47.checked 17901580206607 = true from checked_of_cells (cells := group55_pathCells47) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group55_pathCells48 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w1591, some w132, none, some w443, none, none, none,
  some w26, some w2, none, some w1590, some w131, none, some w527, some w50, none, none, none, none,
  none, some w4633, some w417, none, none, some w56, none, none, none, none, some w27, some w782,
  none, none, some w62, none, none, none, none, none, none, some w31, none, none,
  some w650, none, none, none, none, none, none, none, some w34, some w906, some w7493, some w6230,
  none, none, none, none, none, none, none, some w39, some w1163, some w604, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w258, some w3158, none, some w124, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w232, none, some w1623, none, none, none, none, none, none, none, none, none,
  some w7403, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w312,
  some w14570, none, some w398, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w5489, none, some w1165, none, none, none, none, none,
  none, none, none, none, some w9151
]
private def group55_pathWords48 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 443799937825, 508224447265, 0, 662272697665,
  0, 0, 0, 251665994770, 298089816850, 0, 443799937810, 508224447250, 0,
  662251595650, 728121033010, 0, 0, 0, 0, 0, 443792132515, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 435815068180,
  0, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 662265169765, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591147386230, 662265169750, 728033740150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662249686375, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 27188110098, 31483077394,
  0, 40926265650, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373937238, 0, 41390605398, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 41390605399, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1737073426,
  1967692338, 0, 2557891602, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2015564886, 0, 2586973270, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586973271
]⟩

private def group55_seed48 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901580468751, group55_pathWords48, 2, [1, 5, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group55_pathWords48.checked 17901580468751 = true from checked_of_cells (cells := group55_pathCells48) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group55_pathCells49 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w132, none, some w38, some w11, none, none,
  none, some w2, none, none, some w131, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w3186, none, some w3439, none, none, none, none, none, none, some w4, none, none,
  some w196, none, none, none, none, none, none, none, some w5, none, some w3198, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w139, some w14, some w245, some w1344, none,
  some w1727, some w283, none, none, some w17, some w51, some w15, some w258, some w708, none, some w267, none,
  none, none, none, some w522, none, none, some w7338, none, some w16, some w176, none, none,
  none, none, some w73, some w22, some w352, none, some w1555, some w7415, none, none, none, none,
  none, some w146, some w21, none, some w1484, some w734, none, none, none, none, none, none,
  some w159, some w23, some w882, some w192, none, none, none, none, none, none, none, some w200,
  some w18981, some w1184, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, some w1812, none, some w295,
  none, none, some w2737, none, none, none, none, none, none, some w1498, none, none,
  some w6396, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w515
]
private def group55_pathWords49 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 508224447265, 0, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  508183161220, 0, 662249498500, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249490550, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630613553, 23211909921, 27188110113, 31764027953, 0,
  41398265121, 43896951841, 0, 0, 15729124674, 18630613554, 23211909906, 27188110098, 31764027954,
  0, 41398265154, 0, 0, 0, 0, 17807411619, 0, 0,
  31761664419, 0, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32373936724, 0, 41398265124, 43774207876, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 41391785829, 43774150501, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 41390590070, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41398052199, 45503030631, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609646641, 0, 1164411681, 0, 0, 1985250081,
  0, 0, 0, 0, 0, 0, 1164411666, 0, 0,
  1985250066, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2023371044
]⟩

private def group55_seed49 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901584138903, group55_pathWords49, 3, [0, 1, 3, 6]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group55_pathWords49.checked 17901584138903 = true from checked_of_cells (cells := group55_pathCells49) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group55_pathCells50 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, some w132, none, none, none, none, none,
  some w26, some w2, some w698, none, some w131, none, some w354, some w50, none, none, none, none,
  some w609, none, none, none, none, some w56, none, none, none, none, some w27, none,
  some w72, none, none, none, none, none, none, none, none, some w31, some w2455, none,
  some w3091, some w800, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w2464, some w408, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w15, none, some w708, none, some w124, some w771,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w86, none, some w1288, some w5042, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w28803, some w9405, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w3171, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w2065, none,
  some w6396, none, some w398, some w25058, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w2204, none, some w4545, some w2069, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w10029, some w2285, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w9157
]
private def group55_pathWords50 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 508224447265, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 361107130210, 0, 508224447250, 0,
  662372242450, 728121033010, 0, 0, 0, 0, 361086028195, 0, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517982987860, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 507363629125, 0, 662372229445, 728120832325, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662249559175, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 23211909906, 0, 31764027954,
  0, 40926265650, 43896951826, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 32373940549, 0, 40926064965, 43896938821, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 41398047335, 45504082535, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774268553, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1418306322, 0,
  1985250066, 0, 2557891602, 2736031586, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2023371077, 0, 2557878597, 2843943237, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2554409575, 2843939431,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737198217
]⟩

private def group55_seed50 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901584140815, group55_pathWords50, 2, [1, 4, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group55_pathWords50.checked 17901584140815 = true from checked_of_cells (cells := group55_pathCells50) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group55_pathCells51 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, some w132, none, some w38, some w11, none, none,
  none, some w2, none, none, some w131, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, none, none, none, none, none, none, none, none, some w4, some w2455, none,
  some w2226, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w2464, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w2966, some w3386, some w1310, some w14, some w245, some w8504, none,
  some w28804, some w283, none, none, some w17, some w51, some w15, some w258, some w708, none, some w267, none,
  none, none, none, none, some w319, none, none, none, some w16, some w3298, none, none,
  none, none, some w73, some w22, some w582, some w266, some w4609, some w2220, none, none, none, none,
  none, some w87, some w21, none, some w1577, some w4820, none, none, none, none, none, none,
  some w96, some w23, some w882, some w192, none, none, none, none, none, none, none, some w115,
  some w170, some w619, none, none, none, none, none, none, none, none, some w3165, some w37,
  none, none, none, none, none, none, none, none, none, some w3171, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w2737, none, some w193, some w25207, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w24847, some w2285, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w9157
]
private def group55_pathWords51 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 508224447265, 0, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 507363629125, 0, 662249568325, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249559175, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10289191473, 15728924193, 17825307185, 23211909921, 27188110113, 31713696305, 0,
  41398064673, 43896951841, 0, 0, 15729124674, 18630613554, 23211909906, 27188110098, 31764027954,
  0, 41398265154, 0, 0, 0, 0, 0, 22588918179, 0,
  0, 0, 40926265875, 45504356883, 0, 0, 0, 0, 23211909924,
  27793174820, 32373941844, 36946650708, 41390598020, 45503030868, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 41398264389, 43774277701, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390590070, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 41390597448, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774268553, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1985250081,
  0, 2557891617, 2743359009, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2587378279, 2843939431,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737198217
]⟩

private def group55_seed51 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901584140823, group55_pathWords51, 3, [0, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group55_pathWords51.checked 17901584140823 = true from checked_of_cells (cells := group55_pathCells51) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group55_pathCells52 : List (Option (WordWitness 10)) := [
  none, some w1489, some w3300, some w3, some w6537, none, some w132, some w499, some w32190, some w4440, none, none,
  some w26, some w2, none, some w636, some w131, some w549, some w354, some w50, none, none, none, none,
  some w5056, some w458, none, none, none, some w3330, none, none, none, none, some w27, none,
  none, some w97, none, some w814, none, none, none, none, none, some w31, none, none,
  some w32187, some w6231, none, none, none, none, none, none, some w34, none, some w2185, some w506,
  none, none, none, none, none, none, none, some w39, none, some w408, none, none,
  none, none, none, none, none, none, some w1494, none, none, none, none, none,
  none, none, none, none, none, some w1562, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w14, some w245, some w1344, none,
  some w6145, some w29361, none, none, some w6093, some w51, some w15, some w258, some w708, none, some w124, some w771,
  none, none, none, none, some w767, some w7324, none, none, some w5025, some w93, none, none,
  none, none, some w201, some w82, none, some w407, some w1766, some w1951, none, none, none, none,
  none, some w239, some w86, some w284, some w3289, some w929, none, none, none, none, none, none,
  some w232, some w90, some w774, some w679, none, none, none, none, none, none, none, some w268,
  some w657, some w1357, none, none, none, none, none, none, none, none, some w2395, some w1794,
  none, none, none, none, none, none, none, none, none, some w2027, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w7261, none, none, none, some w2069, none, none,
  none, none, none, none, none, none, none, some w3966
]
private def group55_pathWords52 : PathTable 10 := ⟨#[
  0, 169202981425, 251662788385, 298089816865, 371283630145, 0, 508224447265, 591147787585, 662369036065,
  728069730865, 0, 0, 251665994770, 298089816850, 0, 434886056050, 508224447250, 591146538610,
  662372242450, 728121033010, 0, 0, 0, 0, 371281136035, 434884807075, 0,
  0, 0, 728069730835, 0, 0, 0, 0, 371390558740, 0,
  0, 591146415700, 0, 728048498260, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 662368757605, 728065320805, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662371963990, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662249629000, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700389414025,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211909921, 27188110113, 31764027953, 0,
  40874963505, 43893745441, 0, 0, 15728924274, 18630613554, 23211909906, 27188110098, 31764027954,
  0, 40926265650, 43896951826, 0, 0, 0, 0, 22567946659, 27683752355,
  0, 0, 40874963475, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 0, 36946736724, 40853730900, 45503116884, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36946650981, 41398247749, 45507293509, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 40921928790, 45503091798, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 40854701415, 45503038823, 0,
  0, 0, 0, 0, 0, 0, 0, 41391973704, 43774338376,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43796288649, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1736646981, 0, 0, 0, 2843943237, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2843939926
]⟩

private def group55_seed52 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901584204303, group55_pathWords52, 3, [4, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 39
  validPaths := (show group55_pathWords52.checked 17901584204303 = true from checked_of_cells (cells := group55_pathCells52) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group55_pathCells53 : List (Option (WordWitness 10)) := [
  none, some w1489, some w1, some w3, some w3701, some w182, some w132, none, some w38, some w11, none, none,
  none, some w2, none, none, some w131, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w97, none, some w814, none, none, none, none, none, some w4, none, none,
  some w196, none, none, none, none, none, none, none, some w5, none, some w1513, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w1494, none, none, none, none, none,
  none, none, none, none, none, some w1562, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w139, some w14, some w245, some w1344, none,
  some w79, some w283, none, none, some w17, some w51, some w15, some w258, some w708, none, some w267, none,
  none, none, none, none, some w3057, some w277, none, none, some w16, some w92, none, none,
  none, none, some w73, some w22, none, some w407, some w1766, some w1951, none, none, none, none,
  none, some w87, some w21, some w284, some w2080, some w2127, none, none, none, none, none, none,
  some w96, some w23, some w1423, some w192, none, none, none, none, none, none, none, some w115,
  some w170, some w619, none, none, none, none, none, none, none, none, some w2395, some w1794,
  none, none, none, none, none, none, none, none, none, some w2027, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w1702, some w149, none, none, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2141, none, none, some w11168, none, none, none,
  none, none, none, none, none, none, some w1386
]
private def group55_pathWords53 : PathTable 10 := ⟨#[
  0, 169202981425, 251665994785, 298089816865, 371284548145, 434906896945, 508224447265, 0, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 0, 728048498260, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249636950, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249629000, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700389414025,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 23211909921, 27188110113, 31764027953, 0,
  40926265905, 43896951841, 0, 0, 15729124674, 18630613554, 23211909906, 27188110098, 31764027954,
  0, 41398265154, 0, 0, 0, 0, 0, 23205284259, 27181681059,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36946736724, 40853730900, 45503116884, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650981, 41390602309, 45503031141, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41398248534, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 41391973704, 43774338376,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43796288649, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1418306337, 1737073441, 0,
  0, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1736643141, 0, 0, 2587390533, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2553357398
]⟩

private def group55_seed53 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901584204311, group55_pathWords53, 3, [0, 4, 5, 8]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group55_pathWords53.checked 17901584204311 = true from checked_of_cells (cells := group55_pathCells53) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group55_pathCells54 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1301, some w84, some w132, none, some w38, some w11, none, none,
  none, some w2, some w1300, some w83, some w131, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, some w127,
  some w196, some w568, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w139, some w202, some w245, some w1344, none,
  some w79, some w283, none, none, some w17, some w51, some w203, some w258, some w708, none, some w267, none,
  none, none, none, none, none, none, none, none, some w16, some w92, none, none,
  none, none, some w73, some w22, none, none, none, none, none, none, none, none,
  none, some w87, some w21, some w1066, some w2392, some w5874, none, none, none, none, none, none,
  some w96, some w23, some w882, some w192, none, none, none, none, none, none, none, some w115,
  some w170, some w619, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w8385, none, none, none, some w193, some w3818, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w14685, some w1194, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1842
]
private def group55_pathWords54 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371322364705, 434991899425, 508224447265, 0, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 371322364690, 434991899410, 508224447250, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 662249441125, 728048486245, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 22675039009, 27188110113, 31764027953, 0,
  40926265905, 43896951841, 0, 0, 15729124674, 18630613554, 22675038994, 27188110098, 31764027954,
  0, 41398265154, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946724709, 40853718885, 45503104869, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390590070, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450476321, 0, 0,
  0, 2557891617, 2844213809, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2553431909, 2843939397, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735884169
]⟩

private def group55_seed54 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901584400919, group55_pathWords54, 3, [0, 4, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 14
  validPaths := (show group55_pathWords54.checked 17901584400919 = true from checked_of_cells (cells := group55_pathCells54) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group55_pathCells55 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w1591, some w132, none, some w38, some w11, none, none,
  none, some w2, none, some w1590, some w131, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, none, none, none, none, none, none, none, none, some w4, none, none,
  some w196, none, none, none, none, none, none, none, some w5, some w185, some w1986, some w1474,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w14, some w245, some w2750, none,
  some w2343, some w283, none, none, some w17, some w273, some w15, some w258, some w3158, none, some w267, none,
  none, none, none, none, none, none, none, none, some w16, some w333, none, none,
  none, none, some w432, some w22, none, none, none, none, none, none, none, none,
  none, some w87, some w21, none, some w1484, some w734, none, none, none, none, none, none,
  some w96, some w23, some w6156, some w192, none, none, none, none, none, none, none, some w286,
  some w170, some w1486, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w11088, none, none, some w193, some w2487, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1386, some w1308, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4125
]
private def group55_pathWords55 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 443799937825, 508224447265, 0, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 443799937810, 508224447250, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 662249441110, 728048485750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23211909921, 27188110113, 31483077409, 0,
  41398260769, 43896951841, 0, 0, 15729124674, 18648507154, 23211909906, 27188110098, 31483077394,
  0, 41398265154, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 41391785829, 43774150501, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41391785814, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 40853718375, 45503030359, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1733591841, 0,
  0, 2557891617, 2743555105, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2553357398, 2843944022, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737067913
]⟩

private def group55_seed55 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901584663063, group55_pathWords55, 3, [0, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group55_pathWords55.checked 17901584663063 = true from checked_of_cells (cells := group55_pathCells55) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group55_pathCells56 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, some w529, some w2907, none, none, some w11, none, none,
  some w26, some w2, some w285, some w600, some w2834, none, none, some w50, none, none, none, some w476,
  none, none, none, none, none, some w0, none, none, none, none, some w27, some w109,
  some w699, none, none, some w580, none, none, none, none, none, some w2997, none, none,
  none, none, none, none, none, none, none, none, some w3307, none, some w32060, none,
  none, none, none, none, none, none, none, some w3309, none, none, none, none,
  none, none, none, none, none, none, some w3321, none, none, none, none, none,
  none, none, none, none, none, some w3326, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w139, none, none, none, none,
  none, some w41, none, none, some w17, some w51, none, none, none, none, none, some w88,
  none, none, none, some w522, none, none, none, none, none, some w176, none, none,
  none, none, none, none, none, none, none, some w920, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w2958, some w4746, some w1008,
  none, none, none, none, none, some w1119, none, none, some w3644, some w2064, none, none,
  none, none, none, some w3816, none, none, none, some w23479, none, none, none, none,
  none, some w5792, none, none, none, none, none, none, none, none, none, some w9187
]
private def group55_pathWords56 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 444690801985, 508292641345, 0, 0,
  728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 444690797650, 508292641090, 0,
  0, 728121033010, 0, 0, 0, 279800416675, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 444690797140,
  508292641300, 0, 0, 728121025300, 0, 0, 0, 0, 0,
  444690797605, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982995030, 0, 662251395190, 0, 0, 0, 0,
  0, 0, 0, 0, 591146526055, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662251394680, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700417664905,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630613553, 0, 0, 0, 0,
  0, 45507564577, 0, 0, 15729124674, 18630613554, 0, 0, 0,
  0, 0, 45507564562, 0, 0, 0, 17807411619, 0, 0,
  0, 0, 0, 45507564051, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 45507564052, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609786417, 983061537, 1166648097, 0, 0, 0,
  0, 0, 2844222753, 0, 0, 983061522, 1166648082, 0, 0,
  0, 0, 0, 2844082482, 0, 0, 0, 1092979107, 0,
  0, 0, 0, 0, 2844082707, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2844074772
]⟩

private def group55_seed56 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901592527519, group55_pathWords56, 2, [0, 1, 2, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group55_pathWords56.checked 17901592527519 = true from checked_of_cells (cells := group55_pathCells56) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group55_pathCells57 : List (Option (WordWitness 10)) := [
  none, some w2683, none, some w3, none, some w989, none, none, none, some w13, none, none,
  some w26, some w2, some w824, some w600, some w9436, none, none, some w12, none, none, none, some w476,
  none, none, none, none, none, some w56, none, none, none, none, some w27, some w109,
  some w699, none, none, some w580, none, none, none, none, none, some w2307, none, none,
  none, none, none, none, none, none, none, none, some w2456, none, some w15690, none,
  none, none, none, none, none, none, none, some w2458, none, none, none, none,
  none, none, none, none, none, none, some w2465, none, none, none, none, none,
  none, none, none, none, none, some w2470, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w139, some w14, none, some w275, none,
  some w80, some w1037, none, none, none, some w51, some w15, some w10145, some w289, none, some w85, some w88,
  none, none, none, none, none, none, none, none, some w123, some w176, none, none,
  none, none, some w201, some w986, some w2148, none, some w1116, some w920, none, none, none, none,
  none, some w146, some w7357, none, none, none, none, none, none, none, none, none,
  some w159, some w7928, some w2151, some w29287, none, none, none, none, none, none, none, some w200,
  some w8587, none, none, none, none, none, none, none, none, none, some w234, some w7977,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w2064, none, some w5209,
  some w6399, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w9113, some w1685, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1865
]
private def group55_pathWords57 : PathTable 10 := ⟨#[
  0, 160650863425, 0, 298089816865, 0, 444690810145, 0, 0, 0,
  728121033505, 0, 0, 251665994770, 298089816850, 371390559250, 444690797650, 508292641810, 0,
  0, 728121033490, 0, 0, 0, 279800416675, 0, 0, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690797140,
  508292641300, 0, 0, 728121025300, 0, 0, 0, 0, 0,
  444690809125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983179350, 0, 662298581110, 0, 0, 0, 0,
  0, 0, 0, 0, 591149475175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662298580600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 701172639625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630613553, 23211909921, 0, 31768290081, 0,
  40926266145, 45507564081, 0, 0, 0, 18630613554, 23211909906, 27256304658, 31768290066,
  0, 40926266130, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265635, 45507564051, 0, 0, 0, 0, 23211909908,
  27256304148, 31768290068, 0, 40926257940, 45507564052, 0, 0, 0, 0,
  0, 27793174821, 32373948709, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36946842198, 41390594166, 43823290486, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41393661287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43823289976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1166648082, 0, 1736786706,
  2023371794, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1736778516, 2023371284, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023371350
]⟩

private def group55_seed57 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901592527535, group55_pathWords57, 3, [1, 3, 5, 6]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group55_pathWords57.checked 17901592527535 = true from checked_of_cells (cells := group55_pathCells57) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group55_pathCells58 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w989, some w440, none, none, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w112, none, none, some w1113, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w129, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w139, some w14, some w3270, some w275, none,
  some w80, some w41, none, none, some w17, some w51, some w15, some w1763, some w289, none, some w85, some w204,
  none, none, none, some w522, none, none, none, none, some w16, some w176, none, none,
  none, none, some w73, some w406, some w956, none, some w1554, some w2175, none, none, none, none,
  none, some w146, some w21, none, none, none, none, none, none, none, none, none,
  some w159, some w23, some w2151, some w1069, none, none, none, none, none, none, none, some w200,
  some w35, none, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1008,
  none, some w1895, some w3513, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3953, some w515, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1865
]
private def group55_pathWords58 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 444690810145, 508292641825, 0, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  508292641060, 0, 0, 728121024820, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630613553, 23211909921, 27256304673, 31768290081, 0,
  40926266145, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27793175634, 31768290066,
  0, 40926266130, 45507564594, 0, 0, 0, 17807411619, 0, 0,
  0, 0, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27256303908, 31768290084, 0, 40926257460, 45507564084, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 41390594166, 43774138486, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1166648097, 0, 1736786721, 2023371809,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1703519012, 2023371044, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023371350
]⟩

private def group55_seed58 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901592527543, group55_pathWords58, 3, [0, 3, 5, 6]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group55_pathWords58.checked 17901592527543 = true from checked_of_cells (cells := group55_pathCells58) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group55_pathCells59 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w884, none, none, none, some w11, none, none,
  none, some w2, none, some w661, none, none, none, none, none, none, none, some w1026,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w2832,
  some w112, none, none, some w667, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w129, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w139, some w14, some w4576, some w275, none,
  some w79, some w41, none, none, some w436, some w51, some w15, some w3274, some w289, none, none, some w1132,
  none, none, none, some w522, none, none, none, none, some w16, some w176, none, none,
  none, none, some w73, some w406, some w956, none, some w1225, some w1131, none, none, none, none,
  none, some w400, some w21, none, none, none, none, none, none, none, none, none,
  some w479, some w23, some w4371, some w1069, none, none, none, none, none, none, none, some w662,
  some w35, none, none, none, none, none, none, none, none, none, some w711, some w37,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, some w2958, none, some w1008,
  none, some w1411, none, none, none, none, none, none, none, some w2064, none, some w3052,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w11091
]
private def group55_pathWords59 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690801745, 0, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 444690797890, 0, 0,
  0, 0, 0, 0, 0, 283826948515, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797860,
  508292641060, 0, 0, 728121021220, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630613553, 23211909921, 27793175121, 31768290081, 0,
  40926265905, 45507564577, 0, 0, 15729124626, 18630613554, 23211909906, 27793174866, 31768290066,
  0, 0, 45507563826, 0, 0, 0, 17807411619, 0, 0,
  0, 0, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27256303908, 31768290084, 0, 40926253860, 45507563812, 0, 0, 0, 0,
  0, 27793175061, 32373936709, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373940566, 36946650198, 41391577206, 43774138486, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609786417, 0, 1166648097, 0, 1703519009, 0,
  0, 0, 0, 0, 0, 0, 1166648082, 0, 1703518994,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1736774436
]⟩

private def group55_seed59 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901592527575, group55_pathWords59, 3, [0, 1, 3, 5]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group55_pathWords59.checked 17901592527575 = true from checked_of_cells (cells := group55_pathCells59) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group55_pathCells60 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, some w634, none, some w6573, none, none, none,
  some w26, some w2, some w698, none, some w793, none, some w7007, some w50, none, none, none, some w1360,
  some w609, none, some w6989, none, none, some w56, none, none, none, none, some w27, some w344,
  some w699, none, some w32109, some w5382, none, none, none, none, none, some w31, none, none,
  none, some w800, none, none, none, none, none, none, some w34, none, some w813, none,
  none, none, none, none, none, none, none, some w39, none, some w6599, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w971, some w130, some w139, some w14, some w10135, some w275, some w1067,
  some w28741, some w19097, none, none, some w436, some w51, some w15, none, some w289, some w1273, some w124, some w88,
  none, none, none, some w8471, some w2073, some w9225, some w18416, none, some w123, some w93, none, none,
  none, none, some w201, some w986, some w2148, some w8554, some w11484, some w11623, none, none, none, none,
  none, some w400, some w86, none, some w1288, some w2304, none, none, none, none, none, none,
  some w479, some w90, some w4371, some w9407, none, none, none, none, none, none, none, some w662,
  some w7394, some w10362, none, none, none, none, none, none, none, none, some w711, some w114,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w14690, some w17944,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1992
]
private def group55_pathWords60 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 517983069505, 0, 662270608705,
  0, 0, 0, 251665994770, 298089816850, 361107130210, 0, 517982995810, 0,
  662251603810, 728121033010, 0, 0, 0, 296661518755, 361086028195, 0, 507364346275,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690800980,
  508292641300, 0, 662270608660, 728120832340, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 728120832325, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662265157750, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728085115495, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004881, 15729124673, 18630613553, 23211909921, 26368116033, 31768290081, 36946732353,
  41391913041, 43795318081, 0, 0, 15729124626, 18630613554, 23211909906, 0, 31768290066,
  36946658658, 40926265650, 45507564562, 0, 0, 0, 17488513443, 21783611811, 26328009123,
  31710349731, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211909908,
  27256304148, 31768290068, 36946732308, 40926064980, 45505454868, 0, 0, 0, 0,
  0, 27793175061, 32373940549, 0, 40926064965, 45507552021, 0, 0, 0,
  0, 0, 0, 32373940566, 36946711638, 41391577206, 45505319718, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 40890348135, 45505319527, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2555781908, 2844090900, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736866697
]⟩

private def group55_seed60 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901592529487, group55_pathWords60, 3, [3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group55_pathWords60.checked 17901592529487 = true from checked_of_cells (cells := group55_pathCells60) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group55_pathCells61 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w884, some w1543, none, none, some w11, none, none,
  none, some w2, none, some w661, none, none, none, none, none, none, none, some w1360,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w344,
  some w112, none, some w32080, some w667, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w1955, none, some w129, none,
  none, none, none, none, none, none, none, some w1957, none, none, none, none,
  none, none, none, none, none, none, some w1958, none, none, none, none, none,
  none, none, none, none, none, some w1959, none, none, none, none, none, none,
  none, none, none, none, none, some w971, none, some w10116, some w14, some w5803, some w275, none,
  some w79, some w41, none, none, some w436, some w51, some w15, none, some w289, none, some w28708, some w1132,
  none, none, none, none, some w2073, none, some w18416, none, some w16, some w1251, none, none,
  none, none, some w73, some w406, some w956, some w4163, some w1225, some w1131, none, none, none, none,
  none, some w400, some w21, none, some w4610, some w2304, none, none, none, none, none, none,
  some w479, some w3995, some w4371, some w1069, none, none, none, none, none, none, none, some w662,
  some w4815, some w29982, none, none, none, none, none, none, none, none, some w711, some w4010,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1008,
  none, some w1411, some w6051, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w11091, some w515, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2326
]
private def group55_pathWords61 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 444690801745, 507415927345, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 444690797890, 0, 0,
  0, 0, 0, 0, 0, 296661518755, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690800980,
  508292641060, 0, 662252844580, 728121021220, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982999590, 0, 662249429110, 0, 0, 0, 0,
  0, 0, 0, 0, 591146599015, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662252562040, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700436342665,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004881, 0, 17823210033, 23211909921, 26379590193, 31768290081, 0,
  40926265905, 45507564577, 0, 0, 15729124626, 18630613554, 23211909906, 0, 31768290066,
  0, 41390802786, 45507563826, 0, 0, 0, 0, 21783611811, 0,
  31710349731, 0, 40926265875, 45507563811, 0, 0, 0, 0, 23211909924,
  27256303908, 31768290084, 36946662948, 40926253860, 45507563812, 0, 0, 0, 0,
  0, 27793175061, 32373936709, 0, 41390598021, 45507552021, 0, 0, 0,
  0, 0, 0, 32373940566, 36946662438, 41391577206, 43774138486, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 41390785127, 45505131111, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 43777271416,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1166648097, 0, 1703519009, 1985518129,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1736774436, 2023371044, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023371046
]⟩

private def group55_seed61 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901592529495, group55_pathWords61, 3, [0, 3, 5, 6]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group55_pathWords61.checked 17901592529495 = true from checked_of_cells (cells := group55_pathCells61) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group55_pathCells62 : List (Option (WordWitness 10)) := [
  none, some w65, some w3862, some w3, none, some w529, some w634, none, some w6573, none, none, none,
  some w26, some w2, some w698, some w600, some w793, none, some w7007, some w50, none, none, none, some w476,
  some w609, none, some w6989, none, none, some w3890, none, none, none, none, some w27, some w109,
  some w699, none, some w757, some w580, none, none, none, none, none, some w31, none, none,
  none, some w800, none, none, none, none, none, none, some w4642, none, some w813, none,
  none, none, none, none, none, none, none, some w5081, none, some w6599, none, none,
  none, none, none, none, none, none, some w5085, none, none, none, none, none,
  none, none, none, none, none, some w5091, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w139, some w14, some w10135, some w275, some w1067,
  none, some w1037, none, none, none, some w51, some w15, none, some w289, some w1273, some w124, some w88,
  none, none, none, some w8471, none, some w9225, none, none, some w4368, some w176, none, none,
  none, none, some w201, some w986, some w2148, some w266, some w1116, some w920, none, none, none, none,
  none, some w146, some w86, none, some w1288, some w1359, none, none, none, none, none, none,
  some w159, some w5837, some w2151, some w9407, none, none, none, none, none, none, none, some w200,
  some w7394, some w10362, none, none, none, none, none, none, none, none, some w234, some w6513,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1992
]
private def group55_pathWords62 : PathTable 10 := ⟨#[
  0, 153168078145, 251665982785, 298089816865, 0, 444690801985, 517983069505, 0, 662270608705,
  0, 0, 0, 251665994770, 298089816850, 361107130210, 444690797650, 517982995810, 0,
  662251603810, 728121033010, 0, 0, 0, 279800416675, 361086028195, 0, 507364346275,
  0, 0, 728120841235, 0, 0, 0, 0, 371390558740, 444690797140,
  508292641300, 0, 662249568340, 728121025300, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 728120832325, 0, 0, 0, 0,
  0, 0, 517982995750, 0, 662265157750, 0, 0, 0, 0,
  0, 0, 0, 0, 591146537575, 0, 728085115495, 0, 0,
  0, 0, 0, 0, 0, 0, 662251579000, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700420614025,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630613553, 23211909921, 26368116033, 31768290081, 36946732353,
  0, 45507564081, 0, 0, 0, 18630613554, 23211909906, 0, 31768290066,
  36946658658, 40926265650, 45507564562, 0, 0, 0, 17488513443, 0, 26328009123,
  0, 0, 40926073875, 45507564051, 0, 0, 0, 0, 23211909908,
  27256304148, 31768290068, 36946650708, 40926257940, 45507564052, 0, 0, 0, 0,
  0, 27793174821, 32373940549, 0, 40926064965, 45507551557, 0, 0, 0,
  0, 0, 0, 32373936726, 36946658598, 41390594166, 45505319718, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 40890348135, 45505319527, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43776288376,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736866697
]⟩

private def group55_seed62 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901592529551, group55_pathWords62, 3, [8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group55_pathWords62.checked 17901592529551 = true from checked_of_cells (cells := group55_pathCells62) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group55_pathCells63 : List (Option (WordWitness 10)) := [
  none, some w2905, none, some w3, none, none, some w634, none, some w6573, some w3205, none, none,
  some w26, some w2, some w698, some w477, some w793, none, some w7007, some w50, none, none, none, none,
  some w609, none, some w6989, none, none, some w56, none, none, none, none, some w27, none,
  some w699, none, some w32155, some w397, none, none, none, none, none, some w31, none, none,
  none, some w800, none, none, none, none, none, none, some w2772, none, some w813, none,
  none, none, none, none, none, none, none, some w2915, none, some w6599, none, none,
  none, none, none, none, none, none, some w2922, none, none, none, none, none,
  none, none, none, none, none, some w2925, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w14, some w2252, some w275, some w1067,
  some w13135, some w141, none, none, none, some w51, some w15, none, some w289, some w1273, some w124, some w142,
  none, none, none, some w8471, none, some w9225, none, none, some w123, some w93, none, none,
  none, none, some w201, some w986, some w2148, some w4165, some w684, some w29323, none, none, none, none,
  none, some w239, some w86, none, some w1288, some w919, none, none, none, none, none, none,
  some w232, some w3843, some w4612, some w9407, none, none, none, none, none, none, none, some w268,
  some w4817, some w7993, none, none, none, none, none, none, none, none, some w337, some w3685,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w24833, some w12730,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1992
]
private def group55_pathWords63 : PathTable 10 := ⟨#[
  0, 165232129345, 0, 298089816865, 0, 0, 517983069505, 0, 662270608705,
  728120833345, 0, 0, 251665994770, 298089816850, 361107130210, 444690813970, 517982995810, 0,
  662251603810, 728121033010, 0, 0, 0, 0, 361086028195, 0, 507364346275,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  508292641300, 0, 662323028500, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 728120832325, 0, 0, 0, 0,
  0, 0, 517983256870, 0, 662265157750, 0, 0, 0, 0,
  0, 0, 0, 0, 591150715495, 0, 728085115495, 0, 0,
  0, 0, 0, 0, 0, 0, 662318425720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 701490161545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211909921, 27793175873, 31768290081, 36946732353,
  41395189281, 45507564321, 0, 0, 0, 18630613554, 23211909906, 0, 31768290066,
  36946658658, 40926265650, 45507564306, 0, 0, 0, 17488513443, 0, 26328009123,
  0, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211909908,
  27256304148, 31768290068, 36946928148, 40926261780, 43847737876, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 0, 40926064965, 45507551541, 0, 0, 0,
  0, 0, 0, 32373937238, 36946919718, 41390725238, 45505319718, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41394901607, 45505253991, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43843135096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2587189780, 2844078612, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736866697
]⟩

private def group55_seed63 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901592529679, group55_pathWords63, 3, [3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group55_pathWords63.checked 17901592529679 = true from checked_of_cells (cells := group55_pathCells63) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

def batch7 : Array (CliqueBoxSeed 10 3 7 8 (by decide)) :=
  #[group55_seed0, group55_seed1, group55_seed2, group55_seed3, group55_seed4, group55_seed5, group55_seed6, group55_seed7, group55_seed8, group55_seed9, group55_seed10, group55_seed11, group55_seed12, group55_seed13, group55_seed14, group55_seed15, group55_seed16, group55_seed17, group55_seed18, group55_seed19, group55_seed20, group55_seed21, group55_seed22, group55_seed23, group55_seed24, group55_seed25, group55_seed26, group55_seed27, group55_seed28, group55_seed29, group55_seed30, group55_seed31, group55_seed32, group55_seed33, group55_seed34, group55_seed35, group55_seed36, group55_seed37, group55_seed38, group55_seed39, group55_seed40, group55_seed41, group55_seed42, group55_seed43, group55_seed44, group55_seed45, group55_seed46, group55_seed47, group55_seed48, group55_seed49, group55_seed50, group55_seed51, group55_seed52, group55_seed53, group55_seed54, group55_seed55, group55_seed56, group55_seed57, group55_seed58, group55_seed59, group55_seed60, group55_seed61, group55_seed62, group55_seed63]

end RamseyC11.CliqueProfiles.Ear3Length8
end
