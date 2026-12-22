module
import all RamseyC11.EightEdgeEars.Part01
import all RamseyC11.CliqueEarChecking
import all RamseyC11.FiveClique.Part02
import all RamseyC11.TriangleFree.Part01

import all RamseyC11.EightEdgeEars.Part04Segment002


section
namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 8192
set_option maxHeartbeats 0

open ExactPathReplay TrianglePathBank

private def group5_pathCells0 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w974, none, some w59, some w147, some w388, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w25,
  none, none, some w205, some w28, some w2225, some w0, none, none, none, none, some w7, none,
  some w265, none, some w1658, none, none, none, none, none, none, some w4, some w1456, some w118,
  some w8723, some w18, none, none, none, none, none, none, some w5, none, some w126, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w209, some w14, none, some w749, some w3162,
  some w4607, some w41, none, none, some w17, some w51, some w15, none, some w254, none, some w3067, none,
  none, none, none, some w158, some w111, none, some w1271, some w2979, some w16, some w92, none, none,
  none, none, some w73, some w22, some w2022, some w2544, some w10281, some w165, none, none, none, none,
  none, some w87, some w21, some w11428, some w160, some w475, none, none, none, none, none, none,
  some w96, some w471, some w1068, none, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2429, some w4975, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w4319
]
private def group5_pathWords0 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361491887665, 0, 517983327265, 591218950705, 654885409825,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 0, 517986402835,
  591218950675, 654888485395, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517981943380, 0, 654884025940, 0, 0, 0, 0, 0, 0,
  444690797125, 517986259525, 591218807365, 654888342085, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613537, 23211909921, 0, 32374150177, 36410119201,
  40930530337, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 32373957954,
  0, 40930338114, 0, 0, 0, 0, 18630613539, 23211909651, 0,
  32374150179, 36413194771, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32374141220, 36951175460, 40930521380, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36413051461, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32373941334, 36409779286, 40930321494, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2271416901, 2590184005, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2585867896
]⟩

private def group5_seed0 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨24636067697175, group5_pathWords0, 3, [4, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group5_pathWords0.checked 24636067697175 = true from checked_of_cells (cells := group5_pathCells0) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells1 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w697, some w8004, none, some w713, some w76, some w4429, some w13, none, none,
  none, none, none, none, some w712, some w75, some w4428, some w12, none, none, none, some w25,
  some w744, none, none, none, none, none, none, none, none, none, some w77, none,
  none, none, none, none, none, none, none, none, none, some w66, some w1405, none,
  some w1029, none, none, none, none, none, none, none, some w74, none, some w525, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w2071, some w2439, some w209, some w7312, none, some w10194, some w5830,
  some w80, some w1275, none, none, some w183, none, none, none, some w11391, some w5829, some w85, some w1349,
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
private def group5_pathWords1 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816625, 362514326065, 0, 517986403105, 591218950945, 654888485665,
  728121033505, 0, 0, 0, 0, 0, 0, 517986403090, 591218950930,
  654888485650, 728121033490, 0, 0, 0, 298089816595, 362514326035, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 517981942885, 0, 654825362245, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 654884025430, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157105, 14067210785, 18630613537, 22657145377, 0, 32374145825, 36413195041,
  40926266145, 45507560225, 0, 0, 14049315234, 0, 0, 0, 32374145810,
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

private def group5_seed1 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨24361189794343, group5_pathWords1, 3, [0, 1, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 16
  validPaths := (show group5_pathWords1.checked 24361189794343 = true from checked_of_cells (cells := group5_pathCells1) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells2 : List (Option (WordWitness 10)) := [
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
  none, none, none, none, none, none, none, none, none, none, none, some w14642,
  some w3516, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w10053
]
private def group5_pathWords2 : PathTable 10 := ⟨#[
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
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2275824659, 2557911571, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2590327160
]⟩

private def group5_seed2 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨24636067725839, group5_pathWords2, 3, [2, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 16
  validPaths := (show group5_pathWords2.checked 24636067725839 = true from checked_of_cells (cells := group5_pathCells2) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells3 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w1776, none, some w994, some w713, some w76, some w4429, some w13, none, none,
  none, some w1775, none, none, some w712, some w75, some w4428, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, none,
  none, some w426, some w6569, none, none, none, none, none, none, some w66, none, none,
  some w1029, none, none, none, none, none, none, none, some w74, none, some w525, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w209, some w2441, none, some w5822, some w5830,
  some w80, some w449, none, none, some w183, some w5238, some w2594, some w1725, some w2335, some w5829, some w85, some w204,
  none, none, none, some w158, some w111, none, none, none, none, none, none, none,
  none, none, some w264, some w168, none, some w1522, some w1524, none, none, none, none, none,
  none, some w308, some w169, some w1504, some w1767, none, none, none, none, none, none, none,
  some w336, some w1674, some w2505, none, none, none, none, none, none, none, none, some w385,
  some w167, none, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w17259, none, none,
  none, some w1021, some w3812, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w6854, some w5221, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w9153
]
private def group5_pathWords3 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298141119265, 0, 434923674145, 517986403105, 591218950945, 654888485665,
  728121033505, 0, 0, 0, 298141119250, 0, 0, 517986403090, 591218950930,
  654888485650, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 591129704020, 654765631060, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 654825362245, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 654884025430, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613537, 23263212321, 0, 32374150193, 36413195041,
  40926266145, 45507564593, 0, 0, 14049315234, 18633819954, 23263212306, 27182729634, 32374150194,
  36413195026, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 0, 36945753684, 40926585140, 0, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36350071621, 40930251589, 0, 0, 0, 0,
  0, 0, 0, 32373879894, 36408734806, 40930260054, 0, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1164604178, 0, 0,
  0, 2271560466, 2590327570, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271879476, 2558140724, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2590327672
]⟩

private def group5_seed3 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨24361189917223, group5_pathWords3, 3, [1, 3, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group5_pathWords3.checked 24361189917223 = true from checked_of_cells (cells := group5_pathCells3) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells4 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, some w7440, some w9425, some w977, some w1028, some w6572, some w50, none, none, none, some w30215,
  none, none, some w1038, some w1135, some w7005, some w56, none, none, none, none, some w27, none,
  some w8690, some w15640, none, some w461, none, none, none, none, none, some w31, none, none,
  some w834, none, none, none, none, none, none, none, some w34, none, some w978, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w14, none, none, none,
  none, none, none, none, none, some w26183, some w15, none, some w1445, some w1903, some w7947, some w88,
  none, none, none, some w26184, some w26515, some w12850, some w1446, some w1744, some w10282, some w93, none, none,
  none, none, some w201, some w82, some w10184, some w15205, some w1315, some w1746, none, none, none, none,
  none, some w239, some w86, some w1422, some w1726, some w1203, none, none, none, none, none, none,
  some w232, some w1551, some w4606, none, none, none, none, none, none, none, none, some w268,
  some w113, none, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2800, none, none, none, some w14642,
  none, none, none, none, none, none, none, none, none, some w8416
]
private def group5_pathWords4 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 361205557810, 434892208690, 517986402610, 591218950450,
  654888485170, 728121033010, 0, 0, 0, 298139029795, 0, 0, 517986402595,
  591218950435, 654888485155, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517831108180, 588716340820, 0, 700643309140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 654825431365, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 654885131350, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211909921, 0, 0, 0,
  0, 0, 0, 0, 0, 18633689362, 23211909906, 0, 32374150162,
  36951184402, 40930530322, 45507564562, 0, 0, 0, 18633689363, 23261122851, 27180763043,
  32374150163, 36951184403, 40930530323, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 32364537428, 36796266068, 40926589460, 43781748308, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36350140741, 40930320709, 43790206821, 0, 0, 0,
  0, 0, 0, 32373937238, 36409840726, 40930317398, 0, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1164413203, 0,
  0, 0, 2275824659, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271883796
]⟩

private def group5_seed4 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨24498897175055, group5_pathWords4, 3, [2, 3, 7]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group5_pathWords4.checked 24498897175055 = true from checked_of_cells (cells := group5_pathCells4) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells5 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w30218, some w7441, some w5885, some w713, some w76, some w4429, some w13, none, none,
  none, some w30217, none, none, some w712, some w75, some w4428, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, none,
  some w5333, some w5341, none, some w419, none, none, none, none, none, some w66, none, none,
  some w1029, none, none, none, none, none, none, none, some w74, none, some w525, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w116, some w26518, none, some w1901, some w5830,
  some w80, some w449, none, none, some w183, some w121, some w26517, some w7863, some w2335, some w5829, some w85, some w204,
  none, none, none, some w158, some w111, none, none, none, none, none, none, none,
  none, none, some w264, some w168, some w9269, some w7371, some w1524, some w1036, none, none, none, none,
  none, some w308, some w169, some w1504, some w1767, some w1110, none, none, none, none, none, none,
  some w336, some w1674, some w2505, none, none, none, none, none, none, none, none, some w385,
  some w167, none, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w17262, none, none,
  none, some w1021, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w6854
]
private def group5_pathWords5 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298139030305, 361742428705, 434925763105, 517986403105, 591218950945, 654888485665,
  728121033505, 0, 0, 0, 298139030290, 0, 0, 517986403090, 591218950930,
  654888485650, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  517863548500, 589235385940, 0, 696113460820, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 654825362245, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 654884025430, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611745, 23261123361, 0, 31763700257, 36413195041,
  40926266145, 45507564593, 0, 0, 14049315234, 18630611730, 23261123346, 27182860194, 32374150194,
  36413195026, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 32366569044, 36828771924, 40926585140, 43546867284, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36350071621, 40930251589, 43507091301, 0, 0, 0,
  0, 0, 0, 32373879894, 36408734806, 40930260054, 0, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1164612370, 0, 0,
  0, 2271560466, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271879476
]⟩

private def group5_seed5 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨24362263527975, group5_pathWords5, 3, [1, 3, 7]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group5_pathWords5.checked 24362263527975 = true from checked_of_cells (cells := group5_pathCells5) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells6 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, none, some w713, some w76, some w4429, some w13, none, none,
  none, some w2, none, none, some w712, some w75, some w4428, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, none,
  none, none, none, none, none, none, none, none, none, some w66, none, some w6997,
  some w1029, none, none, none, none, none, none, none, some w74, some w5618, some w525, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, some w1212, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1401, none, none, none, none, none, some w914,
  some w80, some w982, none, none, none, none, none, none, none, some w988, some w85, some w1015,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w1433, none, none,
  none, none, none, none, none, none, none, none, none, some w4530, none, none,
  none, none, none, some w250, some w2327, some w2663, none, none, none, none, none, none,
  none, some w1021, some w6067, some w6876, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1868, some w1595, none, none, none, none, none, none, none, none,
  none, some w5224
]
private def group5_pathWords6 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 0, 517986403105, 591218950945, 654888485665,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 517986403090, 591218950930,
  654888485650, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 590400852805, 654825362245, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 590459515990, 654884025430, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 696108017560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11433038897, 0, 0, 0, 0, 0, 36899734305,
  40926266145, 45489668897, 0, 0, 0, 0, 0, 0, 0,
  36899734290, 40926266130, 45489668882, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751097, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 712397873, 0, 0, 0, 0, 0,
  2271560481, 2539995937, 2808431393, 0, 0, 0, 0, 0, 0,
  0, 2271560466, 2539995922, 2808431378, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2587121272,
  2721339000, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2721339001
]⟩

private def group5_seed6 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨24653247562279, group5_pathWords6, 2, [0, 1, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 16
  validPaths := (show group5_pathWords6.checked 24653247562279 = true from checked_of_cells (cells := group5_pathCells6) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells7 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, some w152, none, none, none,
  some w26, some w2, some w769, none, some w977, some w1028, some w151, some w50, none, none, none, none,
  some w1010, none, some w1038, some w1135, some w7005, some w56, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, none, none,
  some w834, none, none, none, none, none, none, none, some w34, none, some w978, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w14, none, none, some w290,
  some w2985, none, none, none, none, some w51, some w15, some w2076, some w1445, some w292, some w7947, some w88,
  none, none, none, none, some w1598, some w2288, some w1446, some w1744, some w10282, some w93, none, none,
  none, none, some w201, some w82, none, none, some w1315, none, none, none, none, none,
  none, some w239, some w86, some w1422, some w1726, none, none, none, none, none, none, none,
  some w232, some w1551, some w4606, none, none, none, none, none, none, none, none, some w268,
  some w113, none, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w23739, none,
  none, none, some w2870, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w12623
]
private def group5_pathWords7 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 654820287265,
  0, 0, 0, 251665994770, 298089816850, 371390562610, 0, 517986402610, 591218950450,
  654820287250, 728121033010, 0, 0, 0, 0, 371390562595, 0, 517986402595,
  591218950435, 654888485155, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 654825431365, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 654885131350, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211909921, 0, 0, 36344996641,
  40926267953, 0, 0, 0, 0, 18630613554, 23211909906, 27793178930, 32374150162,
  36344996626, 40930530322, 45507564562, 0, 0, 0, 0, 23211910163, 27793178915,
  32374150163, 36951184403, 40930530323, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 0, 0, 40926589460, 0, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36350140741, 40930320709, 0, 0, 0, 0,
  0, 0, 0, 32373937238, 36409840726, 40930317398, 0, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1450852658, 0,
  0, 0, 2557911826, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2558144837
]⟩

private def group5_seed7 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨25048384553487, group5_pathWords7, 3, [1, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group5_pathWords7.checked 25048384553487 = true from checked_of_cells (cells := group5_pathCells7) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells8 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w697, some w592, none, some w713, some w76, some w4429, some w13, none, none,
  none, none, some w591, none, some w712, some w75, some w4428, some w12, none, none, none, some w25,
  none, none, none, none, some w541, none, none, none, none, none, some w77, none,
  none, none, none, none, none, none, none, none, none, some w66, none, none,
  some w1029, none, none, none, none, none, none, none, some w74, none, some w525, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w209, some w1282, some w1142, some w5822, some w5830,
  some w80, some w449, none, none, some w183, none, some w5525, some w1128, some w2335, some w5829, some w85, some w204,
  none, none, none, some w158, some w111, none, none, some w957, some w2079, none, none, none,
  none, none, some w264, some w168, none, none, some w1524, none, none, none, none, none,
  none, some w308, some w169, some w1504, some w1767, none, none, none, none, none, none, none,
  some w336, some w1674, some w2505, none, none, none, none, none, none, none, none, some w385,
  some w167, none, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w17323, none, none, none, some w2283, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w12621
]
private def group5_pathWords8 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816625, 371390563105, 0, 517986403105, 591218950945, 654888485665,
  728121033505, 0, 0, 0, 0, 371390563090, 0, 517986403090, 591218950930,
  654888485650, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 654820286995, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 654825362245, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 654884025430, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613537, 23211909681, 27793179425, 32374150193, 36413195041,
  40926266145, 45507564593, 0, 0, 14049315234, 0, 23211910194, 27793179410, 32374150194,
  36413195026, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 0,
  0, 36344996371, 40926267939, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 0, 0, 40926585140, 0, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36350071621, 40930251589, 0, 0, 0, 0,
  0, 0, 0, 32373879894, 36408734806, 40930260054, 0, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450853153, 0, 0,
  0, 2590327585, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2558141253
]⟩

private def group5_seed8 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨24910945600039, group5_pathWords8, 3, [0, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group5_pathWords8.checked 24910945600039 = true from checked_of_cells (cells := group5_pathCells8) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells9 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w120, some w713, some w76, some w4429, some w13, none, none,
  none, some w2, none, some w119, some w712, some w75, some w4428, some w12, none, none, none, none,
  none, some w63, some w205, some w28, some w2225, some w0, none, none, none, none, some w7, none,
  none, none, some w122, none, none, none, none, none, none, some w4, none, none,
  some w263, none, none, none, none, none, none, none, some w5, none, some w126, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w139, some w14, some w448, some w1260, some w5830,
  some w80, some w41, none, none, some w17, some w51, some w15, some w4779, some w1259, some w5829, some w85, some w204,
  none, none, none, none, none, some w1321, some w424, some w2979, some w16, some w92, none, none,
  none, none, some w73, some w22, none, some w502, some w639, none, none, none, none, none,
  none, some w87, some w21, some w618, some w583, none, none, none, none, none, none, none,
  some w96, some w471, some w1068, none, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1223,
  some w2872, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1868
]
private def group5_pathWords9 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 444690940705, 517986403105, 591218950945, 654888485665,
  728121033505, 0, 0, 0, 298089816850, 0, 444690940690, 517986403090, 591218950930,
  654888485650, 728121033490, 0, 0, 0, 0, 0, 444690940435, 517986402835,
  591218950675, 654888485395, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 654820651300, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 23211909921, 27793175585, 32374080289, 36413195041,
  40926266145, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27793183794, 32374080274,
  36413195026, 40926266130, 45507564594, 0, 0, 0, 0, 0, 27793183779,
  32374080019, 36413194771, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36345360676, 40926589220, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36350136901, 40930316869, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36409779286, 40930321494, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2271560211, 2590327315, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2587121272
]⟩

private def group5_seed9 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨25598140367415, group5_pathWords9, 3, [2, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group5_pathWords9.checked 25598140367415 = true from checked_of_cells (cells := group5_pathCells9) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells10 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, some w390, some w147, some w2224, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, some w63, some w205, some w28, some w2225, some w0, none, none, none, none, some w7, some w852,
  some w1985, some w630, some w13413, some w67, none, none, none, none, none, some w4, none, none,
  some w263, none, none, none, none, none, none, none, some w5, none, some w126, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w139, some w14, some w1601, some w2293, some w1707,
  some w15309, some w141, none, none, some w17, some w51, some w15, some w1600, some w2292, some w1706, some w15308, some w142,
  none, none, none, none, none, some w1321, some w424, some w2979, some w16, some w92, none, none,
  none, none, some w73, some w22, some w2021, some w13004, some w162, some w365, none, none, none, none,
  none, some w87, some w21, some w618, some w583, none, none, none, none, none, none, none,
  some w96, some w471, some w1068, none, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, none, none, some w772, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w612
]
private def group5_pathWords10 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 517986402865, 591218950705, 654825444385,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 444690940435, 517986402835,
  591218950675, 654888485395, 728121033235, 0, 0, 0, 0, 371390558500, 444690936100,
  517986398500, 591218946340, 654888481060, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 23211909921, 27793183521, 32374149921, 36951184161,
  40930530081, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27793183506, 32374149906,
  36951184146, 40930530066, 45507564306, 0, 0, 0, 0, 0, 27793183779,
  32374080019, 36413194771, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32374075684, 36413190436, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36350136901, 40930316869, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36409779286, 40930321494, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 0,
  0, 2557891361, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2586911830
]⟩

private def group5_seed10 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨25598140367639, group5_pathWords10, 3, [0, 5, 8]⟩
  ears := ⟨#[

]⟩
  edges := 18
  validPaths := (show group5_pathWords10.checked 25598140367639 = true from checked_of_cells (cells := group5_pathCells10) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells11 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w231, some w390, some w147, some w3882, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w310,
  none, some w63, some w205, some w28, some w2225, some w0, none, none, none, none, some w7, none,
  some w72, none, some w122, none, none, none, none, none, none, some w4, none, none,
  some w263, none, none, none, none, none, none, none, some w5, none, some w126, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3822, some w14, some w987, some w749, some w837,
  some w353, some w41, none, none, some w17, some w51, some w15, none, none, none, some w363, none,
  none, none, none, some w4564, some w2667, some w1321, some w424, some w2979, some w16, some w92, none, none,
  none, none, some w73, some w22, some w582, some w502, some w639, none, none, none, none, none,
  none, some w87, some w21, some w618, some w583, none, none, none, none, none, none, none,
  some w96, some w471, some w1068, none, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1223,
  some w2872, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1966
]
private def group5_pathWords11 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 444690940465, 517986402865, 591218950705, 654888485425,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 299196965395, 0, 444690940435, 517986402835,
  591218950675, 654888485395, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 654820651300, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18699810337, 23211909921, 27793183777, 32374150177, 36951184417,
  40926290721, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  0, 40926290706, 0, 0, 0, 0, 18699810339, 24319058451, 27793183779,
  32374080019, 36413194771, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32373941844, 36345360676, 40926589220, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36350136901, 40930316869, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36409779286, 40930321494, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2271560211, 2590327315, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586912376
]⟩

private def group5_seed11 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨25598140369431, group5_pathWords11, 3, [2, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group5_pathWords11.checked 25598140369431 = true from checked_of_cells (cells := group5_pathCells11) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells12 : List (Option (WordWitness 10)) := [
  none, some w632, some w15511, some w241, none, some w231, some w390, some w147, some w3882, some w11, none, none,
  none, some w240, none, none, none, none, none, none, none, none, none, none,
  none, some w63, some w205, some w28, some w2225, some w0, none, none, none, none, some w125, none,
  some w145, none, some w565, none, none, none, none, none, none, none, some w1456, some w118,
  some w8723, some w18, none, none, none, none, none, none, some w225, none, some w951, none,
  none, none, none, none, none, none, none, some w331, none, none, none, none,
  none, none, none, none, none, none, some w567, none, none, none, none, none,
  none, none, none, none, none, some w909, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w6444, some w2492, some w987, some w3161, some w837,
  some w15307, some w41, none, none, some w14884, some w3823, some w2491, none, some w3160, none, some w15306, none,
  none, none, none, none, none, some w1321, some w424, some w2979, some w16, some w92, none, none,
  none, none, some w4772, none, some w2022, some w15200, some w10281, some w165, none, none, none, none,
  none, none, some w27421, some w11428, some w160, some w475, none, none, none, none, none, none,
  some w5008, some w15199, some w18912, none, none, none, none, none, none, none, none, some w5022,
  some w3168, none, none, none, none, none, none, none, none, none, some w5038, some w2990,
  none, none, none, none, none, none, none, none, none, some w5293, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w12474,
  none, none, none, none, some w17679, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w6416
]
private def group5_pathWords12 : PathTable 10 := ⟨#[
  0, 156138763825, 233951613985, 299196965665, 0, 444690940465, 517986402865, 591218950705, 654888485425,
  728121033265, 0, 0, 0, 299196965650, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 444690940435, 517986402835,
  591218950675, 654888485395, 728121033235, 0, 0, 0, 0, 389104939300, 0,
  517985415460, 0, 654887498020, 0, 0, 0, 0, 0, 0,
  0, 517986259525, 591218807365, 654888342085, 728120889925, 0, 0, 0, 0,
  0, 0, 517985280310, 0, 654887362870, 0, 0, 0, 0,
  0, 0, 0, 0, 591183090535, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662836426360, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 709778171785,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18699810353, 24319058721, 27793183777, 32374088481, 36951184417,
  40930468641, 45507564577, 0, 0, 14621975874, 18699810354, 24319058706, 0, 32374088466,
  0, 40930468626, 0, 0, 0, 0, 0, 0, 27793183779,
  32374080019, 36413194771, 40926265875, 45507564579, 0, 0, 0, 0, 24319058724,
  0, 32374141220, 36412207396, 40930521380, 45507555620, 0, 0, 0, 0,
  0, 0, 32374141509, 36413051461, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32374080054, 36412072246, 40930460214, 0, 0, 0,
  0, 0, 0, 0, 0, 36948943719, 41427276647, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41427285624, 44361135736,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44361279369, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1168597793, 0, 0, 0,
  0, 2558157601, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2589339940
]⟩

private def group5_seed12 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨25323262464535, group5_pathWords12, 3, [0, 3, 8]⟩
  ears := ⟨#[

]⟩
  edges := 18
  validPaths := (show group5_pathWords12.checked 25323262464535 = true from checked_of_cells (cells := group5_pathCells12) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells13 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w231, some w390, some w147, some w3882, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w2155,
  none, some w63, some w205, some w28, some w2225, some w0, none, none, none, none, some w7, none,
  none, some w97, some w122, none, none, none, none, none, none, some w4, none, none,
  some w263, none, none, none, none, none, none, none, some w5, none, some w126, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3968, some w14, some w987, some w749, some w837,
  some w353, some w41, none, none, some w17, some w51, some w15, none, none, none, some w363, none,
  none, none, none, some w2286, some w3653, some w2886, some w424, some w2979, some w16, some w92, none, none,
  none, none, some w73, some w22, none, some w502, some w639, none, none, none, none, none,
  none, some w87, some w21, some w618, some w583, none, none, none, none, none, none, none,
  some w96, some w471, some w1068, none, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1223,
  some w2872, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w6863
]
private def group5_pathWords13 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690940465, 517986402865, 591218950705, 654888485425,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298141118995, 0, 444690940435, 517986402835,
  591218950675, 654888485395, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 654820651300, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18633819937, 23211909921, 27793183777, 32374150177, 36951184417,
  40926290721, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  0, 40926290706, 0, 0, 0, 0, 18699809299, 23263212051, 27289743891,
  32374080019, 36413194771, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36345360676, 40926589220, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36350136901, 40930316869, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36409779286, 40930321494, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2271560211, 2590327315, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2590327416
]⟩

private def group5_seed13 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨25598140432919, group5_pathWords13, 3, [2, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group5_pathWords13.checked 25598140432919 = true from checked_of_cells (cells := group5_pathCells13) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells14 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w231, some w390, some w147, some w3882, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w664,
  none, some w63, some w205, some w28, some w2225, some w0, none, none, none, none, some w7, none,
  none, none, some w122, none, none, none, none, none, none, some w4, none, none,
  some w263, none, none, none, none, none, none, none, some w5, none, some w126, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w4768, some w14, some w987, some w749, some w837,
  some w353, some w41, none, none, some w17, some w51, some w15, none, none, none, some w363, none,
  none, none, none, some w12798, some w3269, some w1321, some w424, some w2979, some w16, some w92, none, none,
  none, none, some w73, some w22, some w6466, some w502, some w639, some w326, none, none, none, none,
  none, some w87, some w21, some w618, some w583, none, none, none, none, none, none, none,
  some w96, some w471, some w1068, none, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1223,
  some w2872, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w7811
]
private def group5_pathWords14 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690940465, 517986402865, 591218950705, 654888485425,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298091905555, 0, 444690940435, 517986402835,
  591218950675, 654888485395, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 654820651300, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630744097, 23211909921, 27793183777, 32374150177, 36951184417,
  40926290721, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  0, 40926290706, 0, 0, 0, 0, 18696602131, 23213998611, 27793183779,
  32374080019, 36413194771, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32247096916, 36345360676, 40926589220, 43774408276, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36350136901, 40930316869, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36409779286, 40930321494, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2271560211, 2590327315, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2591446056
]⟩

private def group5_seed14 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨25598144561687, group5_pathWords14, 3, [2, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group5_pathWords14.checked 25598144561687 = true from checked_of_cells (cells := group5_pathCells14) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells15 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, none, some w788, some w977, some w1028, some w6572, some w50, none, none, none, some w25,
  none, some w731, some w1038, some w1135, some w7005, some w56, none, none, none, none, some w27, none,
  none, none, some w550, none, none, none, none, none, none, some w31, none, none,
  some w834, none, none, none, none, none, none, none, some w34, none, some w978, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w209, some w14, none, none, none,
  some w353, none, none, none, none, some w51, some w15, some w1343, some w1445, some w1903, some w363, some w88,
  none, none, none, some w158, some w111, some w1354, some w1446, some w1744, some w1167, some w93, none, none,
  none, none, some w563, some w82, none, some w997, some w1315, none, none, none, none, none,
  none, some w675, some w86, some w1422, some w1726, none, none, none, none, none, none, none,
  some w725, some w1551, some w4370, none, none, none, none, none, none, none, none, some w781,
  some w113, none, none, none, none, none, none, none, none, none, some w768, some w114,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1385, none, none,
  some w3516, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1165
]
private def group5_pathWords15 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 444690940210, 517986402610, 591218950450,
  654888485170, 728121033010, 0, 0, 0, 298089816595, 0, 444690940195, 517986402595,
  591218950435, 654888485155, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 654820651540, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 654825431365, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 654885131350, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630613537, 23211909921, 0, 0, 0,
  40926290721, 0, 0, 0, 0, 18630613554, 23211909906, 27793183762, 32374150162,
  36951184402, 40926290706, 45507564562, 0, 0, 0, 18630613539, 23211909651, 27793183763,
  32374150163, 36951184403, 40926290451, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 0, 36345360916, 40926589460, 0, 0, 0, 0, 0,
  0, 27793170757, 32373940549, 36350140741, 40930320709, 0, 0, 0, 0,
  0, 0, 0, 32373871702, 36409840726, 40930251862, 0, 0, 0,
  0, 0, 0, 0, 0, 36945610087, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373947512, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507869577, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1737073171, 0, 0, 2557911571, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2586973270
]⟩

private def group5_seed15 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨25735579320847, group5_pathWords15, 3, [2, 5, 8]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group5_pathWords15.checked 25735579320847 = true from checked_of_cells (cells := group5_pathCells15) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells16 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w120, some w713, some w76, some w4429, some w13, none, none,
  none, some w2, none, some w119, some w712, some w75, some w4428, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, none,
  none, none, some w428, none, none, none, none, none, none, some w66, none, none,
  some w1029, none, none, none, none, none, none, none, some w74, none, some w525, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w209, some w14, some w7331, some w1260, some w5830,
  some w80, some w449, none, none, some w183, some w51, some w15, some w4779, some w1259, some w5829, some w85, some w204,
  none, none, none, some w158, some w111, none, none, none, some w1167, none, none, none,
  none, none, some w264, some w168, none, some w1584, some w1524, none, none, none, none, none,
  none, some w308, some w169, some w1504, some w1767, none, none, none, none, none, none, none,
  some w336, some w1674, some w2505, none, none, none, none, none, none, none, none, some w385,
  some w167, none, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1021, some w3812, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1868
]
private def group5_pathWords16 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 444690940705, 517986403105, 591218950945, 654888485665,
  728121033505, 0, 0, 0, 298089816850, 0, 444690940690, 517986403090, 591218950930,
  654888485650, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 0, 654820647220, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 654825362245, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 654884025430, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613537, 23211909921, 27793183793, 32374080289, 36413195041,
  40926266145, 45507564593, 0, 0, 14049315234, 18630613554, 23211909906, 27793183794, 32374080274,
  36413195026, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 0,
  0, 0, 40926290451, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 0, 36345356596, 40926585140, 0, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36350071621, 40930251589, 0, 0, 0, 0,
  0, 0, 0, 32373879894, 36408734806, 40930260054, 0, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2271560466, 2590327570, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2587121272
]⟩

private def group5_seed16 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨25735579320871, group5_pathWords16, 3, [1, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group5_pathWords16.checked 25735579320871 = true from checked_of_cells (cells := group5_pathCells16) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells17 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w100, none, none, some w460, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w184, some w0, none, none, none, none, some w7, none,
  some w72, none, some w2006, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w14, some w5813, some w281, none,
  some w3291, some w141, none, none, some w17, some w399, some w15, some w373, none, none, some w3853, some w142,
  none, none, none, none, some w319, none, none, none, some w16, some w465, none, none,
  none, none, some w581, some w22, some w1620, some w266, some w162, some w3071, none, none, none, none,
  none, some w720, some w21, none, some w15361, some w919, none, none, none, none, none, none,
  some w1283, some w23, some w756, none, none, none, none, none, none, none, none, some w1468,
  some w18918, none, none, none, none, none, none, none, none, none, some w1711, some w37,
  none, none, none, none, none, none, none, none, none, some w1874, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w772, some w6080, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1231
]
private def group5_pathWords17 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 444690813985, 0, 0, 663696523825,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 663696519460, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23211909921, 27793773601, 32373953569, 0,
  41481032481, 45507564321, 0, 0, 15729124674, 18630615826, 23211909906, 27793175874, 0,
  0, 41481032466, 45507564306, 0, 0, 0, 0, 22588918179, 0,
  0, 0, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27793174820, 32373954084, 36946650708, 40926261540, 45221228836, 0, 0, 0, 0,
  0, 27793756741, 32373936709, 0, 41481019701, 45507551541, 0, 0, 0,
  0, 0, 0, 32373953574, 36946650198, 40973182038, 0, 0, 0,
  0, 0, 0, 0, 0, 36946920039, 40973451879, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41394906744, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43843217289, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2557891361, 2826326817, 0, 0, 0, 0, 0, 0,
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

private def group5_seed17 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697651997463, group5_pathWords17, 3, [0, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group5_pathWords17.checked 26697651997463 = true from checked_of_cells (cells := group5_pathCells17) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells18 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, some w59, none, some w460, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w184, some w0, none, none, none, none, some w7, some w109,
  some w72, none, some w6578, some w801, none, none, none, none, none, some w4, none, none,
  some w1531, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w372, some w14, none, none, none,
  some w2816, some w41, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w581, none, none, none, some w2152, some w165, none, none, none, none,
  none, none, none, none, some w6951, some w897, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w12462,
  some w2869, none, none, none, some w2960, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w4963, none, none, none, some w1442, some w7291,
  none, none, none, none, none, none, none, none, some w10039, some w12697, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1231
]
private def group5_pathWords18 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 517983327265, 0, 663696523825,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  517982987860, 0, 663696380500, 728120889940, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 663696380485, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630615841, 23211909921, 0, 0, 0,
  40973521953, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211946276,
  0, 0, 0, 41481023780, 45507555620, 0, 0, 0, 0,
  0, 0, 0, 0, 41481023781, 45507555621, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1114081841, 1450746657, 0, 0,
  0, 2592564001, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450746660, 0, 0, 0, 2557882660, 2826318116, 0, 0, 0,
  0, 0, 0, 0, 0, 2557882661, 2826318117, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735892361
]⟩

private def group5_seed18 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697652001431, group5_pathWords18, 2, [0, 3, 4, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group5_pathWords18.checked 26697652001431 = true from checked_of_cells (cells := group5_pathCells18) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells19 : List (Option (WordWitness 10)) := [
  none, some w1452, some w1, some w3, some w137, none, some w59, none, some w460, some w11, none, none,
  none, some w2, some w136, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w184, some w0, none, none, none, none, some w7, some w109,
  some w1699, none, some w6578, some w801, none, none, none, none, none, some w4, some w211, none,
  some w1531, some w18, none, none, none, none, none, none, some w1454, none, none, none,
  none, none, none, none, none, none, none, some w1529, some w8069, none, none, none,
  none, none, none, none, none, none, some w1512, none, none, none, none, none,
  none, none, none, none, none, some w1532, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w372, some w3971, none, none, none,
  some w2816, some w41, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w581, none, none, none, some w2152, some w165, none, none, none, none,
  none, none, none, none, some w6951, some w897, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w9098,
  some w2869, none, none, none, some w2960, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w4963, none, none, none, some w1442, some w7291,
  none, none, none, none, none, none, none, none, some w10039, some w12697, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4126
]
private def group5_pathWords19 : PathTable 10 := ⟨#[
  0, 160096098865, 251665994785, 298089816865, 362514326305, 0, 517983327265, 0, 663696523825,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  517982987620, 0, 663696380500, 728120889940, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 0, 663696380485, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987590, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146407015, 655570916455, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249490040, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700387190665,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630615841, 22657147681, 0, 0, 0,
  40973521953, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211946276,
  0, 0, 0, 41481023780, 45507555620, 0, 0, 0, 0,
  0, 0, 0, 0, 41481023781, 45507555621, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1182311201, 1450746657, 0, 0,
  0, 2592564001, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450746660, 0, 0, 0, 2557882660, 2826318116, 0, 0, 0,
  0, 0, 0, 0, 0, 2557882661, 2826318117, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737072009
]⟩

private def group5_seed19 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697652007575, group5_pathWords19, 2, [0, 3, 4, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group5_pathWords19.checked 26697652007575 = true from checked_of_cells (cells := group5_pathCells19) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells20 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w182, some w59, none, some w460, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w184, some w0, none, none, none, none, some w7, some w109,
  none, some w97, some w6578, some w801, none, none, none, none, none, some w4, none, none,
  some w1531, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w14, some w4334, some w2498, some w188,
  some w2816, some w41, none, none, some w17, some w399, some w15, none, some w254, none, none, none,
  none, none, none, some w522, none, some w277, none, none, some w16, some w465, none, none,
  none, none, some w581, some w22, some w1541, some w9324, some w2152, some w165, none, none, none, none,
  none, some w146, some w21, some w1553, some w6951, some w897, none, none, none, none, none, none,
  some w159, some w23, some w756, none, none, none, none, none, none, none, none, some w1355,
  some w9346, none, none, none, none, none, none, none, none, none, some w1449, some w37,
  none, none, none, none, none, none, none, none, none, some w1625, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w23522,
  none, none, none, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w7291
]
private def group5_pathWords20 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434906896945, 517983327265, 0, 663696523825,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 591146415700, 663696380500, 728120889940, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 663696380485, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23211909921, 27181681201, 32383587361, 36946990113,
  40973521953, 45507564577, 0, 0, 15729124674, 18630615826, 23211909906, 0, 32373957954,
  0, 0, 0, 0, 0, 0, 17807411619, 0, 27181681059,
  0, 0, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27793174820, 32373957924, 36946997844, 41481023780, 45507555620, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36946997829, 41481023781, 45507555621, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 40973182038, 0, 0, 0,
  0, 0, 0, 0, 0, 36946990119, 40973521959, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41396028024, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43861157769, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1160219185, 0, 0, 0,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2826318116
]⟩

private def group5_seed20 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697652064919, group5_pathWords20, 3, [0, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group5_pathWords20.checked 26697652064919 = true from checked_of_cells (cells := group5_pathCells20) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells21 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w182, some w59, none, some w460, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w184, some w0, none, none, none, none, some w7, none,
  some w72, some w97, some w8078, some w790, none, none, none, none, none, some w4, none, none,
  some w1531, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w372, some w14, none, none, none,
  some w2816, some w41, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w581, none, none, none, some w2152, some w165, none, none, none, none,
  none, none, none, none, some w160, some w2348, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1625, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w12462,
  some w2869, none, none, none, some w2960, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w4963, none, none, none, some w1442, some w7291,
  none, none, none, none, none, none, none, none, some w2381, some w11207, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1231
]
private def group5_pathWords21 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 434906896945, 517983327265, 0, 663696523825,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 591146415700, 663692064340, 728116573780, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 663696380485, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630615841, 23211909921, 0, 0, 0,
  40973521953, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211946276,
  0, 0, 0, 41481023780, 45507555620, 0, 0, 0, 0,
  0, 0, 0, 0, 40926122565, 45221089861, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43861157769, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1114081841, 1450746657, 0, 0,
  0, 2592564001, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450746660, 0, 0, 0, 2557882660, 2826318116, 0, 0, 0,
  0, 0, 0, 0, 0, 2560823877, 2826318405, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735892361
]⟩

private def group5_seed21 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697652066839, group5_pathWords21, 2, [0, 3, 4, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group5_pathWords21.checked 26697652066839 = true from checked_of_cells (cells := group5_pathCells21) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells22 : List (Option (WordWitness 10)) := [
  none, some w1452, some w1, some w3, some w137, some w182, none, none, some w460, some w11, none, none,
  none, some w2, some w136, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w184, some w0, none, none, none, none, some w7, some w109,
  some w1699, some w97, some w2463, none, none, none, none, none, none, some w4, some w211, some w1176,
  some w10445, none, none, none, none, none, none, none, some w1454, none, none, none,
  none, none, none, none, none, none, none, some w1529, some w8069, none, none, none,
  none, none, none, none, none, none, some w1512, none, none, none, none, none,
  none, none, none, none, none, some w1532, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w581, none, some w352, some w3541, some w343, none, none, none, none, none,
  none, none, some w21, some w15249, some w2545, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w376,
  some w3677, none, none, none, none, none, none, none, none, none, some w509, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w4963, none, some w515, some w2661, some w6073, none,
  none, none, none, none, none, none, some w2282, some w631, some w17731, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w24504, some w3959, none, none, none, none, none, none, none,
  none, none, some w4756
]
private def group5_pathWords22 : PathTable 10 := ⟨#[
  0, 160096098865, 251665994785, 298089816865, 362514326305, 434906896945, 0, 0, 663696523825,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  517982987620, 591146415700, 655570925140, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 591146415685, 655570925125, 0, 0, 0, 0, 0,
  0, 0, 517982987590, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146407015, 655570916455, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249490040, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700387190665,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211946276,
  0, 32373936724, 37095634516, 41390601812, 0, 0, 0, 0, 0,
  0, 0, 32373936709, 37095634501, 41390601797, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 40973182055, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450746660, 0, 2023371044, 2309165652, 2592564516, 0, 0, 0, 0,
  0, 0, 0, 2023371045, 2309165637, 2592564261, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2318476391, 2586911847, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586986104
]⟩

private def group5_seed22 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697652069015, group5_pathWords22, 2, [3, 4, 6, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group5_pathWords22.checked 26697652069015 = true from checked_of_cells (cells := group5_pathCells22) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells23 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, some w182, none, none, some w460, some w11, none, none,
  none, some w2, some w136, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w184, some w0, none, none, none, none, some w7, none,
  some w72, some w97, some w2463, none, none, none, none, none, none, some w4, some w1244, some w1176,
  some w10445, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w581, none, some w3402, some w266, some w5847, none, none, none, none, none,
  none, none, some w21, some w2813, some w18917, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w376,
  some w3677, none, none, none, none, none, none, none, none, none, some w509, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w4963, none, some w515, some w14672, some w3381, none,
  none, none, none, none, none, none, some w7790, some w631, some w2381, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1230, some w5783, none, none, none, none, none, none, none,
  none, none, some w1966
]
private def group5_pathWords23 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 434906896945, 0, 0, 663696523825,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 591146415700, 655570925140, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987845, 591146415685, 655570925125, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211946276,
  0, 32383247956, 36946650708, 40973182548, 0, 0, 0, 0, 0,
  0, 0, 32373936709, 36946650693, 40973182533, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 40973182055, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450746660, 0, 2023371044, 2318476884, 2586912340, 0, 0, 0, 0,
  0, 0, 0, 2023952965, 2309165637, 2560823877, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309165671, 2560823911, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586912376
]⟩

private def group5_seed23 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697652070935, group5_pathWords23, 2, [3, 4, 6, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group5_pathWords23.checked 26697652070935 = true from checked_of_cells (cells := group5_pathCells23) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells24 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, none, some w107, some w2562, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w184, some w0, none, none, none, none, some w7, none,
  none, none, some w2006, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w1831, some w91,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w14, some w5813, some w281, some w5562,
  some w3291, some w141, none, none, some w17, some w399, some w15, some w373, none, some w246, some w3853, some w142,
  none, none, none, none, none, none, none, none, some w16, some w465, none, none,
  none, none, some w581, some w22, none, none, some w162, some w3071, none, none, none, none,
  none, some w720, some w21, none, some w4008, some w189, none, none, none, none, none, none,
  some w763, some w23, some w181, some w3858, none, none, none, none, none, none, none, some w927,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, none, none, some w772, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w612
]
private def group5_pathWords24 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 0, 591152960545, 655577469985,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 663696519460, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 663693108310, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23211909921, 27793773601, 32373953569, 37102179361,
  41481032481, 45507564321, 0, 0, 15729124674, 18630615826, 23211909906, 27793175874, 0,
  36947060034, 41481032466, 45507564306, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27793174820, 0, 0, 40926261540, 45221228836, 0, 0, 0, 0,
  0, 27793756741, 32373936709, 0, 41480819269, 45507351109, 0, 0, 0,
  0, 0, 0, 32383247446, 36946650198, 40922850390, 45217817686, 0, 0,
  0, 0, 0, 0, 0, 37095621991, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 0,
  0, 2557891361, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2586911830
]⟩

private def group5_seed24 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697652126487, group5_pathWords24, 3, [0, 5, 8]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group5_pathWords24.checked 26697652126487 = true from checked_of_cells (cells := group5_pathCells24) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells25 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, none, some w107, some w2562, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w184, some w0, none, none, none, none, some w7, none,
  some w72, none, some w15705, some w705, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w1831, some w91,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w14, none, none, some w5562,
  some w418, some w41, none, none, some w17, some w399, some w15, none, none, some w246, some w6942, none,
  none, none, none, none, some w319, none, none, none, some w16, some w465, none, none,
  none, none, some w581, some w22, some w3402, some w266, some w1239, some w19196, none, none, none, none,
  none, some w720, some w21, some w1447, some w4008, some w189, none, none, none, none, none, none,
  some w763, some w23, some w181, some w3858, none, none, none, none, none, none, none, some w927,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w12462,
  none, none, none, none, some w193, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w14730, some w642,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1231
]
private def group5_pathWords25 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 0, 591152960545, 655577469985,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 663693108820, 728117618260, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 663693108310, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23211909921, 0, 0, 37102179361,
  41397146657, 45507564577, 0, 0, 15729124674, 18630615826, 23211909906, 0, 0,
  36947060034, 40973591874, 0, 0, 0, 0, 0, 22588918179, 0,
  0, 0, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27793174820, 32383247956, 36946650708, 40922850900, 45217818196, 0, 0, 0, 0,
  0, 27793756741, 32373936709, 36947059269, 41480819269, 45507351109, 0, 0, 0,
  0, 0, 0, 32383247446, 36946650198, 40922850390, 45217817686, 0, 0,
  0, 0, 0, 0, 0, 37095621991, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1114081841, 0, 0, 0,
  0, 2557891617, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2592551204, 2844209444, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735892361
]⟩

private def group5_seed25 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697652128279, group5_pathWords25, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group5_pathWords25.checked 26697652128279 = true from checked_of_cells (cells := group5_pathCells25) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells26 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w59, some w107, some w7497, some w1046, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w184, some w0, none, none, none, none, some w7, some w109,
  none, none, some w6578, some w801, none, none, none, none, none, some w4, none, none,
  some w1531, some w18, none, none, none, none, none, none, some w5, none, some w1831, some w91,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w581, some w22, none, none, some w2152, some w165, none, none, none, none,
  none, some w146, none, none, some w6951, some w897, none, none, none, none, none, none,
  none, none, some w13159, some w1003, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w4963, some w6394, none, none, some w1442, some w7291,
  none, none, none, none, none, some w12528, none, none, some w10039, some w12697, none, none,
  none, none, none, none, none, none, some w10033, some w25437, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2284
]
private def group5_pathWords26 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 517983327265, 591152960545, 663693448225,
  728117957665, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 0, 663696380500, 728120889940, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 663696380485, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 663693108310, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211946276,
  27793174820, 0, 0, 41481023780, 45507555620, 0, 0, 0, 0,
  0, 27793174821, 0, 0, 41481023781, 45507555621, 0, 0, 0,
  0, 0, 0, 0, 0, 41480819286, 45507351126, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450746660, 1737109796, 0, 0, 2557882660, 2826318116, 0, 0, 0,
  0, 0, 1737109797, 0, 0, 2557882661, 2826318117, 0, 0,
  0, 0, 0, 0, 0, 0, 2557678166, 2826113622, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737137545
]⟩

private def group5_seed26 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697652130455, group5_pathWords26, 2, [3, 4, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group5_pathWords26.checked 26697652130455 = true from checked_of_cells (cells := group5_pathCells26) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells27 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, none, some w107, some w765, some w13, none, none,
  none, some w2, some w136, none, none, none, some w764, some w12, none, none, none, none,
  none, none, none, none, some w184, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w211, none,
  some w10458, some w1913, none, none, none, none, none, none, some w5, none, some w1831, some w91,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, none, none, some w3971, none, none, none,
  some w80, some w1346, none, none, none, none, some w5524, none, none, none, some w85, some w1367,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w4008, some w189, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, some w14447, none, none,
  some w2869, none, none, none, some w4122, some w17870, none, none, none, none, some w6046, none,
  none, none, some w8432, some w17869, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w2068, some w7290, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4126
]
private def group5_pathWords27 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 0, 591152960545, 663696524065,
  728121033505, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  663696524050, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 0, 663693108325, 728117617765, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 663693108310, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 0, 0, 22657147681, 0, 0, 0,
  40926266145, 45221233441, 0, 0, 0, 0, 22657147666, 0, 0,
  0, 40926266130, 45221233426, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 41480819269, 45507351109, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 610765361, 0, 0, 1450746657, 0, 0,
  0, 2557887265, 2826322721, 0, 0, 0, 0, 1450746642, 0,
  0, 0, 2557887250, 2826322706, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2557678149, 2826113605, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737072009
]⟩

private def group5_seed27 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697652134455, group5_pathWords27, 2, [0, 1, 4, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group5_pathWords27.checked 26697652134455 = true from checked_of_cells (cells := group5_pathCells27) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells28 : List (Option (WordWitness 10)) := [
  none, some w1452, some w1, some w3, some w137, none, none, some w107, some w2562, some w11, none, none,
  none, some w2, some w136, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w184, some w0, none, none, none, none, some w7, some w109,
  some w1699, none, some w32312, some w10479, none, none, none, none, none, some w4, some w211, none,
  some w10458, some w1913, none, none, none, none, none, none, some w1454, none, some w32311, some w7024,
  none, none, none, none, none, none, none, some w1529, some w8069, none, none, none,
  none, none, none, none, none, none, some w1512, none, none, none, none, none,
  none, none, none, none, none, some w1532, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w581, some w22, none, none, some w15312, some w2993, none, none, none, none,
  none, some w146, none, none, some w28645, some w189, none, none, none, none, none, none,
  none, none, some w11541, some w1487, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w4963, some w6394, none, none, some w14730, some w642,
  none, none, none, none, none, some w12528, none, none, some w24935, some w3137, none, none,
  none, none, none, none, none, none, some w10032, some w12694, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4126
]
private def group5_pathWords28 : PathTable 10 := ⟨#[
  0, 160096098865, 251665994785, 298089816865, 362514326305, 0, 0, 591152960545, 655577469985,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  517982987620, 0, 663693108580, 728117618020, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 0, 663693108325, 728117617765, 0, 0, 0, 0,
  0, 0, 517982987590, 0, 663693108550, 728117617990, 0, 0, 0,
  0, 0, 0, 0, 591146407015, 655570916455, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249490040, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700387190665,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211946276,
  27793174820, 0, 0, 40973591844, 45507351124, 0, 0, 0, 0,
  0, 27793174821, 0, 0, 40973591589, 45507351109, 0, 0, 0,
  0, 0, 0, 0, 0, 41480819270, 45507351110, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450746660, 1737109796, 0, 0, 2592551204, 2844209444, 0, 0, 0,
  0, 0, 1737109797, 0, 0, 2592551205, 2844209445, 0, 0,
  0, 0, 0, 0, 0, 0, 2557678150, 2826113606, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737072009
]⟩

private def group5_seed28 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697652134551, group5_pathWords28, 2, [3, 4, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group5_pathWords28.checked 26697652134551 = true from checked_of_cells (cells := group5_pathCells28) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells29 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, some w59, some w107, some w7497, some w1046, none, none,
  none, some w2, some w136, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w184, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w211, none,
  some w1531, some w18, none, none, none, none, none, none, some w5, none, some w1831, some w91,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w3971, none, some w2498, some w188,
  some w1483, some w11591, none, none, some w17, some w399, some w5524, none, some w254, some w246, some w13160, some w1695,
  none, none, none, none, none, none, none, none, some w16, some w465, none, none,
  none, none, some w581, some w22, none, none, some w2152, some w165, none, none, none, none,
  none, some w720, some w21, some w871, some w160, some w2348, none, none, none, none, none, none,
  some w321, some w23, some w11541, some w1487, none, none, none, none, none, none, none, some w376,
  some w3677, none, none, none, none, none, none, none, none, none, some w509, some w37,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w2068, some w7290, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4126
]
private def group5_pathWords29 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 517983327265, 591152960545, 663693448225,
  728117957665, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 0, 663696380485, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 663693108310, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 22657147681, 0, 32383587361, 36946990113,
  40923190305, 45218157601, 0, 0, 15729124674, 18630615826, 22657147666, 0, 32373957954,
  36947060034, 41480840514, 45507372354, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27793174820, 0, 0, 41481023780, 45507555620, 0, 0, 0, 0,
  0, 27793756741, 32373936709, 36946650213, 40926122565, 45221089861, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 41480819270, 45507351110, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 40973182055, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2557678149, 2826113605, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737072009
]⟩

private def group5_seed29 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697652138519, group5_pathWords29, 3, [4, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group5_pathWords29.checked 26697652138519 = true from checked_of_cells (cells := group5_pathCells29) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells30 : List (Option (WordWitness 10)) := [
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
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w17670, some w17867, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1231
]
private def group5_pathWords30 : PathTable 10 := ⟨#[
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
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2557879109, 2826314565, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735892361
]⟩

private def group5_seed30 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697652259367, group5_pathWords30, 3, [4, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group5_pathWords30.checked 26697652259367 = true from checked_of_cells (cells := group5_pathCells30) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells31 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w84, none, some w107, some w765, some w13, none, none,
  none, some w2, none, some w83, none, none, some w764, some w12, none, none, none, none,
  none, none, none, none, some w184, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, some w127,
  some w2919, none, none, none, none, none, none, none, some w5, none, some w1831, some w91,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, none, none, none, some w3150, none, none,
  some w80, some w1346, none, none, none, none, none, some w3390, none, none, some w85, some w1367,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w181, some w3858, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, some w1813, none, none,
  none, some w149, none, none, some w11173, some w1944, none, none, none, none, none, some w312,
  none, none, some w14732, some w4557, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w612, some w10079, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1842
]
private def group5_pathWords31 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 434991899425, 0, 591152960545, 663696524065,
  728121033505, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  663696524050, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 655570913125, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 663693108310, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 0, 0, 0, 27186996001, 0, 0,
  40926266145, 45221233441, 0, 0, 0, 0, 0, 27186995986, 0,
  0, 40926266130, 45221233426, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 40922850390, 45217817686, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 611883569, 0, 0, 0, 1737073441, 0,
  0, 2592555809, 2844214049, 0, 0, 0, 0, 0, 1737073426,
  0, 0, 2592555794, 2844214034, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2586911830, 2826118230, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735884169
]⟩

private def group5_seed31 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697652388407, group5_pathWords31, 2, [0, 1, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group5_pathWords31.checked 26697652388407 = true from checked_of_cells (cells := group5_pathCells31) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells32 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1362, some w84, none, some w107, some w2562, some w11, none, none,
  none, some w2, some w1361, some w83, none, none, none, none, none, none, none, none,
  none, none, none, none, some w184, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w211, some w127,
  some w10458, some w1913, none, none, none, none, none, none, some w5, none, some w1831, some w91,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w14971, some w3150, none, none,
  some w418, some w41, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w720, none, none, some w4008, some w189, none, none, none, none, none, none,
  none, none, some w11541, some w1487, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w11065, some w23813, none, none, some w193, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w7262, none, none, some w2068, some w7290, none, none,
  none, none, none, none, none, none, some w10032, some w12694, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1842
]
private def group5_pathWords32 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 370567389985, 434991899425, 0, 591152960545, 655577469985,
  728121033265, 0, 0, 0, 298089816850, 370567389970, 434991899410, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 591146403685, 663693108325, 728117617765, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 663693108310, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 23160464161, 27186996001, 0, 0,
  41397146657, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793756741, 0, 0, 41480819269, 45507351109, 0, 0, 0,
  0, 0, 0, 0, 0, 41480819270, 45507351110, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1417192225, 1685627681, 0,
  0, 2557891617, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737110085, 0, 0, 2557678149, 2826113605, 0, 0,
  0, 0, 0, 0, 0, 0, 2557678150, 2826113606, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735884169
]⟩

private def group5_seed32 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697652396567, group5_pathWords32, 2, [0, 4, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group5_pathWords32.checked 26697652396567 = true from checked_of_cells (cells := group5_pathCells32) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells33 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w1606, none, none, some w765, some w13, none, none,
  none, some w2, none, none, none, none, some w764, some w12, none, none, none, none,
  none, none, none, none, some w184, some w0, none, none, none, none, some w7, some w155,
  none, none, some w2006, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, some w2918, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, none, some w372, none, none, none, none,
  some w80, some w1346, none, none, none, some w399, none, none, none, none, some w85, some w1367,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w162, some w3071, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, some w9956, none, some w7253,
  none, none, none, none, some w2738, some w12696, none, none, none, some w7769, none, none,
  none, none, some w10037, some w12695, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w9150, some w14801,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4125
]
private def group5_pathWords33 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 435815068705, 0, 0, 663696524065,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  663696524050, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 663696519460, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 655570912630, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 0, 18630615841, 0, 0, 0, 0,
  40926266145, 45221233441, 0, 0, 0, 18630615826, 0, 0, 0,
  0, 40926266130, 45221233426, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 40926261540, 45221228836, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609716785, 0, 1165533985, 0, 0, 0,
  0, 2557821729, 2826257185, 0, 0, 0, 1165533970, 0, 0,
  0, 0, 2557821714, 2826257170, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2557817124, 2826252580, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737067913
]⟩

private def group5_seed33 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697652519735, group5_pathWords33, 2, [0, 1, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group5_pathWords33.checked 26697652519735 = true from checked_of_cells (cells := group5_pathCells33) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells34 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w182, none, none, some w460, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w184, some w0, none, none, none, none, some w7, some w155,
  none, some w97, some w2463, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, some w2918, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w14, some w302, none, none,
  some w959, some w41, none, none, some w17, some w399, some w15, some w303, none, none, none, none,
  none, none, none, some w522, none, some w277, none, none, some w16, some w465, none, none,
  none, none, some w581, some w4995, some w352, some w3541, some w343, none, none, none, none, none,
  none, some w146, some w21, some w284, some w6494, none, none, none, none, none, none, none,
  some w159, some w23, some w756, none, none, none, none, none, none, none, none, some w286,
  some w5033, none, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w6394, none, some w2661, some w6073, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2143, some w10046, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w17697
]
private def group5_pathWords34 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434906896945, 0, 0, 663696523825,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 591146415700, 655570925140, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 655570912630, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23211909921, 27238441761, 0, 0,
  41481032737, 45507564577, 0, 0, 15729124674, 18630615826, 23211909906, 27238441746, 0,
  0, 0, 0, 0, 0, 0, 17807411619, 0, 27181681059,
  0, 0, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27238478116, 32373936724, 37095634516, 41390601812, 0, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36946650981, 40973182821, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 40973182038, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 40973182039, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737109796, 0, 2309165652, 2592564516, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309165654, 2560823894, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586912120
]⟩

private def group5_seed34 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697652585111, group5_pathWords34, 3, [3, 5, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group5_pathWords34.checked 26697652585111 = true from checked_of_cells (cells := group5_pathCells34) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells35 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w84, none, none, some w765, some w13, none, none,
  none, some w2, none, some w83, none, none, some w764, some w12, none, none, none, none,
  none, none, none, none, some w184, some w0, none, none, none, none, some w7, some w155,
  none, none, none, none, none, none, none, none, none, some w4, none, some w127,
  some w2919, none, none, none, none, none, none, none, some w5, some w1560, some w13414, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w202, some w3150, none, none,
  some w80, some w1346, none, none, some w17, some w399, some w203, some w3390, none, none, some w85, some w1367,
  none, none, none, none, none, none, none, none, some w16, some w465, none, none,
  none, none, some w581, some w4995, none, none, none, none, none, none, none, none,
  none, some w720, some w21, some w6141, some w896, none, none, none, none, none, none, none,
  some w763, some w23, some w756, none, none, none, none, none, none, none, none, some w286,
  some w5033, none, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w11065, some w6843, none, none, some w2738, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w7262, none, none, some w2381, none, none, none,
  none, none, none, none, none, none, some w612
]
private def group5_pathWords35 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 434991899425, 0, 0, 663696524065,
  728121033505, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  663696524050, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 655570913125, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403670, 655570913110, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 22675039009, 27186996001, 0, 0,
  40926266145, 45221233441, 0, 0, 15729124674, 18630615826, 22675038994, 27186995986, 0,
  0, 40926266130, 45221233426, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27238478116, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793756741, 32373936709, 37095622501, 41390589797, 0, 0, 0, 0,
  0, 0, 0, 32383247446, 36946650198, 40973182038, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 40973182039, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1417192225, 1702404897, 0,
  0, 2557821729, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737110085, 0, 0, 2560823877, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2586911830
]⟩

private def group5_seed35 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697652781623, group5_pathWords35, 3, [0, 4, 5, 8]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group5_pathWords35.checked 26697652781623 = true from checked_of_cells (cells := group5_pathCells35) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells36 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, some w143, none, some w460, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w184, some w0, none, none, none, none, some w7, some w109,
  some w72, none, some w62, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w14, some w483, some w4782, none,
  some w959, some w41, none, none, some w17, some w399, some w15, none, none, none, none, none,
  none, none, none, some w1994, some w319, none, some w248, none, some w16, some w465, none, none,
  none, none, some w581, some w22, some w352, some w266, some w5847, some w326, none, none, none, none,
  none, some w146, some w21, none, some w282, none, none, none, none, none, none, none,
  some w159, some w23, some w756, none, none, none, none, none, none, none, none, some w200,
  some w4003, none, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1281,
  none, none, none, none, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w6073
]
private def group5_pathWords36 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 508218087985, 0, 663696523825,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  517982987860, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23211909921, 27181750833, 31763630641, 0,
  41481032737, 45507564577, 0, 0, 15729124674, 18630615826, 23211909906, 0, 0,
  0, 0, 0, 0, 0, 0, 18562386339, 22588918179, 0,
  31763630499, 0, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27793174820, 32373936724, 36946650708, 40973182548, 43774408276, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 41390606181, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 40973182038, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 40973182311, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411441, 0, 0, 0,
  0, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2592564516
]⟩

private def group5_seed36 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697656191639, group5_pathWords36, 3, [0, 3, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group5_pathWords36.checked 26697656191639 = true from checked_of_cells (cells := group5_pathCells36) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells37 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w59, none, some w460, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w184, some w0, none, none, none, none, some w7, some w109,
  none, none, some w6578, some w801, none, none, none, none, none, some w4, none, none,
  some w1531, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w14, some w483, some w2498, some w188,
  some w2816, some w41, none, none, some w17, some w399, some w15, none, some w254, none, none, none,
  none, none, none, some w522, none, none, some w248, none, some w16, some w465, none, none,
  none, none, some w581, some w22, some w1541, none, some w2152, some w165, none, none, none, none,
  none, some w146, some w21, none, some w6951, some w897, none, none, none, none, none, none,
  some w159, some w23, some w756, none, none, none, none, none, none, none, none, some w200,
  some w4003, none, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w24164, none, some w2960, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w12636
]
private def group5_pathWords37 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 517983327265, 0, 663696523825,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 0, 663696380500, 728120889940, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 663696380485, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23211909921, 27181750833, 32383587361, 36946990113,
  40973521953, 45507564577, 0, 0, 15729124674, 18630615826, 23211909906, 0, 32373957954,
  0, 0, 0, 0, 0, 0, 17807411619, 0, 0,
  31763630499, 0, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27793174820, 32373957924, 0, 41481023780, 45507555620, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 41481023781, 45507555621, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 40973182038, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 40973182311, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2023974177,
  0, 2592564001, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2592215911
]⟩

private def group5_seed37 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697656193687, group5_pathWords37, 3, [0, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group5_pathWords37.checked 26697656193687 = true from checked_of_cells (cells := group5_pathCells37) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells38 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, some w59, none, some w460, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w184, some w0, none, none, none, none, some w7, none,
  some w72, none, some w62, none, none, none, none, none, none, some w4, none, none,
  some w1531, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w14, some w483, some w2498, some w188,
  some w2816, some w41, none, none, some w17, some w399, some w15, none, some w254, none, none, none,
  none, none, none, none, some w319, none, some w248, none, some w16, some w465, none, none,
  none, none, some w581, some w22, some w3402, some w266, some w2152, some w165, none, none, none, none,
  none, some w720, some w21, none, some w160, some w2348, none, none, none, none, none, none,
  some w763, some w23, some w756, none, none, none, none, none, none, none, none, some w927,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w6400, none, some w2960, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w5783
]
private def group5_pathWords38 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 517983327265, 0, 663696523825,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 663696380485, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23211909921, 27181750833, 32383587361, 36946990113,
  40973521953, 45507564577, 0, 0, 15729124674, 18630615826, 23211909906, 0, 32373957954,
  0, 0, 0, 0, 0, 0, 0, 22588918179, 0,
  31763630499, 0, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27793174820, 32383247956, 36946650708, 41481023780, 45507555620, 0, 0, 0, 0,
  0, 27793756741, 32373936709, 0, 40926122565, 45221089861, 0, 0, 0,
  0, 0, 0, 32383247446, 36946650198, 40973182038, 0, 0, 0,
  0, 0, 0, 0, 0, 37095621991, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2023372321,
  0, 2592564001, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2560823911
]⟩

private def group5_seed38 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697656195607, group5_pathWords38, 3, [0, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group5_pathWords38.checked 26697656195607 = true from checked_of_cells (cells := group5_pathCells38) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells39 : List (Option (WordWitness 10)) := [
  none, some w1452, some w1, some w3, some w137, none, some w143, none, some w460, some w11, none, none,
  none, some w2, some w136, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w184, some w0, none, none, none, none, some w7, some w109,
  some w1699, none, some w62, none, none, none, none, none, none, some w4, some w211, none,
  some w1101, none, none, none, none, none, none, none, some w1454, none, none, none,
  none, none, none, none, none, none, none, some w1529, some w8069, none, none, none,
  none, none, none, none, none, none, some w1512, none, none, none, none, none,
  none, none, none, none, none, some w1532, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w372, some w3971, none, some w4782, none,
  some w959, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w581, none, some w352, none, some w584, none, none, none, none, none,
  none, none, some w21, none, some w2547, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w3677, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w9098,
  some w2869, none, some w17410, none, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w4963, none, some w515, none, some w6073, none,
  none, none, none, none, none, none, some w2282, none, some w17731, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w3959
]
private def group5_pathWords39 : PathTable 10 := ⟨#[
  0, 160096098865, 251665994785, 298089816865, 362514326305, 0, 508218087985, 0, 663696523825,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  517982987620, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 0, 662249698885, 0, 0, 0, 0, 0,
  0, 0, 517982987590, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146407015, 655570916455, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249490040, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700387190665,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630615841, 22657147681, 0, 31763630641, 0,
  41481032737, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211946276,
  0, 32373936724, 0, 41392043604, 0, 0, 0, 0, 0,
  0, 0, 32373936709, 0, 41392043589, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 40973182055, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1182311201, 1450746657, 0, 1984072241,
  0, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450746660, 0, 2023371044, 0, 2592564516, 0, 0, 0, 0,
  0, 0, 0, 2023371045, 0, 2592564261, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586911847
]⟩

private def group5_seed39 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697656197783, group5_pathWords39, 2, [0, 3, 4, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group5_pathWords39.checked 26697656197783 = true from checked_of_cells (cells := group5_pathCells39) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells40 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, some w143, none, some w460, some w11, none, none,
  none, some w2, some w136, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w184, some w0, none, none, none, none, some w7, none,
  some w72, none, some w62, none, none, none, none, none, none, some w4, some w1244, none,
  some w1101, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w372, some w3971, none, some w4782, none,
  some w959, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w581, none, some w3402, none, some w5847, none, none, none, none, none,
  none, none, some w21, none, some w18917, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w3677, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w9098,
  some w2869, none, some w17410, none, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w4963, none, some w515, none, some w3381, none,
  none, none, none, none, none, none, some w7790, none, some w2381, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w5783
]
private def group5_pathWords40 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 508218087985, 0, 663696523825,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987845, 0, 662249698885, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630615841, 22657147681, 0, 31763630641, 0,
  41481032737, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211946276,
  0, 32383247956, 0, 40973182548, 0, 0, 0, 0, 0,
  0, 0, 32373936709, 0, 40973182533, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 40973182055, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1182311201, 1450746657, 0, 1984072241,
  0, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450746660, 0, 2023371044, 0, 2586912340, 0, 0, 0, 0,
  0, 0, 0, 2023952965, 0, 2560823877, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2560823911
]⟩

private def group5_seed40 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697656199703, group5_pathWords40, 2, [0, 3, 4, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group5_pathWords40.checked 26697656199703 = true from checked_of_cells (cells := group5_pathCells40) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells41 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, some w59, none, some w460, some w11, none, none,
  none, some w2, some w136, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w184, some w0, none, none, none, none, some w7, none,
  none, none, some w62, none, none, none, none, none, none, some w4, some w211, none,
  some w1531, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w3971, some w483, some w2498, some w188,
  some w2816, some w41, none, none, some w17, some w399, some w5524, none, some w254, none, none, none,
  none, none, none, none, none, none, some w248, none, some w16, some w465, none, none,
  none, none, some w581, some w22, none, none, some w2152, some w165, none, none, none, none,
  none, some w720, some w21, some w871, some w160, some w2348, none, none, none, none, none, none,
  some w321, some w23, some w756, none, none, none, none, none, none, none, none, some w376,
  some w3677, none, none, none, none, none, none, none, none, none, some w509, some w37,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w2869, none, none, none, some w2960, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w2381
]
private def group5_pathWords41 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 517983327265, 0, 663696523825,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 0, 663696380485, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 22657147681, 27181750833, 32383587361, 36946990113,
  40973521953, 45507564577, 0, 0, 15729124674, 18630615826, 22657147666, 0, 32373957954,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  31763630499, 0, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27793174820, 0, 0, 41481023780, 45507555620, 0, 0, 0, 0,
  0, 27793756741, 32373936709, 36946650213, 40926122565, 45221089861, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 40973182038, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 40973182055, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450746657, 0, 0,
  0, 2592564001, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2560823877
]⟩

private def group5_seed41 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697656201751, group5_pathWords41, 3, [0, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group5_pathWords41.checked 26697656201751 = true from checked_of_cells (cells := group5_pathCells41) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells42 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w182, some w143, none, some w460, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w184, some w0, none, none, none, none, some w7, some w109,
  none, some w97, some w2463, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w14, some w4334, some w4782, none,
  some w959, some w41, none, none, some w17, some w399, some w15, none, none, none, none, none,
  none, none, none, some w1419, none, some w277, some w248, none, some w16, some w465, none, none,
  none, none, some w581, some w22, some w352, some w3541, some w343, some w326, none, none, none, none,
  none, some w146, some w21, some w284, some w6494, none, none, none, none, none, none, none,
  some w159, some w23, some w756, none, none, none, none, none, none, none, none, some w200,
  some w4003, none, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1281,
  none, none, none, none, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w6073
]
private def group5_pathWords42 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434906896945, 508218087985, 0, 663696523825,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 591146415700, 655570925140, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23211909921, 27181681201, 31763630641, 0,
  41481032737, 45507564577, 0, 0, 15729124674, 18630615826, 23211909906, 0, 0,
  0, 0, 0, 0, 0, 0, 18630216099, 0, 27181681059,
  31763630499, 0, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27793174820, 32373936724, 37095634516, 41390601812, 43774408276, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36946650981, 40973182821, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 40973182038, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 40973182311, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411441, 0, 0, 0,
  0, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2592564516
]⟩

private def group5_seed42 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697656255127, group5_pathWords42, 3, [0, 3, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group5_pathWords42.checked 26697656255127 = true from checked_of_cells (cells := group5_pathCells42) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells43 : List (Option (WordWitness 10)) := [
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
  none, none, none, none, none, none, none, none, none, none, none, some w1281,
  none, none, none, none, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w3381
]
private def group5_pathWords43 : PathTable 10 := ⟨#[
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
  0, 0, 0, 0, 0, 1164411441, 0, 0, 0,
  0, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2586912340
]⟩

private def group5_seed43 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697656257047, group5_pathWords43, 3, [0, 3, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group5_pathWords43.checked 26697656257047 = true from checked_of_cells (cells := group5_pathCells43) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells44 : List (Option (WordWitness 10)) := [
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
  none, none, none, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w7291
]
private def group5_pathWords44 : PathTable 10 := ⟨#[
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
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2826318116
]⟩

private def group5_seed44 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697656259095, group5_pathWords44, 3, [0, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group5_pathWords44.checked 26697656259095 = true from checked_of_cells (cells := group5_pathCells44) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells45 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, some w182, some w143, none, some w460, some w11, none, none,
  none, some w2, some w136, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w184, some w0, none, none, none, none, some w7, none,
  none, some w97, some w2463, none, none, none, none, none, none, some w4, some w211, some w1176,
  some w10445, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w3971, some w4334, some w4782, none,
  some w959, some w41, none, none, some w17, some w399, some w5524, none, none, none, none, none,
  none, none, none, some w1419, some w10125, some w277, some w248, none, some w16, some w465, none, none,
  none, none, some w581, some w22, none, some w3541, some w343, some w326, none, none, none, none,
  none, some w720, some w21, some w15249, some w2545, some w2126, none, none, none, none, none, none,
  some w321, some w23, some w756, none, none, none, none, none, none, none, none, some w376,
  some w3677, none, none, none, none, none, none, none, none, none, some w509, some w37,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w4963, none, none, none, some w5223, none,
  none, none, none, none, none, none, none, none, some w2381
]
private def group5_pathWords45 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 434906896945, 508218087985, 0, 663696523825,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 655570925140, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 591146415685, 655570925125, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 22657147681, 27181681201, 31763630641, 0,
  41481032737, 45507564577, 0, 0, 15729124674, 18630615826, 22657147666, 0, 0,
  0, 0, 0, 0, 0, 0, 18630216099, 22656747939, 27181681059,
  31763630499, 0, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27793174820, 0, 37095634516, 41390601812, 43774408276, 0, 0, 0, 0,
  0, 27793756741, 32373936709, 37095634501, 41390601797, 43774408261, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 40973182038, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 40973182055, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450746660, 0, 0, 0, 2586998356, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2560823877
]⟩

private def group5_seed45 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697656263191, group5_pathWords45, 3, [3, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group5_pathWords45.checked 26697656263191 = true from checked_of_cells (cells := group5_pathCells45) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells46 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w2156, some w143, none, some w460, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w184, some w0, none, none, none, none, some w7, some w155,
  none, none, some w62, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, some w2918, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w14, some w302, some w4782, none,
  some w959, some w41, none, none, some w17, some w399, some w15, some w303, none, none, none, none,
  none, none, none, some w522, none, some w1869, some w248, none, some w16, some w465, none, none,
  none, none, some w581, some w4995, some w352, none, some w584, some w326, none, none, none, none,
  none, some w146, some w21, none, some w282, none, none, none, none, none, none, none,
  some w159, some w23, some w756, none, none, none, none, none, none, none, none, some w286,
  some w5033, none, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w7253,
  none, some w6843, none, none, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w6394, none, none, some w6073, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w10046
]
private def group5_pathWords46 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 443793578545, 508218087985, 0, 663696523825,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 655570912630, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23211909921, 27238441761, 31763630641, 0,
  41481032737, 45507564577, 0, 0, 15729124674, 18630615826, 23211909906, 27238441746, 0,
  0, 0, 0, 0, 0, 0, 17807411619, 0, 27737098659,
  31763630499, 0, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27238478116, 32373936724, 0, 41392043604, 43774408276, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 41390606181, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 40973182038, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 40973182039, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1165533985, 0, 1702404897, 0,
  0, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737109796, 0, 0, 2592564516, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2560823894
]⟩

private def group5_seed46 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697656713879, group5_pathWords46, 3, [0, 3, 5, 8]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group5_pathWords46.checked 26697656713879 = true from checked_of_cells (cells := group5_pathCells46) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells47 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w2156, some w143, none, some w460, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w184, some w0, none, none, none, none, some w7, some w155,
  none, some w97, some w2463, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, some w2918, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w14, some w302, some w4782, none,
  some w959, some w41, none, none, some w17, some w399, some w15, some w303, none, none, none, none,
  none, none, none, some w1419, none, some w1869, some w248, none, some w16, some w465, none, none,
  none, none, some w581, some w4995, none, some w3541, some w343, some w326, none, none, none, none,
  none, some w720, some w21, some w284, some w6494, none, none, none, none, none, none, none,
  some w763, some w23, some w756, none, none, none, none, none, none, none, none, some w286,
  some w5033, none, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w6394, none, some w11139, some w5223, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w12592, some w612, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w5499
]
private def group5_pathWords47 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 443793578545, 508218087985, 0, 663696523825,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 591146415700, 655570925140, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 655570912630, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23211909921, 27238441761, 31763630641, 0,
  41481032737, 45507564577, 0, 0, 15729124674, 18630615826, 23211909906, 27238441746, 0,
  0, 0, 0, 0, 0, 0, 18630216099, 0, 27737098659,
  31763630499, 0, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27238478116, 0, 37095634516, 41390601812, 43774408276, 0, 0, 0, 0,
  0, 27793756741, 32373936709, 36946650981, 40973182821, 0, 0, 0, 0,
  0, 0, 0, 32383247446, 36946650198, 40973182038, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 40973182039, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737109796, 0, 2318562900, 2586998356, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2318476374, 2586911830, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586985848
]⟩

private def group5_seed47 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697656779287, group5_pathWords47, 3, [3, 5, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group5_pathWords47.checked 26697656779287 = true from checked_of_cells (cells := group5_pathCells47) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells48 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, none, none, some w38, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w184, some w0, none, none, none, none, some w7, some w109,
  some w72, none, none, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w1661, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w14, none, none, none,
  some w959, some w283, none, none, some w17, some w399, some w15, none, none, none, some w267, none,
  none, none, none, some w1994, some w319, none, none, none, some w16, some w465, none, none,
  none, none, some w581, some w22, some w352, some w266, some w1555, some w2220, none, none, none, none,
  none, some w146, some w21, none, some w1577, none, none, none, none, none, none, none,
  some w159, some w23, some w3682, some w192, none, none, none, none, none, none, none, some w200,
  some w11540, some w1184, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, some w8378, none,
  none, none, none, none, some w193, some w2531, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w6410, some w12698, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1231
]
private def group5_pathWords48 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 0, 0, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  517982987860, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 663623976295, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23211909921, 0, 0, 0,
  41481032737, 43896951841, 0, 0, 15729124674, 18630615826, 23211909906, 0, 0,
  0, 41398265154, 0, 0, 0, 0, 18562386339, 22588918179, 0,
  0, 0, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27793174820, 32373936724, 36946650708, 41398265124, 45503030868, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 41398264389, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 41476498518, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41476498791, 45503030631, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 947278881, 0, 0, 0, 0,
  0, 2557891617, 2826327073, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2557891091, 2826326547, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735892361
]⟩

private def group5_seed48 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697660385943, group5_pathWords48, 3, [0, 2, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 16
  validPaths := (show group5_pathWords48.checked 26697660385943 = true from checked_of_cells (cells := group5_pathCells48) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells49 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w59, none, some w38, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w184, some w0, none, none, none, none, some w7, some w109,
  none, none, some w6578, some w801, none, none, none, none, none, some w4, none, none,
  some w1531, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w1661, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w14, none, some w2498, some w188,
  some w8590, some w1404, none, none, some w17, some w399, some w15, none, some w254, none, some w267, none,
  none, none, none, some w522, none, none, none, none, some w16, some w465, none, none,
  none, none, some w581, some w22, some w1541, none, some w2152, some w165, none, none, none, none,
  none, some w146, some w21, none, some w6951, some w897, none, none, none, none, none, none,
  some w159, some w23, some w3682, some w192, none, none, none, none, none, none, none, some w200,
  some w11540, some w1184, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w3131, none, some w2960, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w7801
]
private def group5_pathWords49 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 517983327265, 0, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 0, 663696380500, 728120889940, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 663696380485, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 663623976295, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23211909921, 0, 32383587361, 36946990113,
  41476838433, 45503370273, 0, 0, 15729124674, 18630615826, 23211909906, 0, 32373957954,
  0, 41398265154, 0, 0, 0, 0, 17807411619, 0, 0,
  0, 0, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27793174820, 32373957924, 0, 41481023780, 45507555620, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 41481023781, 45507555621, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 41476498518, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41476498791, 45503030631, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2016826401,
  0, 2592564001, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2553357671
]⟩

private def group5_seed49 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697660387991, group5_pathWords49, 3, [0, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group5_pathWords49.checked 26697660387991 = true from checked_of_cells (cells := group5_pathCells49) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells50 : List (Option (WordWitness 10)) := [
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
  none, none, some w3131, none, some w2960, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w14728
]
private def group5_pathWords50 : PathTable 10 := ⟨#[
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
  0, 2592564001, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2592281191
]⟩

private def group5_seed50 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697660389911, group5_pathWords50, 3, [0, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group5_pathWords50.checked 26697660389911 = true from checked_of_cells (cells := group5_pathCells50) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells51 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, some w59, none, some w38, some w11, none, none,
  none, some w2, some w136, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w184, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w211, none,
  some w1531, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w1661, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w3971, none, some w2498, none,
  some w8590, some w1404, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w21, none, some w160, some w2348, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w15360, some w2000, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w2203, none, some w3131, none, some w2960, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w7790, none, some w11172, some w1194, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w9146, some w17864, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4126
]
private def group5_pathWords51 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 517983327265, 0, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 0, 663696380485, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 663623976295, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 22657147681, 0, 32383587361, 0,
  41476838433, 45503370273, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 32373936709, 0, 40926122565, 45221089861, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 41476498535, 45503030375, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1416069921, 0, 2016826401,
  0, 2592564001, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2023952965, 0, 2592281157, 2843939397, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2553357415, 2821792871,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737072009
]⟩

private def group5_seed51 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697660396055, group5_pathWords51, 2, [0, 4, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group5_pathWords51.checked 26697660396055 = true from checked_of_cells (cells := group5_pathCells51) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells52 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w182, none, none, some w38, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w184, some w0, none, none, none, none, some w7, some w109,
  none, some w97, some w13438, some w814, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w1661, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w14, some w4334, none, none,
  some w959, some w283, none, none, some w17, some w399, some w15, none, none, none, some w267, none,
  none, none, none, some w522, none, some w277, none, none, some w16, some w465, none, none,
  none, none, some w581, some w22, some w352, some w3541, some w1555, some w29647, none, none, none, none,
  none, some w146, some w21, some w284, some w28953, some w2127, none, none, none, none, none, none,
  some w159, some w23, some w3682, some w192, none, none, none, none, none, none, none, some w200,
  some w11540, some w1184, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w6073, some w2662,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2284
]
private def group5_pathWords52 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434906896945, 0, 0, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 591146415700, 663623988820, 728048498260, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 663623976295, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23211909921, 27181681201, 0, 0,
  41481032737, 43896951841, 0, 0, 15729124674, 18630615826, 23211909906, 0, 0,
  0, 41398265154, 0, 0, 0, 0, 17807411619, 0, 27181681059,
  0, 0, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27793174820, 32373936724, 37095634516, 41398265124, 45148698196, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36946650981, 41476499301, 45503031141, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 41476498518, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41476498791, 45503030631, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2592564516, 2743559460, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737137545
]⟩

private def group5_seed52 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697660449431, group5_pathWords52, 3, [3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group5_pathWords52.checked 26697660449431 = true from checked_of_cells (cells := group5_pathCells52) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells53 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w182, none, none, some w38, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w184, some w0, none, none, none, none, some w7, none,
  some w72, some w97, some w13438, some w814, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w1661, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w14, some w4334, none, none,
  some w959, some w283, none, none, some w17, some w399, some w15, none, none, none, some w267, none,
  none, none, none, some w1967, some w319, some w277, none, none, some w16, some w465, none, none,
  none, none, some w581, some w22, some w3402, some w266, some w13158, some w2220, none, none, none, none,
  none, some w720, some w21, some w284, some w1577, some w2127, none, none, none, none, none, none,
  some w763, some w23, some w3682, some w192, none, none, none, none, none, none, none, some w927,
  some w170, some w5045, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w6414, some w25430,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1231
]
private def group5_pathWords53 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 434906896945, 0, 0, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 591146415700, 663623988820, 728048498260, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 663623976295, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23211909921, 27181681201, 0, 0,
  41481032737, 43896951841, 0, 0, 15729124674, 18630615826, 23211909906, 0, 0,
  0, 41398265154, 0, 0, 0, 0, 18625300899, 22588918179, 27181681059,
  0, 0, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27793174820, 32383247956, 36946650708, 41476499028, 45503030868, 0, 0, 0, 0,
  0, 27793756741, 32373936709, 36946650981, 41398264389, 45503031141, 0, 0, 0,
  0, 0, 0, 32383247446, 36946650198, 41476498518, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 37095621991, 40853718375, 45148685671, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2587391524, 2821793364, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735892361
]⟩

private def group5_seed53 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697660451351, group5_pathWords53, 3, [3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group5_pathWords53.checked 26697660451351 = true from checked_of_cells (cells := group5_pathCells53) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells54 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w182, some w59, none, some w38, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w184, some w0, none, none, none, none, some w7, none,
  none, some w97, some w8078, some w790, none, none, none, none, none, some w4, none, none,
  some w1531, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w1661, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w14, some w4334, some w2498, some w188,
  some w8590, some w1404, none, none, some w17, some w399, some w15, none, some w254, none, some w267, none,
  none, none, none, none, none, some w277, none, none, some w16, some w465, none, none,
  none, none, some w581, some w22, none, some w3541, some w2152, some w165, none, none, none, none,
  none, some w720, some w21, some w1553, some w160, some w2348, none, none, none, none, none, none,
  some w763, some w23, some w3682, some w192, none, none, none, none, none, none, none, some w1355,
  some w28955, some w4182, none, none, none, none, none, none, none, none, some w1449, some w37,
  none, none, none, none, none, none, none, none, none, some w1625, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w3131, none, some w2960, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w24660
]
private def group5_pathWords54 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434906896945, 517983327265, 0, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 663692064340, 728116573780, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 663696380485, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 663623976295, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23211909921, 27181681201, 32383587361, 36946990113,
  41476838433, 45503370273, 0, 0, 15729124674, 18630615826, 23211909906, 0, 32373957954,
  0, 41398265154, 0, 0, 0, 0, 0, 0, 27181681059,
  0, 0, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27793174820, 0, 37095634516, 41481023780, 45507555620, 0, 0, 0, 0,
  0, 27793756741, 32373936709, 36946997829, 40926122565, 45221089861, 0, 0, 0,
  0, 0, 0, 32383247446, 36946650198, 41476498518, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946990119, 41476838439, 45503370279, 0,
  0, 0, 0, 0, 0, 0, 0, 41396028024, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43861157769, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2016826401,
  0, 2592564001, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2553697319
]⟩

private def group5_seed54 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697660453399, group5_pathWords54, 3, [0, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group5_pathWords54.checked 26697660453399 = true from checked_of_cells (cells := group5_pathCells54) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells55 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, none, some w107, some w10457, some w750, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w184, some w0, none, none, none, none, some w7, some w109,
  none, none, none, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w1831, some w91,
  none, none, none, none, none, none, none, some w6, some w1661, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w14, none, none, some w5562,
  some w1482, some w19192, none, none, some w17, some w399, some w15, none, none, some w246, some w19021, some w2221,
  none, none, none, some w522, none, none, none, none, some w16, some w465, none, none,
  none, none, some w581, some w22, some w352, some w1388, some w28956, some w6186, none, none, none, none,
  none, some w146, some w21, none, some w4008, some w189, none, none, none, none, none, none,
  some w159, some w23, some w13159, some w1003, none, none, none, none, none, none, none, some w200,
  some w11540, some w1184, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w193, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2284
]
private def group5_pathWords55 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 0, 591152960545, 663630533665,
  728055043105, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 663693108310, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 663623976295, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23211909921, 0, 0, 37102179361,
  40860275745, 45155243041, 0, 0, 15729124674, 18630615826, 23211909906, 0, 0,
  36947060034, 41476908354, 45503440194, 0, 0, 0, 17807411619, 0, 0,
  0, 0, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27793174820, 32373936724, 36947060004, 41476908324, 45503440164, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 41480819269, 45507351109, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 41480819286, 45507351126, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41476498791, 45503030631, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2557891617, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737137545
]⟩

private def group5_seed55 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697660514967, group5_pathWords55, 3, [0, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group5_pathWords55.checked 26697660514967 = true from checked_of_cells (cells := group5_pathCells55) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells56 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, none, some w107, some w10457, some w750, none, none,
  none, some w2, some w136, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w184, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w211, none,
  some w10458, some w1913, none, none, none, none, none, none, some w5, none, some w1831, some w91,
  none, none, none, none, none, none, none, some w6, some w1661, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w720, some w21, none, some w4008, some w189, none, none, none, none, none, none,
  some w321, none, some w11541, some w1487, none, none, none, none, none, none, none, none,
  some w15360, some w2000, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2141, some w7790, none, some w2068, some w7290, none, none,
  none, none, none, none, some w17479, none, some w10032, some w12694, none, none, none, none,
  none, none, none, none, some w9146, some w17864, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4126
]
private def group5_pathWords56 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 0, 591152960545, 663630533665,
  728055043105, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 0, 663693108325, 728117617765, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 663693108310, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 663623976295, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793756741, 32373936709, 0, 41480819269, 45507351109, 0, 0, 0,
  0, 0, 0, 32373936710, 0, 41480819270, 45507351110, 0, 0,
  0, 0, 0, 0, 0, 0, 41476498535, 45503030375, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1736643141, 2023952965, 0, 2557678149, 2826113605, 0, 0,
  0, 0, 0, 0, 2023952966, 0, 2557678150, 2826113606, 0,
  0, 0, 0, 0, 0, 0, 0, 2553357415, 2821792871,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737072009
]⟩

private def group5_seed56 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697660523031, group5_pathWords56, 2, [4, 5, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group5_pathWords56.checked 26697660523031 = true from checked_of_cells (cells := group5_pathCells56) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells57 : List (Option (WordWitness 10)) := [
  none, some w658, some w1, some w3, some w1207, some w84, none, none, some w38, some w11, none, none,
  none, some w2, none, some w83, none, none, none, none, none, none, none, none,
  none, none, none, none, some w184, some w0, none, none, none, none, some w7, none,
  some w72, none, none, none, none, none, none, none, none, some w4, none, some w252,
  some w32302, some w1611, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w186, some w32301, some w459, none, none,
  none, none, none, none, none, none, some w429, none, none, none, none, none,
  none, none, none, none, none, some w530, none, none, none, none, none, none,
  none, none, none, none, none, some w12757, some w505, some w372, some w202, some w3150, none, none,
  some w959, some w283, none, none, some w17, some w399, some w203, some w3390, none, none, some w267, none,
  none, none, none, none, some w3056, none, none, none, some w16, some w465, none, none,
  none, none, some w581, some w22, some w3402, some w266, some w13158, some w2220, none, none, none, none,
  none, some w720, some w21, some w13062, some w1577, some w29646, none, none, none, none, none, none,
  some w763, some w23, some w3682, some w192, none, none, none, none, none, none, none, some w13061,
  some w4600, some w29645, none, none, none, none, none, none, none, none, some w2546, some w1769,
  none, none, none, none, none, none, none, none, none, some w2300, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w11172, some w1194, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1842
]
private def group5_pathWords57 : PathTable 10 := ⟨#[
  0, 164625947185, 251665994785, 298089816865, 369979071025, 434991899425, 0, 0, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591146411845, 663623984965, 728048494405, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146411335, 663623984455, 728048493895, 0, 0,
  0, 0, 0, 0, 0, 0, 662249559160, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700388296585,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10289121841, 15711228961, 18630615841, 22675039009, 27186996001, 0, 0,
  41481032737, 43896951841, 0, 0, 15729124674, 18630615826, 22675038994, 27186995986, 0,
  0, 41398265154, 0, 0, 0, 0, 0, 23123691939, 0,
  0, 0, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27793174820, 32383247956, 36946650708, 41476499028, 45503030868, 0, 0, 0, 0,
  0, 27793756741, 32373936709, 37095630661, 41398264389, 45148694341, 0, 0, 0,
  0, 0, 0, 32383247446, 36946650198, 41476498518, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 37095630151, 40853726535, 45148693831, 0,
  0, 0, 0, 0, 0, 0, 0, 41391903864, 43774268536,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43795171209, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2592281157, 2843939397, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735884169
]⟩

private def group5_seed57 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697660647959, group5_pathWords57, 3, [4, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group5_pathWords57.checked 26697660647959 = true from checked_of_cells (cells := group5_pathCells57) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells58 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1362, some w84, none, none, some w38, some w11, none, none,
  none, some w2, some w1361, some w83, none, none, none, none, none, none, none, none,
  none, none, none, none, some w184, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w211, some w127,
  some w10456, some w568, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w1661, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w14971, some w3150, none, none,
  some w959, some w283, none, none, some w17, some w399, some w18191, some w3390, none, none, some w267, none,
  none, none, none, none, none, none, none, none, some w16, some w465, none, none,
  none, none, some w581, some w22, none, none, none, none, none, none, none, none,
  none, some w720, some w21, some w871, some w28952, some w7430, none, none, none, none, none, none,
  some w321, some w23, some w3682, some w192, none, none, none, none, none, none, none, some w376,
  some w15360, some w2000, none, none, none, none, none, none, none, none, some w509, some w37,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w7255, none, none, none, some w193, some w2531, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w11172, some w1194, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1842
]
private def group5_pathWords58 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 370567389985, 434991899425, 0, 0, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 370567389970, 434991899410, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 591146403685, 663623976805, 728048486245, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 663623976295, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23160464161, 27186996001, 0, 0,
  41481032737, 43896951841, 0, 0, 15729124674, 18630615826, 23160464146, 27186995986, 0,
  0, 41398265154, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27793174820, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793756741, 32373936709, 36946650213, 41476498533, 45503030373, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 41476498518, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41476498535, 45503030375, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1447527201, 0, 0,
  0, 2557891617, 2826327073, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2592281157, 2843939397, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735884169
]⟩

private def group5_seed58 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697660654103, group5_pathWords58, 3, [0, 4, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group5_pathWords58.checked 26697660654103 = true from checked_of_cells (cells := group5_pathCells58) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells59 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w84, none, some w107, some w10457, some w750, none, none,
  none, some w2, none, some w83, none, none, none, none, none, none, none, none,
  none, none, none, none, some w184, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, some w127,
  some w10456, some w568, none, none, none, none, none, none, some w5, none, some w1831, some w91,
  none, none, none, none, none, none, none, some w6, some w1661, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w202, some w3150, none, some w5562,
  some w1482, some w19192, none, none, some w17, some w399, some w203, some w3390, none, some w246, some w19021, some w2221,
  none, none, none, none, none, none, none, none, some w16, some w465, none, none,
  none, none, some w581, some w22, none, none, none, none, none, none, none, none,
  none, some w720, some w21, some w6141, some w4008, some w189, none, none, none, none, none, none,
  some w763, some w23, some w181, some w3858, none, none, none, none, none, none, none, some w927,
  some w170, some w5045, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2141, none, none, some w2068, some w7290, none, none,
  none, none, none, none, none, none, some w1386, some w12693, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1842
]
private def group5_pathWords59 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434991899425, 0, 591152960545, 663630533665,
  728055043105, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 663623976805, 728048486245, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 663693108310, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 663623976295, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 22675039009, 27186996001, 0, 37102179361,
  40860275745, 45155243041, 0, 0, 15729124674, 18630615826, 22675038994, 27186995986, 0,
  36947060034, 41476908354, 45503440194, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27793174820, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793756741, 32373936709, 37095622501, 41480819269, 45507351109, 0, 0, 0,
  0, 0, 0, 32383247446, 36946650198, 40922850390, 45217817686, 0, 0,
  0, 0, 0, 0, 0, 37095621991, 40853718375, 45148685671, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1736643141, 0, 0, 2557678149, 2826113605, 0, 0,
  0, 0, 0, 0, 0, 0, 2553357398, 2821792854, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735884169
]⟩

private def group5_seed59 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697660776983, group5_pathWords59, 3, [4, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group5_pathWords59.checked 26697660776983 = true from checked_of_cells (cells := group5_pathCells59) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells60 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, none, none, some w38, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w184, some w0, none, none, none, none, some w7, some w155,
  none, none, some w2006, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, some w13437, some w1474,
  none, none, none, none, none, none, none, some w6, some w1661, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w372, none, some w302, none, none,
  some w3291, some w141, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w4995, none, none, some w162, some w3071, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w3682, some w192, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, some w6843, none, none, some w772, some w6080, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2801, none, none, some w9150, some w14801,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1386, some w12693, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4125
]
private def group5_pathWords60 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 0, 0, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 663696519460, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 663623976310, 728048485750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 663623976295, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630615841, 0, 27238441761, 0, 0,
  41481032481, 45507564321, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  27238478116, 0, 0, 40926261540, 45221228836, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 41476498518, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 1702404897, 0,
  0, 2557891361, 2826326817, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1702375716, 0, 0, 2557817124, 2826252580, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2553357398, 2821792854, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737067913
]⟩

private def group5_seed60 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697660908311, group5_pathWords60, 2, [0, 3, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group5_pathWords60.checked 26697660908311 = true from checked_of_cells (cells := group5_pathCells60) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells61 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w84, none, none, some w38, some w11, none, none,
  none, some w2, none, some w83, none, none, none, none, none, none, none, none,
  none, none, none, none, some w184, some w0, none, none, none, none, some w7, some w155,
  none, none, none, none, none, none, none, none, none, some w4, none, some w127,
  some w10456, some w568, none, none, none, none, none, none, some w5, some w1560, some w32300, some w8089,
  none, none, none, none, none, none, none, some w6, some w1661, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w202, some w3150, none, none,
  some w959, some w283, none, none, some w17, some w399, some w203, some w3390, none, none, some w267, none,
  none, none, none, none, none, none, none, none, some w16, some w465, none, none,
  none, none, some w581, some w4995, none, none, none, none, none, none, none, none,
  none, some w720, some w21, some w6141, some w2392, some w29644, none, none, none, none, none, none,
  some w763, some w23, some w3682, some w192, none, none, none, none, none, none, none, some w286,
  some w19019, some w1486, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2141, none, none, some w11172, some w1194, none, none,
  none, none, none, none, none, none, some w1386, some w12693, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1842
]
private def group5_pathWords61 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434991899425, 0, 0, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 663623976805, 728048486245, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403670, 663623976790, 728048486230, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 663623976295, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 22675039009, 27186996001, 0, 0,
  41481032737, 43896951841, 0, 0, 15729124674, 18630615826, 22675038994, 27186995986, 0,
  0, 41398265154, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27238478116, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793756741, 32373936709, 37095622501, 40853718885, 45148686181, 0, 0, 0,
  0, 0, 0, 32383247446, 36946650198, 41476498518, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41476498519, 45503030359, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1736643141, 0, 0, 2592281157, 2843939397, 0, 0,
  0, 0, 0, 0, 0, 0, 2553357398, 2821792854, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735884169
]⟩

private def group5_seed61 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697661170199, group5_pathWords61, 3, [4, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group5_pathWords61.checked 26697661170199 = true from checked_of_cells (cells := group5_pathCells61) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells62 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, some w100, some w132, none, some w2466, some w11, none, none,
  some w26, some w2, some w285, some w477, some w131, none, some w7010, some w50, none, none, none, none,
  none, none, none, none, some w184, some w0, none, none, none, none, some w27, none,
  none, none, some w9492, some w397, none, none, none, none, none, some w31, none, none,
  some w650, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w8738, some w1833, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w596, none, some w372, some w14, none, none, none,
  some w3291, none, none, none, none, some w399, some w15, none, none, none, some w3853, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1919, none, none, none, some w684, none, none, none, none, none,
  none, none, none, none, some w4814, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w11035, none, some w9974,
  some w2869, none, none, none, some w17728, none, none, none, none, some w14500, some w6046, none,
  none, none, some w17727, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w17319, none, none, none, some w6068, none,
  none, none, none, none, none, none, none, none, some w24929
]
private def group5_pathWords62 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 444690813985, 508224447265, 0, 662320940065,
  728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 444690813970, 508224447250, 0,
  662320940050, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 663696519700, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 662265169765, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 663641732455, 728066241895, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 0, 18630615841, 23211909921, 0, 0, 0,
  41481032481, 0, 0, 0, 0, 18630615826, 23211909906, 0, 0,
  0, 41481032466, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211946516,
  0, 0, 0, 40926261780, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 41390737253, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 612853041, 0, 1215714081, 1450746657, 0, 0,
  0, 2592363297, 0, 0, 0, 0, 1215714066, 1450746642, 0,
  0, 0, 2592363282, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450746644, 0, 0, 0, 2557891348, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2592350517
]⟩

private def group5_seed62 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697668772639, group5_pathWords62, 2, [0, 1, 3, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group5_pathWords62.checked 26697668772639 = true from checked_of_cells (cells := group5_pathCells62) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells63 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w100, some w132, none, some w765, some w13, none, none,
  none, some w2, none, none, some w131, none, some w764, some w12, none, none, none, none,
  none, none, none, none, some w184, some w0, none, none, none, none, some w7, none,
  none, none, some w2006, some w67, none, none, none, none, none, some w4, none, none,
  some w196, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w8738, some w1833, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, none, none, none, none, some w3277, none,
  some w80, some w1346, none, none, none, none, none, none, some w3276, none, some w85, some w1367,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w2984, some w19193, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, some w11035, none, none,
  none, none, some w3513, none, some w17728, some w3053, none, none, none, none, none, none,
  some w17424, none, some w17727, some w6879, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w11148, some w25431, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1549
]
private def group5_pathWords63 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 444690813985, 508224447265, 0, 663696524065,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  663696524050, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 663696519460, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 663641732455, 728066241895, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 0, 0, 0, 0, 31764030241, 0,
  40926266145, 45221233441, 0, 0, 0, 0, 0, 0, 31764030226,
  0, 40926266130, 45221233426, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 40871474535, 45166441831, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 612853041, 0, 0, 0, 0, 2023371809,
  0, 2592363297, 2844021537, 0, 0, 0, 0, 0, 0,
  1985251890, 0, 2592363282, 2844021522, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2554475879, 2822911335,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2739234697
]⟩

private def group5_seed63 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697668772663, group5_pathWords63, 2, [0, 1, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group5_pathWords63.checked 26697668772663 = true from checked_of_cells (cells := group5_pathCells63) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

def batch85 : Array (CliqueBoxSeed 10 3 7 8 (by decide)) :=
  #[group5_seed0, group5_seed1, group5_seed2, group5_seed3, group5_seed4, group5_seed5, group5_seed6, group5_seed7, group5_seed8, group5_seed9, group5_seed10, group5_seed11, group5_seed12, group5_seed13, group5_seed14, group5_seed15, group5_seed16, group5_seed17, group5_seed18, group5_seed19, group5_seed20, group5_seed21, group5_seed22, group5_seed23, group5_seed24, group5_seed25, group5_seed26, group5_seed27, group5_seed28, group5_seed29, group5_seed30, group5_seed31, group5_seed32, group5_seed33, group5_seed34, group5_seed35, group5_seed36, group5_seed37, group5_seed38, group5_seed39, group5_seed40, group5_seed41, group5_seed42, group5_seed43, group5_seed44, group5_seed45, group5_seed46, group5_seed47, group5_seed48, group5_seed49, group5_seed50, group5_seed51, group5_seed52, group5_seed53, group5_seed54, group5_seed55, group5_seed56, group5_seed57, group5_seed58, group5_seed59, group5_seed60, group5_seed61, group5_seed62, group5_seed63]

end RamseyC11.CliqueProfiles.Ear3Length8
end

section
namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 8192
set_option maxHeartbeats 0

open ExactPathReplay TrianglePathBank

private def group6_pathCells0 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, some w132, none, some w765, some w13, none, none,
  none, some w2, some w136, none, some w131, none, some w764, some w12, none, none, none, none,
  none, none, none, none, some w184, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w211, none,
  some w196, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, none, none, some w3971, none, some w3277, none,
  some w80, none, none, none, none, none, some w5524, none, some w3276, none, some w85, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w21, none, some w11495, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w3677, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w14447, none, none,
  some w2325, none, some w17415, none, some w4122, none, none, none, none, none, some w4307, none,
  some w24005, none, some w8432, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w7790, none, some w2381, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w3959
]
private def group6_pathWords0 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 508224447265, 0, 663696524065,
  728121033505, 0, 0, 0, 298089816850, 362514326290, 0, 508224447250, 0,
  663696524050, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 0, 662249441125, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 0, 0, 22657147681, 0, 31764030241, 0,
  40926266145, 0, 0, 0, 0, 0, 22657147666, 0, 31764030226,
  0, 40926266130, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 32373936709, 0, 40973182053, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 40973182055, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 610765361, 0, 0, 1450722081, 0, 1984471841,
  0, 2557887265, 0, 0, 0, 0, 0, 1450722066, 0,
  1984471826, 0, 2557887250, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2023952965, 0, 2560823877, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586911847
]⟩

private def group6_seed0 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697668780599, group6_pathWords0, 2, [0, 1, 4, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group6_pathWords0.checked 26697668780599 = true from checked_of_cells (cells := group6_pathCells0) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells1 : List (Option (WordWitness 10)) := [
  none, some w1489, some w1, some w3, some w3701, some w182, some w132, none, some w460, some w11, none, none,
  none, some w2, none, none, some w131, none, none, none, none, none, none, none,
  none, none, none, none, some w184, some w0, none, none, none, none, some w7, none,
  none, some w97, some w2463, none, none, none, none, none, none, some w4, none, none,
  some w196, none, none, none, none, none, none, none, some w5, none, some w1513, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w1494, none, none, none, none, none,
  none, none, none, none, none, some w1562, none, none, none, none, none, none,
  none, none, none, none, none, some w17993, some w505, some w372, some w14, some w245, some w3277, none,
  some w959, some w41, none, none, some w17, some w399, some w15, some w258, some w3276, none, none, none,
  none, none, none, none, some w3057, some w277, none, none, some w16, some w465, none, none,
  none, none, some w581, some w22, none, some w3541, some w343, none, none, none, none, none,
  none, some w720, some w21, some w284, some w2080, some w734, none, none, none, none, none, none,
  some w763, some w23, some w756, some w3547, none, none, none, none, none, none, none, some w927,
  some w35, none, none, none, none, none, none, none, none, none, some w2395, some w1794,
  none, none, none, none, none, none, none, none, none, some w2027, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w12514, some w17423, none, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w7264, none, some w612, none, none, none, none, none,
  none, none, none, none, some w1307
]
private def group6_pathWords1 : PathTable 10 := ⟨#[
  0, 169202981425, 251665994785, 298089816865, 371284548145, 434906896945, 508224447265, 0, 663696523825,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 655570925140, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249636950, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249629000, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700389414025,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10575186481, 15711228961, 18630615841, 23211909921, 27188110113, 31764030241, 0,
  41481032737, 45507564577, 0, 0, 15729124674, 18630615826, 23211909906, 27188110098, 31764030226,
  0, 0, 0, 0, 0, 0, 0, 23205284259, 27181681059,
  0, 0, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27793174820, 0, 37095634516, 41390601812, 0, 0, 0, 0, 0,
  0, 27793756741, 32373936709, 36946650981, 41390602309, 43774150501, 0, 0, 0,
  0, 0, 0, 32383247446, 36946650198, 40973182038, 43774346326, 0, 0,
  0, 0, 0, 0, 0, 37095621991, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391973704, 43774338376,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43796288649, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1699259169, 1985251889,
  0, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023957590, 0, 2586911830, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586985831
]⟩

private def group6_seed1 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697668837911, group6_pathWords1, 3, [0, 5, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group6_pathWords1.checked 26697668837911 = true from checked_of_cells (cells := group6_pathCells1) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells2 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w1591, some w132, none, some w765, some w13, none, none,
  none, some w2, none, some w1590, some w131, none, some w764, some w12, none, none, none, none,
  none, none, none, none, some w184, some w0, none, none, none, none, some w7, some w155,
  none, none, none, none, none, none, none, none, none, some w4, none, none,
  some w196, none, none, none, none, none, none, none, some w5, some w185, some w1986, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, none, none, none, some w12865, some w3277, none,
  some w80, none, none, none, none, none, none, some w12864, some w3276, none, some w85, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w763, none, some w756, none, none, none, none, none, none, none, none, none,
  some w5033, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w9956, none, none,
  none, some w8391, some w14572, none, some w2738, none, none, none, none, none, none, some w11084,
  some w14571, none, some w10037, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w7264, none, some w612, none, none, none, none, none,
  none, none, none, none, some w3647
]
private def group6_pathWords2 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 443799937825, 508224447265, 0, 663696524065,
  728121033505, 0, 0, 0, 298089816850, 0, 443799937810, 508224447250, 0,
  663696524050, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 662249441110, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 0, 0, 0, 27737498401, 31764030241, 0,
  40926266145, 0, 0, 0, 0, 0, 0, 27737498386, 31764030226,
  0, 40926266130, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32383247446, 0, 40973182038, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 40973182039, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609716785, 0, 0, 0, 1702380321, 1967694625,
  0, 2557821729, 0, 0, 0, 0, 0, 0, 1702380306,
  1967694610, 0, 2557821714, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023957590, 0, 2586911830, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586911831
]⟩

private def group6_seed2 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697669296695, group6_pathWords2, 2, [0, 1, 5, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group6_pathWords2.checked 26697669296695 = true from checked_of_cells (cells := group6_pathCells2) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells3 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, some w132, none, some w460, some w11, none, none,
  none, some w2, some w136, none, some w131, none, none, none, none, none, none, none,
  none, none, none, none, some w184, some w0, none, none, none, none, some w7, none,
  none, none, some w62, none, none, none, none, none, none, some w4, some w211, none,
  some w1101, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w3971, some w245, some w3277, none,
  some w959, some w41, none, none, some w17, some w399, some w5524, some w258, some w3276, none, none, none,
  none, none, none, none, none, none, some w248, none, some w16, some w465, none, none,
  none, none, some w581, some w22, none, none, some w584, some w326, none, none, none, none,
  none, some w720, some w21, some w871, some w2547, some w2126, none, none, none, none, none, none,
  some w321, some w23, some w756, none, none, none, none, none, none, none, none, some w376,
  some w3677, some w4379, none, none, none, none, none, none, none, none, some w509, some w37,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w23712, none, some w17415, none, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w7790, none, some w2381, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w3959
]
private def group6_pathWords3 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 508224447265, 0, 663696523825,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 508224447250, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 0, 662249698885, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 22657147681, 27188110113, 31764030241, 0,
  41481032737, 45507564577, 0, 0, 15729124674, 18630615826, 22657147666, 27188110098, 31764030226,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  31763630499, 0, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27793174820, 0, 0, 41392043604, 43774408276, 0, 0, 0, 0,
  0, 27793756741, 32373936709, 36946650213, 41392043589, 43774408261, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 40973182038, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 40973182055, 43774395751, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1447600929, 0, 1984471841,
  0, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2023952965, 0, 2560823877, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586911847
]⟩

private def group6_seed3 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697672974871, group6_pathWords3, 3, [0, 4, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group6_pathWords3.checked 26697672974871 = true from checked_of_cells (cells := group6_pathCells3) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells4 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w1591, some w132, none, some w460, some w11, none, none,
  none, some w2, none, some w1590, some w131, none, none, none, none, none, none, none,
  none, none, none, none, some w184, some w0, none, none, none, none, some w7, some w155,
  none, none, some w62, none, none, none, none, none, none, some w4, none, none,
  some w196, none, none, none, none, none, none, none, some w5, some w185, some w1986, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w14, some w12865, some w3277, none,
  some w959, some w41, none, none, some w17, some w399, some w15, some w12864, some w3276, none, none, none,
  none, none, none, none, none, some w1869, some w248, none, some w16, some w465, none, none,
  none, none, some w581, some w4995, none, none, some w584, some w326, none, none, none, none,
  none, some w720, some w21, none, some w282, some w734, none, none, none, none, none, none,
  some w763, some w23, some w756, some w5857, none, none, none, none, none, none, none, some w286,
  some w5033, some w4379, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w7264, none, some w612, none, none, none, none, none,
  none, none, none, none, some w3647
]
private def group6_pathWords4 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 443799937825, 508224447265, 0, 663696523825,
  728121033265, 0, 0, 0, 298089816850, 0, 443799937810, 508224447250, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 662249441110, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23211909921, 27737498401, 31764030241, 0,
  41481032737, 45507564577, 0, 0, 15729124674, 18630615826, 23211909906, 27737498386, 31764030226,
  0, 0, 0, 0, 0, 0, 0, 0, 27737098659,
  31763630499, 0, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27238478116, 0, 0, 41392043604, 43774408276, 0, 0, 0, 0,
  0, 27793756741, 32373936709, 0, 41390606181, 43774150501, 0, 0, 0,
  0, 0, 0, 32383247446, 36946650198, 40973182038, 43774150486, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 40973182039, 43774395751, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023957590, 0, 2586911830, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586911831
]⟩

private def group6_seed4 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697673490967, group6_pathWords4, 3, [5, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group6_pathWords4.checked 26697673490967 = true from checked_of_cells (cells := group6_pathCells4) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells5 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w132, none, some w460, some w11, none, none,
  none, some w2, none, none, some w131, none, some w1396, none, none, none, none, none,
  none, none, some w1528, none, some w184, some w0, none, none, none, none, some w7, none,
  none, none, some w598, none, none, none, none, none, none, some w4, none, none,
  some w196, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w256, some w1610, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w14, some w245, some w3277, none,
  some w959, some w41, none, none, some w17, some w399, some w15, some w258, some w3276, none, none, some w2026,
  none, none, none, none, none, some w2167, some w27197, none, some w16, some w465, none, none,
  none, none, some w581, some w22, none, none, some w2986, some w1009, none, none, none, none,
  none, some w720, some w21, none, some w1057, some w734, none, none, none, none, none, none,
  some w763, some w23, some w756, some w2219, none, none, none, none, none, none, none, some w927,
  some w35, some w2398, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w17423, none, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w5217
]
private def group6_pathWords5 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 508224447265, 0, 663696523825,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  662255920450, 0, 0, 0, 0, 0, 0, 0, 508217624995,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 662265427540, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 728017028455, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23211909921, 27188110113, 31764030241, 0,
  41481032737, 45507564577, 0, 0, 15729124674, 18630615826, 23211909906, 27188110098, 31764030226,
  0, 0, 43780629826, 0, 0, 0, 0, 0, 27181287843,
  31763601571, 0, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27793174820, 0, 0, 41390995028, 43790136916, 0, 0, 0, 0,
  0, 27793756741, 32373936709, 0, 41391589221, 43774150501, 0, 0, 0,
  0, 0, 0, 32383247446, 36946650198, 40973182038, 45501064278, 0, 0,
  0, 0, 0, 0, 0, 37095621991, 41390589287, 45501007207, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1985251889,
  0, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2551334247
]⟩

private def group6_seed5 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697670869527, group6_pathWords5, 3, [0, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group6_pathWords5.checked 26697670869527 = true from checked_of_cells (cells := group6_pathCells5) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells6 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w100, some w440, none, some w765, some w13, none, none,
  none, some w2, none, none, none, none, some w764, some w12, none, none, none, none,
  none, none, none, none, some w184, some w0, none, none, none, none, some w7, none,
  some w112, none, some w2006, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w129, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, none, some w372, none, none, none, none,
  some w80, some w1346, none, none, none, some w399, none, none, none, none, some w85, some w1367,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w162, some w3071, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, some w2958, none, some w1008,
  none, none, none, none, some w7282, some w1538, none, none, none, some w2064, none, none,
  none, none, some w12637, some w3519, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w17729, some w3382,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1107
]
private def group6_pathWords6 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 444690813985, 508292641825, 0, 663696524065,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  663696524050, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  508292641060, 0, 663696519460, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 0, 18630615841, 0, 0, 0, 0,
  40926266145, 45221233441, 0, 0, 0, 18630615826, 0, 0, 0,
  0, 40926266130, 45221233426, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 40926261540, 45221228836, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609786417, 0, 1166648097, 0, 0, 0,
  0, 2592424737, 2844082977, 0, 0, 0, 1166648082, 0, 0,
  0, 0, 2592424722, 2844082962, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2592420132, 2844078372, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735883657
]⟩

private def group6_seed6 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697685549879, group6_pathWords6, 2, [0, 1, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group6_pathWords6.checked 26697685549879 = true from checked_of_cells (cells := group6_pathCells6) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells7 : List (Option (WordWitness 10)) := [
  none, some w960, some w1, some w383, some w78, some w387, some w440, none, some w765, some w13, none, none,
  none, some w382, none, some w386, none, none, some w764, some w12, none, none, none, none,
  none, none, none, none, some w184, some w0, none, none, none, none, some w7, none,
  some w112, none, none, none, none, none, none, none, none, some w4, none, some w127,
  some w2919, none, none, none, none, none, none, none, some w5, none, some w559, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w495, none, none, none, none, none,
  none, none, none, none, none, some w887, none, none, none, none, none, none,
  none, none, none, none, none, some w25794, some w505, some w18139, some w202, some w18322, some w2254, none,
  some w80, some w1346, none, none, some w17, some w18138, some w203, some w18321, some w2253, none, some w85, some w1367,
  none, none, none, none, none, none, none, none, some w16, some w465, none, none,
  none, none, some w581, some w406, some w3663, none, none, none, none, none, none, none,
  none, some w720, some w21, some w6141, some w896, none, none, none, none, none, none, none,
  some w763, some w23, some w756, some w10314, none, none, none, none, none, none, none, some w927,
  some w35, none, none, none, none, none, none, none, none, none, some w5034, some w3854,
  none, none, none, none, none, none, none, none, none, some w4381, none, none,
  none, none, none, none, none, none, none, none, none, some w2958, none, none,
  none, none, none, none, some w7282, some w1538, none, none, none, none, none, none,
  none, none, some w12637, some w3519, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1107
]
private def group6_pathWords7 : PathTable 10 := ⟨#[
  0, 156604340785, 251665994785, 306646197025, 371390559265, 443548279585, 508292641825, 0, 663696524065,
  728121033505, 0, 0, 0, 306646197010, 0, 443548279570, 0, 0,
  663696524050, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  508292641060, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 655570913125, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249437270, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249436760, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386338185,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9787771441, 15711228961, 19165389601, 22675039009, 27721769761, 31231419169, 0,
  40926266145, 45221233441, 0, 0, 15729124674, 19165389586, 22675038994, 27721769746, 31231419154,
  0, 40926266130, 45221233426, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27256303908, 31768326436, 0, 0, 0, 0, 0, 0, 0,
  0, 27793756741, 32373936709, 37095622501, 41390589797, 0, 0, 0, 0,
  0, 0, 0, 32383247446, 36946650198, 40973182038, 43774146646, 0, 0,
  0, 0, 0, 0, 0, 37095621991, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391781464, 43774146136,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793212809, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609786417, 0, 0, 0, 0, 0,
  0, 2592424737, 2844082977, 0, 0, 0, 0, 0, 0,
  0, 0, 2592424722, 2844082962, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735883657
]⟩

private def group6_seed7 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697685811767, group6_pathWords7, 3, [0, 1, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group6_pathWords7.checked 26697685811767 = true from checked_of_cells (cells := group6_pathCells7) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells8 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w6983, some w440, none, some w765, some w13, none, none,
  none, some w2, none, none, none, none, some w764, some w12, none, none, none, none,
  none, none, none, none, some w184, some w0, none, none, none, none, some w7, some w1378,
  some w112, none, none, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, some w2918, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w14, some w1971, some w275, none,
  some w80, some w1346, none, none, some w17, some w399, some w15, some w2168, some w289, none, some w85, some w1367,
  none, none, none, none, none, none, none, none, some w16, some w465, none, none,
  none, none, some w581, some w12868, some w3663, none, none, none, none, none, none, none,
  none, some w720, some w21, none, none, none, none, none, none, none, none, none,
  some w763, some w23, some w756, some w1069, none, none, none, none, none, none, none, some w286,
  some w5033, none, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, some w9956, none, none,
  none, none, none, none, some w2738, some w12696, none, none, none, none, none, none,
  none, none, some w10037, some w12695, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1107
]
private def group6_pathWords8 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 443868132385, 508292641825, 0, 663696524065,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  663696524050, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 443868131620,
  508292641060, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 655570912630, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23211909921, 27741758241, 31768290081, 0,
  40926266145, 45221233441, 0, 0, 15729124674, 18630615826, 23211909906, 27741758226, 31768290066,
  0, 40926266130, 45221233426, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27741794596, 31768326436, 0, 0, 0, 0, 0, 0, 0,
  0, 27793756741, 32373936709, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32383247446, 36946650198, 40973182038, 43774138486, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 40973182039, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609716785, 0, 0, 0, 0, 0,
  0, 2557821729, 2826257185, 0, 0, 0, 0, 0, 0,
  0, 0, 2557821714, 2826257170, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735883657
]⟩

private def group6_seed8 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697686073911, group6_pathWords8, 3, [0, 1, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 16
  validPaths := (show group6_pathWords8.checked 26697686073911 = true from checked_of_cells (cells := group6_pathCells8) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells9 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w143, none, some w460, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w184, some w0, none, none, none, none, some w7, some w109,
  some w112, none, some w62, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w129, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w14, some w483, some w275, none,
  some w959, some w41, none, none, some w17, some w399, some w15, none, some w289, none, none, none,
  none, none, none, some w522, none, none, some w248, none, some w16, some w465, none, none,
  none, none, some w581, some w406, some w3663, none, some w584, some w326, none, none, none, none,
  none, some w146, some w21, none, some w282, none, none, none, none, none, none, none,
  some w159, some w23, some w756, some w1069, none, none, none, none, none, none, none, some w200,
  some w4003, none, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w12518, some w515, none, some w6073, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w14609, none, some w10046, none, none, none, none, none,
  none, none, none, none, some w3263
]
private def group6_pathWords9 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 508218087985, 0, 663696523825,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  508292641060, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23211909921, 27181750833, 31768290081, 0,
  41481032737, 45507564577, 0, 0, 15729124674, 18630615826, 23211909906, 0, 31768290066,
  0, 0, 0, 0, 0, 0, 17807411619, 0, 0,
  31763630499, 0, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27256303908, 31768326436, 0, 41392043604, 43774408276, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 41390606181, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 40973182038, 43774138486, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 40973182311, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1703555364, 2023371044, 0, 2592564516, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023952982, 0, 2560823894, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586912103
]⟩

private def group6_seed9 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697689744023, group6_pathWords9, 3, [3, 5, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 16
  validPaths := (show group6_pathWords9.checked 26697689744023 = true from checked_of_cells (cells := group6_pathCells9) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells10 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w2156, some w143, none, some w460, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w184, some w0, none, none, none, none, some w7, some w1378,
  some w112, none, some w62, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, some w2918, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w372, none, some w1971, some w275, none,
  some w959, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w12868, some w3663, none, some w584, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w763, none, some w756, none, none, none, none, none, none, none, none, none,
  some w5033, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w7253,
  none, some w23879, some w8402, none, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w12518, some w17405, none, some w24826, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w7264, none, some w612, none, none, none, none, none,
  none, none, none, none, some w3647
]
private def group6_pathWords10 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 443793578545, 508218087985, 0, 663696523825,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 443868131620,
  508292641060, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 655570912630, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630615841, 0, 27741758241, 31768290081, 0,
  41481032737, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  27741794596, 31768326436, 0, 41392043604, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32383247446, 0, 40973182038, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 40973182039, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1165533985, 0, 1733862177, 1985520417,
  0, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1703555364, 1971990820, 0, 2587002708, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023957590, 0, 2586911830, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586911831
]⟩

private def group6_seed10 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697690268183, group6_pathWords10, 2, [0, 3, 5, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group6_pathWords10.checked 26697690268183 = true from checked_of_cells (cells := group6_pathCells10) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells11 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, none, none, some w38, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w184, some w0, none, none, none, none, some w7, some w1378,
  some w112, none, none, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, some w13437, some w1474,
  none, none, none, none, none, none, none, some w6, some w1661, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w14, some w1971, some w275, none,
  some w959, some w283, none, none, some w17, some w399, some w15, some w2168, some w289, none, some w267, none,
  none, none, none, none, none, none, none, none, some w16, some w465, none, none,
  none, none, some w581, some w12868, some w3663, none, none, none, none, none, none, none,
  none, some w720, some w21, none, none, none, none, none, none, none, none, none,
  some w763, some w23, some w3682, some w192, none, none, none, none, none, none, none, some w286,
  some w19019, some w1486, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2657, none, some w1386, some w12693, none, none, none, none,
  none, none, none, none, some w9145, some w25429, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1107
]
private def group6_pathWords11 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 0, 0, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 443868131620,
  508292641060, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 663623976310, 728048485750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 663623976295, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23211909921, 27741758241, 31768290081, 0,
  41481032737, 43896951841, 0, 0, 15729124674, 18630615826, 23211909906, 27741758226, 31768290066,
  0, 41398265154, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27741794596, 31768326436, 0, 0, 0, 0, 0, 0, 0,
  0, 27793756741, 32373936709, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32383247446, 36946650198, 41476498518, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41476498519, 45503030359, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2016486486, 0, 2553357398, 2821792854, 0,
  0, 0, 0, 0, 0, 0, 0, 2553357399, 2821792855,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735883657
]⟩

private def group6_seed11 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697694462487, group6_pathWords11, 3, [5, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group6_pathWords11.checked 26697694462487 = true from checked_of_cells (cells := group6_pathCells11) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells12 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, none, some w132, none, some w765, some w13, none, none,
  none, some w2, none, none, some w131, none, some w764, some w12, none, none, none, none,
  none, none, none, none, some w184, some w0, none, none, none, none, some w7, none,
  some w112, none, none, none, none, none, none, none, none, some w4, none, none,
  some w196, none, none, none, none, none, none, none, some w5, none, some w129, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w14, some w245, some w3277, none,
  some w80, some w1346, none, none, some w17, some w399, some w15, some w258, some w3276, none, some w85, some w1367,
  none, none, none, none, none, none, none, none, some w16, some w465, none, none,
  none, none, some w581, some w406, some w3663, none, none, none, none, none, none, none,
  none, some w720, some w21, none, some w1484, some w734, none, none, none, none, none, none,
  some w763, some w23, some w756, some w1069, none, none, none, none, none, none, none, some w927,
  some w35, some w7413, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, some w2958, none, none,
  none, none, none, none, some w7282, some w1538, none, none, none, none, none, none,
  none, none, some w12637, some w3519, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1107
]
private def group6_pathWords12 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 0, 508224447265, 0, 663696524065,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  663696524050, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  508292641060, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23211909921, 27188110113, 31764030241, 0,
  40926266145, 45221233441, 0, 0, 15729124674, 18630615826, 23211909906, 27188110098, 31764030226,
  0, 40926266130, 45221233426, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27256303908, 31768326436, 0, 0, 0, 0, 0, 0, 0,
  0, 27793756741, 32373936709, 0, 41391785829, 43774150501, 0, 0, 0,
  0, 0, 0, 32383247446, 36946650198, 40973182038, 43774138486, 0, 0,
  0, 0, 0, 0, 0, 37095621991, 41390589287, 43774149991, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609786417, 0, 0, 0, 0, 0,
  0, 2592424737, 2844082977, 0, 0, 0, 0, 0, 0,
  0, 0, 2592424722, 2844082962, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735883657
]⟩

private def group6_seed12 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697702326839, group6_pathWords12, 3, [0, 1, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group6_pathWords12.checked 26697702326839 = true from checked_of_cells (cells := group6_pathCells12) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells13 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w1591, some w132, none, some w460, some w11, none, none,
  none, some w2, none, some w1590, some w131, none, none, none, none, none, none, none,
  none, none, none, none, some w184, some w0, none, none, none, none, some w7, some w1378,
  some w112, none, none, none, none, none, none, none, none, some w4, none, none,
  some w196, none, none, none, none, none, none, none, some w5, some w185, some w1986, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, none, some w372, none, some w12865, some w3277, none,
  none, none, none, none, none, some w399, none, some w12864, some w3276, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w12868, some w3663, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w763, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w9956, none, some w7253,
  none, some w12514, some w14572, none, none, none, none, none, none, some w7769, none, some w14541,
  some w14571, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w12518, some w17405, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w7264
]
private def group6_pathWords13 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 443799937825, 508224447265, 0, 663696523825,
  728121033265, 0, 0, 0, 298089816850, 0, 443799937810, 508224447250, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 443868131620,
  508292641060, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 662249441110, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 0, 18630615841, 0, 27737498401, 31764030241, 0,
  0, 0, 0, 0, 0, 18630615826, 0, 27737498386, 31764030226,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  27741794596, 31768326436, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32383247446, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609716785, 0, 1165533985, 0, 1699259169, 1967694625,
  0, 0, 0, 0, 0, 0, 1165533970, 0, 1699259154,
  1967694610, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1703555364, 1971990820, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023957590
]⟩

private def group6_seed13 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697702851095, group6_pathWords13, 2, [0, 1, 3, 5, 6]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group6_pathWords13.checked 26697702851095 = true from checked_of_cells (cells := group6_pathCells13) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells14 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w132, none, some w460, some w11, none, none,
  none, some w2, none, none, some w131, none, none, none, none, none, none, none,
  none, none, none, none, some w184, some w0, none, none, none, none, some w7, none,
  some w112, none, some w62, none, none, none, none, none, none, some w4, none, none,
  some w196, none, none, none, none, none, none, none, some w5, none, some w129, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w14, some w245, some w3277, none,
  some w959, some w41, none, none, some w17, some w399, some w15, some w258, some w3276, none, none, none,
  none, none, none, none, none, none, some w248, none, some w16, some w465, none, none,
  none, none, some w581, some w406, some w3663, none, some w584, some w326, none, none, none, none,
  none, some w720, some w21, none, some w282, some w734, none, none, none, none, none, none,
  some w763, some w23, some w756, some w1069, none, none, none, none, none, none, none, some w927,
  some w35, some w4379, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w8402, none, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1307
]
private def group6_pathWords14 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 508224447265, 0, 663696523825,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  508292641060, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23211909921, 27188110113, 31764030241, 0,
  41481032737, 45507564577, 0, 0, 15729124674, 18630615826, 23211909906, 27188110098, 31764030226,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  31763630499, 0, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27256303908, 31768326436, 0, 41392043604, 43774408276, 0, 0, 0, 0,
  0, 27793756741, 32373936709, 0, 41390606181, 43774150501, 0, 0, 0,
  0, 0, 0, 32383247446, 36946650198, 40973182038, 43774138486, 0, 0,
  0, 0, 0, 0, 0, 37095621991, 41390589287, 43774395751, 0,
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
  0, 0, 0, 0, 0, 0, 0, 2586985831
]⟩

private def group6_seed14 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697706521111, group6_pathWords14, 3, [0, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group6_pathWords14.checked 26697706521111 = true from checked_of_cells (cells := group6_pathCells14) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells15 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w100, some w1656, none, some w765, some w13, none, none,
  none, some w2, none, none, none, none, some w764, some w12, none, none, none, none,
  none, none, none, none, some w184, some w0, none, none, none, none, some w7, none,
  none, none, some w2006, some w67, none, none, none, none, none, some w4, some w198, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, none, some w372, none, none, none, none,
  some w80, some w1346, none, none, none, some w399, none, none, none, none, some w85, some w1367,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w162, some w3071, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, some w9955, none, some w7767,
  none, none, none, none, some w2430, some w10078, none, none, none, some w14486, none, none,
  none, none, some w6860, some w11206, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w11151, some w25435,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2164
]
private def group6_pathWords15 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 444690813985, 509115323425, 0, 663696524065,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  663696524050, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 663696519460, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 0, 18630615841, 0, 0, 0, 0,
  40926266145, 45221233441, 0, 0, 0, 18630615826, 0, 0, 0,
  0, 40926266130, 45221233426, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 40926261540, 45221228836, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609651249, 0, 1164485409, 0, 0, 0,
  0, 2556773153, 2825208609, 0, 0, 0, 1164485394, 0, 0,
  0, 0, 2556773138, 2825208594, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2556768548, 2825204004, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737067657
]⟩

private def group6_seed15 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697719104311, group6_pathWords15, 2, [0, 1, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group6_pathWords15.checked 26697719104311 = true from checked_of_cells (cells := group6_pathCells15) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells16 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w59, none, some w460, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w184, some w0, none, none, none, none, some w7, some w109,
  some w1698, none, some w6578, some w801, none, none, none, none, none, some w4, some w198, none,
  some w1531, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w14, none, some w2498, some w188,
  some w2816, some w41, none, none, some w17, some w399, some w15, none, some w254, none, none, none,
  none, none, none, some w522, none, none, none, none, some w16, some w465, none, none,
  none, none, some w581, some w22, some w484, none, some w2152, some w165, none, none, none, none,
  none, some w146, some w1945, none, some w6951, some w897, none, none, none, none, none, none,
  some w159, some w23, some w756, none, none, none, none, none, none, none, none, some w200,
  some w4003, some w1054, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w7767,
  none, none, some w850, none, some w2960, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w9997, none, some w1442, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w3263
]
private def group6_pathWords16 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 517983327265, 0, 663696523825,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  509115306580, 0, 663696380500, 728120889940, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 663696380485, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23211909921, 0, 32383587361, 36946990113,
  40973521953, 45507564577, 0, 0, 15729124674, 18630615826, 23211909906, 0, 32373957954,
  0, 0, 0, 0, 0, 0, 17807411619, 0, 0,
  0, 0, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27793174820, 31819706660, 0, 41481023780, 45507555620, 0, 0, 0, 0,
  0, 27793174821, 31819706661, 0, 41481023781, 45507555621, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 40973182038, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 40973182311, 43774137991, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164485409, 0, 0, 1988731681,
  0, 2592564001, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1988768036, 0, 2557882660, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586912103
]⟩

private def group6_seed16 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697719108247, group6_pathWords16, 3, [0, 3, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group6_pathWords16.checked 26697719108247 = true from checked_of_cells (cells := group6_pathCells16) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells17 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, some w59, none, some w460, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w184, some w0, none, none, none, none, some w7, none,
  some w72, none, none, none, none, none, none, none, none, some w4, some w198, none,
  some w1531, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w14, none, some w2498, some w188,
  some w2816, some w41, none, none, some w17, some w399, some w15, none, some w254, none, none, none,
  none, none, none, none, some w319, none, none, none, some w16, some w465, none, none,
  none, none, some w581, some w22, some w484, some w266, some w2152, some w165, none, none, none, none,
  none, some w720, some w5256, none, some w160, some w2348, none, none, none, none, none, none,
  some w763, some w23, some w756, none, none, none, none, none, none, none, none, some w927,
  some w35, some w1054, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w2869, none, some w850, none, some w2960, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w3377, none, some w17657, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w5783
]
private def group6_pathWords17 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 517983327265, 0, 663696523825,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 663696380485, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23211909921, 0, 32383587361, 36946990113,
  40973521953, 45507564577, 0, 0, 15729124674, 18630615826, 23211909906, 0, 32373957954,
  0, 0, 0, 0, 0, 0, 0, 22588918179, 0,
  0, 0, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27793174820, 31819706660, 36946650708, 41481023780, 45507555620, 0, 0, 0, 0,
  0, 27793756741, 31820288581, 0, 40926122565, 45221089861, 0, 0, 0,
  0, 0, 0, 32383247446, 36946650198, 40973182038, 0, 0, 0,
  0, 0, 0, 0, 0, 37095621991, 41390589287, 43774137991, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450746657, 0, 1988731681,
  0, 2592564001, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2019758661, 0, 2556629573, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2560823911
]⟩

private def group6_seed17 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697719110167, group6_pathWords17, 3, [0, 4, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group6_pathWords17.checked 26697719110167 = true from checked_of_cells (cells := group6_pathCells17) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells18 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, some w59, none, some w460, some w11, none, none,
  none, some w2, some w136, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w184, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w198, none,
  some w1531, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w3971, none, some w2498, some w188,
  some w2816, some w41, none, none, some w17, some w399, some w5524, none, some w254, none, none, none,
  none, none, none, none, none, none, none, none, some w16, some w465, none, none,
  none, none, some w581, some w22, some w484, none, some w2152, some w165, none, none, none, none,
  none, some w720, some w5256, some w871, some w160, some w2348, none, none, none, none, none, none,
  some w321, some w23, some w756, none, none, none, none, none, none, none, none, some w376,
  some w3677, some w1054, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w17300, none, some w850, none, some w2960, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w3377, none, some w17657, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w3959
]
private def group6_pathWords18 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 517983327265, 0, 663696523825,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 663696380485, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 22657147681, 0, 32383587361, 36946990113,
  40973521953, 45507564577, 0, 0, 15729124674, 18630615826, 22657147666, 0, 32373957954,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27793174820, 31819706660, 0, 41481023780, 45507555620, 0, 0, 0, 0,
  0, 27793756741, 31820288581, 36946650213, 40926122565, 45221089861, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 40973182038, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 40973182055, 43774137991, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1416143649, 0, 1988731681,
  0, 2592564001, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2019758661, 0, 2556629573, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586911847
]⟩

private def group6_seed18 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697719116311, group6_pathWords18, 3, [0, 4, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group6_pathWords18.checked 26697719116311 = true from checked_of_cells (cells := group6_pathCells18) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells19 : List (Option (WordWitness 10)) := [
  none, some w2508, some w1, some w2131, none, some w100, some w1656, none, some w460, some w11, none, none,
  none, some w2130, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w184, some w0, none, none, none, none, some w2688, some w155,
  some w2770, none, some w2006, some w67, none, none, none, none, none, some w4, some w198, none,
  none, none, none, none, none, none, none, none, some w5, some w185, some w2918, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w2616, none, none, none, none, none,
  none, none, none, none, none, some w2702, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w12793, none, some w302, some w3977, none,
  some w3291, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w4995, some w15070, none, some w162, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w763, none, some w756, none, none, none, none, none, none, none, none, none,
  some w5033, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w7767,
  none, some w6843, some w17404, none, some w772, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w17390, some w5774, none, some w11151, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w7264, none, some w612, none, none, none, none, none,
  none, none, none, none, some w3647
]
private def group6_pathWords19 : PathTable 10 := ⟨#[
  0, 156085295665, 251665994785, 298341475105, 0, 444690813985, 509115323425, 0, 663696523825,
  728121033265, 0, 0, 0, 298341475090, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 375417090340, 435815067940,
  504266109220, 0, 663696519460, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 655570912630, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428840, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386211465,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18646344481, 0, 27238441761, 31516631841, 0,
  41481032481, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  27238478116, 31516668196, 0, 40926261540, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32383247446, 0, 40973182038, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 40973182039, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164485409, 0, 1702404897, 1969791777,
  0, 2557891361, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1752510756, 2019897636, 0, 2556768548, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023957590, 0, 2586911830, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586911831
]⟩

private def group6_seed19 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697719628567, group6_pathWords19, 2, [0, 3, 5, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group6_pathWords19.checked 26697719628567 = true from checked_of_cells (cells := group6_pathCells19) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells20 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w143, none, some w460, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w184, some w0, none, none, none, none, some w7, some w109,
  some w1698, none, some w62, none, none, none, none, none, none, some w4, some w198, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w14, some w483, some w4782, none,
  some w959, some w41, none, none, some w17, some w399, some w15, none, none, none, none, none,
  none, none, none, some w522, none, none, some w248, none, some w16, some w465, none, none,
  none, none, some w581, some w22, some w484, none, some w584, some w326, none, none, none, none,
  none, some w146, some w1945, none, some w282, none, none, none, none, none, none, none,
  some w159, some w23, some w756, none, none, none, none, none, none, none, none, some w200,
  some w4003, some w1054, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w7767,
  none, none, some w850, none, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w9997, none, some w6073, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w3263
]
private def group6_pathWords20 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 508218087985, 0, 663696523825,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  509115306580, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23211909921, 27181750833, 31763630641, 0,
  41481032737, 45507564577, 0, 0, 15729124674, 18630615826, 23211909906, 0, 0,
  0, 0, 0, 0, 0, 0, 17807411619, 0, 0,
  31763630499, 0, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27793174820, 31819706660, 0, 41392043604, 43774408276, 0, 0, 0, 0,
  0, 27793174821, 31819706661, 0, 41390606181, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 40973182038, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 40973182311, 43774137991, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164485409, 0, 0, 1988731681,
  0, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1988768036, 0, 2592564516, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586912103
]⟩

private def group6_seed20 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697723298455, group6_pathWords20, 3, [0, 3, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group6_pathWords20.checked 26697723298455 = true from checked_of_cells (cells := group6_pathCells20) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells21 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, some w143, none, some w460, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w184, some w0, none, none, none, none, some w7, none,
  some w72, none, some w62, none, none, none, none, none, none, some w4, some w198, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w14, some w483, some w4782, none,
  some w959, some w41, none, none, some w17, some w399, some w15, none, none, none, none, none,
  none, none, none, none, some w319, none, some w248, none, some w16, some w465, none, none,
  none, none, some w581, some w22, some w484, some w266, some w5847, some w326, none, none, none, none,
  none, some w720, some w5256, none, some w282, none, none, none, none, none, none, none,
  some w763, some w23, some w756, none, none, none, none, none, none, none, none, some w927,
  some w35, some w1054, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w7767,
  none, none, some w850, none, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w9997, none, some w3381, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w5783
]
private def group6_pathWords21 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 508218087985, 0, 663696523825,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23211909921, 27181750833, 31763630641, 0,
  41481032737, 45507564577, 0, 0, 15729124674, 18630615826, 23211909906, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 22588918179, 0,
  31763630499, 0, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27793174820, 31819706660, 36946650708, 40973182548, 43774408276, 0, 0, 0, 0,
  0, 27793756741, 31820288581, 0, 41390606181, 0, 0, 0, 0,
  0, 0, 0, 32383247446, 36946650198, 40973182038, 0, 0, 0,
  0, 0, 0, 0, 0, 37095621991, 41390589287, 43774137991, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164485409, 0, 0, 1988731681,
  0, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1988768036, 0, 2586912340, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2560823911
]⟩

private def group6_seed21 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697723300375, group6_pathWords21, 3, [0, 3, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group6_pathWords21.checked 26697723300375 = true from checked_of_cells (cells := group6_pathCells21) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells22 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w59, none, some w460, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w184, some w0, none, none, none, none, some w7, none,
  none, none, some w62, none, none, none, none, none, none, some w4, some w198, none,
  some w1531, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w14, some w483, some w2498, some w188,
  some w2816, some w41, none, none, some w17, some w399, some w15, none, some w254, none, none, none,
  none, none, none, none, none, none, some w248, none, some w16, some w465, none, none,
  none, none, some w581, some w22, some w484, none, some w2152, some w165, none, none, none, none,
  none, some w720, some w5256, none, some w160, some w2348, none, none, none, none, none, none,
  some w763, some w23, some w756, none, none, none, none, none, none, none, none, some w927,
  some w35, some w1054, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w850, none, some w2960, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w12636
]
private def group6_pathWords22 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 517983327265, 0, 663696523825,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 663696380485, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23211909921, 27181750833, 32383587361, 36946990113,
  40973521953, 45507564577, 0, 0, 15729124674, 18630615826, 23211909906, 0, 32373957954,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  31763630499, 0, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27793174820, 31819706660, 0, 41481023780, 45507555620, 0, 0, 0, 0,
  0, 27793756741, 31820288581, 0, 40926122565, 45221089861, 0, 0, 0,
  0, 0, 0, 32383247446, 36946650198, 40973182038, 0, 0, 0,
  0, 0, 0, 0, 0, 37095621991, 41390589287, 43774137991, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1988731681,
  0, 2592564001, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2592215911
]⟩

private def group6_seed22 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697723302423, group6_pathWords22, 3, [0, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group6_pathWords22.checked 26697723302423 = true from checked_of_cells (cells := group6_pathCells22) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells23 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, some w143, none, some w460, some w11, none, none,
  none, some w2, some w136, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w184, some w0, none, none, none, none, some w7, none,
  none, none, some w62, none, none, none, none, none, none, some w4, some w198, none,
  some w1101, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w3971, some w483, some w4782, none,
  some w959, some w41, none, none, some w17, some w399, some w5524, none, none, none, none, none,
  none, none, none, none, none, none, some w248, none, some w16, some w465, none, none,
  none, none, some w581, some w22, some w484, none, some w584, some w326, none, none, none, none,
  none, some w720, some w5256, some w871, some w2547, some w2126, none, none, none, none, none, none,
  some w321, some w23, some w756, none, none, none, none, none, none, none, none, some w376,
  some w3677, some w1054, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w17300, none, some w850, none, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w7790, none, some w2381, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w3959
]
private def group6_pathWords23 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 508218087985, 0, 663696523825,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 662249698885, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 22657147681, 27181750833, 31763630641, 0,
  41481032737, 45507564577, 0, 0, 15729124674, 18630615826, 22657147666, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  31763630499, 0, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27793174820, 31819706660, 0, 41392043604, 43774408276, 0, 0, 0, 0,
  0, 27793756741, 31820288581, 36946650213, 41392043589, 43774408261, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 40973182038, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 40973182055, 43774137991, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1416143649, 0, 1988731681,
  0, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2023952965, 0, 2560823877, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586911847
]⟩

private def group6_seed23 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697723306519, group6_pathWords23, 3, [0, 4, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group6_pathWords23.checked 26697723306519 = true from checked_of_cells (cells := group6_pathCells23) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells24 : List (Option (WordWitness 10)) := [
  none, some w2508, some w1, some w2131, none, some w2156, some w143, none, some w460, some w11, none, none,
  none, some w2130, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w184, some w0, none, none, none, none, some w2688, some w155,
  some w2770, none, some w62, none, none, none, none, none, none, some w4, some w198, none,
  none, none, none, none, none, none, none, none, some w5, some w185, some w2918, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w2616, none, none, none, none, none,
  none, none, none, none, none, some w2702, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w12793, none, some w302, some w3977, none,
  some w959, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w4995, some w15070, none, some w584, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w763, none, some w756, none, none, none, none, none, none, none, none, none,
  some w5033, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w7767,
  none, some w6843, some w17404, none, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w6394, some w9997, none, some w12629, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w7264, none, some w612, none, none, none, none, none,
  none, none, none, none, some w3647
]
private def group6_pathWords24 : PathTable 10 := ⟨#[
  0, 156085295665, 251665994785, 298341475105, 0, 443793578545, 508218087985, 0, 663696523825,
  728121033265, 0, 0, 0, 298341475090, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 375417090340, 435815067940,
  504266109220, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 655570912630, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428840, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386211465,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18646344481, 0, 27238441761, 31516631841, 0,
  41481032737, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  27238478116, 31516668196, 0, 41392043604, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32383247446, 0, 40973182038, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 40973182039, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164485409, 0, 1702404897, 1969791777,
  0, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737109796, 1988768036, 0, 2587002452, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023957590, 0, 2586911830, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586911831
]⟩

private def group6_seed24 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697723822615, group6_pathWords24, 2, [0, 3, 5, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group6_pathWords24.checked 26697723822615 = true from checked_of_cells (cells := group6_pathCells24) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells25 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w59, none, some w38, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w184, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w198, none,
  some w1531, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w1661, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w14, none, some w2498, some w188,
  some w8590, some w1404, none, none, some w17, some w399, some w15, none, some w254, none, some w267, none,
  none, none, none, none, none, none, none, none, some w16, some w465, none, none,
  none, none, some w581, some w22, some w484, none, some w2152, some w165, none, none, none, none,
  none, some w720, some w5256, none, some w160, some w2348, none, none, none, none, none, none,
  some w763, some w23, some w3682, some w192, none, none, none, none, none, none, none, some w927,
  some w170, some w5045, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w850, none, some w2960, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2113
]
private def group6_pathWords25 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 517983327265, 0, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 663696380485, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 663623976295, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23211909921, 0, 32383587361, 36946990113,
  41476838433, 45503370273, 0, 0, 15729124674, 18630615826, 23211909906, 0, 32373957954,
  0, 41398265154, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27793174820, 31819706660, 0, 41481023780, 45507555620, 0, 0, 0, 0,
  0, 27793756741, 31820288581, 0, 40926122565, 45221089861, 0, 0, 0,
  0, 0, 0, 32383247446, 36946650198, 41476498518, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 37095621991, 40853718375, 45148685671, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1988731681,
  0, 2592564001, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2553431399
]⟩

private def group6_seed25 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697727496727, group6_pathWords25, 3, [0, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group6_pathWords25.checked 26697727496727 = true from checked_of_cells (cells := group6_pathCells25) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells26 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, none, some w132, none, some w765, some w13, none, none,
  none, some w2, none, none, some w131, none, some w764, some w12, none, none, none, none,
  none, none, none, none, some w184, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w198, none,
  some w196, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w14, some w245, some w3277, none,
  some w80, some w1346, none, none, some w17, some w399, some w15, some w258, some w3276, none, some w85, some w1367,
  none, none, none, none, none, none, none, none, some w16, some w465, none, none,
  none, none, some w581, some w22, some w484, none, none, none, none, none, none, none,
  none, some w720, some w5256, none, some w1484, some w734, none, none, none, none, none, none,
  some w763, some w23, some w756, none, none, none, none, none, none, none, none, some w927,
  some w35, some w1054, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, some w9955, none, none,
  none, none, none, none, some w2430, some w10078, none, none, none, none, none, none,
  none, none, some w6860, some w11206, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2164
]
private def group6_pathWords26 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 0, 508224447265, 0, 663696524065,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  663696524050, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 662249441125, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23211909921, 27188110113, 31764030241, 0,
  40926266145, 45221233441, 0, 0, 15729124674, 18630615826, 23211909906, 27188110098, 31764030226,
  0, 40926266130, 45221233426, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27793174820, 31819706660, 0, 0, 0, 0, 0, 0, 0,
  0, 27793756741, 31820288581, 0, 41391785829, 43774150501, 0, 0, 0,
  0, 0, 0, 32383247446, 36946650198, 40973182038, 0, 0, 0,
  0, 0, 0, 0, 0, 37095621991, 41390589287, 43774137991, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609651249, 0, 0, 0, 0, 0,
  0, 2556773153, 2825208609, 0, 0, 0, 0, 0, 0,
  0, 0, 2556773138, 2825208594, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737067657
]⟩

private def group6_seed26 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697735881271, group6_pathWords26, 3, [0, 1, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 16
  validPaths := (show group6_pathWords26.checked 26697735881271 = true from checked_of_cells (cells := group6_pathCells26) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells27 : List (Option (WordWitness 10)) := [
  none, some w2508, some w1, some w2131, none, some w1591, some w132, none, some w460, some w11, none, none,
  none, some w2130, none, some w1590, some w131, none, none, none, none, none, none, none,
  none, none, none, none, some w184, some w0, none, none, none, none, some w2688, some w155,
  some w2770, none, none, none, none, none, none, none, none, some w4, some w198, none,
  some w196, none, none, none, none, none, none, none, some w5, some w185, some w1986, none,
  none, none, none, none, none, none, none, some w6, some w13422, none, none, none,
  none, none, none, none, none, none, some w2616, none, none, none, none, none,
  none, none, none, none, none, some w2702, none, none, none, none, none, none,
  none, none, none, none, none, some w25776, none, some w12793, none, some w12865, some w3277, none,
  none, none, none, none, none, some w18102, none, some w12864, some w3276, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w4995, some w15070, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w763, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w9955, none, some w7767,
  none, some w12514, some w14572, none, none, none, none, none, none, some w14486, none, some w14541,
  some w14571, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w6394, some w9997, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w7264
]
private def group6_pathWords27 : PathTable 10 := ⟨#[
  0, 156085295665, 251665994785, 298341475105, 0, 443799937825, 508224447265, 0, 663696523825,
  728121033265, 0, 0, 0, 298341475090, 0, 443799937810, 508224447250, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 375417090340, 435815067940,
  504266109220, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 662249441125, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 662249441110, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249440855, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428840, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386211465,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755331121, 0, 18646344481, 0, 27737498401, 31764030241, 0,
  0, 0, 0, 0, 0, 18646344466, 0, 27737498386, 31764030226,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  27238478116, 31516668196, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32383247446, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609651249, 0, 1164485409, 0, 1699259169, 1967694625,
  0, 0, 0, 0, 0, 0, 1164485394, 0, 1699259154,
  1967694610, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737109796, 1988768036, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023957590
]⟩

private def group6_seed27 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697736405527, group6_pathWords27, 2, [0, 1, 3, 5, 6]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group6_pathWords27.checked 26697736405527 = true from checked_of_cells (cells := group6_pathCells27) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells28 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w132, none, some w460, some w11, none, none,
  none, some w2, none, none, some w131, none, none, none, none, none, none, none,
  none, none, none, none, some w184, some w0, none, none, none, none, some w7, none,
  none, none, some w62, none, none, none, none, none, none, some w4, some w198, none,
  some w196, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w14, some w245, some w3277, none,
  some w959, some w41, none, none, some w17, some w399, some w15, some w258, some w3276, none, none, none,
  none, none, none, none, none, none, some w248, none, some w16, some w465, none, none,
  none, none, some w581, some w22, some w484, none, some w584, some w326, none, none, none, none,
  none, some w720, some w5256, none, some w282, some w734, none, none, none, none, none, none,
  some w763, some w23, some w756, none, none, none, none, none, none, none, none, some w927,
  some w35, some w4379, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w850, none, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1307
]
private def group6_pathWords28 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 508224447265, 0, 663696523825,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 662249441125, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23211909921, 27188110113, 31764030241, 0,
  41481032737, 45507564577, 0, 0, 15729124674, 18630615826, 23211909906, 27188110098, 31764030226,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  31763630499, 0, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27793174820, 31819706660, 0, 41392043604, 43774408276, 0, 0, 0, 0,
  0, 27793756741, 31820288581, 0, 41390606181, 43774150501, 0, 0, 0,
  0, 0, 0, 32383247446, 36946650198, 40973182038, 0, 0, 0,
  0, 0, 0, 0, 0, 37095621991, 41390589287, 43774395751, 0,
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
  0, 0, 0, 0, 0, 0, 0, 2586985831
]⟩

private def group6_seed28 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697740075543, group6_pathWords28, 3, [0, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group6_pathWords28.checked 26697740075543 = true from checked_of_cells (cells := group6_pathCells28) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells29 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, none, some w440, none, some w765, some w13, none, none,
  none, some w2, none, none, none, none, some w764, some w12, none, none, none, none,
  none, none, none, none, some w184, some w0, none, none, none, none, some w7, none,
  some w112, none, none, none, none, none, none, none, none, some w4, some w198, none,
  none, none, none, none, none, none, none, none, some w5, none, some w129, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w14, some w3270, some w275, none,
  some w80, some w1346, none, none, some w17, some w399, some w15, none, some w289, none, some w85, some w1367,
  none, none, none, none, none, none, none, none, some w16, some w465, none, none,
  none, none, some w581, some w406, some w3663, none, none, none, none, none, none, none,
  none, some w720, some w5256, none, none, none, none, none, none, none, none, none,
  some w763, some w23, some w756, some w1069, none, none, none, none, none, none, none, some w927,
  some w35, some w5578, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, some w9955, none, none,
  none, none, none, none, some w2430, some w10078, none, none, none, none, none, none,
  none, none, some w6860, some w11206, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1107
]
private def group6_pathWords29 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 0, 508292641825, 0, 663696524065,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  663696524050, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  508292641060, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23211909921, 27256304673, 31768290081, 0,
  40926266145, 45221233441, 0, 0, 15729124674, 18630615826, 23211909906, 0, 31768290066,
  0, 40926266130, 45221233426, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27256303908, 31768326436, 0, 0, 0, 0, 0, 0, 0,
  0, 27793756741, 31820288581, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32383247446, 36946650198, 40973182038, 43774138486, 0, 0,
  0, 0, 0, 0, 0, 37095621991, 41390589287, 43774138471, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609651249, 0, 0, 0, 0, 0,
  0, 2556773153, 2825208609, 0, 0, 0, 0, 0, 0,
  0, 0, 2556773138, 2825208594, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735883657
]⟩

private def group6_seed29 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697752658487, group6_pathWords29, 3, [0, 1, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group6_pathWords29.checked 26697752658487 = true from checked_of_cells (cells := group6_pathCells29) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells30 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, some w1656, none, some w460, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w184, some w0, none, none, none, none, some w7, none,
  some w112, none, some w2006, some w67, none, none, none, none, none, some w4, some w198, none,
  none, none, none, none, none, none, none, none, some w5, none, some w129, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w14, some w5813, some w275, none,
  some w3291, some w141, none, none, some w17, some w399, some w15, some w373, some w289, none, some w3853, some w142,
  none, none, none, none, none, none, none, none, some w16, some w465, none, none,
  none, none, some w581, some w406, some w3663, none, some w162, some w3071, none, none, none, none,
  none, some w720, some w5256, none, none, none, none, none, none, none, none, none,
  some w763, some w23, some w756, some w1069, none, none, none, none, none, none, none, some w927,
  some w35, some w5578, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1411, some w8402, none, some w772, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w7264, none, some w612, none, none, none, none, none,
  none, none, none, none, some w1307
]
private def group6_pathWords30 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 509115323425, 0, 663696523825,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  508292641060, 0, 663696519460, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23211909921, 27793773601, 31768290081, 0,
  41481032481, 45507564321, 0, 0, 15729124674, 18630615826, 23211909906, 27793175874, 31768290066,
  0, 41481032466, 45507564306, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27256303908, 31768326436, 0, 40926261540, 45221228836, 0, 0, 0, 0,
  0, 27793756741, 31820288581, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32383247446, 36946650198, 40973182038, 43774138486, 0, 0,
  0, 0, 0, 0, 0, 37095621991, 41390589287, 43774138471, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1703519009, 1985520417,
  0, 2557891361, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023957590, 0, 2586911830, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586985831
]⟩

private def group6_seed30 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697752658711, group6_pathWords30, 3, [0, 5, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group6_pathWords30.checked 26697752658711 = true from checked_of_cells (cells := group6_pathCells30) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells31 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w143, none, some w460, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w184, some w0, none, none, none, none, some w7, none,
  some w112, none, some w62, none, none, none, none, none, none, some w4, some w198, none,
  none, none, none, none, none, none, none, none, some w5, none, some w129, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w14, some w483, some w275, none,
  some w959, some w41, none, none, some w17, some w399, some w15, none, some w289, none, none, none,
  none, none, none, none, none, none, some w248, none, some w16, some w465, none, none,
  none, none, some w581, some w406, some w3663, none, some w584, some w326, none, none, none, none,
  none, some w720, some w5256, none, some w282, none, none, none, none, none, none, none,
  some w763, some w23, some w756, some w1069, none, none, none, none, none, none, none, some w927,
  some w35, some w5578, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w8402, none, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1307
]
private def group6_pathWords31 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 508218087985, 0, 663696523825,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  508292641060, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23211909921, 27181750833, 31768290081, 0,
  41481032737, 45507564577, 0, 0, 15729124674, 18630615826, 23211909906, 0, 31768290066,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  31763630499, 0, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27256303908, 31768326436, 0, 41392043604, 43774408276, 0, 0, 0, 0,
  0, 27793756741, 31820288581, 0, 41390606181, 0, 0, 0, 0,
  0, 0, 0, 32383247446, 36946650198, 40973182038, 43774138486, 0, 0,
  0, 0, 0, 0, 0, 37095621991, 41390589287, 43774138471, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1985520417,
  0, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586985831
]⟩

private def group6_seed31 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697756852759, group6_pathWords31, 3, [0, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group6_pathWords31.checked 26697756852759 = true from checked_of_cells (cells := group6_pathCells31) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells32 : List (Option (WordWitness 10)) := [
  none, some w1773, some w1, some w1697, none, none, some w9446, none, some w2312, some w117, none, none,
  none, some w1696, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w184, some w0, none, none, none, none, some w1877, some w9432,
  none, none, some w6578, some w801, none, none, none, none, none, some w1878, none, none,
  some w1531, some w18, none, none, none, none, none, none, some w1906, none, none, none,
  none, none, none, none, none, none, none, some w1908, some w256, some w1960, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w1754, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w4568, none, some w1313, some w13065,
  some w2816, some w11593, none, none, some w17, some w121, some w4567, none, some w12958, none, some w6144, some w456,
  none, none, none, some w11261, none, none, none, none, some w16, some w465, none, none,
  none, none, some w156, some w4577, some w27436, none, some w2152, some w165, none, none, none, none,
  none, some w11339, some w3986, none, some w6951, some w897, none, none, none, none, none, none,
  some w12957, some w4168, some w756, some w4385, none, none, none, none, none, none, none, some w13064,
  some w4003, some w13213, none, none, none, none, none, none, none, none, some w234, some w1368,
  none, none, none, none, none, none, none, none, none, some w13212, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w3263, some w8449, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w12699
]
private def group6_pathWords32 : PathTable 10 := ⟨#[
  0, 156069570865, 251665994785, 298089878305, 0, 0, 518234985505, 0, 634186519585,
  702637560865, 0, 0, 0, 298089878290, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371391541540, 444706525780,
  0, 0, 663696380500, 728120889940, 0, 0, 0, 0, 0,
  444706525765, 0, 0, 663696380485, 728120889925, 0, 0, 0, 0,
  0, 0, 518234645590, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 595172935015, 655570912615, 724021953895, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 723539730745,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211971361, 0, 32366810145, 37198648353,
  40973521953, 45251712033, 0, 0, 15729124674, 18630611730, 23211971346, 0, 32389686594,
  0, 39636657474, 43914847554, 0, 0, 0, 17807411859, 0, 0,
  0, 0, 40926265875, 45221233171, 0, 0, 0, 0, 23211880740,
  27794157860, 32389686564, 0, 41481023780, 45507555620, 0, 0, 0, 0,
  0, 27794157861, 32389665349, 0, 41481023781, 45507555621, 0, 0, 0,
  0, 0, 0, 32389665366, 37198308438, 40973182038, 45251372118, 0, 0,
  0, 0, 0, 0, 0, 37198308711, 40973182311, 45251372391, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 45417125496,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  45221224761, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586912103, 2838570343,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2826326585
]⟩

private def group6_seed32 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26698725741207, group6_pathWords32, 3, [6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group6_pathWords32.checked 26698725741207 = true from checked_of_cells (cells := group6_pathCells32) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells33 : List (Option (WordWitness 10)) := [
  none, some w1773, some w1, some w1697, some w8006, none, none, none, some w765, some w13, none, none,
  none, some w1696, some w8005, none, none, none, some w764, some w12, none, none, none, none,
  none, none, none, none, some w184, some w0, none, none, none, none, some w1877, none,
  none, none, none, none, none, none, none, none, none, some w1878, some w8044, none,
  none, none, none, none, none, none, none, none, some w1906, none, none, none,
  none, none, none, none, none, none, none, some w1908, some w256, some w1960, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w1754, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w1319, some w18359, none, none,
  some w80, some w1346, none, none, some w17, some w121, some w1412, none, none, none, some w85, some w1367,
  none, none, none, none, none, none, none, none, some w16, some w465, none, none,
  none, none, some w156, some w4577, none, none, none, none, none, none, none, none,
  none, some w191, some w3986, some w15251, some w11495, some w15436, none, none, none, none, none, none,
  some w15132, some w4168, some w756, some w4385, none, none, none, none, none, none, none, some w13063,
  some w3677, some w8615, none, none, none, none, none, none, none, none, some w509, some w1795,
  none, none, none, none, none, none, none, none, none, some w8614, none, none,
  none, none, none, none, none, none, none, none, none, some w4529, none, none,
  none, none, none, none, some w4122, some w17870, none, none, none, none, none, none,
  none, none, some w8432, some w17869, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w9169
]
private def group6_pathWords33 : PathTable 10 := ⟨#[
  0, 156069570865, 251665994785, 298089878305, 362514387745, 0, 0, 0, 663696524065,
  728121033505, 0, 0, 0, 298089878290, 362514387730, 0, 0, 0,
  663696524050, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371391541540, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444706525765, 518234645605, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 518234645590, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 595172935015, 655570912615, 724021953895, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 723539730745,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 22657143585, 27794158625, 0, 0,
  40926266145, 45221233441, 0, 0, 15729124674, 18630611730, 22657143570, 0, 0,
  0, 40926266130, 45221233426, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45221233171, 0, 0, 0, 0, 23211880740,
  27794157860, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27792708165, 32389665349, 37198308453, 40973182053, 45251372133, 0, 0, 0,
  0, 0, 0, 32389665350, 37198308438, 40973182038, 45251372118, 0, 0,
  0, 0, 0, 0, 0, 37198308455, 40973182055, 45251372135, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 45417121400,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  45221159225, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 610765105, 0, 0, 0, 0, 0,
  0, 2557887265, 2826322721, 0, 0, 0, 0, 0, 0,
  0, 0, 2557887250, 2826322706, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2826322489
]⟩

private def group6_seed33 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26698725745207, group6_pathWords33, 3, [0, 1, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group6_pathWords33.checked 26698725745207 = true from checked_of_cells (cells := group6_pathCells33) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells34 : List (Option (WordWitness 10)) := [
  none, some w30083, some w1, some w1697, some w8006, none, none, none, some w2312, some w117, none, none,
  none, some w1696, some w8005, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w184, some w0, none, none, none, none, some w1877, some w9432,
  some w31181, none, none, none, none, none, none, none, none, some w1878, some w8044, none,
  none, none, none, none, none, none, none, none, some w31180, none, none, none,
  none, none, none, none, none, none, none, some w31753, some w8069, some w32751, none, none,
  none, none, none, none, none, none, some w1512, some w7021, none, none, none, none,
  none, none, none, none, none, some w1754, none, none, none, none, none, none,
  none, none, none, none, none, some w9196, some w150, some w116, some w1319, none, none, none,
  some w959, some w41, none, none, some w17, some w121, some w1412, none, none, none, some w6144, some w456,
  none, none, none, some w11261, some w26343, none, none, none, some w16, some w465, none, none,
  none, none, some w156, some w4577, some w12956, some w28226, some w15269, some w2218, none, none, none, none,
  none, some w11339, some w3986, some w15251, some w28333, some w10336, none, none, none, none, none, none,
  some w15132, some w28225, some w28638, some w29672, none, none, none, none, none, none, none, some w13063,
  some w3677, some w8615, none, none, none, none, none, none, none, none, some w509, some w1795,
  none, none, none, none, none, none, none, none, none, some w8614, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w11142, some w2589, none, none, none, none, none, none, none, none,
  none, some w9169
]
private def group6_pathWords34 : PathTable 10 := ⟨#[
  0, 160096102705, 251665994785, 298089878305, 362514387745, 0, 0, 0, 634186519585,
  702637560865, 0, 0, 0, 298089878290, 362514387730, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371391541540, 444706525780,
  518234645860, 0, 0, 0, 0, 0, 0, 0, 0,
  444706525765, 518234645605, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 518234645830, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 595172938855, 655570916455, 724021957735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249490040, 726673999480, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 723539730745,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10006006065, 15442793505, 18630611745, 22657143585, 0, 0, 0,
  41481032737, 45507564577, 0, 0, 15729124674, 18630611730, 22657143570, 0, 0,
  0, 39636657474, 43914847554, 0, 0, 0, 17807411859, 22085601939, 0,
  0, 0, 40926265875, 45221233171, 0, 0, 0, 0, 23211880740,
  27794157860, 32389665364, 37198308708, 39636657444, 43914847524, 0, 0, 0, 0,
  0, 27794157861, 32389665349, 37198308453, 39636657189, 43914847269, 0, 0, 0,
  0, 0, 0, 32389665350, 37198308678, 40973182278, 45251372358, 0, 0,
  0, 0, 0, 0, 0, 37198308455, 40973182055, 45251372135, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 45417121400,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  45221159225, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2467448440,
  2735883896, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2826322489
]⟩

private def group6_seed34 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26698725745303, group6_pathWords34, 3, [7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group6_pathWords34.checked 26698725745303 = true from checked_of_cells (cells := group6_pathCells34) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells35 : List (Option (WordWitness 10)) := [
  none, some w1773, some w1, some w1697, some w8006, none, some w9446, none, some w2312, some w117, none, none,
  none, some w1696, some w8005, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w184, some w0, none, none, none, none, some w1877, none,
  none, none, none, none, none, none, none, none, none, some w1878, some w8044, none,
  some w1531, some w18, none, none, none, none, none, none, some w1906, none, none, none,
  none, none, none, none, none, none, none, some w1908, some w256, some w1960, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w1754, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w1319, none, some w1313, none,
  some w2816, some w11593, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w3986, none, some w160, some w2348, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w3677, some w8615, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w8614, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w1106, none, some w17462, none, some w2960, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w3378, none, some w2381, some w9171, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w3959, some w3965, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w9169
]
private def group6_pathWords35 : PathTable 10 := ⟨#[
  0, 156069570865, 251665994785, 298089878305, 362514387745, 0, 518234985505, 0, 634186519585,
  702637560865, 0, 0, 0, 298089878290, 362514387730, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371391541540, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444706525765, 518234645605, 0, 663696380485, 728120889925, 0, 0, 0, 0,
  0, 0, 518234645590, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 595172935015, 655570912615, 724021953895, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 723539730745,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 22657143585, 0, 32366810145, 0,
  40973521953, 45251712033, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 32389665349, 0, 40926122565, 45221089861, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 40973182055, 45251372135, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  45221159225, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450742561, 0, 2022925345,
  0, 2592564001, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2022904389, 0, 2560823877, 2828210757, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586911847, 2838570087,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2826322489
]⟩

private def group6_seed35 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26698725749271, group6_pathWords35, 2, [0, 4, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group6_pathWords35.checked 26698725749271 = true from checked_of_cells (cells := group6_pathCells35) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells36 : List (Option (WordWitness 10)) := [
  none, some w1773, some w1, some w1697, none, some w11664, none, none, some w2312, some w117, none, none,
  none, some w1696, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w184, some w0, none, none, none, none, some w1877, some w9432,
  none, some w11728, some w2463, some w13476, none, none, none, none, none, some w1878, none, none,
  none, none, none, none, none, none, none, none, some w1906, none, none, none,
  none, none, none, none, none, none, none, some w1908, some w256, some w1960, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w1754, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w4568, some w1969, none, none,
  some w959, some w41, none, none, some w17, some w121, some w4567, none, none, none, some w6144, some w456,
  none, none, none, some w11261, none, some w15000, none, none, some w16, some w465, none, none,
  none, none, some w156, some w4577, some w12956, some w1285, some w15269, some w2218, none, none, none, none,
  none, some w11339, some w3986, some w18785, some w6494, some w19203, none, none, none, none, none, none,
  some w12957, some w4168, some w756, some w4385, none, none, none, none, none, none, none, some w13064,
  some w4003, some w13213, none, none, none, none, none, none, none, none, some w234, some w1368,
  none, none, none, none, none, none, none, none, none, some w13212, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w6066, some w1581, none, none, none, none, none, none, none, none,
  none, some w12699
]
private def group6_pathWords36 : PathTable 10 := ⟨#[
  0, 156069570865, 251665994785, 298089878305, 0, 434906900785, 0, 0, 634186519585,
  702637560865, 0, 0, 0, 298089878290, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371391541540, 444706525780,
  0, 595172947540, 655570925140, 724021966420, 0, 0, 0, 0, 0,
  444706525765, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 518234645590, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 595172935015, 655570912615, 724021953895, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 723539730745,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211971361, 27181680945, 0, 0,
  41481032737, 45507564577, 0, 0, 15729124674, 18630611730, 23211971346, 0, 0,
  0, 39636657474, 43914847554, 0, 0, 0, 17807411859, 0, 27181681299,
  0, 0, 40926265875, 45221233171, 0, 0, 0, 0, 23211880740,
  27794157860, 32389665364, 36827199060, 39636657444, 43914847524, 0, 0, 0, 0,
  0, 27794157861, 32389665349, 37198309221, 40973182821, 45251372901, 0, 0, 0,
  0, 0, 0, 32389665366, 37198308438, 40973182038, 45251372118, 0, 0,
  0, 0, 0, 0, 0, 37198308711, 40973182311, 45251372391, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 45417125496,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  45221224761, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2467452536,
  2735887992, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2826326585
]⟩

private def group6_seed36 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26698725802647, group6_pathWords36, 3, [7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group6_pathWords36.checked 26698725802647 = true from checked_of_cells (cells := group6_pathCells36) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells37 : List (Option (WordWitness 10)) := [
  none, some w1773, some w1, some w1697, none, some w11664, some w9446, none, some w2312, some w117, none, none,
  none, some w1696, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w184, some w0, none, none, none, none, some w1877, none,
  none, some w11728, some w8078, some w790, none, none, none, none, none, some w1878, none, none,
  some w1531, some w18, none, none, none, none, none, none, some w1906, none, none, none,
  none, none, none, none, none, none, none, some w1908, some w256, some w1960, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w1754, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w4568, some w1969, some w1313, some w13065,
  some w2816, some w11593, none, none, some w17, some w121, some w4567, none, some w12958, none, some w6144, some w456,
  none, none, none, none, none, some w15000, none, none, some w16, some w465, none, none,
  none, none, some w156, some w4577, none, some w1285, some w2152, some w165, none, none, none, none,
  none, some w191, some w3986, some w28230, some w160, some w2348, none, none, none, none, none, none,
  some w222, some w4168, some w756, some w4385, none, none, none, none, none, none, none, some w28229,
  some w9346, some w29675, none, none, none, none, none, none, none, none, some w1449, some w5870,
  none, none, none, none, none, none, none, none, none, some w5588, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2525,
  none, none, none, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w7291
]
private def group6_pathWords37 : PathTable 10 := ⟨#[
  0, 156069570865, 251665994785, 298089878305, 0, 434906900785, 518234985505, 0, 634186519585,
  702637560865, 0, 0, 0, 298089878290, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371391541540, 0,
  0, 595172947540, 663692064340, 728116573780, 0, 0, 0, 0, 0,
  444706525765, 0, 0, 663696380485, 728120889925, 0, 0, 0, 0,
  0, 0, 518234645590, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 595172935015, 655570912615, 724021953895, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 723539730745,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211971361, 27181680945, 32366810145, 37198648353,
  40973521953, 45251712033, 0, 0, 15729124674, 18630611730, 23211971346, 0, 32389686594,
  0, 39636657474, 43914847554, 0, 0, 0, 0, 0, 27181681299,
  0, 0, 40926265875, 45221233171, 0, 0, 0, 0, 23211880740,
  27794157860, 0, 36827199060, 41481023780, 45507555620, 0, 0, 0, 0,
  0, 27792708165, 32389665349, 37198656069, 40926122565, 45221089861, 0, 0, 0,
  0, 0, 0, 32366470230, 37198308438, 40973182038, 45251372118, 0, 0,
  0, 0, 0, 0, 0, 37198648359, 40973521959, 45251712039, 0,
  0, 0, 0, 0, 0, 0, 0, 41396028024, 45422559864,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  45221233209, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164413233, 0, 0, 0,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2826318116
]⟩

private def group6_seed37 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26698725806615, group6_pathWords37, 3, [0, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group6_pathWords37.checked 26698725806615 = true from checked_of_cells (cells := group6_pathCells37) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells38 : List (Option (WordWitness 10)) := [
  none, some w1773, some w1, some w1697, some w8006, some w11664, none, none, some w2312, some w117, none, none,
  none, some w1696, some w8005, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w184, some w0, none, none, none, none, some w1877, none,
  none, some w11728, some w2463, some w13476, none, none, none, none, none, some w1878, some w8044, some w31754,
  some w10445, some w32752, none, none, none, none, none, none, some w1906, none, none, none,
  none, none, none, none, none, none, none, some w1908, some w256, some w1960, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w1754, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w3986, some w7370, some w2545, some w10344, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w13063,
  some w3677, some w8615, none, none, none, none, none, none, none, none, some w509, some w1795,
  none, none, none, none, none, none, none, none, none, some w8614, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w3378, some w17595, some w2381, some w9171, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w10017, some w3959, some w3965, none, none, none, none, none, none,
  none, none, some w11142, some w2589, none, none, none, none, none, none, none, none,
  none, some w9169
]
private def group6_pathWords38 : PathTable 10 := ⟨#[
  0, 156069570865, 251665994785, 298089878305, 362514387745, 434906900785, 0, 0, 634186519585,
  702637560865, 0, 0, 0, 298089878290, 362514387730, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371391541540, 0,
  0, 595172947540, 655570925140, 724021966420, 0, 0, 0, 0, 0,
  444706525765, 518234645605, 595172947525, 655570925125, 724021966405, 0, 0, 0, 0,
  0, 0, 518234645590, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 595172935015, 655570912615, 724021953895, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 723539730745,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 32389665349, 36827199045, 41390601797, 45417133637, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 37198308455, 40973182055, 45251372135, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 45417121400,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  45221159225, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2022904389, 2324894277, 2560823877, 2828210757, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2301699175, 2586911847, 2838570087,
  0, 0, 0, 0, 0, 0, 0, 0, 2467448440,
  2735883896, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2826322489
]⟩

private def group6_seed38 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26698725810711, group6_pathWords38, 2, [4, 6, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group6_pathWords38.checked 26698725810711 = true from checked_of_cells (cells := group6_pathCells38) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells39 : List (Option (WordWitness 10)) := [
  none, some w1773, some w1, some w1697, none, none, none, some w8708, some w2562, some w11763, none, none,
  none, some w1696, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w184, some w0, none, none, none, none, some w1877, some w9432,
  none, none, none, none, none, none, none, none, none, some w1878, none, none,
  none, none, none, none, none, none, none, none, some w1906, none, some w1831, some w91,
  none, none, none, none, none, none, none, some w1908, some w256, some w1960, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w1754, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w4568, none, none, some w1324,
  some w418, some w1469, none, none, some w17, some w121, some w4567, none, none, some w18786, some w6942, some w19204,
  none, none, none, some w11261, none, none, none, none, some w16, some w465, none, none,
  none, none, some w156, some w4577, some w12956, some w28231, some w15312, some w29676, none, none, none, none,
  none, some w11339, some w3986, none, some w4008, some w189, none, none, none, none, none, none,
  some w12957, some w4168, some w13159, some w1003, none, none, none, none, none, none, none, some w13064,
  some w4003, some w13213, none, none, none, none, none, none, none, none, some w234, some w1368,
  none, none, none, none, none, none, none, none, none, some w13212, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w6066, some w1581, none, none, none, none, none, none, none, none,
  none, some w12699
]
private def group6_pathWords39 : PathTable 10 := ⟨#[
  0, 156069570865, 251665994785, 298089878305, 0, 0, 0, 595179492385, 655577469985,
  724028511265, 0, 0, 0, 298089878290, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371391541540, 444706525780,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444706525765, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 518234645590, 0, 663693108310, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 595172935015, 655570912615, 724021953895, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 723539730745,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211971361, 0, 0, 36833743905,
  41397146657, 45423678497, 0, 0, 15729124674, 18630611730, 23211971346, 0, 0,
  37198718274, 40973591874, 45251781954, 0, 0, 0, 17807411859, 0, 0,
  0, 0, 40926265875, 45221233171, 0, 0, 0, 0, 23211880740,
  27794157860, 32389665364, 37198718244, 40973591844, 45251781924, 0, 0, 0, 0,
  0, 27794157861, 32389665349, 0, 41480819269, 45507351109, 0, 0, 0,
  0, 0, 0, 32389665366, 37198308438, 41480819286, 45507351126, 0, 0,
  0, 0, 0, 0, 0, 37198308711, 40973182311, 45251372391, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 45417125496,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  45221224761, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2467452536,
  2735887992, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2826326585
]⟩

private def group6_seed39 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26698725868183, group6_pathWords39, 3, [7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group6_pathWords39.checked 26698725868183 = true from checked_of_cells (cells := group6_pathCells39) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells40 : List (Option (WordWitness 10)) := [
  none, some w1773, some w1, some w1697, some w8006, none, none, some w8708, some w2562, some w11763, none, none,
  none, some w1696, some w8005, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w184, some w0, none, none, none, none, some w1877, none,
  none, none, none, none, none, none, none, none, none, some w1878, some w8044, none,
  some w10458, some w1913, none, none, none, none, none, none, some w1906, none, some w1831, some w91,
  none, none, none, none, none, none, none, some w1908, some w256, some w1960, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w1754, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w191, some w3986, none, some w4008, some w189, none, none, none, none, none, none,
  some w15132, none, some w11541, some w1487, none, none, none, none, none, none, none, none,
  some w3677, some w8615, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w8614, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w3511, some w3378, none, some w2068, some w7290, none, none,
  none, none, none, none, some w17460, none, some w10032, some w12694, none, none, none, none,
  none, none, none, none, some w3959, some w3965, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w9169
]
private def group6_pathWords40 : PathTable 10 := ⟨#[
  0, 156069570865, 251665994785, 298089878305, 362514387745, 0, 0, 595179492385, 655577469985,
  724028511265, 0, 0, 0, 298089878290, 362514387730, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371391541540, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444706525765, 518234645605, 0, 663693108325, 728117617765, 0, 0, 0, 0,
  0, 0, 518234645590, 0, 663693108310, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 595172935015, 655570912615, 724021953895, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 723539730745,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27792708165, 32389665349, 0, 41480819269, 45507351109, 0, 0, 0,
  0, 0, 0, 32389665350, 0, 41480819270, 45507351110, 0, 0,
  0, 0, 0, 0, 0, 0, 40973182055, 45251372135, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  45221159225, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737044549, 2022904389, 0, 2557678149, 2826113605, 0, 0,
  0, 0, 0, 0, 2022904390, 0, 2557678150, 2826113606, 0,
  0, 0, 0, 0, 0, 0, 0, 2586911847, 2838570087,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2826322489
]⟩

private def group6_seed40 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26698725876247, group6_pathWords40, 2, [4, 5, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group6_pathWords40.checked 26698725876247 = true from checked_of_cells (cells := group6_pathCells40) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells41 : List (Option (WordWitness 10)) := [
  none, some w1773, some w1, some w1697, some w10387, some w13321, none, none, some w765, some w13, none, none,
  none, some w1696, none, some w13320, none, none, some w764, some w12, none, none, none, none,
  none, none, none, none, some w184, some w0, none, none, none, none, some w1877, none,
  none, none, none, none, none, none, none, none, none, some w1878, none, some w13397,
  some w2919, some w13475, none, none, none, none, none, none, some w1906, none, none, none,
  none, none, none, none, none, none, none, some w1908, some w256, some w1960, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w1754, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w18179, some w1216, none, none,
  some w80, some w1346, none, none, some w17, some w121, some w18178, some w1232, none, none, some w85, some w1367,
  none, none, none, none, none, none, none, none, some w16, some w465, none, none,
  none, none, some w156, some w4577, none, none, none, none, none, none, none, none,
  none, some w191, some w3986, some w2338, some w896, some w5869, none, none, none, none, none, none,
  some w222, some w4168, some w756, some w4385, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w5588, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w3951, none, none, none, some w11173, some w1944, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w2381, some w9171, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w14800
]
private def group6_pathWords41 : PathTable 10 := ⟨#[
  0, 156069570865, 251665994785, 298089878305, 371391542305, 434991960865, 0, 0, 663696524065,
  728121033505, 0, 0, 0, 298089878290, 0, 434991960850, 0, 0,
  663696524050, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371391541540, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444706525765, 0, 595172935525, 655570913125, 724021954405, 0, 0, 0, 0,
  0, 0, 518234645590, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 595172935015, 655570912615, 724021953895, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 723539730745,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 22675100449, 27186991905, 0, 0,
  40926266145, 45221233441, 0, 0, 15729124674, 18630611730, 22675100434, 27186991890, 0,
  0, 40926266130, 45221233426, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45221233171, 0, 0, 0, 0, 23211880740,
  27794157860, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27792708165, 32389665349, 36827187045, 41390589797, 45417121637, 0, 0, 0,
  0, 0, 0, 32366470230, 37198308438, 40973182038, 45251372118, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  45221233209, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1417188129, 0, 0,
  0, 2592555809, 2844214049, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2560823877, 2828210757, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2826182969
]⟩

private def group6_seed41 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26698725999159, group6_pathWords41, 3, [0, 4, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group6_pathWords41.checked 26698725999159 = true from checked_of_cells (cells := group6_pathCells41) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells42 : List (Option (WordWitness 10)) := [
  none, some w1773, some w1, some w1697, some w30384, some w13321, none, none, some w2312, some w117, none, none,
  none, some w1696, some w30383, some w13320, none, none, none, none, none, none, none, none,
  none, none, none, none, some w184, some w0, none, none, none, none, some w1877, none,
  none, none, none, none, none, none, none, none, none, some w1878, some w8044, some w13397,
  some w2919, some w13475, none, none, none, none, none, none, some w1906, none, none, none,
  none, none, none, none, none, none, none, some w1908, some w256, some w1960, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w1754, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w3986, some w15251, some w11495, some w15436, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w13063,
  some w3677, some w8615, none, none, none, none, none, none, none, none, some w509, some w1795,
  none, none, none, none, none, none, none, none, none, some w8614, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w3378, some w17595, some w2381, some w9171, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w24508, some w17681, some w25451, none, none, none, none, none, none,
  none, none, some w1867, some w2435, none, none, none, none, none, none, none, none,
  none, some w14800
]
private def group6_pathWords42 : PathTable 10 := ⟨#[
  0, 156069570865, 251665994785, 298089878305, 370567451425, 434991960865, 0, 0, 634186519585,
  702637560865, 0, 0, 0, 298089878290, 370567451410, 434991960850, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371391541540, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444706525765, 518234645605, 595172935525, 655570913125, 724021954405, 0, 0, 0, 0,
  0, 0, 518234645590, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 595172935015, 655570912615, 724021953895, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 723539730745,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 32389665349, 37198308453, 40973182053, 45251372133, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 37198308455, 40973182055, 45251372135, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 45417121400,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  45221159225, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2022904389, 2324894277, 2560823877, 2828210757, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2324894279, 2560823879, 2828210759,
  0, 0, 0, 0, 0, 0, 0, 0, 2586911864,
  2838570104, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2826182969
]⟩

private def group6_seed42 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26698726007319, group6_pathWords42, 2, [4, 6, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group6_pathWords42.checked 26698726007319 = true from checked_of_cells (cells := group6_pathCells42) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells43 : List (Option (WordWitness 10)) := [
  none, some w1773, some w1, some w1697, none, some w13321, none, some w8708, some w2562, some w11763, none, none,
  none, some w1696, none, some w13320, none, none, none, none, none, none, none, none,
  none, none, none, none, some w184, some w0, none, none, none, none, some w1877, none,
  none, none, none, none, none, none, none, none, none, some w1878, none, some w13397,
  some w2919, some w13475, none, none, none, none, none, none, some w1906, none, some w1831, some w91,
  none, none, none, none, none, none, none, some w1908, some w256, some w1960, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w1754, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w18179, some w1216, none, some w1324,
  some w418, some w1469, none, none, some w17, some w121, some w18178, some w1232, none, some w18786, some w6942, some w19204,
  none, none, none, none, none, none, none, none, some w16, some w465, none, none,
  none, none, some w156, some w4577, none, none, none, none, none, none, none, none,
  none, some w191, some w3986, some w2338, some w4008, some w189, none, none, none, none, none, none,
  some w222, some w4168, some w181, some w3858, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w5588, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w3511, none, none, some w2068, some w7290, none, none,
  none, none, none, none, none, none, some w612, some w926, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w14800
]
private def group6_pathWords43 : PathTable 10 := ⟨#[
  0, 156069570865, 251665994785, 298089878305, 0, 434991960865, 0, 595179492385, 655577469985,
  724028511265, 0, 0, 0, 298089878290, 0, 434991960850, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371391541540, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444706525765, 0, 595172935525, 655570913125, 724021954405, 0, 0, 0, 0,
  0, 0, 518234645590, 0, 663693108310, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 595172935015, 655570912615, 724021953895, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 723539730745,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 22675100449, 27186991905, 0, 36833743905,
  41397146657, 45423678497, 0, 0, 15729124674, 18630611730, 22675100434, 27186991890, 0,
  37198718274, 40973591874, 45251781954, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45221233171, 0, 0, 0, 0, 23211880740,
  27794157860, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27792708165, 32389665349, 36827187045, 41480819269, 45507351109, 0, 0, 0,
  0, 0, 0, 32366470230, 37198308438, 40922850390, 45217817686, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  45221233209, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737044549, 0, 0, 2557678149, 2826113605, 0, 0,
  0, 0, 0, 0, 0, 0, 2586911830, 2838570070, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2826182969
]⟩

private def group6_seed43 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26698726130199, group6_pathWords43, 3, [4, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group6_pathWords43.checked 26698726130199 = true from checked_of_cells (cells := group6_pathCells43) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells44 : List (Option (WordWitness 10)) := [
  none, some w1773, some w1, some w1697, none, none, some w10409, none, some w2312, some w117, none, none,
  none, some w1696, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w184, some w0, none, none, none, none, some w1877, some w9432,
  none, none, some w62, some w659, none, none, none, none, none, some w1878, none, none,
  none, none, none, none, none, none, none, none, some w1906, none, none, none,
  none, none, none, none, none, none, none, some w1908, some w256, some w1960, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w1754, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w4568, some w15002, some w1973, none,
  some w959, some w41, none, none, some w17, some w121, some w4567, none, none, none, some w6144, some w456,
  none, none, none, some w11261, none, none, some w11359, none, some w16, some w465, none, none,
  none, none, some w156, some w4577, some w12956, none, some w15269, some w2218, none, none, none, none,
  none, some w11339, some w3986, none, some w282, some w1603, none, none, none, none, none, none,
  some w12957, some w4168, some w756, some w4385, none, none, none, none, none, none, none, some w13064,
  some w4003, some w13213, none, none, none, none, none, none, none, none, some w234, some w1368,
  none, none, none, none, none, none, none, none, none, some w13212, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w3263, some w8449, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w12699
]
private def group6_pathWords44 : PathTable 10 := ⟨#[
  0, 156069570865, 251665994785, 298089878305, 0, 0, 508218091825, 0, 634186519585,
  702637560865, 0, 0, 0, 298089878290, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371391541540, 444706525780,
  0, 0, 662249698900, 726674208340, 0, 0, 0, 0, 0,
  444706525765, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 518234645590, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 595172935015, 655570912615, 724021953895, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 723539730745,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211971361, 27181754673, 31763630385, 0,
  41481032737, 45507564577, 0, 0, 15729124674, 18630611730, 23211971346, 0, 0,
  0, 39636657474, 43914847554, 0, 0, 0, 17807411859, 0, 0,
  31763630739, 0, 40926265875, 45221233171, 0, 0, 0, 0, 23211880740,
  27794157860, 32389665364, 0, 39636657444, 43914847524, 0, 0, 0, 0,
  0, 27794157861, 32389665349, 0, 41390606181, 45417138021, 0, 0, 0,
  0, 0, 0, 32389665366, 37198308438, 40973182038, 45251372118, 0, 0,
  0, 0, 0, 0, 0, 37198308711, 40973182311, 45251372391, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 45417125496,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  45221224761, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586912103, 2838570343,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2826326585
]⟩

private def group6_seed44 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26698729931415, group6_pathWords44, 3, [6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group6_pathWords44.checked 26698729931415 = true from checked_of_cells (cells := group6_pathCells44) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells45 : List (Option (WordWitness 10)) := [
  none, some w1773, some w1, some w1697, none, none, some w9446, none, some w2312, some w117, none, none,
  none, some w1696, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w184, some w0, none, none, none, none, some w1877, none,
  none, none, some w62, some w659, none, none, none, none, none, some w1878, none, none,
  some w1531, some w18, none, none, none, none, none, none, some w1906, none, none, none,
  none, none, none, none, none, none, none, some w1908, some w256, some w1960, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w1754, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w4568, some w15002, some w1313, some w13065,
  some w2816, some w11593, none, none, some w17, some w121, some w4567, none, some w12958, none, some w6144, some w456,
  none, none, none, none, none, none, some w11359, none, some w16, some w465, none, none,
  none, none, some w156, some w4577, none, none, some w2152, some w165, none, none, none, none,
  none, some w191, some w3986, none, some w160, some w2348, none, none, none, none, none, none,
  some w222, some w4168, some w756, some w4385, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w5588, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w12636, some w2873, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w25428
]
private def group6_pathWords45 : PathTable 10 := ⟨#[
  0, 156069570865, 251665994785, 298089878305, 0, 0, 518234985505, 0, 634186519585,
  702637560865, 0, 0, 0, 298089878290, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371391541540, 0,
  0, 0, 662249698900, 726674208340, 0, 0, 0, 0, 0,
  444706525765, 0, 0, 663696380485, 728120889925, 0, 0, 0, 0,
  0, 0, 518234645590, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 595172935015, 655570912615, 724021953895, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 723539730745,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211971361, 27181754673, 32366810145, 37198648353,
  40973521953, 45251712033, 0, 0, 15729124674, 18630611730, 23211971346, 0, 32389686594,
  0, 39636657474, 43914847554, 0, 0, 0, 0, 0, 0,
  31763630739, 0, 40926265875, 45221233171, 0, 0, 0, 0, 23211880740,
  27794157860, 0, 0, 41481023780, 45507555620, 0, 0, 0, 0,
  0, 27792708165, 32389665349, 0, 40926122565, 45221089861, 0, 0, 0,
  0, 0, 0, 32366470230, 37198308438, 40973182038, 45251372118, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  45221233209, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2592215911, 2843874151,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2820953657
]⟩

private def group6_seed45 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26698729935383, group6_pathWords45, 3, [6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group6_pathWords45.checked 26698729935383 = true from checked_of_cells (cells := group6_pathCells45) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells46 : List (Option (WordWitness 10)) := [
  none, some w1773, some w1, some w1697, some w8006, none, some w10409, none, some w2312, some w117, none, none,
  none, some w1696, some w8005, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w184, some w0, none, none, none, none, some w1877, none,
  none, none, some w62, some w659, none, none, none, none, none, some w1878, some w8044, none,
  some w1101, some w6592, none, none, none, none, none, none, some w1906, none, none, none,
  none, none, none, none, none, none, none, some w1908, some w256, some w1960, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w1754, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w1319, none, some w1973, none,
  some w959, some w41, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w3986, none, some w7389, some w2126, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w3677, some w8615, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w8614, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w1106, none, some w24002, none, some w193, some w2531, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w3378, none, some w2381, some w9171, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w3959, some w3965, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w9169
]
private def group6_pathWords46 : PathTable 10 := ⟨#[
  0, 156069570865, 251665994785, 298089878305, 362514387745, 0, 508218091825, 0, 634186519585,
  702637560865, 0, 0, 0, 298089878290, 362514387730, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371391541540, 0,
  0, 0, 662249698900, 726674208340, 0, 0, 0, 0, 0,
  444706525765, 518234645605, 0, 662249698885, 726674208325, 0, 0, 0, 0,
  0, 0, 518234645590, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 595172935015, 655570912615, 724021953895, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 723539730745,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 22657143585, 0, 31763630385, 0,
  41481032737, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 32389665349, 0, 39479440965, 43774408261, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 40973182055, 45251372135, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  45221159225, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450742561, 0, 1984071985,
  0, 2557891617, 2826327073, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2022904389, 0, 2560823877, 2828210757, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586911847, 2838570087,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2826322489
]⟩

private def group6_seed46 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26698729939479, group6_pathWords46, 2, [0, 4, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group6_pathWords46.checked 26698729939479 = true from checked_of_cells (cells := group6_pathCells46) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells47 : List (Option (WordWitness 10)) := [
  none, some w1773, some w1, some w1697, none, some w11664, some w10409, none, some w2312, some w117, none, none,
  none, some w1696, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w184, some w0, none, none, none, none, some w1877, none,
  none, some w11728, some w2463, some w13476, none, none, none, none, none, some w1878, none, none,
  none, none, none, none, none, none, none, none, some w1906, none, none, none,
  none, none, none, none, none, none, none, some w1908, some w256, some w1960, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w1754, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w4568, some w1969, some w1973, none,
  some w959, some w41, none, none, some w17, some w121, some w4567, none, none, none, some w6144, some w456,
  none, none, none, some w26171, none, some w15000, some w11359, none, some w16, some w465, none, none,
  none, none, some w156, some w4577, none, some w1285, some w343, some w1526, none, none, none, none,
  none, some w191, some w3986, some w18785, some w6494, some w19203, none, none, none, none, none, none,
  some w222, some w4168, some w756, some w4385, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w5588, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1281,
  none, none, none, none, none, some w2531, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w3813
]
private def group6_pathWords47 : PathTable 10 := ⟨#[
  0, 156069570865, 251665994785, 298089878305, 0, 434906900785, 508218091825, 0, 634186519585,
  702637560865, 0, 0, 0, 298089878290, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371391541540, 0,
  0, 595172947540, 655570925140, 724021966420, 0, 0, 0, 0, 0,
  444706525765, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 518234645590, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 595172935015, 655570912615, 724021953895, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 723539730745,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211971361, 27181680945, 31763630385, 0,
  41481032737, 45507564577, 0, 0, 15729124674, 18630611730, 23211971346, 0, 0,
  0, 39636657474, 43914847554, 0, 0, 0, 18630216339, 0, 27181681299,
  31763630739, 0, 40926265875, 45221233171, 0, 0, 0, 0, 23211880740,
  27794157860, 0, 36827199060, 41390601812, 45417133652, 0, 0, 0, 0,
  0, 27792708165, 32389665349, 37198309221, 40973182821, 45251372901, 0, 0, 0,
  0, 0, 0, 32366470230, 37198308438, 40973182038, 45251372118, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  45221233209, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411441, 0, 0, 0,
  0, 0, 2826327073, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2735896148
]⟩

private def group6_seed47 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26698729996823, group6_pathWords47, 3, [0, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group6_pathWords47.checked 26698729996823 = true from checked_of_cells (cells := group6_pathCells47) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells48 : List (Option (WordWitness 10)) := [
  none, some w1773, some w1, some w1697, some w8006, none, some w7456, none, some w2312, some w117, none, none,
  none, some w1696, some w8005, none, some w7455, none, none, none, none, none, none, none,
  none, none, none, none, some w184, some w0, none, none, none, none, some w1877, none,
  none, none, none, none, none, none, none, none, none, some w1878, some w8044, none,
  some w196, some w1425, none, none, none, none, none, none, some w1906, none, none, none,
  none, none, none, none, none, none, none, some w1908, some w256, some w1960, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w1754, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w1319, none, some w1108, none,
  some w959, some w41, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w3986, none, some w11495, some w15436, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w3677, some w8615, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w8614, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w12492, none, some w14575, none, some w193, some w2531, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w3378, none, some w2381, some w9171, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w3959, some w3965, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w9169
]
private def group6_pathWords48 : PathTable 10 := ⟨#[
  0, 156069570865, 251665994785, 298089878305, 362514387745, 0, 508224508705, 0, 634186519585,
  702637560865, 0, 0, 0, 298089878290, 362514387730, 0, 508224508690, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371391541540, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444706525765, 518234645605, 0, 662249441125, 726673950565, 0, 0, 0, 0,
  0, 0, 518234645590, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 595172935015, 655570912615, 724021953895, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 723539730745,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 22657143585, 0, 31764026145, 0,
  41481032737, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 32389665349, 0, 40973182053, 45251372133, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 40973182055, 45251372135, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  45221159225, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1447596833, 0, 1984467745,
  0, 2557891617, 2826327073, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2022904389, 0, 2560823877, 2828210757, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586911847, 2838570087,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2826322489
]⟩

private def group6_seed48 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26698742522391, group6_pathWords48, 2, [0, 4, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group6_pathWords48.checked 26698742522391 = true from checked_of_cells (cells := group6_pathCells48) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells49 : List (Option (WordWitness 10)) := [
  none, some w1773, some w1, some w1697, none, none, some w7456, none, some w2312, some w117, none, none,
  none, some w1696, none, none, some w7455, none, none, none, none, none, none, none,
  none, none, none, none, some w184, some w0, none, none, none, none, some w1877, none,
  none, none, some w62, some w659, none, none, none, none, none, some w1878, none, none,
  some w196, some w1425, none, none, none, none, none, none, some w1906, none, none, none,
  none, none, none, none, none, none, none, some w1908, some w256, some w1960, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w1754, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w4568, some w18281, some w1108, none,
  some w959, some w41, none, none, some w17, some w121, some w4567, some w18280, some w1157, none, some w6144, some w456,
  none, none, none, none, none, none, some w11359, none, some w16, some w465, none, none,
  none, none, some w156, some w4577, none, none, some w1345, some w326, none, none, none, none,
  none, some w191, some w3986, none, some w282, some w1603, none, none, none, none, none, none,
  some w222, some w4168, some w756, some w4385, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w5588, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w12538, none, none, some w2531, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w351
]
private def group6_pathWords49 : PathTable 10 := ⟨#[
  0, 156069570865, 251665994785, 298089878305, 0, 0, 508224508705, 0, 634186519585,
  702637560865, 0, 0, 0, 298089878290, 0, 0, 508224508690, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371391541540, 0,
  0, 0, 662249698900, 726674208340, 0, 0, 0, 0, 0,
  444706525765, 0, 0, 662249441125, 726673950565, 0, 0, 0, 0,
  0, 0, 518234645590, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 595172935015, 655570912615, 724021953895, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 723539730745,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211971361, 27188171553, 31764026145, 0,
  41481032737, 45507564577, 0, 0, 15729124674, 18630611730, 23211971346, 27188171538, 31764026130,
  0, 39636657474, 43914847554, 0, 0, 0, 0, 0, 0,
  31763630739, 0, 40926265875, 45221233171, 0, 0, 0, 0, 23211880740,
  27794157860, 0, 0, 39479440980, 43774408276, 0, 0, 0, 0,
  0, 27792708165, 32389665349, 0, 41390606181, 45417138021, 0, 0, 0,
  0, 0, 0, 32366470230, 37198308438, 40973182038, 45251372118, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  45221233209, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1985249841,
  0, 0, 2826327073, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2735883623
]⟩

private def group6_seed49 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26698746708503, group6_pathWords49, 3, [0, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group6_pathWords49.checked 26698746708503 = true from checked_of_cells (cells := group6_pathCells49) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells50 : List (Option (WordWitness 10)) := [
  none, some w1773, some w1, some w1697, some w10387, none, none, none, some w765, some w13, none, none,
  none, some w1696, none, none, none, none, some w764, some w12, none, none, none, none,
  none, none, none, none, some w184, some w0, none, none, none, none, some w1877, none,
  none, none, none, none, none, none, none, none, none, some w1878, some w8688, none,
  none, none, none, none, none, none, none, none, some w1906, none, none, none,
  none, none, none, none, none, none, none, some w1908, some w256, some w1960, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w1754, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w4568, some w18359, some w27251, none,
  some w80, some w1346, none, none, some w17, some w121, some w4567, none, none, none, some w85, some w1367,
  none, none, none, none, none, none, none, none, some w16, some w465, none, none,
  none, none, some w156, some w4577, some w11363, none, none, none, none, none, none, none,
  none, some w191, some w1974, none, none, none, none, none, none, none, none, none,
  some w222, some w4168, some w756, some w4385, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w348, some w1648,
  none, none, none, none, none, none, none, none, none, some w11590, none, none,
  none, none, none, none, none, none, none, none, none, some w7758, none, none,
  none, none, none, none, some w2430, some w10078, none, none, none, none, none, none,
  none, none, some w6860, some w11206, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w11205
]
private def group6_pathWords50 : PathTable 10 := ⟨#[
  0, 156069570865, 251665994785, 298089878305, 371391542305, 0, 0, 0, 663696524065,
  728121033505, 0, 0, 0, 298089878290, 0, 0, 0, 0,
  663696524050, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371391541540, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444706525765, 509131035205, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 518234645590, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 595172935015, 655570912615, 724021953895, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 723539730745,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211971361, 27794158625, 31820690465, 0,
  40926266145, 45221233441, 0, 0, 15729124674, 18630611730, 23211971346, 0, 0,
  0, 40926266130, 45221233426, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45221233171, 0, 0, 0, 0, 23211880740,
  27794157860, 31820689700, 0, 0, 0, 0, 0, 0, 0,
  0, 27792708165, 31819240005, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32366470230, 37198308438, 40973182038, 45251372118, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 45417121128,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  45203333433, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609650993, 0, 0, 0, 0, 0,
  0, 2556773153, 2825208609, 0, 0, 0, 0, 0, 0,
  0, 0, 2556773138, 2825208594, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2825208377
]⟩

private def group6_seed50 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26698792845879, group6_pathWords50, 3, [0, 1, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group6_pathWords50.checked 26698792845879 = true from checked_of_cells (cells := group6_pathCells50) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells51 : List (Option (WordWitness 10)) := [
  none, some w1773, some w1, some w1697, none, some w10403, some w30979, none, some w2312, some w117, none, none,
  none, some w1696, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w184, some w0, none, none, none, none, some w1877, none,
  none, none, some w2006, some w67, none, none, none, none, none, some w1878, some w8688, none,
  none, none, none, none, none, none, none, none, some w1906, none, none, none,
  none, none, none, none, none, none, none, some w1908, some w256, some w1960, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w1754, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w4568, some w1464, some w8511, none,
  some w3291, some w141, none, none, some w17, some w121, some w4567, some w26902, some w27252, none, some w3853, some w142,
  none, none, none, none, none, none, none, none, some w16, some w465, none, none,
  none, none, some w156, some w4577, some w11363, none, some w162, some w3071, none, none, none, none,
  none, some w191, some w1974, none, none, none, none, none, none, none, none, none,
  some w222, some w4168, some w756, some w4385, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w348, some w1648,
  none, none, none, none, none, none, none, none, none, some w11590, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w17432, none, some w772, some w6080, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2205, some w351, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w11205
]
private def group6_pathWords51 : PathTable 10 := ⟨#[
  0, 156069570865, 251665994785, 298089878305, 0, 444706542625, 509131052065, 0, 634186519585,
  702637560865, 0, 0, 0, 298089878290, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371391541540, 0,
  0, 0, 663696519460, 728121028900, 0, 0, 0, 0, 0,
  444706525765, 509131035205, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 518234645590, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 595172935015, 655570912615, 724021953895, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 723539730745,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211971361, 27792725025, 31819256865, 0,
  41481032481, 45507564321, 0, 0, 15729124674, 18630611730, 23211971346, 27794158914, 31820690754,
  0, 41481032466, 45507564306, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45221233171, 0, 0, 0, 0, 23211880740,
  27794157860, 31820689700, 0, 40926261540, 45221228836, 0, 0, 0, 0,
  0, 27792708165, 31819240005, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32366470230, 37198308438, 40973182038, 45251372118, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 45417121128,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  45203333433, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1988793121,
  0, 2557891361, 2826326817, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2467448167, 2735883623,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2825208377
]⟩

private def group6_seed51 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26698792846103, group6_pathWords51, 3, [0, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group6_pathWords51.checked 26698792846103 = true from checked_of_cells (cells := group6_pathCells51) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells52 : List (Option (WordWitness 10)) := [
  none, some w1773, some w1, some w1697, none, none, some w9446, none, some w2312, some w117, none, none,
  none, some w1696, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w184, some w0, none, none, none, none, some w1877, none,
  none, none, none, none, none, none, none, none, none, some w1878, some w8688, none,
  some w1531, some w18, none, none, none, none, none, none, some w1906, none, none, none,
  none, none, none, none, none, none, none, some w1908, some w256, some w1960, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w1754, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w4568, none, some w1313, some w13065,
  some w2816, some w11593, none, none, some w17, some w121, some w4567, none, some w12958, none, some w6144, some w456,
  none, none, none, none, none, none, none, none, some w16, some w465, none, none,
  none, none, some w156, some w4577, some w11363, none, some w2152, some w165, none, none, none, none,
  none, some w191, some w1974, none, some w160, some w2348, none, none, none, none, none, none,
  some w222, some w4168, some w756, some w4385, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w348, some w1648,
  none, none, none, none, none, none, none, none, none, some w11590, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2205, some w351, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w11205
]
private def group6_pathWords52 : PathTable 10 := ⟨#[
  0, 156069570865, 251665994785, 298089878305, 0, 0, 518234985505, 0, 634186519585,
  702637560865, 0, 0, 0, 298089878290, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371391541540, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444706525765, 509131035205, 0, 663696380485, 728120889925, 0, 0, 0, 0,
  0, 0, 518234645590, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 595172935015, 655570912615, 724021953895, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 723539730745,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211971361, 0, 32366810145, 37198648353,
  40973521953, 45251712033, 0, 0, 15729124674, 18630611730, 23211971346, 0, 32389686594,
  0, 39636657474, 43914847554, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45221233171, 0, 0, 0, 0, 23211880740,
  27794157860, 31820689700, 0, 41481023780, 45507555620, 0, 0, 0, 0,
  0, 27792708165, 31819240005, 0, 40926122565, 45221089861, 0, 0, 0,
  0, 0, 0, 32366470230, 37198308438, 40973182038, 45251372118, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 45417121128,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  45203333433, 0, 0, 0, 0, 0, 0, 0, 0,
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
  0, 2825208377
]⟩

private def group6_seed52 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26698792849943, group6_pathWords52, 3, [6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group6_pathWords52.checked 26698792849943 = true from checked_of_cells (cells := group6_pathCells52) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells53 : List (Option (WordWitness 10)) := [
  none, some w1773, some w1, some w1697, none, none, some w10409, none, some w2312, some w117, none, none,
  none, some w1696, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w184, some w0, none, none, none, none, some w1877, none,
  none, none, some w62, some w659, none, none, none, none, none, some w1878, some w8688, none,
  none, none, none, none, none, none, none, none, some w1906, none, none, none,
  none, none, none, none, none, none, none, some w1908, some w256, some w1960, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w1754, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w4568, some w15002, some w1973, none,
  some w959, some w41, none, none, some w17, some w121, some w4567, none, none, none, some w6144, some w456,
  none, none, none, none, none, none, some w11359, none, some w16, some w465, none, none,
  none, none, some w156, some w4577, some w11363, none, some w1345, some w326, none, none, none, none,
  none, some w191, some w1974, none, some w282, some w1603, none, none, none, none, none, none,
  some w222, some w4168, some w756, some w4385, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w348, some w1648,
  none, none, none, none, none, none, none, none, none, some w11590, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2205, some w351, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w11205
]
private def group6_pathWords53 : PathTable 10 := ⟨#[
  0, 156069570865, 251665994785, 298089878305, 0, 0, 508218091825, 0, 634186519585,
  702637560865, 0, 0, 0, 298089878290, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371391541540, 0,
  0, 0, 662249698900, 726674208340, 0, 0, 0, 0, 0,
  444706525765, 509131035205, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 518234645590, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 595172935015, 655570912615, 724021953895, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 723539730745,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211971361, 27181754673, 31763630385, 0,
  41481032737, 45507564577, 0, 0, 15729124674, 18630611730, 23211971346, 0, 0,
  0, 39636657474, 43914847554, 0, 0, 0, 0, 0, 0,
  31763630739, 0, 40926265875, 45221233171, 0, 0, 0, 0, 23211880740,
  27794157860, 31820689700, 0, 39479440980, 43774408276, 0, 0, 0, 0,
  0, 27792708165, 31819240005, 0, 41390606181, 45417138021, 0, 0, 0,
  0, 0, 0, 32366470230, 37198308438, 40973182038, 45251372118, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 45417121128,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  45203333433, 0, 0, 0, 0, 0, 0, 0, 0,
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
  0, 2825208377
]⟩

private def group6_seed53 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26698797040151, group6_pathWords53, 3, [6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group6_pathWords53.checked 26698797040151 = true from checked_of_cells (cells := group6_pathCells53) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells54 : List (Option (WordWitness 10)) := [
  none, some w1773, some w1, some w1697, none, none, some w7456, none, some w2312, some w117, none, none,
  none, some w1696, none, none, some w7455, none, none, none, none, none, none, none,
  none, none, none, none, some w184, some w0, none, none, none, none, some w1877, none,
  none, none, none, none, none, none, none, none, none, some w1878, some w8688, none,
  some w196, some w1425, none, none, none, none, none, none, some w1906, none, none, none,
  none, none, none, none, none, none, none, some w1908, some w256, some w1960, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w1754, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w4568, some w18281, some w1108, none,
  some w959, some w41, none, none, some w17, some w121, some w4567, some w18280, some w1157, none, some w6144, some w456,
  none, none, none, none, none, none, none, none, some w16, some w465, none, none,
  none, none, some w156, some w4577, some w11363, none, none, none, none, none, none, none,
  none, some w191, some w1974, none, some w3065, some w734, none, none, none, none, none, none,
  some w222, some w4168, some w756, some w4385, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w348, some w1648,
  none, none, none, none, none, none, none, none, none, some w11590, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w17432, none, some w193, some w2531, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2205, some w351, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w11205
]
private def group6_pathWords54 : PathTable 10 := ⟨#[
  0, 156069570865, 251665994785, 298089878305, 0, 0, 508224508705, 0, 634186519585,
  702637560865, 0, 0, 0, 298089878290, 0, 0, 508224508690, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371391541540, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444706525765, 509131035205, 0, 662249441125, 726673950565, 0, 0, 0, 0,
  0, 0, 518234645590, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 595172935015, 655570912615, 724021953895, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 723539730745,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211971361, 27188171553, 31764026145, 0,
  41481032737, 45507564577, 0, 0, 15729124674, 18630611730, 23211971346, 27188171538, 31764026130,
  0, 39636657474, 43914847554, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45221233171, 0, 0, 0, 0, 23211880740,
  27794157860, 31820689700, 0, 0, 0, 0, 0, 0, 0,
  0, 27792708165, 31819240005, 0, 39479183205, 43774150501, 0, 0, 0,
  0, 0, 0, 32366470230, 37198308438, 40973182038, 45251372118, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 45417121128,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  45203333433, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1988793121,
  0, 2557891617, 2826327073, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2467448167, 2735883623,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2825208377
]⟩

private def group6_seed54 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26698809623063, group6_pathWords54, 3, [0, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group6_pathWords54.checked 26698809623063 = true from checked_of_cells (cells := group6_pathCells54) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells55 : List (Option (WordWitness 10)) := [
  none, some w3693, some w1, some w2510, none, some w19459, some w13357, some w1424, some w15661, some w11, none, none,
  none, some w2509, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w3315, some w184, some w0, none, none, none, none, some w4020, none,
  none, some w31756, some w8078, some w790, none, none, none, none, none, some w4023, none, some w13399,
  some w1531, some w18, none, none, none, none, none, none, some w3874, some w173, some w4419, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w9221, some w4334, some w2498, some w188,
  some w2816, some w41, none, none, some w17, some w399, some w9220, none, some w15137, some w2757, some w18844, none,
  none, none, none, none, none, some w26698, none, some w362, some w16, some w465, none, none,
  none, none, some w581, some w10159, none, some w15252, some w2152, some w165, none, none, none, none,
  none, some w720, some w11395, some w1691, some w160, some w2348, none, none, none, none, none, none,
  some w763, some w23, some w756, none, none, none, none, none, none, none, none, some w1355,
  some w9346, none, none, none, none, none, none, none, none, none, some w1449, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2960, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w25181
]
private def group6_pathWords55 : PathTable 10 := ⟨#[
  0, 156069628465, 251665994785, 298090799905, 0, 434906958385, 522009859105, 582407836705, 650858877985,
  728121033265, 0, 0, 0, 298090799890, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  595245482515, 663696523795, 728121033235, 0, 0, 0, 0, 371406287140, 0,
  0, 595241023060, 663692064340, 728116573780, 0, 0, 0, 0, 0,
  444942455365, 0, 595245339205, 663696380485, 728120889925, 0, 0, 0, 0,
  0, 0, 522009519190, 582407496790, 650858538070, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23212892961, 27181681201, 32383587361, 36946990113,
  40973521953, 45507564577, 0, 0, 15729124674, 18630615826, 23212892946, 0, 32625616194,
  36400489794, 40678679874, 0, 0, 0, 0, 0, 0, 27181684899,
  0, 36899734035, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27808903460, 0, 37202833700, 41481023780, 45507555620, 0, 0, 0, 0,
  0, 27793756741, 32625594949, 36899590725, 40926122565, 45221089861, 0, 0, 0,
  0, 0, 0, 32383247446, 36946650198, 40973182038, 0, 0, 0,
  0, 0, 0, 0, 0, 36946990119, 40973521959, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41396028024, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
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
  0, 2741322361
]⟩

private def group6_seed55 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26714831933975, group6_pathWords55, 3, [0, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group6_pathWords55.checked 26714831933975 = true from checked_of_cells (cells := group6_pathCells55) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells56 : List (Option (WordWitness 10)) := [
  none, some w3693, some w1, some w2510, none, none, some w13357, some w31758, some w7497, some w1046, none, none,
  none, some w2509, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w3315, some w184, some w0, none, none, none, none, some w4020, none,
  none, none, none, none, none, none, none, none, none, some w4023, none, some w13399,
  some w1531, some w18, none, none, none, none, none, none, some w3874, some w13398, some w1831, some w91,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w9221, none, some w2498, some w7920,
  some w1483, some w11591, none, none, some w17, some w399, some w9220, none, some w15137, some w28232, some w13160, some w1695,
  none, none, none, none, none, none, none, some w362, some w16, some w465, none, none,
  none, none, some w581, some w10159, none, some w15252, some w2152, some w165, none, none, none, none,
  none, some w720, some w11395, some w1691, some w160, some w2348, none, none, none, none, none, none,
  some w763, some w2295, some w181, some w3858, none, none, none, none, none, none, none, some w927,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w17632, some w7290, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2382
]
private def group6_pathWords56 : PathTable 10 := ⟨#[
  0, 156069628465, 251665994785, 298090799905, 0, 0, 522009859105, 595242406945, 663693448225,
  728117957665, 0, 0, 0, 298090799890, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  595245482515, 663696523795, 728121033235, 0, 0, 0, 0, 371406287140, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444942455365, 0, 595245339205, 663696380485, 728120889925, 0, 0, 0, 0,
  0, 0, 522009519190, 595242067030, 663693108310, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23212892961, 0, 32383587361, 36896658465,
  40923190305, 45218157601, 0, 0, 15729124674, 18630615826, 23212892946, 0, 32625616194,
  37202650434, 41480840514, 45507372354, 0, 0, 0, 0, 0, 0,
  0, 36899734035, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27808903460, 0, 37202833700, 41481023780, 45507555620, 0, 0, 0, 0,
  0, 27793756741, 32625594949, 36899590725, 40926122565, 45221089861, 0, 0, 0,
  0, 0, 0, 32383247446, 36896318550, 40922850390, 45217817686, 0, 0,
  0, 0, 0, 0, 0, 37095621991, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2539852357, 2826113605, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737067641
]⟩

private def group6_seed56 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26714831999511, group6_pathWords56, 3, [4, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group6_pathWords56.checked 26714831999511 = true from checked_of_cells (cells := group6_pathCells56) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells57 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w989, none, none, some w765, some w13, none, none,
  none, some w2, none, none, none, none, some w764, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w109,
  none, none, some w19841, some w1113, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, some w1329, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1897, none, some w372, none, none, none, none,
  some w80, some w1346, none, none, none, some w399, none, none, none, none, some w85, some w1367,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1554, some w19201, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, some w17198, none, some w8380,
  none, none, none, none, some w24745, some w1119, none, none, none, some w9094, none, none,
  none, none, some w3810, some w12700, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w6411, some w25449,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2284
]
private def group6_pathWords57 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 444690810145, 0, 0, 663696524065,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  663696524050, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 444690797140,
  0, 0, 663696515380, 728121024820, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 655554200935, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11416261681, 0, 18630615841, 0, 0, 0, 0,
  40926266145, 45221233441, 0, 0, 0, 18630615826, 0, 0, 0,
  0, 40926266130, 45221233426, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 40926257460, 45221224756, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 627542577, 0, 1164413473, 0, 0, 0,
  0, 2560836897, 2844222753, 0, 0, 0, 1164413490, 0, 0,
  0, 0, 2557891634, 2826327090, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2557891124, 2826326580, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737137545
]⟩

private def group6_seed57 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26835090948775, group6_pathWords57, 2, [0, 1, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group6_pathWords57.checked 26835090948775 = true from checked_of_cells (cells := group6_pathCells57) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells58 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w974, none, some w59, none, some w460, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w25,
  none, none, none, none, some w184, some w0, none, none, none, none, some w7, some w109,
  some w265, none, some w6578, some w801, none, none, none, none, none, some w4, none, none,
  some w1531, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w372, some w14, none, none, none,
  some w2816, some w41, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w581, none, none, none, some w2152, some w165, none, none, none, none,
  none, none, none, none, some w6951, some w897, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w8380,
  some w2869, none, none, none, some w2960, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w4963, none, none, none, some w1442, some w7291,
  none, none, none, none, none, none, none, none, some w10039, some w12697, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4549
]
private def group6_pathWords58 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361491887665, 0, 517983327265, 0, 663696523825,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  517981943380, 0, 663696380500, 728120889940, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 663696380485, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630615841, 23211909921, 0, 0, 0,
  40973521953, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211946276,
  0, 0, 0, 41481023780, 45507555620, 0, 0, 0, 0,
  0, 0, 0, 0, 41481023781, 45507555621, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164413473, 1450746657, 0, 0,
  0, 2592564001, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450746660, 0, 0, 0, 2557882660, 2826318116, 0, 0, 0,
  0, 0, 0, 0, 0, 2557882661, 2826318117, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2719180681
]⟩

private def group6_seed58 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26835090952855, group6_pathWords58, 2, [0, 3, 4, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group6_pathWords58.checked 26835090952855 = true from checked_of_cells (cells := group6_pathCells58) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells59 : List (Option (WordWitness 10)) := [
  none, some w24, some w5879, some w3, some w137, none, none, none, some w765, some w13, none, none,
  none, some w2, some w136, none, none, none, some w764, some w12, none, none, none, some w25,
  some w744, none, none, none, none, none, none, none, none, none, some w77, some w490,
  some w5071, none, none, none, none, none, none, none, none, some w66, some w1405, none,
  none, none, none, none, none, none, none, none, some w4852, none, none, none,
  none, none, none, none, none, none, none, some w5342, some w31977, none, none, none,
  none, none, none, none, none, none, some w5351, none, none, none, none, none,
  none, none, none, none, none, some w5364, none, none, none, none, none, none,
  none, none, none, none, none, some w1897, some w25962, some w372, some w3971, none, none, some w526,
  some w80, some w1346, none, none, some w11253, some w399, some w5524, none, none, none, some w85, some w1367,
  none, none, none, some w1642, some w18176, none, none, none, none, none, none, none,
  none, none, some w2210, some w168, some w1322, some w9308, some w28633, none, none, none, none, none,
  none, some w752, some w169, some w4161, some w18914, none, none, none, none, none, none, none,
  some w1847, some w7922, some w28632, none, none, none, none, none, none, none, none, some w1979,
  some w18915, none, none, none, none, none, none, none, none, none, some w2171, some w8593,
  none, none, none, none, none, none, none, none, none, some w2396, none, none,
  none, none, none, none, none, none, none, none, none, some w14453, none, some w9098,
  some w2869, none, none, none, none, none, none, none, none, some w11058, some w6046, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w12497
]
private def group6_pathWords59 : PathTable 10 := ⟨#[
  0, 182946518065, 228815575585, 298089816865, 362514326305, 0, 0, 0, 663696524065,
  728121033505, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  663696524050, 728121033490, 0, 0, 0, 298089816595, 362514326035, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 444690731860,
  517981943140, 0, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 517981942885, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981943110, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129695335, 655554204775, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982103160, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696109000585,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11416261681, 14300973601, 18630615841, 22657147681, 0, 0, 36344969761,
  40926266145, 45221233441, 0, 0, 14300973474, 18630615826, 22657147666, 0, 0,
  0, 40926266130, 45221233426, 0, 0, 0, 18630615571, 22657147411, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211942196,
  27793170740, 32373871444, 36945605988, 40972137828, 0, 0, 0, 0, 0,
  0, 27793170741, 32373871429, 36945605733, 40972137573, 0, 0, 0, 0,
  0, 0, 0, 32373871430, 36945605958, 40972137798, 0, 0, 0,
  0, 0, 0, 0, 0, 36945605735, 40972137575, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373877880, 43506812536,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506755465, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 713516081, 0, 1182311201, 1450746657, 0, 0,
  0, 0, 0, 0, 0, 0, 1182311186, 1450746642, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450746420
]⟩

private def group6_seed59 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26835090957095, group6_pathWords59, 3, [0, 1, 3, 4]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group6_pathWords59.checked 26835090957095 = true from checked_of_cells (cells := group6_pathCells59) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells60 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, none, some w845, none, none, some w1277, some w50, none, none, none, some w25,
  none, some w1527, none, none, some w1336, some w56, none, none, none, none, some w27, some w344,
  none, some w311, some w5627, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w1030, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w372, some w14, none, none, none,
  none, none, none, none, some w1518, some w399, some w15, some w10138, none, some w913, some w1821, some w88,
  none, none, none, some w1642, some w111, some w18266, none, some w881, some w1850, some w93, none, none,
  none, none, some w1919, some w82, some w895, some w8563, some w928, none, none, none, none, none,
  none, some w400, some w86, some w958, some w13119, none, none, none, none, none, none, none,
  some w479, some w90, some w1947, none, none, none, none, none, none, none, none, some w662,
  some w11496, none, none, none, none, none, none, none, none, none, some w711, some w114,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w9960, some w23519, none, none,
  none, none, some w398, none, none, none, none, some w23518, none, none, none, none,
  some w611, none, none, none, none, none, none, none, none, none, some w12638
]
private def group6_pathWords60 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 434890119730, 0, 0,
  663696523570, 728121033010, 0, 0, 0, 298089816595, 0, 434890119715, 0,
  0, 663696523555, 728121032995, 0, 0, 0, 0, 371390558740, 444690800980,
  0, 591147398740, 655571908180, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 655571895655, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630615841, 23211909921, 0, 0, 0,
  0, 0, 0, 0, 15711228946, 18630615826, 23211909906, 27180632626, 0,
  36344959906, 41481032722, 45507564562, 0, 0, 0, 18630615571, 23211909651, 27180632611,
  0, 36344959651, 41481032723, 45507564563, 0, 0, 0, 0, 23211946516,
  27793175060, 32373940564, 37096617556, 41391584852, 0, 0, 0, 0, 0,
  0, 27793175061, 32373940549, 36946712421, 40973244261, 0, 0, 0, 0,
  0, 0, 0, 32373940566, 36946711638, 40973243478, 0, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 40973243751, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 981951762, 1159170610, 0, 0,
  0, 0, 2557891602, 0, 0, 0, 0, 1159170595, 0,
  0, 0, 0, 2557891603, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2592564500
]⟩

private def group6_seed60 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26835090981455, group6_pathWords60, 3, [1, 2, 3, 8]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group6_pathWords60.checked 26835090981455 = true from checked_of_cells (cells := group6_pathCells60) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells61 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w994, none, none, some w765, some w13, none, none,
  none, some w2, none, none, none, none, some w764, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w490,
  none, some w426, some w6214, none, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, some w1329, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1897, some w2438, some w372, some w14, some w11318, none, some w526,
  some w80, some w1346, none, none, some w183, some w399, some w15, some w1725, none, none, some w85, some w1367,
  none, none, none, some w1642, some w111, none, none, none, none, none, none, none,
  none, none, some w2210, some w168, some w1322, some w10254, some w1226, none, none, none, none, none,
  none, some w752, some w169, some w1218, some w13118, none, none, none, none, none, none, none,
  some w862, some w174, some w2342, none, none, none, none, none, none, none, none, some w1053,
  some w15310, none, none, none, none, none, none, none, none, none, some w1129, some w161,
  none, none, none, none, none, none, none, none, none, some w1202, none, none,
  none, none, none, none, none, none, none, none, none, some w14454, none, some w2140,
  none, none, none, none, some w772, none, none, none, none, some w9094, none, none,
  none, none, some w1615, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w17732
]
private def group6_pathWords61 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 434923674145, 0, 0, 663696524065,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  663696524050, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 444690731860,
  0, 591129704020, 655554213460, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 655554200935, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11416261681, 14049315361, 18630615841, 23211909921, 27182729761, 0, 36344969761,
  40926266145, 45221233441, 0, 0, 14049315234, 18630615826, 23211909906, 27182729634, 0,
  0, 40926266130, 45221233426, 0, 0, 0, 18630615571, 23211909651, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211942196,
  27793170740, 32373871444, 37078922836, 41373890132, 0, 0, 0, 0, 0,
  0, 27793170741, 32373871429, 36945606501, 40972138341, 0, 0, 0, 0,
  0, 0, 0, 32373871446, 36945605718, 40972137558, 0, 0, 0,
  0, 0, 0, 0, 0, 36945605991, 40972137831, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373881976, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506821001, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 713516337, 0, 1164392993, 0, 0, 0,
  0, 2557891361, 0, 0, 0, 0, 1164413490, 0, 0,
  0, 0, 2557891346, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2592564532
]⟩

private def group6_seed61 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26835091079975, group6_pathWords61, 3, [0, 1, 3, 8]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group6_pathWords61.checked 26835091079975 = true from checked_of_cells (cells := group6_pathCells61) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells62 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w823, some w994, some w431, none, some w765, some w13, none, none,
  none, some w2, none, none, none, none, some w764, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, none,
  some w72, some w426, some w15705, some w705, none, none, none, none, none, some w66, none, none,
  some w9490, some w154, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, some w1329, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w372, some w14, none, none, none,
  some w80, some w1346, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w2210, none, none, none, some w11542, some w1196, none, none, none, none,
  none, none, none, none, some w1182, some w11592, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w6166, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w17245,
  some w2869, none, none, none, some w5501, some w1815, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w12497, none, none, none, some w3380, some w17866,
  none, none, none, none, none, none, none, none, some w6412, some w17867, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1231
]
private def group6_pathWords62 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 361760323105, 434923674145, 517983196705, 0, 663696524065,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  663696524050, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  517982987860, 591129704020, 663693108820, 728117618260, 0, 0, 0, 0, 0,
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
  0, 0, 0, 0, 40926057285, 45221024581, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43592726409, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1135113761, 1450746657, 0, 0,
  0, 2587121185, 2844222001, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450746420, 0, 0, 0, 2557878580, 2826314036, 0, 0, 0,
  0, 0, 0, 0, 0, 2560758597, 2826314565, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735892361
]⟩

private def group6_seed62 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26835091081767, group6_pathWords62, 2, [0, 3, 4, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group6_pathWords62.checked 26835091081767 = true from checked_of_cells (cells := group6_pathCells62) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells63 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w704, some w994, none, none, some w765, some w13, none, none,
  none, some w2, none, none, none, none, some w764, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, none,
  some w265, some w426, some w6214, none, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, some w1329, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1897, some w2438, some w372, some w14, some w11318, none, some w526,
  some w80, some w1346, none, none, some w183, some w399, some w15, some w1725, none, none, some w85, some w1367,
  none, none, none, some w1642, some w111, none, none, none, none, none, none, none,
  none, none, some w2210, some w168, some w11393, some w1143, some w13117, none, none, none, none, none,
  none, some w2496, some w169, some w1218, some w13118, none, none, none, none, none, none, none,
  some w2540, some w174, some w2342, none, none, none, none, none, none, none, none, some w2678,
  some w167, none, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, some w5479, none, some w2140,
  none, none, none, none, some w2960, none, none, none, none, some w9094, none, none,
  none, none, some w14733, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w6069
]
private def group6_pathWords63 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 361691126305, 434923674145, 0, 0, 663696524065,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  663696524050, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  517981943380, 591129704020, 655554213460, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 655554200935, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11416261681, 14049315361, 18630615841, 23211909921, 27182729761, 0, 36344969761,
  40926266145, 45221233441, 0, 0, 14049315234, 18630615826, 23211909906, 27182729634, 0,
  0, 40926266130, 45221233426, 0, 0, 0, 18630615571, 23211909651, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211942196,
  27793170740, 32382203476, 36945606228, 40972138068, 0, 0, 0, 0, 0,
  0, 27793691461, 32373871429, 36945606501, 40972138341, 0, 0, 0, 0,
  0, 0, 0, 32382202966, 36945605718, 40972137558, 0, 0, 0,
  0, 0, 0, 0, 0, 37078910311, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 714634801, 0, 1164392993, 0, 0, 0,
  0, 2592564001, 0, 0, 0, 0, 1164413490, 0, 0,
  0, 0, 2592563986, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2585867860
]⟩

private def group6_seed63 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26835091083815, group6_pathWords63, 3, [0, 1, 3, 8]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group6_pathWords63.checked 26835091083815 = true from checked_of_cells (cells := group6_pathCells63) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

def batch86 : Array (CliqueBoxSeed 10 3 7 8 (by decide)) :=
  #[group6_seed0, group6_seed1, group6_seed2, group6_seed3, group6_seed4, group6_seed5, group6_seed6, group6_seed7, group6_seed8, group6_seed9, group6_seed10, group6_seed11, group6_seed12, group6_seed13, group6_seed14, group6_seed15, group6_seed16, group6_seed17, group6_seed18, group6_seed19, group6_seed20, group6_seed21, group6_seed22, group6_seed23, group6_seed24, group6_seed25, group6_seed26, group6_seed27, group6_seed28, group6_seed29, group6_seed30, group6_seed31, group6_seed32, group6_seed33, group6_seed34, group6_seed35, group6_seed36, group6_seed37, group6_seed38, group6_seed39, group6_seed40, group6_seed41, group6_seed42, group6_seed43, group6_seed44, group6_seed45, group6_seed46, group6_seed47, group6_seed48, group6_seed49, group6_seed50, group6_seed51, group6_seed52, group6_seed53, group6_seed54, group6_seed55, group6_seed56, group6_seed57, group6_seed58, group6_seed59, group6_seed60, group6_seed61, group6_seed62, group6_seed63]

end RamseyC11.CliqueProfiles.Ear3Length8
end
