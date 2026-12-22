module
import all RamseyC11.EightEdgeEars.Part01
import all RamseyC11.CliqueEarChecking

import all RamseyC11.EightEdgeEars.Part03Segment007


section
namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 8192
set_option maxHeartbeats 0

open ExactPathReplay TrianglePathBank

private def group15_pathCells0 : List (Option (WordWitness 10)) := [
  none, some w658, some w1, some w3, some w1207, some w84, none, some w148, none, some w11, none, none,
  none, some w2, none, some w83, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, some w1510, none, some w135, none, none, none, none, none, some w4, none, some w252,
  none, none, none, none, none, none, none, none, some w5, some w173, none, some w1254,
  none, none, none, none, none, none, none, some w186, none, none, none, none,
  none, none, none, none, none, none, some w429, some w9495, none, none, none, none,
  none, none, none, none, none, some w530, none, none, none, none, none, none,
  none, none, none, none, none, some w12758, some w488, some w369, some w202, some w2442, some w820, some w1366,
  some w79, some w41, none, none, some w17, some w377, some w203, some w2494, none, none, none, none,
  none, none, none, some w134, some w3056, some w1311, none, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, some w2675, some w266, none, some w474, none, none, none, none,
  none, some w638, some w21, some w649, some w3679, some w2217, none, none, none, none, none, none,
  some w693, some w23, none, some w2082, none, none, none, none, none, none, none, some w2502,
  some w2024, none, none, none, none, none, none, none, none, none, some w2546, some w1769,
  none, none, none, none, none, none, none, none, none, some w13166, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, none, some w1089, none, some w1181, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w12573, none, some w12664, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w11189
]
private def group15_pathWords0 : PathTable 10 := ⟨#[
  0, 164625947185, 251665994785, 298089816865, 369979071025, 434991899425, 0, 581519448625, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 582407497300, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 591146411845, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 700391650390, 0, 0, 0,
  0, 0, 0, 0, 591146411335, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249559160, 700388296600, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700388296585,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10289125937, 15728006177, 18630681377, 22675039009, 27187061537, 31763634737, 36899734065,
  40926265905, 45507564577, 0, 0, 15729124674, 18630681362, 22675038994, 27187061522, 0,
  0, 0, 0, 0, 0, 0, 18630611475, 23123691939, 27186991635,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 32651683412, 36946650708, 0, 43798525524, 0, 0, 0, 0,
  0, 27810533957, 32373936709, 36400468549, 41390597957, 43774478149, 0, 0, 0,
  0, 0, 0, 32651682902, 36946650198, 0, 43798525014, 0, 0,
  0, 0, 0, 0, 0, 36946732359, 41390597447, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391903864, 43774268536,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774268537, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 0,
  2306233377, 0, 2843104289, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2275029286, 0, 2737402966, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737198200
]⟩

private def group15_seed0 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17919275977239, group15_pathWords0, 3, [0, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group15_pathWords0.checked 17919275977239 = true from checked_of_cells (cells := group15_pathCells0) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells1 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w84, none, none, none, some w464, none, none,
  some w26, some w2, none, some w83, none, some w453, none, some w50, none, none, none, none,
  none, none, none, some w279, none, some w56, none, none, none, none, some w27, none,
  none, none, none, some w135, none, none, none, none, none, some w31, none, some w694,
  none, none, none, none, none, none, none, none, some w34, some w1058, none, some w1254,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w3384, some w691, some w369, some w202, some w2442, none, none,
  none, some w8608, none, none, some w1740, some w377, some w203, some w2494, some w1312, some w2501, some w124, some w88,
  none, none, none, some w134, some w7857, some w1311, some w1166, some w2758, some w123, some w93, none, none,
  none, none, some w1900, some w82, none, none, none, some w474, none, none, none, none,
  none, some w2019, some w86, some w1978, some w1948, some w2217, none, none, none, none, none, none,
  some w2121, some w90, none, some w2082, none, none, none, none, none, none, none, some w904,
  some w113, some w838, none, none, none, none, none, none, none, none, some w1002, some w114,
  none, none, none, none, none, none, none, none, none, some w1647, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w312,
  none, some w2587, none, some w2436, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w17526, none, some w1738, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w5789
]
private def group15_pathWords1 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 434991899425, 0, 0, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 0, 434991899410, 0, 581519358610,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690800965, 0, 591147386725, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 582407558230, 0, 700391650390, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9572934977, 13581641025, 18630681377, 22675039009, 27187061537, 0, 0,
  0, 43798455617, 0, 0, 15728006162, 18630681362, 22675038994, 27187061522, 31763544722,
  36899733810, 40926265650, 45507564562, 0, 0, 0, 18630611475, 23207160227, 27186991635,
  31763540387, 36899733795, 40926265635, 45507564563, 0, 0, 0, 0, 23212995092,
  27793175060, 0, 0, 0, 43798525524, 0, 0, 0, 0,
  0, 27810537797, 32373940549, 36400472389, 41391572837, 43774478149, 0, 0, 0,
  0, 0, 0, 32651744342, 36946711638, 0, 43798525014, 0, 0,
  0, 0, 0, 0, 0, 36812440935, 41391572327, 45402375527, 0,
  0, 0, 0, 0, 0, 0, 0, 39243241080, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866617, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1737073426,
  0, 2306233362, 0, 2843104274, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2274497622, 0, 2837648470, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2837648504
]⟩

private def group15_seed1 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17919275975183, group15_pathWords1, 3, [1, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group15_pathWords1.checked 17919275975183 = true from checked_of_cells (cells := group15_pathCells1) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells2 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w84, none, some w148, none, some w11, none, none,
  none, some w2, none, some w83, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w97, none, some w135, none, none, none, none, none, some w4, none, some w127,
  none, none, none, none, none, none, none, none, some w5, some w173, none, some w1254,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w202, some w2442, some w820, some w1366,
  some w79, some w41, none, none, some w17, some w377, some w203, some w2494, none, none, none, none,
  none, none, none, some w134, none, some w1311, none, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, none, some w407, some w343, some w474, none, none, none, none,
  none, some w638, some w21, some w649, some w896, some w2217, none, none, none, none, none, none,
  some w693, some w23, some w4611, some w2082, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, none, some w1089, none, some w1181, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1140, none, some w2206, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group15_pathWords2 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434991899425, 0, 581519448625, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 700391650390, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 22675039009, 27187061537, 31763634737, 36899734065,
  40926265905, 45507564577, 0, 0, 15729124674, 18630681362, 22675038994, 27187061522, 0,
  0, 0, 0, 0, 0, 0, 18630611475, 0, 27186991635,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 0, 36946736724, 41390601812, 43798525524, 0, 0, 0, 0,
  0, 27810533957, 32373936709, 36400468549, 41390589797, 43774478149, 0, 0, 0,
  0, 0, 0, 32651682902, 36946650198, 41390601302, 43798525014, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 0,
  2306233377, 0, 2843104289, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309170262, 0, 2844206166, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group15_seed2 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17919276040727, group15_pathWords2, 3, [0, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group15_pathWords2.checked 17919276040727 = true from checked_of_cells (cells := group15_pathCells2) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells3 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w84, none, some w107, none, some w11, none, none,
  none, some w2, none, some w83, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w135, none, none, none, none, none, some w4, none, some w127,
  none, none, none, none, none, none, none, none, some w5, some w173, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w202, some w2442, some w820, some w1366,
  some w418, some w41, none, none, some w17, some w377, some w203, some w2494, none, some w246, none, none,
  none, none, none, some w134, none, some w1311, none, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, none, some w2294, none, some w2083, none, none, none, none,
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
private def group15_pathWords3 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434991899425, 0, 591152960545, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 22675039009, 27187061537, 31763634737, 36899734065,
  41397146657, 45507564577, 0, 0, 15729124674, 18630681362, 22675038994, 27187061522, 0,
  36947060034, 0, 0, 0, 0, 0, 18630611475, 0, 27186991635,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 0, 36810487380, 0, 45400421972, 0, 0, 0, 0,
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

private def group15_seed3 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17919276106263, group15_pathWords3, 3, [0, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group15_pathWords3.checked 17919276106263 = true from checked_of_cells (cells := group15_pathCells3) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells4 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w84, none, some w148, none, some w11, none, none,
  none, some w2, none, some w83, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, none, none, some w135, none, none, none, none, none, some w4, none, some w127,
  none, none, none, none, none, none, none, none, some w5, some w173, none, some w1254,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w202, some w2442, some w820, some w1366,
  some w79, some w41, none, none, some w17, some w377, some w203, some w2494, none, none, none, none,
  none, none, none, some w134, none, some w1311, none, some w362, some w16, some w381, none, none,
  none, none, some w553, some w7868, none, none, none, some w474, none, none, none, none,
  none, some w638, some w21, some w649, some w896, some w2217, none, none, none, none, none, none,
  some w693, some w23, some w5567, some w2082, none, none, none, none, none, none, none, some w286,
  some w35, none, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w8393, none, some w1089, none, some w1181, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1140, none, some w12664, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2018
]
private def group15_pathWords4 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434991899425, 0, 581519448625, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 700391650390, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 22675039009, 27187061537, 31763634737, 36899734065,
  40926265905, 45507564577, 0, 0, 15729124674, 18630681362, 22675038994, 27187061522, 0,
  0, 0, 0, 0, 0, 0, 18630611475, 0, 27186991635,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27239526692, 0, 0, 0, 43798525524, 0, 0, 0, 0,
  0, 27810533957, 32373936709, 36400468549, 41390589797, 43774478149, 0, 0, 0,
  0, 0, 0, 32651682902, 36946650198, 41390589782, 43798525014, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1702470433, 0,
  2306233377, 0, 2843104289, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309170262, 0, 2737402966, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2735883640
]⟩

private def group15_seed4 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17919276499479, group15_pathWords4, 3, [0, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group15_pathWords4.checked 17919276499479 = true from checked_of_cells (cells := group15_pathCells4) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells5 : List (Option (WordWitness 10)) := [
  none, some w1678, none, some w3, none, none, none, none, none, some w2098, none, none,
  some w26, some w2, none, none, none, some w15616, some w354, some w15725, none, none, none, none,
  none, none, none, some w279, none, some w56, none, none, none, none, some w27, none,
  none, none, none, some w907, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w1058, none, some w15761,
  none, none, none, none, none, none, none, some w39, none, some w408, none, none,
  none, none, none, none, none, none, some w47, some w19950, none, none, none, none,
  none, none, none, none, none, some w1662, none, none, none, none, none, none,
  none, none, none, none, none, some w17967, some w691, some w5237, some w14, none, none, some w27546,
  some w2893, some w8608, none, none, some w18055, some w5798, some w15, some w26676, some w4581, some w2501, some w124, some w771,
  none, none, none, some w134, none, some w26669, some w3531, some w2758, some w123, some w93, none, none,
  none, none, some w18208, some w82, none, some w18547, some w1849, some w2900, none, none, none, none,
  none, some w18364, some w86, some w1978, none, some w19273, none, none, none, none, none, none,
  some w18528, some w90, some w18843, some w679, none, none, none, none, none, none, none, some w904,
  some w657, some w838, none, none, none, none, none, none, none, none, some w18841, some w15474,
  none, none, none, none, none, none, none, none, none, some w1647, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2587, none, some w2436, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1141
]
private def group15_pathWords5 : PathTable 10 := ⟨#[
  0, 178837218625, 0, 298089816865, 0, 0, 0, 0, 0,
  726445548865, 0, 0, 251665994770, 298089816850, 0, 0, 0, 565483820050,
  662372242450, 702385902610, 0, 0, 0, 0, 0, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 726406821460, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 582407558230, 0, 727866020950, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 727834694200, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 702351229225,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9539380545, 13581641025, 18630673185, 23211909921, 0, 0, 35208521025,
  39250781505, 43798455617, 0, 0, 15191135250, 18630673170, 23211909906, 27180369810, 31763544210,
  36899733810, 40926265650, 43896951826, 0, 0, 0, 18630611475, 0, 27180308355,
  31763540355, 36899733795, 40926265635, 45507564563, 0, 0, 0, 0, 23212864020,
  27793175060, 0, 35184539220, 39212054100, 45402846804, 0, 0, 0, 0,
  0, 27808440645, 32373940549, 36400472389, 0, 45491626309, 0, 0, 0,
  0, 0, 0, 32618189910, 36946711638, 40671253590, 45503091798, 0, 0,
  0, 0, 0, 0, 0, 36812440935, 40854701415, 45402375527, 0,
  0, 0, 0, 0, 0, 0, 0, 40639926840, 45489668408,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866617, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2306233362, 0, 2843104274, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2736019064
]⟩

private def group15_seed5 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17919284101647, group15_pathWords5, 3, [1, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group15_pathWords5.checked 17919284101647 = true from checked_of_cells (cells := group15_pathCells5) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells6 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, none, some w5896, some w38, some w6225, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w907, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w173, none, some w5633,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w5379, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w6435, some w6438, some w5237, some w14, some w26701, some w2334, some w1366,
  some w79, some w283, none, none, some w17, some w5798, some w15, none, none, some w8528, some w267, some w9389,
  none, none, none, some w134, none, none, none, some w362, some w16, some w381, none, none,
  none, none, some w6899, some w22, none, some w18547, some w1849, some w2900, none, none, none, none,
  none, some w6910, some w21, some w649, none, some w6530, none, none, none, none, none, none,
  some w6925, some w23, some w6489, some w192, none, none, none, none, none, none, none, some w115,
  some w170, some w619, none, none, none, none, none, none, none, none, some w5563, some w6966,
  none, none, none, none, none, none, none, none, none, some w1183, none, none,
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
private def group15_pathWords6 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 0, 565483820065, 662372242465,
  702385902625, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 726406821460, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 727865959510, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 727834698040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754351665, 15191135265, 18630673185, 23211909921, 27181807665, 31763634225, 36899734065,
  40926265905, 43896951841, 0, 0, 15729124674, 18630673170, 23211909906, 0, 0,
  35342738754, 41398265154, 43899118914, 0, 0, 0, 18630611475, 0, 0,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212863780,
  27793174820, 0, 35184539220, 39212054100, 45402846804, 0, 0, 0, 0,
  0, 27808436805, 32373936709, 36400468549, 0, 45491622469, 0, 0, 0,
  0, 0, 0, 32618128470, 36946650198, 40671192150, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 40639930680, 45489668664,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43896951849, 0, 0, 0, 0, 0, 0, 0, 0,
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

private def group15_seed6 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17919284101655, group15_pathWords6, 3, [0, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 37
  validPaths := (show group15_pathWords6.checked 17919284101655 = true from checked_of_cells (cells := group15_pathCells6) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells7 : List (Option (WordWitness 10)) := [
  none, some w2351, some w1, some w2086, some w9417, none, some w2612, some w148, none, some w11, none, none,
  none, some w2085, some w9416, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w2609, none,
  none, none, none, some w135, none, none, none, none, none, some w2610, some w198, some w2773,
  none, some w1680, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, some w247, some w3324, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w2566, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w2883, none, some w7897, some w1366,
  none, some w41, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w21, some w649, none, some w3069, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w376,
  none, some w1054, none, none, none, none, none, none, none, none, none, some w37,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w2280, none, some w850, some w8410, none, some w1181, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w6058, some w631, none, some w14765, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w4119, none, some w351, none, none, none, none, none, none,
  none, none, none, some w2245
]
private def group15_pathWords7 : PathTable 10 := ⟨#[
  0, 156070550065, 251665994785, 298105545505, 362530054945, 0, 517094939185, 581519448625, 0,
  728121033265, 0, 0, 0, 298105545490, 362530054930, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371642216740, 0,
  0, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  448717328965, 509115306565, 577566347845, 0, 700391650885, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 700386207895, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 22657213217, 0, 32621543985, 36899734065,
  0, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 32373936709, 36400468549, 0, 43798525509, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 0, 43774137991, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450812193, 0, 1988731681,
  2256118561, 0, 2843104289, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2040730181, 2309165637, 0, 2737403461, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309170279, 0, 2735883623,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2735883624
]⟩

private def group15_seed7 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17919342830103, group15_pathWords7, 2, [0, 4, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group15_pathWords7.checked 17919342830103 = true from checked_of_cells (cells := group15_pathCells7) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells8 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, none, some w1328, none, some w11, none, none,
  none, some w2, none, none, none, none, none, some w1103, none, none, none, none,
  none, none, none, some w874, none, some w0, none, none, none, none, some w7, none,
  none, some w5897, none, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w173, none, some w7502,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w794, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w14, some w4336, some w281, some w5269,
  some w79, some w141, none, none, some w1268, some w377, some w15, some w7873, none, some w5266, none, some w142,
  none, none, none, some w678, none, some w8495, some w2333, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, some w7881, some w2500, some w162, some w2507, none, none, none, none,
  none, some w638, some w21, some w649, none, some w1203, none, none, none, none, none, none,
  some w693, some w23, none, some w29309, none, none, none, none, none, none, none, some w1467,
  some w35, some w1347, none, none, none, none, none, none, none, none, some w1505, some w6180,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, none, some w4315, none, some w3134, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w24317, none, some w3265, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w12701
]
private def group15_pathWords8 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 0, 581519424145, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 700507972930, 0, 0, 0, 0, 0, 0, 0,
  581519415715, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 581518922020, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 701491157110, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726170621560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23211909921, 27810550817, 32373953569, 36400485409,
  40926265905, 45507564321, 0, 0, 13313205570, 18630681362, 23211909906, 27792586050, 0,
  36344932626, 0, 45507564306, 0, 0, 0, 18630611235, 0, 27792581715,
  31763601827, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 31763108132, 36899729700, 40926261540, 45489664292, 0, 0, 0, 0,
  0, 27810533957, 32373936709, 36400468549, 0, 43790206821, 0, 0, 0,
  0, 0, 0, 32651682902, 36946650198, 0, 43843197302, 0, 0,
  0, 0, 0, 0, 0, 36795729255, 41390589287, 45385663847, 0,
  0, 0, 0, 0, 0, 0, 0, 38975854200, 45384685176,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 0,
  2306233121, 0, 2843104033, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2274435926, 0, 2836603990, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2836616824
]⟩

private def group15_seed8 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17919007277847, group15_pathWords8, 3, [0, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 41
  validPaths := (show group15_pathWords8.checked 17919007277847 = true from checked_of_cells (cells := group15_pathCells8) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells9 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, none, some w1328, none, some w11, none, none,
  none, some w2, none, none, none, none, none, some w1103, none, none, none, none,
  none, none, none, some w874, none, some w0, none, none, none, none, some w7, none,
  some w72, some w1510, none, some w461, none, none, none, none, none, some w4, none, none,
  none, some w5630, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w794, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w14, none, some w2539, some w1366,
  some w79, some w41, none, none, some w1268, some w377, some w15, none, none, none, none, some w10321,
  none, none, none, some w678, some w5243, none, some w2333, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, some w2675, some w266, none, some w6516, none, none, none, none,
  none, some w638, some w21, some w649, none, some w29187, none, none, none, none, none, none,
  some w693, some w23, none, none, none, none, none, none, none, none, none, some w1467,
  some w35, some w1347, none, none, none, none, none, none, none, none, some w1505, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w6836,
  none, none, none, some w1089, none, some w1181, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w2162, none, some w25078,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w7292
]
private def group15_pathWords9 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 0, 581519424145, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 700507972930, 0, 0, 0, 0, 0, 0, 0,
  581519415715, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 582407497300, 0, 700643309140, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 700507972165, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726170621560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23211909921, 0, 31763610257, 36899734065,
  40926265905, 45507564577, 0, 0, 13313205570, 18630681362, 23211909906, 0, 0,
  0, 0, 43781678402, 0, 0, 0, 18630611235, 22588918035, 0,
  31763601827, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 32651683412, 36946650708, 0, 43781748260, 0, 0, 0, 0,
  0, 27810533957, 32373936709, 36400468549, 0, 43781677637, 0, 0, 0,
  0, 0, 0, 32651682902, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36795729255, 41390589287, 45385663847, 0,
  0, 0, 0, 0, 0, 0, 0, 38975854200, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1114085937, 0, 0, 0,
  2306233377, 0, 2843104289, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2275029284, 0, 2736354852, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2836604536
]⟩

private def group15_seed9 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17919007279639, group15_pathWords9, 3, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group15_pathWords9.checked 17919007279639 = true from checked_of_cells (cells := group15_pathCells9) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells10 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w59, some w1424, none, some w11, none, none,
  none, some w2, none, none, none, none, none, some w1103, none, none, none, none,
  none, none, none, some w874, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w461, none, none, none, none, none, some w4, none, some w4644,
  none, some w18, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, none, some w5916, none, none,
  none, none, none, none, none, none, some w8, some w794, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w14, none, some w2390, some w188,
  some w79, some w41, none, none, some w1268, some w377, some w15, none, some w6468, some w27819, none, some w10321,
  none, none, none, some w678, some w7311, none, some w6919, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, some w4788, some w5264, none, some w165, none, none, none, none,
  none, some w638, some w21, some w1691, some w160, some w1950, none, none, none, none, none, none,
  some w693, some w23, none, none, none, none, none, none, none, none, none, some w1467,
  some w35, some w1347, none, none, none, none, none, none, none, none, some w1505, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, some w12451, none,
  none, none, none, some w1089, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1223,
  none, some w7830, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w6082
]
private def group15_pathWords10 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 517983327265, 582407836705, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 700507972930, 0, 0, 0, 0, 0, 0, 0,
  581519415715, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 700643309140, 0, 0, 0, 0, 0,
  444690797125, 0, 581492609605, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 701778499975, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726170621560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23211909921, 0, 32652022817, 36946990113,
  40926265905, 45507564577, 0, 0, 13313205570, 18630681362, 23211909906, 0, 32364520770,
  36391052610, 0, 43781678402, 0, 0, 0, 18630611235, 22583805795, 0,
  32364447075, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 32364443220, 36343288100, 0, 45507555620, 0, 0, 0, 0,
  0, 27810533957, 32373936709, 36899590725, 40926122565, 45489525317, 0, 0, 0,
  0, 0, 0, 32651682902, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36795729255, 41390589287, 45385663847, 0,
  0, 0, 0, 0, 0, 0, 0, 38975854200, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 843409297, 0, 0, 0, 0,
  2306233377, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2271560211, 0, 2843104291, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2836543096
]⟩

private def group15_seed10 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17919007281687, group15_pathWords10, 3, [0, 2, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group15_pathWords10.checked 17919007281687 = true from checked_of_cells (cells := group15_pathCells10) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells11 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w182, none, some w1328, none, some w11, none, none,
  none, some w2, none, none, none, none, none, some w1103, none, none, none, none,
  none, none, none, some w874, none, some w0, none, none, none, none, some w7, none,
  none, some w97, none, some w461, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w173, none, some w4865,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w794, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w14, some w4146, some w2539, some w1366,
  some w79, some w41, none, none, some w1268, some w377, some w15, none, none, none, none, some w10321,
  none, none, none, some w678, none, some w6110, some w2333, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, none, some w7914, some w343, some w8616, none, none, none, none,
  none, some w638, some w21, some w649, none, some w7973, none, none, none, none, none, none,
  some w693, some w23, none, some w29186, none, none, none, none, none, none, none, some w1467,
  some w35, some w1347, none, none, none, none, none, none, none, none, some w1505, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, none, some w1089, none, some w1181, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w17525, none, some w3265, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group15_pathWords11 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434906896945, 0, 581519424145, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 700507972930, 0, 0, 0, 0, 0, 0, 0,
  581519415715, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 0, 700643309140, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 700507956310, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726170621560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23211909921, 27181685297, 31763610257, 36899734065,
  40926265905, 45507564577, 0, 0, 13313205570, 18630681362, 23211909906, 0, 0,
  0, 0, 43781678402, 0, 0, 0, 18630611235, 0, 27181680915,
  31763601827, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 0, 36795741780, 41390601812, 45385676372, 0, 0, 0, 0,
  0, 27810533957, 32373936709, 36400468549, 0, 43781747269, 0, 0, 0,
  0, 0, 0, 32651682902, 36946650198, 0, 43781661782, 0, 0,
  0, 0, 0, 0, 0, 36795729255, 41390589287, 45385663847, 0,
  0, 0, 0, 0, 0, 0, 0, 38975854200, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 0,
  2306233377, 0, 2843104289, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2274436182, 0, 2836603990, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group15_seed11 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17919007343127, group15_pathWords11, 3, [0, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group15_pathWords11.checked 17919007343127 = true from checked_of_cells (cells := group15_pathCells11) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells12 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w84, none, some w1328, none, some w11, none, none,
  none, some w2, none, some w83, none, none, none, some w1103, none, none, none, none,
  none, none, none, some w874, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w461, none, none, none, none, none, some w4, none, some w127,
  none, none, none, none, none, none, none, none, some w5, some w173, none, some w3885,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w794, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w202, some w2442, some w2539, some w1366,
  some w79, some w41, none, none, some w1268, some w377, some w203, some w2494, none, none, none, some w10321,
  none, none, none, some w678, some w11297, some w4335, some w2333, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, none, none, none, some w1746, none, none, none, none,
  none, some w638, some w21, some w649, some w896, some w5289, none, none, none, none, none, none,
  some w693, some w23, none, some w9379, none, none, none, none, none, none, none, some w1467,
  some w35, some w1347, none, none, none, none, none, none, none, none, some w1505, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, none, some w1089, none, some w1181, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w17525, none, some w3265, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w9173
]
private def group15_pathWords12 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434991899425, 0, 581519424145, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 700507972930, 0, 0, 0, 0, 0, 0, 0,
  581519415715, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 700643309140, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 700643308630, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726170621560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 22675039009, 27187061537, 31763610257, 36899734065,
  40926265905, 45507564577, 0, 0, 13313205570, 18630681362, 22675038994, 27187061522, 0,
  0, 0, 43781678402, 0, 0, 0, 18630611235, 23207221667, 27186991395,
  31763601827, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 0, 0, 0, 43781748308, 0, 0, 0, 0,
  0, 27810533957, 32373936709, 36400468549, 41390589797, 43790206789, 0, 0, 0,
  0, 0, 0, 32651682902, 36946650198, 0, 43781747798, 0, 0,
  0, 0, 0, 0, 0, 36795729255, 41390589287, 45385663847, 0,
  0, 0, 0, 0, 0, 0, 0, 38975854200, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 0,
  2306233377, 0, 2843104289, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2274436182, 0, 2836603990, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2836604024
]⟩

private def group15_seed12 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17919007539735, group15_pathWords12, 3, [0, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group15_pathWords12.checked 17919007539735 = true from checked_of_cells (cells := group15_pathCells12) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells13 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, some w100, none, none, none, some w117, none, none,
  some w26, some w2, some w285, some w477, none, none, none, some w579, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w27, none,
  none, none, none, some w397, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w1058, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w1464, some w281, some w5269,
  some w79, some w141, none, none, some w613, some w121, some w15, some w3831, some w851, some w15195, some w124, some w142,
  none, none, none, none, none, none, none, some w362, some w16, some w381, none, none,
  none, none, some w656, some w82, none, some w13024, some w684, some w11607, none, none, none, none,
  none, some w773, some w86, some w1978, none, none, none, none, none, none, none, none,
  some w832, some w10222, none, none, none, none, none, none, none, none, none, some w870,
  some w113, some w795, none, none, none, none, none, none, none, none, some w972, some w114,
  none, none, none, none, none, none, none, none, none, some w1647, none, none,
  none, none, none, none, none, none, none, none, none, some w7757, none, none,
  none, none, none, none, none, some w3134, none, none, none, none, none, none,
  none, none, none, some w9182
]
private def group15_pathWords13 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 444690813985, 0, 0, 0,
  702637560865, 0, 0, 251665994770, 298089816850, 371390558530, 444690813970, 0, 0,
  0, 702637560850, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 582407558230, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27792725025, 32373953569, 36400485409,
  40926265905, 45507564321, 0, 0, 15442793490, 18630611730, 23211909906, 27792725010, 32373953554,
  36400485394, 40926265650, 45507564306, 0, 0, 0, 0, 0, 0,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23211880980,
  27793175060, 0, 36899729940, 40926261780, 45489664532, 0, 0, 0, 0,
  0, 27792712005, 32373940549, 36400472389, 0, 0, 0, 0, 0,
  0, 0, 0, 32366531670, 36393063510, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36828169575, 41391572327, 45418104167, 0,
  0, 0, 0, 0, 0, 0, 0, 39494899320, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866617, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609646897, 0, 0, 0, 0, 0,
  0, 0, 2843104033, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2843104018
]⟩

private def group15_seed13 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17919812584223, group15_pathWords13, 3, [0, 1, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group15_pathWords13.checked 17919812584223 = true from checked_of_cells (cells := group15_pathCells13) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells14 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w100, none, none, none, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w448, some w281, some w914,
  some w80, some w982, none, none, some w17, some w121, some w15, some w373, none, some w988, some w85, some w1015,
  none, none, none, none, none, none, none, some w362, some w16, some w381, none, none,
  none, none, some w156, some w22, none, some w2500, some w162, some w2507, none, none, none, none,
  none, some w191, some w21, some w649, none, none, none, none, none, none, none, none,
  some w222, some w3537, none, none, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, some w7757, none, some w4747,
  none, none, none, none, none, some w3134, none, none, none, some w11055, none, none,
  none, none, none, some w9182, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w8457
]
private def group15_pathWords14 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 444690813985, 0, 0, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27793175585, 32373953569, 36899734305,
  40926266145, 45489668897, 0, 0, 15729124674, 18630611730, 23211909906, 27793175874, 0,
  36899734290, 40926266130, 45489668882, 0, 0, 0, 0, 0, 0,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 36899729700, 40926261540, 45489664292, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36400468549, 0, 0, 0, 0, 0,
  0, 0, 0, 32366470230, 36393002070, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609646897, 0, 1164415777, 0, 0, 0,
  0, 0, 2843104033, 0, 0, 0, 1164415762, 0, 0,
  0, 0, 0, 2843104018, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2843104036
]⟩

private def group15_seed14 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17919812584247, group15_pathWords14, 3, [0, 1, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group15_pathWords14.checked 17919812584247 = true from checked_of_cells (cells := group15_pathCells14) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells15 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, none, some w59, some w1424, none, some w117, none, none,
  some w26, some w2, some w285, none, some w422, some w8699, none, some w579, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, none, none,
  none, some w374, none, none, none, none, none, none, some w34, some w1058, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w1249, some w1313, some w11422,
  some w79, some w41, none, none, some w613, some w121, some w15, some w1035, some w3159, some w27822, some w124, some w88,
  none, none, none, none, none, none, none, some w362, some w16, some w381, none, none,
  none, none, some w656, some w82, none, none, none, some w546, none, none, none, none,
  none, some w773, some w86, some w7921, some w564, some w7991, none, none, none, none, none, none,
  some w832, some w10222, none, none, none, none, none, none, none, none, none, some w870,
  some w113, some w795, none, none, none, none, none, none, none, none, some w972, some w114,
  none, none, none, none, none, none, none, none, none, some w1647, none, none,
  none, none, none, none, none, none, none, none, none, some w7757, none, none,
  none, none, none, none, none, some w244, none, none, none, none, none, none,
  none, none, none, some w806
]
private def group15_pathWords15 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 0, 517983327265, 582407836705, 0,
  702637560865, 0, 0, 251665994770, 298089816850, 371390558530, 0, 517983327250, 582407836690,
  0, 702637560850, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 582407558230, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27793175105, 32366810145, 36393341985,
  40926265905, 45507564577, 0, 0, 15442793490, 18630611730, 23211909906, 27793174850, 32366810130,
  36393341970, 40926265650, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23211880980,
  27793175060, 0, 0, 0, 45507555860, 0, 0, 0, 0,
  0, 27792712005, 32373940549, 36899594565, 40926126405, 45489529157, 0, 0, 0,
  0, 0, 0, 32366531670, 36393063510, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36828169575, 41391572327, 45418104167, 0,
  0, 0, 0, 0, 0, 0, 0, 39494899320, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866617, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609646897, 0, 0, 0, 0, 0,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2844222226
]⟩

private def group15_seed15 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17919812588063, group15_pathWords15, 3, [0, 1, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group15_pathWords15.checked 17919812588063 = true from checked_of_cells (cells := group15_pathCells15) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells16 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, some w59, some w1424, none, some w542, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w67, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w1464, some w281, some w9307,
  some w1448, some w141, none, none, some w17, some w121, some w15, some w373, some w254, some w2757, none, some w142,
  none, none, none, none, none, none, none, some w362, some w16, some w381, none, none,
  none, none, some w156, some w22, none, some w2500, some w162, some w2507, none, none, none, none,
  none, some w191, some w21, some w1691, some w160, some w1950, none, none, none, none, none, none,
  some w222, some w3537, none, none, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, some w10004, some w4315, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w12558, some w1942, none, none, none, none, none, none,
  none, none, none, some w2244
]
private def group15_pathWords16 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 517983327265, 582407836705, 0,
  728120906785, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27792725025, 32373953569, 36899607585,
  40926139425, 45507564321, 0, 0, 15729124674, 18630611730, 23211909906, 27793175874, 32373957954,
  36400489794, 0, 45507564306, 0, 0, 0, 0, 0, 0,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 36899729700, 40926261540, 45489664292, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36899590725, 40926122565, 45489525317, 0, 0, 0,
  0, 0, 0, 32366470230, 36393002070, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 2022921249,
  2306233121, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2033263702, 2301699158, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2301773159
]⟩

private def group15_seed16 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17919812588311, group15_pathWords16, 3, [0, 5, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group15_pathWords16.checked 17919812588311 = true from checked_of_cells (cells := group15_pathCells16) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells17 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, some w59, some w1424, none, some w117, none, none,
  none, some w2, some w136, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w211, some w2695,
  none, some w18, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w1319, none, some w1313, some w11422,
  some w79, some w41, none, none, some w17, some w121, some w1412, none, some w254, some w2757, none, some w456,
  none, none, none, none, none, none, none, some w362, some w16, some w381, none, none,
  none, none, some w156, some w22, none, none, none, some w165, none, none, none, none,
  none, some w191, some w21, some w1691, some w160, some w1950, none, none, none, none, none, none,
  some w321, some w4593, none, none, none, none, none, none, none, none, none, some w376,
  some w35, some w187, none, none, none, none, none, none, none, none, some w509, some w1795,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w11063, none, none, some w7269, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2429, none, some w7829, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2589
]
private def group15_pathWords17 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 517983327265, 582407836705, 0,
  702637560865, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 582407496805, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 22657143585, 0, 32366810145, 36393341985,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 22657143570, 0, 32373957954,
  36400489794, 0, 43914847554, 0, 0, 0, 0, 0, 0,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 0, 0, 45507555620, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36899590725, 40926122565, 45489525317, 0, 0, 0,
  0, 0, 0, 32373936710, 36400468550, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 45417121400,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1416074017, 0, 0,
  2302039073, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2271416901, 0, 2843095621, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2735883896
]⟩

private def group15_seed17 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17919812596247, group15_pathWords17, 3, [0, 4, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group15_pathWords17.checked 17919812596247 = true from checked_of_cells (cells := group15_pathCells17) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells18 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w797, none, some w721, none, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w97, none, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w173, none, some w758,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w448, none, some w914,
  some w80, some w982, none, none, some w17, some w121, some w15, some w1550, none, some w988, some w85, some w1015,
  none, none, none, none, none, some w277, none, some w362, some w16, some w381, none, none,
  none, none, some w156, some w22, none, some w1285, some w343, some w1526, none, none, none, none,
  none, some w191, some w21, some w649, none, some w1100, none, none, none, none, none, none,
  some w222, some w3537, some w1175, some w1949, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, none, some w250, none, some w1181, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1942, none, some w926, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group15_pathWords18 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 434926880545, 0, 591149754145, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 728116573270, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27793175585, 0, 36899734305,
  40926266145, 45489668897, 0, 0, 15729124674, 18630611730, 23211909906, 27182930034, 0,
  36899734290, 40926266130, 45489668882, 0, 0, 0, 0, 0, 27181681059,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 36827199060, 41390601812, 45417133652, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36400468549, 0, 45507285829, 0, 0, 0,
  0, 0, 0, 32366470230, 36393002070, 40921805910, 43914830934, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 0,
  2271560481, 0, 2843104289, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2301699158, 0, 2838570070, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group15_seed18 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17919812649527, group15_pathWords18, 3, [0, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group15_pathWords18.checked 17919812649527 = true from checked_of_cells (cells := group15_pathCells18) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells19 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w182, some w59, some w1424, none, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w97, none, some w790, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w1969, some w1313, some w11422,
  some w79, some w41, none, none, some w17, some w121, some w15, none, some w254, some w2757, none, some w456,
  none, none, none, none, none, some w277, none, some w362, some w16, some w381, none, none,
  none, none, some w156, some w22, none, some w10228, some w1403, some w165, none, none, none, none,
  none, some w191, some w21, some w1691, some w160, some w1950, none, none, none, none, none, none,
  some w222, some w3537, none, some w1949, none, none, none, none, none, none, none, some w1355,
  some w35, some w187, none, none, none, none, none, none, none, none, some w1449, some w5870,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w4747,
  none, none, none, some w7269, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w4752, none, some w4760,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w4551
]
private def group15_pathWords19 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434906896945, 517983327265, 582407836705, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 0, 728116573780, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27181680945, 32366810145, 36393341985,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 0, 32373957954,
  36400489794, 0, 43914847554, 0, 0, 0, 0, 0, 27181681059,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 36895274580, 40921806420, 45507555620, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36899590725, 40926122565, 45489525317, 0, 0, 0,
  0, 0, 0, 32366470230, 36393002070, 0, 43914830934, 0, 0,
  0, 0, 0, 0, 0, 36946990119, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41396028024, 45422559864,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164415777, 0, 0, 0,
  2302039073, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2306224420, 0, 2843095332, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2741322360
]⟩

private def group15_seed19 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17919812653591, group15_pathWords19, 3, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group15_pathWords19.checked 17919812653591 = true from checked_of_cells (cells := group15_pathCells19) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells20 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, none, none, some w107, none, some w117, none, none,
  some w26, some w2, some w285, none, none, some w473, none, some w579, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w1058, none, some w457,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w1249, none, some w1324,
  some w418, some w1469, none, none, some w613, some w121, some w15, some w1035, none, some w3991, some w1091, some w3859,
  none, none, none, none, none, none, none, some w362, some w16, some w381, none, none,
  none, none, some w656, some w82, none, none, none, none, none, none, none, none,
  none, some w773, some w86, some w1978, none, some w739, none, none, none, none, none, none,
  some w832, some w15216, some w761, some w15472, none, none, none, none, none, none, none, some w870,
  some w113, some w795, none, none, none, none, none, none, none, none, some w972, some w114,
  none, none, none, none, none, none, none, none, none, some w1647, none, none,
  none, none, none, none, none, none, none, none, none, some w7757, none, none,
  none, none, none, some w1089, none, some w545, none, none, none, none, none, none,
  none, some w2587, none, some w1418, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1141
]
private def group15_pathWords20 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 0, 0, 591152960545, 0,
  702637560865, 0, 0, 251665994770, 298089816850, 371390558530, 0, 0, 591152960530,
  0, 702637560850, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 582407558230, 0, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27793175105, 0, 36833743905,
  41397146657, 45423678497, 0, 0, 15442793490, 18630611730, 23211909906, 27793174850, 0,
  36833743890, 41397146642, 45423678482, 0, 0, 0, 0, 0, 0,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23211880980,
  27793175060, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27792712005, 32373940549, 36400472389, 0, 45507354949, 0, 0, 0,
  0, 0, 0, 32366531670, 36896379990, 40922911830, 45486314582, 0, 0,
  0, 0, 0, 0, 0, 36828169575, 41391572327, 45418104167, 0,
  0, 0, 0, 0, 0, 0, 0, 39494899320, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866617, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609646897, 0, 0, 0, 0, 0,
  2306233377, 0, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 2306233362, 0, 2742440978, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2736019064
]⟩

private def group15_seed20 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17919812715039, group15_pathWords20, 3, [0, 1, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group15_pathWords20.checked 17919812715039 = true from checked_of_cells (cells := group15_pathCells20) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells21 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, none, some w107, none, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, some w1510, none, some w705, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w173, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, none, none, some w1324,
  some w418, some w1469, none, none, some w17, some w121, some w15, none, none, some w246, none, some w456,
  none, none, none, none, some w319, none, none, some w362, some w16, some w381, none, none,
  none, none, some w156, some w22, some w1481, some w7919, some w1239, some w8627, none, none, none, none,
  none, some w191, some w21, some w649, none, some w189, none, none, none, none, none, none,
  some w222, some w2295, some w181, some w2350, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w4747,
  none, none, none, some w1089, none, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w2162, none, some w642,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2739
]
private def group15_pathWords21 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 0, 591152960545, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 582407497300, 0, 728117618260, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 0, 0, 36833743905,
  41397146657, 45423678497, 0, 0, 15729124674, 18630611730, 23211909906, 0, 0,
  36947060034, 0, 43914847554, 0, 0, 0, 0, 22588918179, 0,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23211880740,
  27793174820, 32366470740, 36896319060, 40922850900, 45486253652, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36400468549, 0, 45507351109, 0, 0, 0,
  0, 0, 0, 32366470230, 36896318550, 40922850390, 45486253142, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164415777, 0, 0, 0,
  2306233377, 0, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2275029284, 0, 2844209444, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2838570616
]⟩

private def group15_seed21 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17919812717079, group15_pathWords21, 3, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group15_pathWords21.checked 17919812717079 = true from checked_of_cells (cells := group15_pathCells21) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells22 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, none, some w107, none, some w117, none, none,
  none, some w2, some w136, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w211, some w2695,
  none, some w1913, none, none, none, none, none, none, some w5, some w173, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w1319, none, none, some w1324,
  some w418, some w1469, none, none, some w17, some w121, some w1412, none, none, some w246, none, some w456,
  none, none, none, none, none, none, none, some w362, some w16, some w381, none, none,
  none, none, some w156, some w22, none, none, none, none, none, none, none, none,
  none, some w191, some w21, some w649, some w4803, some w189, none, none, none, none, none, none,
  some w321, some w4593, some w181, some w1487, none, none, none, none, none, none, none, some w376,
  some w35, some w187, none, none, none, none, none, none, none, none, some w509, some w1795,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w11063, none, none, some w1089, none, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w7796, none, some w9181, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2589
]
private def group15_pathWords22 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 0, 591152960545, 0,
  702637560865, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 582407496805, 0, 728117617765, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 22657143585, 0, 0, 36833743905,
  41397146657, 45423678497, 0, 0, 15729124674, 18630611730, 22657143570, 0, 0,
  36947060034, 0, 43914847554, 0, 0, 0, 0, 0, 0,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36400468549, 40922850405, 45507351109, 0, 0, 0,
  0, 0, 0, 32373936710, 36400468550, 40922850390, 45507351110, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 45417121400,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1416074017, 0, 0,
  2306233377, 0, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2306019909, 0, 2842890821, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2735883896
]⟩

private def group15_seed22 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17919812723223, group15_pathWords22, 3, [0, 4, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group15_pathWords22.checked 17919812723223 = true from checked_of_cells (cells := group15_pathCells22) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells23 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w182, none, some w107, none, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w97, none, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w173, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w1969, none, some w1324,
  some w418, some w1469, none, none, some w17, some w121, some w15, none, none, some w246, none, some w456,
  none, none, none, none, none, some w277, none, some w362, some w16, some w381, none, none,
  none, none, some w156, some w22, none, some w1285, some w343, some w1526, none, none, none, none,
  none, some w191, some w21, some w649, none, some w189, none, none, none, none, none, none,
  some w222, some w2295, some w181, some w2350, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, none, some w1089, none, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1372, none, some w926, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group15_pathWords23 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434906896945, 0, 591152960545, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27181680945, 0, 36833743905,
  41397146657, 45423678497, 0, 0, 15729124674, 18630611730, 23211909906, 0, 0,
  36947060034, 0, 43914847554, 0, 0, 0, 0, 0, 27181681059,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 36827199060, 41390601812, 45417133652, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36400468549, 0, 45507351109, 0, 0, 0,
  0, 0, 0, 32366470230, 36896318550, 40922850390, 45486253142, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 0,
  2306233377, 0, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2268144726, 0, 2838570070, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group15_seed23 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17919812780567, group15_pathWords23, 3, [0, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group15_pathWords23.checked 17919812780567 = true from checked_of_cells (cells := group15_pathCells23) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells24 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w84, none, some w107, none, some w117, none, none,
  none, some w2, none, some w83, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, some w127,
  none, none, none, none, none, none, none, none, some w5, some w173, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w202, some w1216, none, some w1324,
  some w418, some w1469, none, none, some w17, some w121, some w203, some w1232, none, some w246, none, some w456,
  none, none, none, none, none, none, none, some w362, some w16, some w381, none, none,
  none, none, some w156, some w22, none, none, none, none, none, none, none, none,
  none, some w191, some w21, some w649, some w896, some w189, none, none, none, none, none, none,
  some w222, some w2295, some w181, some w2350, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w14540, none, some w1089, none, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1372, none, some w926, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2435
]
private def group15_pathWords24 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434991899425, 0, 591152960545, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 22675039009, 27186991905, 0, 36833743905,
  41397146657, 45423678497, 0, 0, 15729124674, 18630611730, 22675038994, 27186991890, 0,
  36947060034, 0, 43914847554, 0, 0, 0, 0, 0, 0,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36400468549, 41390589797, 45507351109, 0, 0, 0,
  0, 0, 0, 32366470230, 36896318550, 40922850390, 45486253142, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1699189537, 0,
  2306233377, 0, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2268144726, 0, 2838570070, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2838570104
]⟩

private def group15_seed24 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17919812977175, group15_pathWords24, 3, [0, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group15_pathWords24.checked 17919812977175 = true from checked_of_cells (cells := group15_pathCells24) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells25 : List (Option (WordWitness 10)) := [
  none, some w2351, some w1, some w2086, some w13305, none, none, none, none, some w117, none, none,
  some w26, some w2085, some w13304, none, none, none, none, some w579, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w6978, none,
  none, none, none, none, none, none, none, none, none, some w6987, some w944, some w6996,
  none, none, none, none, none, none, none, none, some w34, some w1058, none, none,
  none, none, none, none, none, none, none, some w39, some w1102, some w7508, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w6583, none, none, none, none, none, none,
  none, none, none, none, none, some w11242, some w150, some w11271, some w4142, some w12889, some w7897, some w1366,
  some w79, some w41, none, none, some w613, some w11270, some w4141, some w12888, some w15133, some w2501, some w124, some w88,
  none, none, none, none, none, none, some w4156, some w362, some w16, some w381, none, none,
  none, none, some w26497, some w10160, some w1672, some w11402, none, none, none, none, none, none,
  none, some w26956, some w10178, some w27630, none, none, none, none, none, none, none, none,
  some w832, some w10222, none, none, none, none, none, none, none, none, none, some w870,
  some w113, some w795, none, none, none, none, none, none, none, none, some w1576, some w11599,
  none, none, none, none, none, none, none, none, none, some w1647, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w8418, some w8422, some w936, none, none, none, none, none, none,
  none, none, some w24548, some w9156, none, none, none, none, none, none, none, none,
  none, some w10062
]
private def group15_pathWords25 : PathTable 10 := ⟨#[
  0, 156070550065, 251665994785, 298105545505, 371642217025, 0, 0, 0, 0,
  702637560865, 0, 0, 251665994770, 298105545490, 371642216770, 0, 0, 0,
  0, 702637560850, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371642216980, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  448717332805, 509115310405, 577566351685, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 582407558230, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662265157255, 726689666695, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637866105,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754409265, 15442793505, 18631594785, 23227638561, 28044833345, 32621543985, 36899734065,
  40926265905, 45507564577, 0, 0, 15442793490, 18631594770, 23227638546, 28044833090, 32621543730,
  36899733810, 40926265650, 45507564562, 0, 0, 0, 0, 0, 0,
  32621543955, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23227609620,
  28044833300, 31819706900, 36097896980, 0, 0, 0, 0, 0, 0,
  0, 28044370245, 31819243845, 36097433925, 0, 0, 0, 0, 0,
  0, 0, 0, 32366531670, 36393063510, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36828169575, 41391572327, 45418104167, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572328, 45418104168,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866617, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2301707623, 2468431207, 2736866663,
  0, 0, 0, 0, 0, 0, 0, 0, 2468431208,
  2736866664, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736019065
]⟩

private def group15_seed25 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17919879692831, group15_pathWords25, 3, [6, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group15_pathWords25.checked 17919879692831 = true from checked_of_cells (cells := group15_pathCells25) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells26 : List (Option (WordWitness 10)) := [
  none, some w2351, some w1, some w2086, none, none, some w59, some w1424, none, some w117, none, none,
  none, some w2085, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w2609, none,
  none, none, none, none, none, none, none, none, none, some w2610, some w198, some w2773,
  none, some w18, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, some w247, some w1594, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w2566, none, none, none, none, none, none,
  none, none, none, none, none, some w11242, some w150, some w11271, some w4142, none, some w1313, some w11422,
  some w79, some w41, none, none, some w17, some w11270, some w4141, none, some w254, some w2757, none, some w456,
  none, none, none, none, none, none, some w4156, some w362, some w16, some w381, none, none,
  none, none, some w12833, some w4999, some w484, some w6475, none, some w165, none, none, none, none,
  none, some w12887, some w11394, some w1691, some w160, some w1950, none, none, none, none, none, none,
  some w222, some w3537, none, none, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w348, some w1648,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2244, none, some w351, none, none, none, none, none, none,
  none, none, none, some w2245
]
private def group15_pathWords26 : PathTable 10 := ⟨#[
  0, 156070550065, 251665994785, 298105545505, 0, 0, 517983327265, 582407836705, 0,
  702637560865, 0, 0, 0, 298105545490, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371642216740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  448717328965, 509115306565, 577566347845, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 726673938055, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754409265, 15442793505, 18631594785, 23227638561, 0, 32366810145, 36393341985,
  40926265905, 45507564577, 0, 0, 15729124674, 18631594770, 23227638546, 0, 32373957954,
  36400489794, 0, 43914847554, 0, 0, 0, 0, 0, 0,
  32621543955, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23227609380,
  28044833060, 31819706660, 36097896740, 0, 45507555620, 0, 0, 0, 0,
  0, 28044366405, 32621400645, 36899590725, 40926122565, 45489525317, 0, 0, 0,
  0, 0, 0, 32366470230, 36393002070, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 45417121128,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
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

private def group15_seed26 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17919879696919, group15_pathWords26, 3, [6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group15_pathWords26.checked 17919879696919 = true from checked_of_cells (cells := group15_pathCells26) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells27 : List (Option (WordWitness 10)) := [
  none, some w2351, some w1, some w2086, none, none, some w31199, some w5896, some w38, some w6225, none, none,
  none, some w2085, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w2609, none,
  none, none, none, none, none, none, none, none, none, some w2610, some w198, some w2773,
  none, some w32880, none, none, none, none, none, none, some w5, some w173, none, some w5633,
  none, none, none, none, none, none, none, some w6, some w247, some w53, none, none,
  none, none, none, none, none, none, some w8, some w5379, none, none, none, none,
  none, none, none, none, none, some w2566, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w7897, some w1366,
  some w2604, some w283, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w115,
  some w170, some w619, none, none, none, none, none, none, none, none, some w5563, some w6966,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w850, some w8410, some w193, some w25663, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w7265, some w2113, some w351, none, none, none, none, none, none,
  none, none, some w7273, some w2245, none, none, none, none, none, none, none, none,
  none, some w2382
]
private def group15_pathWords27 : PathTable 10 := ⟨#[
  0, 156070550065, 251665994785, 298105545505, 0, 0, 522434532385, 565483820065, 662372242465,
  702385902625, 0, 0, 0, 298105545490, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371642216740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  448717328965, 509115306565, 577566347845, 0, 727837774405, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 727865959510, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 727834698040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 32621543985, 36899734065,
  41398195233, 43896951841, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 40639930680, 45489668664,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1988731681,
  2256118561, 2557891617, 2843116321, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2199012711, 2553431399, 2735883623,
  0, 0, 0, 0, 0, 0, 0, 0, 2539995704,
  2735883624, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737067641
]⟩

private def group15_seed27 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17918814339607, group15_pathWords27, 2, [0, 6, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group15_pathWords27.checked 17918814339607 = true from checked_of_cells (cells := group15_pathCells27) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells28 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, some w1472, none, some w13, none, none,
  some w26, some w2, some w824, none, none, some w453, none, some w12, none, none, none, none,
  none, none, none, some w279, none, some w56, none, none, none, none, some w27, none,
  none, none, none, some w135, none, none, none, none, none, some w31, none, none,
  none, some w3008, none, none, none, none, none, none, some w34, some w1058, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w1596, some w2072, some w369, some w14, none, some w2672, some w914,
  some w80, some w982, none, none, some w1740, some w377, some w15, some w1845, some w1312, some w988, some w85, some w1015,
  none, none, none, some w134, some w6898, none, some w1166, some w2758, some w123, some w93, none, none,
  none, none, some w1900, some w82, none, none, none, some w474, none, none, none, none,
  none, some w2019, some w86, some w1978, none, some w588, none, none, none, none, none, none,
  some w2121, some w90, none, some w9384, none, none, none, none, none, none, none, some w904,
  some w113, some w838, none, none, none, none, none, none, none, none, some w1002, some w114,
  none, none, none, none, none, none, none, none, none, some w1647, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w12449, none, none, none,
  none, some w1021, none, some w2436, none, none, none, none, none, none, none, some w4316,
  none, some w4323, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1141
]
private def group15_pathWords28 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 581519517985, 0,
  728121033505, 0, 0, 251665994770, 298089816850, 371390559250, 0, 0, 581519358610,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 701172909925, 0, 0, 0, 0,
  0, 0, 517983048790, 582407558230, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11147826225, 14049315105, 18630681377, 23211909921, 0, 31763704097, 36899734305,
  40926266145, 45489668897, 0, 0, 15728006162, 18630681362, 23211909906, 27793175570, 31763544722,
  36899734290, 40926266130, 45489668882, 0, 0, 0, 18630611475, 23211876675, 0,
  31763540387, 36899733795, 40926265635, 45507564563, 0, 0, 0, 0, 23212995092,
  27793175060, 0, 0, 0, 43798525524, 0, 0, 0, 0,
  0, 27810537797, 32373940549, 36400472389, 0, 43774478181, 0, 0, 0,
  0, 0, 0, 32651744342, 36946711638, 0, 43823306870, 0, 0,
  0, 0, 0, 0, 0, 36812440935, 41391572327, 45402375527, 0,
  0, 0, 0, 0, 0, 0, 0, 39243241080, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866617, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 826632082, 0, 0, 0,
  0, 2271560466, 0, 2843104274, 0, 0, 0, 0, 0,
  0, 0, 2306233363, 0, 2843104275, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2736019064
]⟩

private def group15_seed28 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17919275713071, group15_pathWords28, 3, [1, 2, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 39
  validPaths := (show group15_pathWords28.checked 17919275713071 = true from checked_of_cells (cells := group15_pathCells28) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells29 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, none, some w148, none, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, some w1510, none, some w135, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, none, some w820, some w1366,
  some w79, some w41, none, none, some w17, some w121, some w15, none, none, none, none, some w456,
  none, none, none, some w134, some w319, none, none, some w362, some w16, some w381, none, none,
  none, none, some w156, some w22, some w1481, some w15191, none, some w474, none, none, none, none,
  none, some w191, some w21, some w649, none, some w2989, none, none, none, none, none, none,
  some w222, some w3537, none, none, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w4747,
  none, none, none, some w1089, none, some w1181, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w2162, none, some w5226,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2739
]
private def group15_pathWords29 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 0, 581519448625, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 582407497300, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 0, 31763634737, 36899734065,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 0, 0,
  0, 0, 43914847554, 0, 0, 0, 18630611475, 22588918179, 0,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23211880740,
  27793174820, 32366470740, 36393002580, 0, 43798525524, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36400468549, 0, 43914846789, 0, 0, 0,
  0, 0, 0, 32366470230, 36393002070, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164415777, 0, 0, 0,
  2306233377, 0, 2843104289, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2275029284, 0, 2744677924, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2838570616
]⟩

private def group15_seed29 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17920349456919, group15_pathWords29, 3, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group15_pathWords29.checked 17920349456919 = true from checked_of_cells (cells := group15_pathCells29) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells30 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, none, some w464, none, none,
  some w26, some w2, none, none, some w422, some w8699, none, some w50, none, none, none, none,
  none, none, none, some w279, none, some w56, none, none, none, none, some w27, none,
  none, none, none, some w135, none, none, none, none, none, some w31, none, some w2310,
  none, some w374, none, none, none, none, none, none, some w34, some w1058, none, none,
  none, none, none, none, none, none, none, some w39, none, some w2926, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w3384, some w691, some w369, some w14, none, some w3063, some w27820,
  none, some w8608, none, none, some w1740, some w377, some w15, none, some w12959, some w607, some w124, some w88,
  none, none, none, some w134, some w2882, none, some w2889, some w2758, some w123, some w93, none, none,
  none, none, some w1900, some w82, some w1643, some w2676, none, some w546, none, none, none, none,
  none, some w2019, some w86, some w7921, some w564, some w7991, none, none, none, none, none, none,
  some w2121, some w90, none, none, none, none, none, none, none, none, none, some w904,
  some w113, some w838, none, none, none, none, none, none, none, none, some w1002, some w114,
  none, none, none, none, none, none, none, none, none, some w1647, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w12449, none, none, none,
  none, some w2587, none, some w806, none, none, none, none, none, none, none, some w4316,
  none, some w4323, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2961
]
private def group15_pathWords30 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 0, 0, 517983327250, 582407836690,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690800965, 0, 581492613445, 0, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 582407558230, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 701778438535, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9572934977, 13581641025, 18630681377, 23211909921, 0, 32365569345, 36392101185,
  0, 43798455617, 0, 0, 15728006162, 18630681362, 23211909906, 0, 32652022802,
  36946990098, 40926265650, 45507564562, 0, 0, 0, 18630611475, 22568077155, 0,
  32365430115, 36899733795, 40926265635, 45507564563, 0, 0, 0, 0, 23212995092,
  27793175060, 32365426260, 36343288340, 0, 45507555860, 0, 0, 0, 0,
  0, 27810537797, 32373940549, 36899594565, 40926126405, 45489529157, 0, 0, 0,
  0, 0, 0, 32651744342, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36812440935, 41391572327, 45402375527, 0,
  0, 0, 0, 0, 0, 0, 0, 39243241080, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866617, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 826632082, 0, 0, 0,
  0, 2306233362, 0, 2844222226, 0, 0, 0, 0, 0,
  0, 0, 2306233363, 0, 2843104275, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2837526136
]⟩

private def group15_seed30 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17919275717135, group15_pathWords30, 3, [1, 2, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group15_pathWords30.checked 17919275717135 = true from checked_of_cells (cells := group15_pathCells30) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells31 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, none, some w148, none, some w117, none, none,
  none, some w2, some w136, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w135, none, none, none, none, none, some w4, some w211, some w2695,
  none, some w1680, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w1319, none, some w820, some w1366,
  some w79, some w41, none, none, some w17, some w121, some w1412, none, none, none, none, some w456,
  none, none, none, some w134, some w2330, none, none, some w362, some w16, some w381, none, none,
  none, none, some w156, some w22, none, none, none, some w474, none, none, none, none,
  none, some w191, some w21, some w649, none, some w3069, none, none, none, none, none, none,
  some w321, some w4593, none, none, none, none, none, none, none, none, none, some w376,
  some w35, some w187, none, none, none, none, none, none, none, none, some w509, some w1795,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w11063, none, none, some w1089, none, some w1181, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w17527, none, some w3264, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2589
]
private def group15_pathWords31 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 0, 581519448625, 0,
  702637560865, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 582407496805, 0, 700391650885, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 22657143585, 0, 31763634737, 36899734065,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 22657143570, 0, 0,
  0, 0, 43914847554, 0, 0, 0, 18630611475, 22657143315, 0,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 0, 0, 43798525524, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36400468549, 0, 43798525509, 0, 0, 0,
  0, 0, 0, 32373936710, 36400468550, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 45417121400,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1416074017, 0, 0,
  2306233377, 0, 2843104289, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2274562629, 0, 2744677957, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2735883896
]⟩

private def group15_seed31 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17920349463063, group15_pathWords31, 3, [0, 4, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group15_pathWords31.checked 17920349463063 = true from checked_of_cells (cells := group15_pathCells31) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells32 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, none, some w464, none, none,
  some w26, some w2, none, some w845, none, some w453, none, some w50, none, none, none, none,
  none, none, none, some w279, none, some w56, none, none, none, none, some w27, none,
  none, some w311, none, some w135, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w1058, none, some w2618,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w3384, some w691, some w369, some w14, none, none, none,
  none, some w8608, none, none, some w1740, some w377, some w15, some w14998, some w1312, some w2501, some w124, some w88,
  none, none, none, some w134, none, some w2746, some w1166, some w2758, some w123, some w93, none, none,
  none, none, some w1900, some w82, none, some w2980, some w928, some w4014, none, none, none, none,
  none, some w2019, some w86, some w1978, none, some w5583, none, none, none, none, none, none,
  some w2121, some w90, none, some w29271, none, none, none, none, none, none, none, some w904,
  some w113, some w838, none, none, none, none, none, none, none, none, some w1002, some w114,
  none, none, none, none, none, none, none, none, none, some w1647, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w312,
  none, some w2587, none, some w2436, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w17526, none, some w1738, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1141
]
private def group15_pathWords32 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 0, 434890119730, 0, 581519358610,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 591147398740, 0, 700391650900, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 582407558230, 0, 700776387670, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9572934977, 13581641025, 18630681377, 23211909921, 0, 0, 0,
  0, 43798455617, 0, 0, 15728006162, 18630681362, 23211909906, 27180636722, 31763544722,
  36899733810, 40926265650, 45507564562, 0, 0, 0, 18630611475, 0, 27180632355,
  31763540387, 36899733795, 40926265635, 45507564563, 0, 0, 0, 0, 23212995092,
  27793175060, 0, 36812453460, 41391584852, 45402388052, 0, 0, 0, 0,
  0, 27810537797, 32373940549, 36400472389, 0, 43798524229, 0, 0, 0,
  0, 0, 0, 32651744342, 36946711638, 0, 43798434902, 0, 0,
  0, 0, 0, 0, 0, 36812440935, 41391572327, 45402375527, 0,
  0, 0, 0, 0, 0, 0, 0, 39243241080, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866617, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1737073426,
  0, 2306233362, 0, 2843104274, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2274497622, 0, 2837648470, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2736019064
]⟩

private def group15_seed32 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17919275745807, group15_pathWords32, 3, [1, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group15_pathWords32.checked 17919275745807 = true from checked_of_cells (cells := group15_pathCells32) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells33 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w182, none, some w148, none, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w97, none, some w135, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w1969, some w820, some w1366,
  some w79, some w41, none, none, some w17, some w121, some w15, none, none, none, none, some w456,
  none, none, none, some w134, none, some w277, none, some w362, some w16, some w381, none, none,
  none, none, some w156, some w22, none, some w1285, some w343, some w1526, none, none, none, none,
  none, some w191, some w21, some w649, none, some w588, none, none, none, none, none, none,
  some w222, some w3537, none, some w1949, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w4747,
  none, none, none, some w1089, none, some w1181, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w2162, none, some w3813,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group15_pathWords33 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434906896945, 0, 581519448625, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27181680945, 31763634737, 36899734065,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 0, 0,
  0, 0, 43914847554, 0, 0, 0, 18630611475, 0, 27181681059,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 36827199060, 41390601812, 45417133652, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36400468549, 0, 43774478181, 0, 0, 0,
  0, 0, 0, 32366470230, 36393002070, 0, 43914830934, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164415777, 0, 0, 0,
  2306233377, 0, 2843104289, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2275029284, 0, 2735896148, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group15_seed33 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17920349520407, group15_pathWords33, 3, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group15_pathWords33.checked 17920349520407 = true from checked_of_cells (cells := group15_pathCells33) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells34 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w84, none, some w148, none, some w117, none, none,
  none, some w2, none, some w83, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w135, none, none, none, none, none, some w4, none, some w127,
  none, none, none, none, none, none, none, none, some w5, some w173, none, some w1254,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w202, some w1216, some w820, some w1366,
  some w79, some w41, none, none, some w17, some w121, some w203, some w1232, none, none, none, some w456,
  none, none, none, some w134, none, some w1311, none, some w362, some w16, some w381, none, none,
  none, none, some w156, some w22, none, none, none, some w474, none, none, none, none,
  none, some w191, some w21, some w649, some w896, some w2217, none, none, none, none, none, none,
  some w222, some w3537, none, some w2082, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w14540, none, some w1089, none, some w1181, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1942, none, some w926, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2435
]
private def group15_pathWords34 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434991899425, 0, 581519448625, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 700391650390, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 22675039009, 27186991905, 31763634737, 36899734065,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 22675038994, 27186991890, 0,
  0, 0, 43914847554, 0, 0, 0, 18630611475, 0, 27186991635,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 0, 0, 43798525524, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36400468549, 41390589797, 43774478149, 0, 0, 0,
  0, 0, 0, 32366470230, 36393002070, 0, 43798525014, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1699189537, 0,
  2306233377, 0, 2843104289, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2301699158, 0, 2838570070, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2838570104
]⟩

private def group15_seed34 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17920349717015, group15_pathWords34, 3, [0, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group15_pathWords34.checked 17920349717015 = true from checked_of_cells (cells := group15_pathCells34) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells35 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w4191, some w132, some w4408, none, none, none, none,
  some w26, some w2, none, some w4190, some w131, some w4407, none, some w579, none, none, none, none,
  none, none, none, none, none, some w56, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, none, some w31259,
  some w650, some w3576, none, none, none, none, none, none, some w34, some w1058, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w1309, none, none, none, some w18278, some w1108, some w18552,
  none, none, none, none, none, none, none, some w18277, some w1157, some w18551, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w832, some w10222, none, none, none, none, none, none, none, none, none, some w870,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w23318, none, none,
  none, some w9985, some w14582, some w24215, none, none, none, none, none, none, none, some w11082,
  some w17421, some w2587, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w24172, some w6061, none, none, none, none, none, none,
  none, none, none, some w8418
]
private def group15_pathWords35 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 435007628065, 508224447265, 568386495265, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 435007628050, 508224447250, 568386495250,
  0, 702637560850, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 567241512805, 662265169765, 726689679205, 0, 0, 0, 0,
  0, 0, 517983048790, 582407558230, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9555109185, 0, 0, 0, 27187974945, 31764026145, 35524154145,
  0, 0, 0, 0, 0, 0, 0, 27187974930, 31764026130,
  35524154130, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32366531670, 36393063510, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36828169575, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 597124417, 0, 0, 0, 1699255073, 1985251633,
  2220259633, 0, 0, 0, 0, 0, 0, 0, 1699255058,
  1985251634, 2306233362, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2033325142, 2301760598, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2301707623
]⟩

private def group15_seed35 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17919829361167, group15_pathWords35, 2, [0, 1, 5, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group15_pathWords35.checked 17919829361167 = true from checked_of_cells (cells := group15_pathCells35) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells36 : List (Option (WordWitness 10)) := [
  none, some w2351, some w1, some w2086, none, none, some w2612, some w148, none, some w117, none, none,
  none, some w2085, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w2609, none,
  none, none, none, some w135, none, none, none, none, none, some w2610, some w198, some w2773,
  none, none, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, some w247, some w1594, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w2566, none, none, none, none, none, none,
  none, none, none, none, none, some w11242, some w150, some w11271, some w4142, none, some w7897, some w1366,
  some w79, some w41, none, none, some w17, some w11270, some w4141, none, none, none, none, some w456,
  none, none, none, some w26175, none, none, some w4156, some w362, some w16, some w381, none, none,
  none, none, some w12833, some w4999, some w484, some w6475, none, some w474, none, none, none, none,
  none, some w12887, some w1974, some w15159, none, some w588, none, none, none, none, none, none,
  some w222, some w3537, none, none, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w348, some w1648,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w850, some w8410, none, some w1181, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2244, none, some w351, none, none, none, none, none, none,
  none, none, none, some w2245
]
private def group15_pathWords36 : PathTable 10 := ⟨#[
  0, 156070550065, 251665994785, 298105545505, 0, 0, 517094939185, 581519448625, 0,
  702637560865, 0, 0, 0, 298105545490, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371642216740, 0,
  0, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  448717328965, 509115306565, 577566347845, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 726673938055, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754409265, 15442793505, 18631594785, 23227638561, 0, 32621543985, 36899734065,
  40926265905, 45507564577, 0, 0, 15729124674, 18631594770, 23227638546, 0, 0,
  0, 0, 43914847554, 0, 0, 0, 18631594515, 0, 0,
  32621543955, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23227609380,
  28044833060, 31819706660, 36097896740, 0, 43798525524, 0, 0, 0, 0,
  0, 28044366405, 31819240005, 36097430085, 0, 43774478181, 0, 0, 0,
  0, 0, 0, 32366470230, 36393002070, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 45417121128,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1988731681,
  2256118561, 0, 2843104289, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2301773159, 0, 2735883623,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2735883624
]⟩

private def group15_seed36 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17920416563735, group15_pathWords36, 3, [0, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group15_pathWords36.checked 17920416563735 = true from checked_of_cells (cells := group15_pathCells36) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells37 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, some w100, none, some w70, none, some w2776, none, none,
  some w26, some w2, some w285, some w477, none, some w69, none, some w7017, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w27, none,
  none, none, none, some w397, none, none, none, none, none, some w31, none, none,
  none, some w825, none, none, none, none, none, none, some w34, some w1058, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w1665, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w2877, none, some w2804, some w14, none, none, none,
  none, some w141, none, none, none, some w2879, some w15, none, none, none, none, some w142,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1900, none, none, none, none, some w11607, none, none, none, none,
  none, none, none, none, none, some w3172, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w23336, none, some w23593,
  some w2280, none, none, none, none, some w3134, none, none, none, some w23592, some w4309, none,
  none, none, none, some w9182, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w12500, none, none, none, none, some w25661,
  none, none, none, none, none, none, none, none, none, some w14757
]
private def group15_pathWords37 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 444690813985, 0, 581519909665, 0,
  701530412065, 0, 0, 251665994770, 298089816850, 371390558530, 444690813970, 0, 581519909650,
  0, 701530412050, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 700638136165, 0, 0, 0, 0,
  0, 0, 517983048790, 582407558230, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726958036600, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9823544625, 0, 19737760545, 23211909921, 0, 0, 0,
  0, 45507564321, 0, 0, 0, 19737760530, 23211909906, 0, 0,
  0, 0, 45507564306, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23212995092,
  0, 0, 0, 0, 45489664532, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 43776575333, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 613901617, 0, 1232491297, 1450812193, 0, 0,
  0, 0, 2843104033, 0, 0, 0, 1232491282, 1450812178, 0,
  0, 0, 0, 2843104018, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450812180, 0, 0, 0, 0, 2843104020, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2736035685
]⟩

private def group15_seed37 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17920886326047, group15_pathWords37, 2, [0, 1, 3, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group15_pathWords37.checked 17920886326047 = true from checked_of_cells (cells := group15_pathCells37) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells38 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, none, some w59, some w70, none, some w11, none, none,
  some w26, some w2, some w285, none, some w422, some w69, none, some w50, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, none, none,
  none, some w374, none, none, none, none, none, none, some w34, some w1058, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w1291, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w1597, some w1249, some w1444, some w9295,
  some w79, some w41, none, none, some w1740, some w377, some w1616, some w1035, some w1465, some w9294, some w124, some w88,
  none, none, none, none, some w280, none, none, some w362, some w16, some w381, none, none,
  none, none, some w1900, some w82, none, none, none, some w546, none, none, none, none,
  none, some w2019, some w86, some w7921, some w564, some w7991, none, none, none, none, none, none,
  some w2121, some w90, none, some w1770, none, none, none, none, none, none, none, some w268,
  some w113, none, none, none, none, none, none, none, none, none, some w337, some w1999,
  none, none, none, none, none, none, none, none, none, some w1647, none, none,
  none, none, none, none, none, none, none, none, none, some w8376, none, none,
  none, none, none, none, none, some w1993, none, none, none, none, none, none,
  none, none, none, some w3814
]
private def group15_pathWords38 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 0, 517983327265, 581519909665, 0,
  728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 0, 517983327250, 581519909650,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 582407558230, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 700637865880, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 22708445985, 27793175105, 32367797025, 36394328865,
  40926265905, 45507564577, 0, 0, 15728006162, 18630681362, 22708445970, 27793174850, 32367797010,
  36394328850, 40926265650, 45507564562, 0, 0, 0, 0, 23211885075, 0,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212995092,
  27793175060, 0, 0, 0, 45507555860, 0, 0, 0, 0,
  0, 27810537797, 32373940549, 36899594565, 40926126405, 45489529157, 0, 0, 0,
  0, 0, 0, 32651744342, 36946711638, 0, 43789883510, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 45434877560,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866617, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 613971505, 0, 0, 0, 0, 0,
  0, 0, 2839896865, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2839896850
]⟩

private def group15_seed38 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17920886329887, group15_pathWords38, 3, [0, 1, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group15_pathWords38.checked 17920886329887 = true from checked_of_cells (cells := group15_pathCells38) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells39 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, none, some w59, some w70, none, some w13, none, none,
  none, some w2, none, none, none, some w69, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w1156, some w448, some w1444, some w914,
  some w80, some w982, none, none, some w17, some w377, some w1174, none, some w1465, some w988, some w85, some w1015,
  none, none, none, none, some w280, none, none, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, none, none, none, some w165, none, none, none, none,
  none, some w638, some w21, some w1691, some w160, some w1950, none, none, none, none, none, none,
  some w693, some w23, none, some w918, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w1999,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, some w8376, none, none,
  none, none, none, some w250, none, some w1993, none, none, none, none, none, none,
  none, some w1021, none, some w3814, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w6428
]
private def group15_pathWords39 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 0, 517983327265, 581519909665, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 581519909650,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23211885345, 27793175585, 32367797025, 36899734305,
  40926266145, 45489668897, 0, 0, 15729124674, 18630681362, 23211885330, 0, 32367797010,
  36899734290, 40926266130, 45489668882, 0, 0, 0, 0, 23211885075, 0,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 0, 0, 0, 45507555620, 0, 0, 0, 0,
  0, 27810533957, 32373936709, 36899590725, 40926122565, 45489525317, 0, 0, 0,
  0, 0, 0, 32651682902, 36946650198, 0, 43774154870, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 45434877560,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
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

private def group15_seed39 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17920886329911, group15_pathWords39, 3, [0, 1, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group15_pathWords39.checked 17920886329911 = true from checked_of_cells (cells := group15_pathCells39) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells40 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, some w59, some w70, none, some w542, none, none,
  none, some w2, none, none, none, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w67, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w1665, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w2877, some w488, some w2804, some w1597, some w3154, some w1444, some w9295,
  some w1448, some w141, none, none, some w17, some w2879, some w1616, some w3271, some w1465, some w9294, none, some w142,
  none, none, none, none, some w280, none, none, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, none, some w2500, some w162, some w2507, none, none, none, none,
  none, some w3394, some w21, some w1691, some w160, some w1950, none, none, none, none, none, none,
  some w3835, some w18641, none, some w918, none, none, none, none, none, none, none, some w3667,
  some w35, some w3415, none, none, none, none, none, none, none, none, some w4169, some w1999,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w17528, none, some w3134, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w6428
]
private def group15_pathWords40 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 517983327265, 581519909665, 0,
  728120906785, 0, 0, 0, 298089816850, 0, 0, 0, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726958036600, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9823544625, 15728006177, 19737760545, 22708445985, 27792790305, 32367797025, 36394328865,
  40926139425, 45507564321, 0, 0, 15729124674, 19737760530, 22708445970, 27792790290, 32367797010,
  36394328850, 0, 45507564306, 0, 0, 0, 0, 23211885075, 0,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 0, 36899729700, 40926261540, 45489664292, 0, 0, 0, 0,
  0, 27792777525, 32373936709, 36899590725, 40926122565, 45489525317, 0, 0, 0,
  0, 0, 0, 32367579990, 36394111830, 0, 43774154870, 0, 0,
  0, 0, 0, 0, 0, 36844942695, 41390589287, 45434877287, 0,
  0, 0, 0, 0, 0, 0, 0, 39763269240, 45434877560,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2274644769, 0, 2843104033, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2839688824
]⟩

private def group15_seed40 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17920886330135, group15_pathWords40, 3, [0, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group15_pathWords40.checked 17920886330135 = true from checked_of_cells (cells := group15_pathCells40) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells41 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, none, some w70, none, some w11, none, none,
  some w26, some w2, some w136, none, none, some w69, none, some w50, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, some w833, some w9455,
  none, some w825, none, none, none, none, none, none, some w34, some w1058, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w1291, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w535, none, none, some w2883, none, none, some w3536,
  none, some w41, none, none, none, none, some w3825, none, none, some w3535, none, some w88,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1978, none, some w3172, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w114,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w9088, none, none,
  some w5206, none, none, some w1089, none, some w1181, none, none, none, none, some w8384, none,
  none, some w2587, none, some w2436, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1686, none, some w14757, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w10063
]
private def group15_pathWords41 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 0, 581519909665, 0,
  728121033265, 0, 0, 251665994770, 298089816850, 362514326290, 0, 0, 581519909650,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 517983048805, 582407558245, 0, 700638136165, 0, 0, 0, 0,
  0, 0, 517983048790, 582407558230, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 700637865880, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 0, 0, 22657213217, 0, 0, 36344275745,
  0, 45507564577, 0, 0, 0, 0, 22657213202, 0, 0,
  36344275730, 0, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 36400472389, 0, 43776575333, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 610769457, 0, 0, 1447666465, 0, 0,
  2306233377, 0, 2843104289, 0, 0, 0, 0, 1447666450, 0,
  0, 2306233362, 0, 2843104274, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309169477, 0, 2736035685, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2736866936
]⟩

private def group15_seed41 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17920886333983, group15_pathWords41, 2, [0, 1, 4, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group15_pathWords41.checked 17920886333983 = true from checked_of_cells (cells := group15_pathCells41) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells42 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, none, some w70, none, some w13, none, none,
  none, some w2, some w136, none, none, some w69, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w211, some w2695,
  none, some w178, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, none, none, some w1156, none, none, some w914,
  none, some w982, none, none, none, none, some w1174, none, none, some w988, none, some w1015,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w649, none, some w1168, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w37,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w9088, none, none,
  some w11075, none, none, some w250, none, some w10091, none, none, none, none, some w17320, none,
  none, some w1021, none, some w11221, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w631, none, some w5504, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2589
]
private def group15_pathWords42 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 0, 581519909665, 0,
  728121033505, 0, 0, 0, 298089816850, 362514326290, 0, 0, 581519909650,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 582407496805, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 0, 0, 23211885345, 0, 0, 36899734305,
  0, 45489668897, 0, 0, 0, 0, 23211885330, 0, 0,
  36899734290, 0, 45489668882, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 36400468549, 0, 43793352549, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 610769457, 0, 0, 1450787617, 0, 0,
  2271560481, 0, 2843099937, 0, 0, 0, 0, 1450787602, 0,
  0, 2271560466, 0, 2843099922, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309165637, 0, 2739504997, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2735883896
]⟩

private def group15_seed42 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17920886334007, group15_pathWords42, 2, [0, 1, 4, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group15_pathWords42.checked 17920886334007 = true from checked_of_cells (cells := group15_pathCells42) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells43 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, some w59, some w70, none, some w11, none, none,
  none, some w2, some w136, none, none, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w211, some w2695,
  none, some w18, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w1597, none, some w1444, some w9295,
  some w79, some w41, none, none, some w17, some w377, some w1616, none, some w1465, some w9294, none, none,
  none, none, none, none, some w280, none, none, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, none, none, none, some w165, none, none, none, none,
  none, some w638, some w21, some w1691, some w160, some w1950, none, none, none, none, none, none,
  some w321, some w4593, none, some w918, none, none, none, none, none, none, none, some w376,
  some w35, none, none, none, none, none, none, none, none, none, some w509, some w1999,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w23686, none, none, some w24322, none, some w1993, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2429, none, some w7829, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w6428
]
private def group15_pathWords43 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 517983327265, 581519909665, 0,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 0, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 582407496805, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 22708445985, 0, 32367797025, 36394328865,
  40926265905, 45507564577, 0, 0, 15729124674, 18630681362, 22708445970, 0, 32367797010,
  36394328850, 0, 0, 0, 0, 0, 0, 23211885075, 0,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 0, 0, 0, 45507555620, 0, 0, 0, 0,
  0, 27810533957, 32373936709, 36899590725, 40926122565, 45489525317, 0, 0, 0,
  0, 0, 0, 32373936710, 36400468550, 0, 43774154870, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 45434877560,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1419207457, 0, 0,
  2274648865, 0, 2839896865, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2271416901, 0, 2843095621, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2839688824
]⟩

private def group15_seed43 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17920886338071, group15_pathWords43, 3, [0, 4, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group15_pathWords43.checked 17920886338071 = true from checked_of_cells (cells := group15_pathCells43) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells44 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, none, some w70, none, some w11, none, none,
  none, some w2, some w136, none, none, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w211, some w2695,
  none, some w1913, none, none, none, none, none, none, some w5, some w173, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w12820, some w1790, some w320, some w1765,
  some w418, some w1772, none, none, some w17, some w377, some w12819, some w1762, some w328, some w1743, none, some w1748,
  none, none, none, none, some w280, none, none, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, none, none, none, none, none, none, none, none,
  none, some w638, some w21, some w649, some w4803, some w189, none, none, none, none, none, none,
  some w321, some w4593, some w181, some w1487, none, none, none, none, none, none, none, some w376,
  some w35, none, none, none, none, none, none, none, none, none, some w509, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w5482, none, none, some w24389, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w7796
]
private def group15_pathWords44 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 0, 581519909665, 0,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 0, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 582407496805, 0, 728117617765, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23162549025, 27189080865, 31764095777, 36848431905,
  41397146657, 45438366497, 0, 0, 15729124674, 18630681362, 23162549010, 27189080850, 31764095762,
  36848431890, 0, 45438366482, 0, 0, 0, 0, 23211885075, 0,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27810533957, 32373936709, 36400468549, 40922850405, 45507351109, 0, 0, 0,
  0, 0, 0, 32373936710, 36400468550, 40922850390, 45507351110, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1419277089, 0, 0,
  2303095585, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2306019909
]⟩

private def group15_seed44 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17920886465047, group15_pathWords44, 3, [0, 4, 7]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group15_pathWords44.checked 17920886465047 = true from checked_of_cells (cells := group15_pathCells44) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells45 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, some w84, none, some w70, none, some w11, none, none,
  some w26, some w2, some w285, some w83, none, some w69, none, some w50, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, none, some w694,
  none, some w825, none, none, none, none, none, none, some w34, some w1058, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w1291, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w535, none, none, some w2745, none, none, some w1366,
  none, some w41, none, none, none, none, some w2744, none, none, some w2501, none, some w88,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1978, none, some w3172, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w114,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1813, none, none,
  some w7773, none, none, some w4969, none, some w1181, none, none, none, none, some w17305, none,
  none, some w8411, none, some w2436, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1686, none, some w7815, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1141
]
private def group15_pathWords45 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 434991899425, 0, 581519909665, 0,
  728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 434991899410, 0, 581519909650,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 591147386725, 0, 700638136165, 0, 0, 0, 0,
  0, 0, 517983048790, 582407558230, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 700637865880, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 0, 0, 23207715617, 0, 0, 36899734065,
  0, 45507564577, 0, 0, 0, 0, 23207715602, 0, 0,
  36899733810, 0, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 36400472389, 0, 43776575333, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 611883569, 0, 0, 1417257761, 0, 0,
  2269750049, 0, 2843104289, 0, 0, 0, 0, 1417257746, 0,
  0, 2269750034, 0, 2843104274, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309169477, 0, 2736867173, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2736019064
]⟩

private def group15_seed45 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17920886587935, group15_pathWords45, 2, [0, 1, 4, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group15_pathWords45.checked 17920886587935 = true from checked_of_cells (cells := group15_pathCells45) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells46 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w84, none, some w70, none, some w13, none, none,
  none, some w2, none, some w83, none, some w69, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, some w127,
  none, some w178, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w1156, some w2442, some w320, some w914,
  some w80, some w982, none, none, some w17, some w377, some w1174, some w2494, some w328, some w988, some w85, some w1015,
  none, none, none, none, some w280, none, none, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, none, none, none, none, none, none, none, none,
  none, some w638, some w21, some w649, some w896, some w1168, none, none, none, none, none, none,
  some w693, some w23, none, some w918, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w11075, some w5210, none, some w250, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w5487, none, some w631, none, none, none, none,
  none, none, none, none, none, some w1140
]
private def group15_pathWords46 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 434991899425, 0, 581519909665, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 434991899410, 0, 581519909650,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23211885345, 27187061537, 31764095777, 36899734305,
  40926266145, 45489668897, 0, 0, 15729124674, 18630681362, 23211885330, 27187061522, 31764095762,
  36899734290, 40926266130, 45489668882, 0, 0, 0, 0, 23211885075, 0,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27810533957, 32373936709, 36400468549, 41390589797, 43793352549, 0, 0, 0,
  0, 0, 0, 32651682902, 36946650198, 0, 43774154870, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450787617, 1737048865, 0,
  2271560481, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1738158661, 0, 2309165637, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309170262
]⟩

private def group15_seed46 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17920886587959, group15_pathWords46, 3, [0, 4, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group15_pathWords46.checked 17920886587959 = true from checked_of_cells (cells := group15_pathCells46) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells47 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w84, none, some w70, none, some w11, none, none,
  none, some w2, none, some w83, none, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, some w127,
  none, some w178, none, none, none, none, none, none, some w5, some w173, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w2745, some w1790, some w320, some w1765,
  some w418, some w1772, none, none, some w17, some w377, some w2744, some w1762, some w328, some w1743, none, some w1748,
  none, none, none, none, some w280, none, none, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, none, none, none, none, none, none, none, none,
  none, some w638, some w21, some w649, some w896, some w189, none, none, none, none, none, none,
  some w693, some w2295, some w181, some w2350, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, some w1813, none, none,
  none, some w23827, none, some w4969, none, none, none, none, none, none, none, some w23826,
  none, some w8411, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1372
]
private def group15_pathWords47 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434991899425, 0, 581519909665, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 434991899410, 0, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23207715617, 27189080865, 31764095777, 36848431905,
  41397146657, 45438366497, 0, 0, 15729124674, 18630681362, 23207715602, 27189080850, 31764095762,
  36848431890, 0, 45438366482, 0, 0, 0, 0, 23211885075, 0,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27810533957, 32373936709, 36400468549, 41390589797, 45507351109, 0, 0, 0,
  0, 0, 0, 32651682902, 36896318550, 40922850390, 45486253142, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 611883569, 0, 0, 0, 1699312417, 0,
  2269750049, 0, 0, 0, 0, 0, 0, 0, 1699312402,
  0, 2269750034, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2268144726
]⟩

private def group15_seed47 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17920886718999, group15_pathWords47, 3, [0, 1, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group15_pathWords47.checked 17920886718999 = true from checked_of_cells (cells := group15_pathCells47) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells48 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w1606, none, some w70, none, some w13, none, none,
  none, some w2, none, none, none, some w69, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, none, none, none, none, none, none, none, none, some w4, none, none,
  none, some w178, none, none, none, none, none, none, some w5, some w173, none, some w2230,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w1156, some w7867, some w320, some w914,
  some w80, some w982, none, none, some w17, some w377, some w1174, some w7866, some w328, some w988, some w85, some w1015,
  none, none, none, none, some w280, some w2595, none, some w362, some w16, some w381, none, none,
  none, none, some w553, some w7868, none, none, none, none, none, none, none, none,
  none, some w638, some w21, some w649, none, some w1168, none, none, none, none, none, none,
  some w693, some w23, some w1250, some w4013, none, none, none, none, none, none, none, some w286,
  some w35, none, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w23838, none, some w250, none, some w8456, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1140, none, some w12670, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2018
]
private def group15_pathWords48 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 435815068705, 0, 581519909665, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 581519909650,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 700386477910, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23211885345, 27238417185, 31764095777, 36899734305,
  40926266145, 45489668897, 0, 0, 15729124674, 18630681362, 23211885330, 27238417170, 31764095762,
  36899734290, 40926266130, 45489668882, 0, 0, 0, 0, 23211885075, 27238416915,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27239526692, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27810533957, 32373936709, 36400468549, 0, 43793352549, 0, 0, 0,
  0, 0, 0, 32651682902, 36946650198, 41390589302, 43793352534, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1702445857, 0,
  2271560481, 0, 2843034401, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309170262, 0, 2739504982, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2735883640
]⟩

private def group15_seed48 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17920886850103, group15_pathWords48, 3, [0, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group15_pathWords48.checked 17920886850103 = true from checked_of_cells (cells := group15_pathCells48) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells49 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w84, none, some w70, none, some w11, none, none,
  none, some w2, none, some w83, none, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, none, none, none, none, none, none, none, none, some w4, none, some w127,
  none, some w178, none, none, none, none, none, none, some w5, some w173, none, some w2230,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w2745, some w2972, some w320, some w2810,
  some w79, some w41, none, none, some w17, some w377, some w2744, some w2971, some w328, some w2752, none, none,
  none, none, none, none, some w280, some w2595, none, some w362, some w16, some w381, none, none,
  none, none, some w553, some w7868, none, none, none, none, none, none, none, none,
  none, some w638, some w21, some w649, some w896, some w1168, none, none, none, none, none, none,
  some w693, some w23, some w5567, some w4013, none, none, none, none, none, none, none, some w286,
  some w35, none, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1917, none, some w4969, none, some w1181, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1140, none, some w8440, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2018
]
private def group15_pathWords49 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434991899425, 0, 581519909665, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 434991899410, 0, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 700386477910, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23207715617, 27737563937, 31764095777, 36327498529,
  40926265905, 45507564577, 0, 0, 15729124674, 18630681362, 23207715602, 27737563922, 31764095762,
  36327498514, 0, 0, 0, 0, 0, 0, 23211885075, 27238416915,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27239526692, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27810533957, 32373936709, 36400468549, 41390589797, 43793352549, 0, 0, 0,
  0, 0, 0, 32651682902, 36946650198, 41390589782, 43793352534, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1699324705, 0,
  2269750049, 0, 2843104289, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309170262, 0, 2735884118, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2735883640
]⟩

private def group15_seed49 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17920887112215, group15_pathWords49, 3, [0, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group15_pathWords49.checked 17920887112215 = true from checked_of_cells (cells := group15_pathCells49) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells50 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1027, none, none, some w70, some w38, some w616, none, none,
  none, some w2, none, none, none, some w69, none, some w615, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, none,
  none, some w1331, none, none, none, none, none, none, some w5, some w173, none, some w5633,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w5379, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w6435, some w6438, some w5237, some w14, some w26736, some w1995, some w1366,
  some w1980, some w283, none, none, some w17, some w5798, some w15, some w26735, some w2119, some w903, some w1997, some w3689,
  none, none, none, none, some w280, none, none, some w362, some w16, some w381, none, none,
  none, none, some w6899, some w22, none, none, none, none, none, none, none, none,
  none, some w6910, some w21, some w649, some w4170, some w6530, none, none, none, none, none, none,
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
  none, some w4553
]
private def group15_pathWords50 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371384292385, 0, 0, 581519909665, 662372242465,
  727013884705, 0, 0, 0, 298089816850, 0, 0, 0, 581519909650,
  0, 727013884690, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 726958049125, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 727865959510, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 727834698040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754351665, 15191135265, 18630673185, 23211909921, 27189019425, 31764087585, 36899734065,
  39819117345, 43896951841, 0, 0, 15729124674, 18630673170, 23211909906, 27189019410, 31764087570,
  36344994354, 39819117330, 45438367794, 0, 0, 0, 0, 23211885075, 0,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212863780,
  27793174820, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27808436805, 32373936709, 36400468549, 39763281765, 45491622469, 0, 0, 0,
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
  0, 2743559497
]⟩

private def group15_seed50 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17920894714391, group15_pathWords50, 3, [0, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group15_pathWords50.checked 17920894714391 = true from checked_of_cells (cells := group15_pathCells50) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells51 : List (Option (WordWitness 10)) := [
  none, some w2351, some w1, some w2086, some w13305, none, some w2038, some w70, none, some w11, none, none,
  some w26, some w2085, some w13304, none, some w2037, some w69, none, some w50, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w6978, none,
  none, none, none, none, none, none, none, none, none, some w6987, some w944, some w6996,
  none, some w825, none, none, none, none, none, none, some w34, some w1058, none, none,
  none, none, none, none, none, none, none, some w39, some w1102, some w7012, none, none,
  none, none, none, none, none, none, some w47, some w1291, none, none, none, none,
  none, none, none, none, none, some w6583, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w4142, some w12889, some w320, some w2892,
  some w79, some w41, none, none, some w1740, some w377, some w4141, some w12888, some w328, some w2975, some w124, some w88,
  none, none, none, none, some w12834, none, some w4156, some w362, some w16, some w381, none, none,
  none, none, some w1900, some w10160, some w1672, some w11402, none, none, none, none, none, none,
  none, some w2019, some w86, some w1978, none, some w3172, none, none, none, none, none, none,
  some w2121, some w90, none, some w1770, none, none, none, none, none, none, none, some w268,
  some w113, some w10323, none, none, none, none, none, none, none, none, some w1576, some w29204,
  none, none, none, none, none, none, none, none, none, some w1647, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w12563, none, some w2436, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w9156
]
private def group15_pathWords51 : PathTable 10 := ⟨#[
  0, 156070550065, 251665994785, 298105545505, 371642217025, 0, 517095400225, 581519909665, 0,
  728121033265, 0, 0, 251665994770, 298105545490, 371642216770, 0, 517095400210, 581519909650,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371642216980, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  448717332805, 509115310405, 577566351685, 0, 700638136165, 0, 0, 0, 0,
  0, 0, 517983048790, 582407558230, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662265157255, 700637866135, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 700637865880, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637866105,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23227638561, 28044833345, 31764095777, 36059063073,
  40926265905, 45507564577, 0, 0, 15728006162, 18630681362, 23227638546, 28044833090, 31764095762,
  36059063058, 40926265650, 45507564562, 0, 0, 0, 0, 23227613715, 0,
  32621543955, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212995092,
  28044833300, 31819706900, 36097896980, 0, 0, 0, 0, 0, 0,
  0, 27810537797, 32373940549, 36400472389, 0, 43776575333, 0, 0, 0,
  0, 0, 0, 32651744342, 36946711638, 0, 43789883510, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 43789883495, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572328, 43789883240,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866617, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2256118546, 0, 2843104274, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2736866664
]⟩

private def group15_seed51 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17920953434655, group15_pathWords51, 3, [1, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group15_pathWords51.checked 17920953434655 = true from checked_of_cells (cells := group15_pathCells51) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells52 : List (Option (WordWitness 10)) := [
  none, some w2351, some w1, some w2086, none, none, some w2038, some w70, none, some w11, none, none,
  none, some w2085, none, none, some w2037, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w2609, none,
  none, none, none, none, none, none, none, none, none, some w2610, some w198, some w2773,
  none, some w18, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, some w247, some w3324, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w2566, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w1597, none, some w1444, some w9295,
  some w79, some w41, none, none, some w17, some w377, some w1616, none, some w1465, some w9294, none, none,
  none, none, none, none, some w12834, none, some w4156, some w362, some w16, some w381, none, none,
  none, none, some w553, some w4999, some w484, some w6475, none, some w165, none, none, none, none,
  none, some w638, some w11394, some w1691, some w160, some w1950, none, none, none, none, none, none,
  some w693, some w23, none, some w918, none, none, none, none, none, none, none, some w115,
  some w35, some w5286, none, none, none, none, none, none, none, none, some w348, some w15377,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w6855, none, some w6426, none, none, none, none, none, none,
  none, none, none, some w14813
]
private def group15_pathWords52 : PathTable 10 := ⟨#[
  0, 156070550065, 251665994785, 298105545505, 0, 0, 517095400225, 581519909665, 0,
  728121033265, 0, 0, 0, 298105545490, 0, 0, 517095400210, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371642216740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  448717328965, 509115306565, 577566347845, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 700386207895, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 22708445985, 0, 32367797025, 36394328865,
  40926265905, 45507564577, 0, 0, 15729124674, 18630681362, 22708445970, 0, 32367797010,
  36394328850, 0, 0, 0, 0, 0, 0, 23227613715, 0,
  32621543955, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  28044833060, 31819706660, 36097896740, 0, 45507555620, 0, 0, 0, 0,
  0, 27810533957, 32621400645, 36899590725, 40926122565, 45489525317, 0, 0, 0,
  0, 0, 0, 32651682902, 36946650198, 0, 43774154870, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774154855, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774154600,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2302808935, 0, 2839679847,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2839679848
]⟩

private def group15_seed52 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17920953438743, group15_pathWords52, 3, [6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group15_pathWords52.checked 17920953438743 = true from checked_of_cells (cells := group15_pathCells52) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells53 : List (Option (WordWitness 10)) := [
  none, some w2351, some w1, some w2086, some w9417, none, some w2038, some w70, none, some w11, none, none,
  none, some w2085, some w9416, none, some w2037, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w2609, none,
  none, none, none, none, none, none, none, none, none, some w2610, some w198, some w2773,
  none, some w178, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, some w247, some w3324, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w2566, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w2883, none, some w320, some w2892,
  none, some w41, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w21, some w649, none, some w1168, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w376,
  none, some w5286, none, none, none, none, none, none, none, none, none, some w15377,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w5206, none, some w12535, some w14620, none, some w1181, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w6058, some w631, none, some w12661, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w4119, none, some w351, none, none, none, none, none, none,
  none, none, none, some w2245
]
private def group15_pathWords53 : PathTable 10 := ⟨#[
  0, 156070550065, 251665994785, 298105545505, 362530054945, 0, 517095400225, 581519909665, 0,
  728121033265, 0, 0, 0, 298105545490, 362530054930, 0, 517095400210, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371642216740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  448717328965, 509115306565, 577566347845, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 700386207895, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 22657213217, 0, 31764095777, 36059063073,
  0, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 32373936709, 36400468549, 0, 43793352549, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 0, 43774154855, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 43774154600,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1447666465, 0, 1984537377,
  2252972833, 0, 2843104289, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2040730181, 2309165637, 0, 2737084261, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309170279, 0, 2735883623,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2735883624
]⟩

private def group15_seed53 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17920953442839, group15_pathWords53, 2, [0, 4, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group15_pathWords53.checked 17920953442839 = true from checked_of_cells (cells := group15_pathCells53) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells54 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, none, some w70, none, some w11, none, none,
  none, some w2, some w136, none, none, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w135, none, none, none, none, none, some w4, some w211, some w2695,
  none, some w1680, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w1381, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w2883, none, some w320, some w3536,
  some w79, some w41, none, none, some w17, some w377, some w3825, none, some w328, some w3535, none, none,
  none, none, none, some w134, some w280, none, none, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, none, none, none, some w474, none, none, none, none,
  none, some w638, some w21, some w649, none, some w3069, none, none, none, none, none, none,
  some w321, some w4593, none, some w918, none, none, none, none, none, none, none, some w376,
  some w35, some w2346, none, none, none, none, none, none, none, none, some w509, some w13167,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w5206, none, none, some w1089, none, some w1181, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w631, none, some w14765, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2589
]
private def group15_pathWords54 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 0, 581519909665, 0,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 0, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 582407496805, 0, 700391650885, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700391380600, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 22657213217, 0, 31764095777, 36344275745,
  40926265905, 45507564577, 0, 0, 15729124674, 18630681362, 22657213202, 0, 31764095762,
  36344275730, 0, 0, 0, 0, 0, 18630611475, 23211885075, 0,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 0, 0, 0, 43798525524, 0, 0, 0, 0,
  0, 27810533957, 32373936709, 36400468549, 0, 43798525509, 0, 0, 0,
  0, 0, 0, 32373936710, 36400468550, 0, 43774154870, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 43774461287, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 43774461560,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1447666465, 0, 0,
  2306233377, 0, 2843104289, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309165637, 0, 2737403461, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2735883896
]⟩

private def group15_seed54 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17921423204887, group15_pathWords54, 3, [0, 4, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group15_pathWords54.checked 17921423204887 = true from checked_of_cells (cells := group15_pathCells54) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells55 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, none, some w70, none, some w11, none, none,
  none, some w2, none, none, none, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w135, none, none, none, none, none, some w4, none, none,
  none, some w178, none, none, none, none, none, none, some w5, some w173, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w1381, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w14, some w1790, some w320, some w1765,
  some w418, some w1772, none, none, some w17, some w377, some w15, some w1762, some w328, some w1743, none, some w1748,
  none, none, none, some w134, some w280, none, none, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, none, some w2294, none, some w2083, none, none, none, none,
  none, some w638, some w21, some w649, none, some w189, none, none, none, none, none, none,
  some w693, some w2295, some w181, some w2350, none, none, none, none, none, none, none, some w115,
  some w35, some w2346, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1089, none, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w6427
]
private def group15_pathWords55 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 0, 581519909665, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700391380600, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23211909921, 27189080865, 31764095777, 36848431905,
  41397146657, 45438366497, 0, 0, 15729124674, 18630681362, 23211909906, 27189080850, 31764095762,
  36848431890, 0, 45438366482, 0, 0, 0, 18630611475, 23211885075, 0,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 0, 36810487380, 0, 45400421972, 0, 0, 0, 0,
  0, 27810533957, 32373936709, 36400468549, 0, 45507351109, 0, 0, 0,
  0, 0, 0, 32651682902, 36896318550, 40922850390, 45486253142, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774461287, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2306233377, 0, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2839679864
]⟩

private def group15_seed55 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17921423327767, group15_pathWords55, 3, [0, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group15_pathWords55.checked 17921423327767 = true from checked_of_cells (cells := group15_pathCells55) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells56 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w84, none, some w70, none, some w11, none, none,
  none, some w2, none, some w83, none, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w135, none, none, none, none, none, some w4, none, some w127,
  none, some w178, none, none, none, none, none, none, some w5, some w173, none, some w1254,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w1381, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w2745, some w2442, some w320, some w1366,
  some w79, some w41, none, none, some w17, some w377, some w2744, some w2494, some w328, some w903, none, none,
  none, none, none, some w134, some w280, some w1311, none, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, none, none, none, some w474, none, none, none, none,
  none, some w638, some w21, some w649, some w896, some w2217, none, none, none, none, none, none,
  some w693, some w23, none, some w2082, none, none, none, none, none, none, none, some w115,
  some w35, some w2346, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1917, none, some w4969, none, some w1181, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1140, none, some w12664, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w11182
]
private def group15_pathWords56 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434991899425, 0, 581519909665, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 434991899410, 0, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 700391650390, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700391380600, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23207715617, 27187061537, 31764095777, 36899734065,
  40926265905, 45507564577, 0, 0, 15729124674, 18630681362, 23207715602, 27187061522, 31764095762,
  36344994354, 0, 0, 0, 0, 0, 18630611475, 23211885075, 27186991635,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 0, 0, 0, 43798525524, 0, 0, 0, 0,
  0, 27810533957, 32373936709, 36400468549, 41390589797, 43774478149, 0, 0, 0,
  0, 0, 0, 32651682902, 36946650198, 0, 43798525014, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774461287, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1699324705, 0,
  2269750049, 0, 2843104289, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309170262, 0, 2737402966, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2735903864
]⟩

private def group15_seed56 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17921423458839, group15_pathWords56, 3, [0, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group15_pathWords56.checked 17921423458839 = true from checked_of_cells (cells := group15_pathCells56) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells57 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, none, some w70, none, some w11, none, none,
  none, some w2, none, none, none, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, none, none, some w135, none, none, none, none, none, some w4, none, none,
  none, some w178, none, none, none, none, none, none, some w5, some w173, none, some w2230,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w1381, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w14, some w2972, some w320, some w2810,
  some w79, some w41, none, none, some w17, some w377, some w15, some w2971, some w328, some w2752, none, none,
  none, none, none, some w134, some w280, some w2595, none, some w362, some w16, some w381, none, none,
  none, none, some w553, some w7868, none, none, none, some w474, none, none, none, none,
  none, some w638, some w21, some w649, none, some w588, none, none, none, none, none, none,
  some w693, some w23, some w1250, some w2899, none, none, none, none, none, none, none, some w286,
  some w35, some w2346, none, none, none, none, none, none, none, none, some w355, some w11565,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w14530, some w6050, none, none, none, some w7818,
  none, none, none, none, none, some w5487, none, none, none, some w4550, none, none,
  none, none, none, none, none, none, none, some w11180
]
private def group15_pathWords57 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 0, 581519909665, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 700386477910, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700391380600, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23211909921, 27737563937, 31764095777, 36327498529,
  40926265905, 45507564577, 0, 0, 15729124674, 18630681362, 23211909906, 27737563922, 31764095762,
  36327498514, 0, 0, 0, 0, 0, 18630611475, 23211885075, 27238416915,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27239526692, 0, 0, 0, 43798525524, 0, 0, 0, 0,
  0, 27810533957, 32373936709, 36400468549, 0, 43774478181, 0, 0, 0,
  0, 0, 0, 32651682902, 36946650198, 41390589302, 43774478166, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 43774461287, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774461304,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1469722916, 1738158372, 0, 0, 0, 2737403476, 0, 0, 0,
  0, 0, 1738158661, 0, 0, 0, 2737407845, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2735903830
]⟩

private def group15_seed57 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17921423720983, group15_pathWords57, 3, [3, 4, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group15_pathWords57.checked 17921423720983 = true from checked_of_cells (cells := group15_pathCells57) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells58 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, some w70, none, some w464, none, none,
  some w26, some w2, none, none, none, some w69, none, some w50, none, none, none, none,
  none, none, none, some w279, none, some w56, none, none, none, none, some w27, none,
  none, none, none, some w135, none, none, none, none, none, some w31, none, none,
  none, some w825, none, none, none, none, none, none, some w34, some w1058, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w3384, some w691, some w369, some w14, none, some w320, some w2541,
  none, some w8608, none, none, some w1740, some w377, some w15, none, some w328, some w2501, some w124, some w88,
  none, none, none, some w134, some w3146, none, some w1166, some w1574, some w123, some w93, none, none,
  none, none, some w1900, some w82, none, none, none, some w474, none, none, none, none,
  none, some w2019, some w86, some w1978, none, some w588, none, none, none, none, none, none,
  some w2121, some w90, none, some w1770, none, none, none, none, none, none, none, some w904,
  some w113, some w838, none, none, none, none, none, none, none, none, some w1002, some w114,
  none, none, none, none, none, none, none, none, none, some w1647, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w12449, none, none, none,
  none, some w2587, none, some w2436, none, none, none, none, none, none, none, some w4316,
  none, some w4323, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1141
]
private def group15_pathWords58 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 581519909665, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 0, 0, 0, 581519909650,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 700638136165, 0, 0, 0, 0,
  0, 0, 517983048790, 582407558230, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9572934977, 13581641025, 18630681377, 23211909921, 0, 31764095777, 36344992305,
  0, 43798455617, 0, 0, 15728006162, 18630681362, 23211909906, 0, 31764095762,
  36899733810, 40926265650, 45507564562, 0, 0, 0, 18630611475, 23211884835, 0,
  31763540387, 36344992275, 40926265635, 45507564563, 0, 0, 0, 0, 23212995092,
  27793175060, 0, 0, 0, 43798525524, 0, 0, 0, 0,
  0, 27810537797, 32373940549, 36400472389, 0, 43774478181, 0, 0, 0,
  0, 0, 0, 32651744342, 36946711638, 0, 43789883510, 0, 0,
  0, 0, 0, 0, 0, 36812440935, 41391572327, 45402375527, 0,
  0, 0, 0, 0, 0, 0, 0, 39243241080, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866617, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 826632082, 0, 0, 0,
  0, 2306233362, 0, 2843104274, 0, 0, 0, 0, 0,
  0, 0, 2306233363, 0, 2843104275, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2736019064
]⟩

private def group15_seed58 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17921423196687, group15_pathWords58, 3, [1, 2, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group15_pathWords58.checked 17921423196687 = true from checked_of_cells (cells := group15_pathCells58) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells59 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, none, some w70, none, some w11, none, none,
  none, some w2, none, none, none, some w69, none, some w1103, none, none, none, none,
  none, none, none, some w874, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w461, none, none, none, none, none, some w4, none, none,
  none, some w178, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w794, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w14, none, some w320, some w1366,
  some w79, some w41, none, none, some w1268, some w377, some w15, none, some w328, some w5826, none, some w10321,
  none, none, none, some w678, some w280, none, some w2333, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, none, none, none, some w1746, none, none, none, none,
  none, some w638, some w21, some w649, none, some w1203, none, none, none, none, none, none,
  some w693, some w23, none, some w918, none, none, none, none, none, none, none, some w1467,
  some w35, some w1347, none, none, none, none, none, none, none, none, some w1505, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, some w12451, none,
  none, none, none, some w1089, none, some w1181, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1223,
  none, some w7830, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group15_pathWords59 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 0, 581519909665, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 581519909650,
  0, 700507972930, 0, 0, 0, 0, 0, 0, 0,
  581519415715, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 700643309140, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726170621560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23211909921, 0, 31764095777, 36899734065,
  40926265905, 45507564577, 0, 0, 13313205570, 18630681362, 23211909906, 0, 31764095762,
  36344992050, 0, 43781678402, 0, 0, 0, 18630611235, 23211885075, 0,
  31763601827, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 0, 0, 0, 43781748308, 0, 0, 0, 0,
  0, 27810533957, 32373936709, 36400468549, 0, 43790206821, 0, 0, 0,
  0, 0, 0, 32651682902, 36946650198, 0, 43774154870, 0, 0,
  0, 0, 0, 0, 0, 36795729255, 41390589287, 45385663847, 0,
  0, 0, 0, 0, 0, 0, 0, 38975854200, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 843409297, 0, 0, 0, 0,
  2306233377, 0, 2843104289, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2271560211, 0, 2843104291, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group15_seed59 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17921154761239, group15_pathWords59, 3, [0, 2, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group15_pathWords59.checked 17921154761239 = true from checked_of_cells (cells := group15_pathCells59) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells60 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, none, none, some w70, none, some w117, none, none,
  some w26, some w2, some w285, none, none, some w69, none, some w579, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, none, none,
  none, some w825, none, none, none, none, none, none, some w34, some w1058, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w1249, some w320, some w1323,
  some w79, some w41, none, none, some w613, some w121, some w15, some w1035, some w328, some w1333, some w124, some w88,
  none, none, none, none, some w280, none, none, some w362, some w16, some w381, none, none,
  none, none, some w656, some w82, none, none, none, none, none, none, none, none,
  none, some w773, some w86, some w1978, none, some w3172, none, none, none, none, none, none,
  some w832, some w10222, none, some w1770, none, none, none, none, none, none, none, some w870,
  some w113, some w795, none, none, none, none, none, none, none, none, some w972, some w114,
  none, none, none, none, none, none, none, none, none, some w1647, none, none,
  none, none, none, none, none, none, none, none, none, some w7757, none, none,
  none, none, none, none, none, some w1181, none, none, none, none, none, none,
  none, none, none, some w2436
]
private def group15_pathWords60 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 0, 0, 581519909665, 0,
  702637560865, 0, 0, 251665994770, 298089816850, 371390558530, 0, 0, 581519909650,
  0, 702637560850, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 700638136165, 0, 0, 0, 0,
  0, 0, 517983048790, 582407558230, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27793175105, 31764095777, 36344992545,
  40926265905, 45507564577, 0, 0, 15442793490, 18630611730, 23211909906, 27793174850, 31764095762,
  36344992530, 40926265650, 45507564562, 0, 0, 0, 0, 23211885075, 0,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23211880980,
  27793175060, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27792712005, 32373940549, 36400472389, 0, 43776575333, 0, 0, 0,
  0, 0, 0, 32366531670, 36393063510, 0, 43789883510, 0, 0,
  0, 0, 0, 0, 0, 36828169575, 41391572327, 45418104167, 0,
  0, 0, 0, 0, 0, 0, 0, 39494899320, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866617, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609646897, 0, 0, 0, 0, 0,
  0, 0, 2843104289, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2843104274
]⟩

private def group15_seed60 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17921960067615, group15_pathWords60, 3, [0, 1, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group15_pathWords60.checked 17921960067615 = true from checked_of_cells (cells := group15_pathCells60) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells61 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, none, none, some w70, none, some w13, none, none,
  none, some w2, none, none, none, some w69, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, none,
  none, some w178, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w1156, some w448, some w320, some w914,
  some w80, some w982, none, none, some w17, some w121, some w1174, none, some w328, some w988, some w85, some w1015,
  none, none, none, none, some w280, none, none, some w362, some w16, some w381, none, none,
  none, none, some w156, some w22, none, none, none, none, none, none, none, none,
  none, some w191, some w21, some w649, none, some w1168, none, none, none, none, none, none,
  some w222, some w3537, none, some w918, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, some w7757, none, none,
  none, none, none, some w250, none, some w1181, none, none, none, none, none, none,
  none, some w1021, none, some w12717, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group15_pathWords61 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 0, 0, 581519909665, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 581519909650,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211885345, 27793175585, 31764095777, 36899734305,
  40926266145, 45489668897, 0, 0, 15729124674, 18630611730, 23211885330, 0, 31764095762,
  36899734290, 40926266130, 45489668882, 0, 0, 0, 0, 23211885075, 0,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36400468549, 0, 43793352549, 0, 0, 0,
  0, 0, 0, 32366470230, 36393002070, 0, 43774154870, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609646897, 0, 0, 0, 0, 0,
  2271560481, 0, 2843104289, 0, 0, 0, 0, 0, 0,
  0, 2271560466, 0, 2843104306, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group15_seed61 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17921960067639, group15_pathWords61, 3, [0, 1, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group15_pathWords61.checked 17921960067639 = true from checked_of_cells (cells := group15_pathCells61) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells62 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, none, some w70, none, some w117, none, none,
  none, some w2, some w136, none, none, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w211, some w2695,
  none, some w178, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w1319, none, some w320, some w1323,
  some w79, some w41, none, none, some w17, some w121, some w1412, none, some w328, some w1333, none, some w456,
  none, none, none, none, some w280, none, none, some w362, some w16, some w381, none, none,
  none, none, some w156, some w22, none, none, none, none, none, none, none, none,
  none, some w191, some w21, some w649, none, some w1168, none, none, none, none, none, none,
  some w321, some w4593, none, some w918, none, none, none, none, none, none, none, some w376,
  some w35, some w187, none, none, none, none, none, none, none, none, some w509, some w1795,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w11063, none, none, some w17514, none, some w1181, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w17527, none, some w3264, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2589
]
private def group15_pathWords62 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 0, 581519909665, 0,
  702637560865, 0, 0, 0, 298089816850, 362514326290, 0, 0, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 582407496805, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 22657143585, 0, 31764095777, 36344992545,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 22657143570, 0, 31764095762,
  36344992530, 0, 43914847554, 0, 0, 0, 0, 23211885075, 0,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36400468549, 0, 43793352549, 0, 0, 0,
  0, 0, 0, 32373936710, 36400468550, 0, 43774154870, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 45417121400,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1416074017, 0, 0,
  2271515425, 0, 2843104289, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2274562629, 0, 2744677957, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2735883896
]⟩

private def group15_seed62 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17921960075799, group15_pathWords62, 3, [0, 4, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group15_pathWords62.checked 17921960075799 = true from checked_of_cells (cells := group15_pathCells62) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells63 : List (Option (WordWitness 10)) := [
  none, some w2351, some w1, some w2086, none, none, some w2038, some w70, none, some w117, none, none,
  none, some w2085, none, none, some w2037, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w2609, none,
  none, none, none, none, none, none, none, none, none, some w2610, some w198, some w2773,
  none, some w178, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, some w247, some w1594, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w2566, none, none, none, none, none, none,
  none, none, none, none, none, some w11242, some w150, some w11271, some w4142, none, some w9266, some w1323,
  some w79, some w41, none, none, some w17, some w11270, some w4141, none, some w9265, some w1333, none, some w456,
  none, none, none, none, some w12834, none, some w4156, some w362, some w16, some w381, none, none,
  none, none, some w12833, some w4999, some w484, some w6475, none, none, none, none, none, none,
  none, some w12887, some w1974, some w15159, none, some w1168, none, none, none, none, none, none,
  some w222, some w3537, none, some w918, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w348, some w1648,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2244, none, some w351, none, none, none, none, none, none,
  none, none, none, some w2245
]
private def group15_pathWords63 : PathTable 10 := ⟨#[
  0, 156070550065, 251665994785, 298105545505, 0, 0, 517095400225, 581519909665, 0,
  702637560865, 0, 0, 0, 298105545490, 0, 0, 517095400210, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371642216740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  448717328965, 509115306565, 577566347845, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 726673938055, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754409265, 15442793505, 18631594785, 23227638561, 0, 32318460705, 36344992545,
  40926265905, 45507564577, 0, 0, 15729124674, 18631594770, 23227638546, 0, 32318460690,
  36344992530, 0, 43914847554, 0, 0, 0, 0, 23227613715, 0,
  32621543955, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23227609380,
  28044833060, 31819706660, 36097896740, 0, 0, 0, 0, 0, 0,
  0, 28044366405, 31819240005, 36097430085, 0, 43793352549, 0, 0, 0,
  0, 0, 0, 32366470230, 36393002070, 0, 43774154870, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 45417121128,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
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

private def group15_seed63 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17922027176471, group15_pathWords63, 3, [6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group15_pathWords63.checked 17922027176471 = true from checked_of_cells (cells := group15_pathCells63) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

def batch63 : Array (CliqueBoxSeed 10 3 7 8 (by decide)) :=
  #[group15_seed0, group15_seed1, group15_seed2, group15_seed3, group15_seed4, group15_seed5, group15_seed6, group15_seed7, group15_seed8, group15_seed9, group15_seed10, group15_seed11, group15_seed12, group15_seed13, group15_seed14, group15_seed15, group15_seed16, group15_seed17, group15_seed18, group15_seed19, group15_seed20, group15_seed21, group15_seed22, group15_seed23, group15_seed24, group15_seed25, group15_seed26, group15_seed27, group15_seed28, group15_seed29, group15_seed30, group15_seed31, group15_seed32, group15_seed33, group15_seed34, group15_seed35, group15_seed36, group15_seed37, group15_seed38, group15_seed39, group15_seed40, group15_seed41, group15_seed42, group15_seed43, group15_seed44, group15_seed45, group15_seed46, group15_seed47, group15_seed48, group15_seed49, group15_seed50, group15_seed51, group15_seed52, group15_seed53, group15_seed54, group15_seed55, group15_seed56, group15_seed57, group15_seed58, group15_seed59, group15_seed60, group15_seed61, group15_seed62, group15_seed63]

end RamseyC11.CliqueProfiles.Ear3Length8
end

section
namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 8192
set_option maxHeartbeats 0

open ExactPathReplay TrianglePathBank

private def group16_pathCells0 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w100, none, some w1392, none, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w172, none, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w173, none, some w301,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w14, some w1025, some w3398, some w914,
  some w80, some w982, none, none, some w17, some w377, some w15, some w1043, none, some w988, some w85, some w1015,
  none, none, none, none, none, some w368, none, some w362, some w16, some w381, none, none,
  none, none, some w553, some w3272, some w622, some w2500, some w162, some w2507, none, none, none, none,
  none, some w638, some w21, some w649, none, none, none, none, none, none, none, none,
  some w693, some w23, none, some w1377, none, none, none, none, none, none, none, some w115,
  some w35, some w1161, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w12530, none, some w250, none, some w3134, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1140, none, some w12669, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group16_pathWords0 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 444690813985, 0, 581525189665, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 581525188900, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23211909921, 27792851745, 31769375777, 36899734305,
  40926266145, 45489668897, 0, 0, 15729124674, 18630681362, 23211909906, 27792851730, 0,
  36899734290, 40926266130, 45489668882, 0, 0, 0, 0, 0, 27792851475,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27792847140, 31769375012, 36899729700, 40926261540, 45489664292, 0, 0, 0, 0,
  0, 27810533957, 32373936709, 36400468549, 0, 0, 0, 0, 0,
  0, 0, 0, 32651682902, 36946650198, 0, 43793094774, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774138759, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737835297, 0,
  2271560481, 0, 2843104033, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309170262, 0, 2739247222, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group16_seed0 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17923033809719, group16_pathWords0, 3, [0, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group16_pathWords0.checked 17923033809719 = true from checked_of_cells (cells := group16_pathCells0) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells1 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, none, none, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  none, some w172, none, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w173, none, some w301,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w14, some w4336, some w281, some w350,
  some w79, some w141, none, none, some w17, some w377, some w15, some w373, none, some w360, none, some w142,
  none, none, none, some w522, none, some w368, none, some w362, some w16, some w381, none, none,
  none, none, some w553, some w3272, some w622, some w2500, some w162, some w2507, none, none, none, none,
  none, some w146, some w21, some w649, none, none, none, none, none, none, none, none,
  some w159, some w3666, none, some w3170, none, none, none, none, none, none, none, some w200,
  some w35, some w1161, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w17387, none, some w1476, none, some w8457,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2143, none, some w10065, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1581
]
private def group16_pathWords1 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 0, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 581525188900, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23211909921, 27810550817, 32373953569, 36345324321,
  40926265905, 45507564321, 0, 0, 15729124674, 18630681362, 23211909906, 27793175874, 0,
  36345324306, 0, 45507564306, 0, 0, 0, 17807411619, 0, 27792851475,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27792847140, 31769375012, 36899729700, 40926261540, 45489664292, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36400468549, 0, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36400468566, 0, 43774220406, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 43774138759, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737830692, 0, 2271555876, 0, 2843104036, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309165654, 0, 2737150070, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2735887992
]⟩

private def group16_seed1 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17923033809815, group16_pathWords1, 3, [3, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group16_pathWords1.checked 17923033809815 = true from checked_of_cells (cells := group16_pathCells1) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells2 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w797, none, some w1392, none, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w172, none, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w173, none, some w758,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w14, some w1025, some w3398, some w914,
  some w80, some w982, none, none, some w17, some w377, some w15, some w1043, none, some w988, some w85, some w1015,
  none, none, none, none, none, some w368, none, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, some w622, some w1284, some w343, some w8622, none, none, none, none,
  none, some w638, some w21, some w649, none, some w1100, none, none, none, none, none, none,
  some w693, some w23, some w1175, some w7990, none, none, none, none, none, none, none, some w115,
  some w35, some w1161, none, none, none, none, none, none, none, none, some w140, some w8621,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w12530, none, some w250, none, some w1181, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1140, none, some w2206, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w14821
]
private def group16_pathWords2 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 434926880545, 0, 581525189665, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 581525188900, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 728116573270, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23211909921, 27792851745, 31769375777, 36899734305,
  40926266145, 45489668897, 0, 0, 15729124674, 18630681362, 23211909906, 27792851730, 0,
  36899734290, 40926266130, 45489668882, 0, 0, 0, 0, 0, 27792851475,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 31769375012, 36345324324, 41390601812, 45456236852, 0, 0, 0, 0,
  0, 27810533957, 32373936709, 36400468549, 0, 45507285829, 0, 0, 0,
  0, 0, 0, 32651682902, 36946650198, 40921805910, 45485208662, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774138759, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 45453873784,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737835297, 0,
  2271560481, 0, 2843104289, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309170262, 0, 2844206166, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2840867448
]⟩

private def group16_seed2 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17923033874999, group16_pathWords2, 3, [0, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 43
  validPaths := (show group16_pathWords2.checked 17923033874999 = true from checked_of_cells (cells := group16_pathCells2) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells3 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, none, none, some w1392, none, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w172, none, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w173, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w14, some w1025, some w3398, some w914,
  some w80, some w982, none, none, some w17, some w377, some w15, some w1043, none, some w988, some w85, some w1015,
  none, none, none, none, none, some w368, none, some w362, some w16, some w381, none, none,
  none, none, some w553, some w3392, some w622, some w2812, none, some w2901, none, none, none, none,
  none, some w638, some w21, some w649, none, some w189, none, none, none, none, none, none,
  some w693, some w2295, some w181, some w2350, none, none, none, none, none, none, none, some w115,
  some w35, some w1161, none, none, none, none, none, none, none, none, some w140, some w2681,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w250, none, some w3266, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w7826
]
private def group16_pathWords3 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 0, 0, 581525189665, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 581525188900, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23211909921, 27792851745, 31769375777, 36899734305,
  40926266145, 45489668897, 0, 0, 15729124674, 18630681362, 23211909906, 27792851730, 0,
  36899734290, 40926266130, 45489668882, 0, 0, 0, 0, 0, 27792851475,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27271835940, 31769375012, 36866306340, 0, 45456240932, 0, 0, 0, 0,
  0, 27810533957, 32373936709, 36400468549, 0, 45507351109, 0, 0, 0,
  0, 0, 0, 32651682902, 36896318550, 40922850390, 45486253142, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774138759, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 45453808504,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2271560481, 0, 2841015073, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2840863608
]⟩

private def group16_seed3 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17923033940535, group16_pathWords3, 3, [0, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group16_pathWords3.checked 17923033940535 = true from checked_of_cells (cells := group16_pathCells3) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells4 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w182, none, some w107, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w172, none, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w173, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w14, some w6111, none, some w350,
  some w418, some w41, none, none, some w17, some w377, some w15, none, none, some w360, none, none,
  none, none, none, none, none, some w368, none, some w362, some w16, some w381, none, none,
  none, none, some w553, some w3392, some w622, some w2812, some w343, some w2901, none, none, none, none,
  none, some w638, some w21, some w649, none, some w189, none, none, none, none, none, none,
  some w693, some w2295, some w181, some w2350, none, none, none, none, none, none, none, some w115,
  some w35, some w1161, none, none, none, none, none, none, none, none, some w140, some w2681,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w6047, none, some w4543, none, some w3266, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1372, none, some w6083, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w7826
]
private def group16_pathWords4 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434906896945, 0, 591152960545, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 581525188900, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23211909921, 27710280737, 0, 36345324321,
  41397146657, 45507564577, 0, 0, 15729124674, 18630681362, 23211909906, 0, 0,
  36345324306, 0, 0, 0, 0, 0, 0, 0, 27792851475,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27271835940, 31769375012, 36866306340, 41390601812, 45456240932, 0, 0, 0, 0,
  0, 27810533957, 32373936709, 36400468549, 0, 45507351109, 0, 0, 0,
  0, 0, 0, 32651682902, 36896318550, 40922850390, 45486253142, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774138759, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 45453808504,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1704489761, 0,
  2304144161, 0, 2841015073, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2268144726, 0, 2842895446, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2840863608
]⟩

private def group16_seed4 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17923034006039, group16_pathWords4, 3, [0, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group16_pathWords4.checked 17923034006039 = true from checked_of_cells (cells := group16_pathCells4) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells5 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w1606, none, some w1392, none, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, some w172, none, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w173, none, some w301,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w14, some w1025, some w3398, some w914,
  some w80, some w982, none, none, some w17, some w377, some w15, some w1043, none, some w988, some w85, some w1015,
  none, none, none, none, none, some w368, none, some w362, some w16, some w381, none, none,
  none, none, some w553, some w3975, some w622, some w4591, none, none, none, none, none, none,
  none, some w638, some w21, some w649, none, none, none, none, none, none, none, none,
  some w693, some w23, some w1250, some w1377, none, none, none, none, none, none, none, some w286,
  some w35, some w1161, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w12530, none, some w250, none, some w8456, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1140, none, some w3960, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2018
]
private def group16_pathWords5 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 435815068705, 0, 581525189665, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 581525188900, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23211909921, 27792851745, 31769375777, 36899734305,
  40926266145, 45489668897, 0, 0, 15729124674, 18630681362, 23211909906, 27792851730, 0,
  36899734290, 40926266130, 45489668882, 0, 0, 0, 0, 0, 27792851475,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27742843172, 31769375012, 36332777764, 0, 0, 0, 0, 0, 0,
  0, 27810533957, 32373936709, 36400468549, 0, 0, 0, 0, 0,
  0, 0, 0, 32651682902, 36946650198, 41390589302, 43793094774, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 43774138759, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737835297, 0,
  2271560481, 0, 2843034401, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309170262, 0, 2735883638, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2735883640
]⟩

private def group16_seed5 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17923034333751, group16_pathWords5, 3, [0, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group16_pathWords5.checked 17923034333751 = true from checked_of_cells (cells := group16_pathCells5) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells6 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w2223, none, some w5896, some w38, some w6225, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w172, none, some w2056, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w173, none, some w5633,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w5379, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w6435, some w6438, some w5237, some w14, some w1233, some w5257, some w350,
  some w79, some w2302, none, none, some w17, some w5798, some w15, some w6457, none, some w360, some w267, some w2397,
  none, none, none, none, none, some w368, none, some w362, some w16, some w381, none, none,
  none, none, some w6899, some w26782, some w3532, some w1284, some w3285, some w4624, none, none, none, none,
  none, some w6910, some w21, some w649, none, some w6530, none, none, none, none, none, none,
  some w6925, some w23, some w6489, some w192, none, none, none, none, none, none, none, some w115,
  some w170, some w619, none, none, none, none, none, none, none, none, some w5563, some w6966,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1089, some w10026, some w1181, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w7273, some w7825, none, none, none, none, none, none, none, none,
  none, some w2382
]
private def group16_pathWords6 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444590543905, 0, 565483820065, 662372242465,
  702385902625, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 581525188900, 0, 727300190500, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 727865959510, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 727834698040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754351665, 15191135265, 18630673185, 23211909921, 27792851505, 32273683489, 36345324321,
  40926265905, 45456261921, 0, 0, 15729124674, 18630673170, 23211909906, 27786908994, 0,
  36345324306, 41398265154, 45456261906, 0, 0, 0, 0, 0, 27792851475,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212863780,
  27270852900, 31769243940, 36345324324, 40105423140, 45456261924, 0, 0, 0, 0,
  0, 27808436805, 32373936709, 36400468549, 0, 45491622469, 0, 0, 0,
  0, 0, 0, 32618128470, 36946650198, 40671192150, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 40639930680, 45489668664,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2306233377, 2506588961, 2843104289, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2539995704,
  2840863032, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737067641
]⟩

private def group16_seed6 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17923042198039, group16_pathWords6, 3, [0, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 37
  validPaths := (show group16_pathWords6.checked 17923042198039 = true from checked_of_cells (cells := group16_pathCells6) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells7 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, none, some w464, none, none,
  some w26, some w2, none, none, none, some w453, none, some w50, none, none, none, none,
  none, none, none, some w279, none, some w56, none, none, none, none, some w27, none,
  none, some w689, none, some w135, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w1058, none, some w1170,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w3384, some w691, some w369, some w14, none, none, some w350,
  none, some w8608, none, none, some w1740, some w377, some w15, some w1689, some w1312, some w360, some w124, some w88,
  none, none, none, some w134, none, some w1583, some w1166, some w2758, some w123, some w93, none, none,
  none, none, some w1900, some w82, some w1332, some w5827, none, some w474, none, none, none, none,
  none, some w2019, some w86, some w1978, none, some w588, none, none, none, none, none, none,
  some w2121, some w90, none, some w4380, none, none, none, none, none, none, none, some w904,
  some w113, some w838, none, none, none, none, none, none, none, none, some w1002, some w114,
  none, none, none, none, none, none, none, none, none, some w1647, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w6838, none, none,
  none, some w2587, none, some w2436, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w6060, none, some w7818,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1141
]
private def group16_pathWords7 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 0, 0, 0, 581519358610,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 581525189140, 0, 700391650900, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 582407558230, 0, 700637878390, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9572934977, 13581641025, 18630681377, 23211909921, 0, 0, 36345324321,
  0, 43798455617, 0, 0, 15728006162, 18630681362, 23211909906, 27792851250, 31763544722,
  36345324306, 40926265650, 45507564562, 0, 0, 0, 18630611475, 0, 27792851235,
  31763540387, 36899733795, 40926265635, 45507564563, 0, 0, 0, 0, 23212995092,
  27793175060, 31769375252, 36345291540, 0, 43798525524, 0, 0, 0, 0,
  0, 27810537797, 32373940549, 36400472389, 0, 43774478181, 0, 0, 0,
  0, 0, 0, 32651744342, 36946711638, 0, 43776317558, 0, 0,
  0, 0, 0, 0, 0, 36812440935, 41391572327, 45402375527, 0,
  0, 0, 0, 0, 0, 0, 0, 39243241080, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866617, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1164417586, 0, 0,
  0, 2306233362, 0, 2843104274, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2275029524, 0, 2737403476, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2736019064
]⟩

private def group16_seed7 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17923570680335, group16_pathWords7, 3, [1, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 41
  validPaths := (show group16_pathWords7.checked 17923570680335 = true from checked_of_cells (cells := group16_pathCells7) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells8 : List (Option (WordWitness 10)) := [
  none, some w2351, some w1, some w2086, none, none, none, none, none, some w117, none, none,
  none, some w2085, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w2609, none,
  some w3430, some w172, none, none, none, none, none, none, none, some w2610, some w198, some w2773,
  none, none, none, none, none, none, none, none, some w5, some w173, none, some w301,
  none, none, none, none, none, none, none, some w6, some w247, some w3728, none, none,
  none, none, none, none, none, none, some w8, some w19851, none, none, none, none,
  none, none, none, none, none, some w2566, none, none, none, none, none, none,
  none, none, none, none, none, some w11242, some w150, some w11271, some w4142, some w26958, some w5006, some w350,
  some w79, some w41, none, none, some w17, some w11270, some w4141, none, some w5545, some w360, none, some w456,
  none, none, none, none, none, some w26957, some w4156, some w362, some w16, some w381, none, none,
  none, none, some w12833, some w4999, some w15102, some w2336, none, none, none, none, none, none,
  none, some w12887, some w1974, some w15159, none, none, none, none, none, none, none, none,
  some w222, some w3537, none, some w1377, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w348, some w1648,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2244, none, some w351, none, none, none, none, none, none,
  none, none, none, some w2245
]
private def group16_pathWords8 : PathTable 10 := ⟨#[
  0, 156070550065, 251665994785, 298105545505, 0, 0, 0, 0, 0,
  702637560865, 0, 0, 0, 298105545490, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371642216740, 0,
  517100679460, 581525188900, 0, 0, 0, 0, 0, 0, 0,
  448717328965, 509115306565, 577566347845, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 700386220135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386219880, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754409265, 15442793505, 18631594785, 23227638561, 28044509745, 32318792481, 36345324321,
  40926265905, 45507564577, 0, 0, 15729124674, 18631594770, 23227638546, 0, 32318792466,
  36345324306, 0, 43914847554, 0, 0, 0, 0, 0, 28044509715,
  32621543955, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23227609380,
  28044833060, 32318763300, 36345295140, 0, 0, 0, 0, 0, 0,
  0, 28044366405, 31819240005, 36097430085, 0, 0, 0, 0, 0,
  0, 0, 0, 32366470230, 36393002070, 0, 43793094774, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 45417121128,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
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

private def group16_seed8 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17924174660119, group16_pathWords8, 3, [6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group16_pathWords8.checked 17924174660119 = true from checked_of_cells (cells := group16_pathCells8) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells9 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, none, none, some w70, none, some w13, none, none,
  none, some w2, none, none, none, some w69, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w172, none, none, none, none, none, none, none, some w4, none, none,
  none, some w178, none, none, none, none, none, none, some w5, some w173, none, some w301,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w2404, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w1156, some w1025, some w320, some w914,
  some w80, some w982, none, none, some w17, some w377, some w1174, some w1043, some w328, some w988, some w85, some w1015,
  none, none, none, none, some w280, some w368, none, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, some w622, some w1284, none, none, none, none, none, none,
  none, some w638, some w21, some w649, none, some w1168, none, none, none, none, none, none,
  some w693, some w23, none, some w918, none, none, none, none, none, none, none, some w115,
  some w35, some w5040, none, none, none, none, none, none, none, none, some w140, some w37,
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
private def group16_pathWords9 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 0, 0, 581519909665, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 581519909650,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 581525188900, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386465400, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23211885345, 27792851745, 31764095777, 36899734305,
  40926266145, 45489668897, 0, 0, 15729124674, 18630681362, 23211885330, 27792851730, 31764095762,
  36899734290, 40926266130, 45489668882, 0, 0, 0, 0, 23211885075, 27792851475,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 31769375012, 36345324324, 0, 0, 0, 0, 0, 0,
  0, 27810533957, 32373936709, 36400468549, 0, 43793352549, 0, 0, 0,
  0, 0, 0, 32651682902, 36946650198, 0, 43774154870, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774154087, 0,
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

private def group16_seed9 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17925181293111, group16_pathWords9, 3, [0, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group16_pathWords9.checked 17925181293111 = true from checked_of_cells (cells := group16_pathCells9) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells10 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, none, some w70, none, some w11, none, none,
  none, some w2, none, none, none, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w172, none, none, none, none, none, none, none, some w4, none, none,
  none, some w178, none, none, none, none, none, none, some w5, some w173, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w2404, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w14, some w1790, some w320, some w1765,
  some w418, some w1772, none, none, some w17, some w377, some w15, some w1762, some w328, some w1743, none, some w1748,
  none, none, none, none, some w280, some w368, none, some w362, some w16, some w381, none, none,
  none, none, some w553, some w3392, some w622, some w2812, none, some w2901, none, none, none, none,
  none, some w638, some w21, some w649, none, some w189, none, none, none, none, none, none,
  some w693, some w2295, some w181, some w2350, none, none, none, none, none, none, none, some w115,
  some w35, some w5040, none, none, none, none, none, none, none, none, some w140, some w2681,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, some w14450, none, some w12475,
  none, none, none, some w4543, none, none, none, none, none, some w14501, none, none,
  none, some w12580, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w2162
]
private def group16_pathWords10 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 0, 581519909665, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 581525188900, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386465400, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23211909921, 27189080865, 31764095777, 36848431905,
  41397146657, 45438366497, 0, 0, 15729124674, 18630681362, 23211909906, 27189080850, 31764095762,
  36848431890, 0, 45438366482, 0, 0, 0, 0, 23211885075, 27792851475,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27271835940, 31769375012, 36866306340, 0, 45456240932, 0, 0, 0, 0,
  0, 27810533957, 32373936709, 36400468549, 0, 45507351109, 0, 0, 0,
  0, 0, 0, 32651682902, 36896318550, 40922850390, 45486253142, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774154087, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 45453808504,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 613771057, 0, 1230402337, 0, 0, 0,
  2304144161, 0, 0, 0, 0, 0, 1230402322, 0, 0,
  0, 2304144146, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2275029284
]⟩

private def group16_seed10 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17925181424151, group16_pathWords10, 3, [0, 1, 3, 7]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group16_pathWords10.checked 17925181424151 = true from checked_of_cells (cells := group16_pathCells10) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells11 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, none, some w70, none, some w11, none, none,
  none, some w2, none, none, none, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, some w172, none, none, none, none, none, none, none, some w4, none, none,
  none, some w178, none, none, none, none, none, none, some w5, some w173, none, some w2230,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w2404, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w14, some w2972, some w320, some w2810,
  some w79, some w41, none, none, some w17, some w377, some w15, some w2971, some w328, some w2752, none, none,
  none, none, none, none, some w280, some w368, none, some w362, some w16, some w381, none, none,
  none, none, some w553, some w3975, some w622, some w4591, none, none, none, none, none, none,
  none, some w638, some w21, some w649, none, some w1168, none, none, none, none, none, none,
  some w693, some w23, some w1250, some w4013, none, none, none, none, none, none, none, some w286,
  some w35, some w5040, none, none, none, none, none, none, none, none, some w355, some w15376,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, some w12443, none, some w9096,
  none, none, none, some w24282, none, none, none, none, none, some w14491, none, none,
  none, some w24281, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w2162
]
private def group16_pathWords11 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 0, 581519909665, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 581525188900, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 700386477910, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386465400, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23211909921, 27737563937, 31764095777, 36327498529,
  40926265905, 45507564577, 0, 0, 15729124674, 18630681362, 23211909906, 27737563922, 31764095762,
  36327498514, 0, 0, 0, 0, 0, 0, 23211885075, 27792851475,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27742843172, 31769375012, 36332777764, 0, 0, 0, 0, 0, 0,
  0, 27810533957, 32373936709, 36400468549, 0, 43793352549, 0, 0, 0,
  0, 0, 0, 32651682902, 36946650198, 41390589302, 43793352534, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 43774154087, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774154104,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609720881, 0, 1165599521, 0, 0, 0,
  2270798625, 0, 0, 0, 0, 0, 1165599506, 0, 0,
  0, 2270798610, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2275029284
]⟩

private def group16_seed11 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17925181817367, group16_pathWords11, 3, [0, 1, 3, 7]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group16_pathWords11.checked 17925181817367 = true from checked_of_cells (cells := group16_pathCells11) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells12 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, none, some w70, none, some w117, none, none,
  none, some w2, none, none, none, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w172, none, none, none, none, none, none, none, some w4, none, none,
  none, some w178, none, none, none, none, none, none, some w5, some w173, none, some w301,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w1233, some w320, some w1323,
  some w79, some w41, none, none, some w17, some w121, some w15, none, some w328, some w1333, none, some w456,
  none, none, none, none, some w280, some w368, none, some w362, some w16, some w381, none, none,
  none, none, some w156, some w22, some w622, some w2336, none, none, none, none, none, none,
  none, some w191, some w21, some w649, none, some w1168, none, none, none, none, none, none,
  some w222, some w3537, none, some w918, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, some w7757, none, some w4747,
  none, none, none, some w5492, none, none, none, none, none, some w11055, none, none,
  none, some w8412, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w2162
]
private def group16_pathWords12 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 0, 581519909665, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 581525188900, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27792851505, 31764095777, 36344992545,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 0, 31764095762,
  36344992530, 0, 43914847554, 0, 0, 0, 0, 23211885075, 27792851475,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23211880740,
  27793174820, 31769375012, 36345295140, 0, 0, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36400468549, 0, 43793352549, 0, 0, 0,
  0, 0, 0, 32366470230, 36393002070, 0, 43774154870, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609646897, 0, 1164415777, 0, 0, 0,
  2271580961, 0, 0, 0, 0, 0, 1164415762, 0, 0,
  0, 2271580946, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2275029284
]⟩

private def group16_seed12 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17926255034903, group16_pathWords12, 3, [0, 1, 3, 7]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group16_pathWords12.checked 17926255034903 = true from checked_of_cells (cells := group16_pathCells12) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells13 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, none, none, none, none, some w11, none, none,
  some w26, some w2, some w285, none, none, none, none, some w50, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, none, some w846,
  none, none, none, none, none, none, none, none, some w34, some w1058, none, none,
  none, none, none, none, none, none, none, some w39, none, some w1017, none, none,
  none, none, none, none, none, none, some w47, some w8745, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w14, some w1249, some w1297, some w1366,
  some w79, some w41, none, none, some w1740, some w377, some w15, some w1035, some w1846, some w2501, some w124, some w88,
  none, none, none, none, none, none, some w297, some w362, some w16, some w381, none, none,
  none, none, some w1900, some w82, none, some w1272, none, none, none, none, none, none,
  none, some w2019, some w1402, some w1978, none, none, none, none, none, none, none, none,
  some w2121, some w90, none, none, none, none, none, none, none, none, none, some w268,
  some w113, some w3548, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w1647, none, none,
  none, none, none, none, none, none, none, none, none, some w2798, some w4531, none,
  none, none, none, none, none, some w1181, none, none, some w3805, none, none, none,
  none, none, none, some w2436, none, none, none, none, none, none, none, none,
  none, some w4321
]
private def group16_pathWords13 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 0, 0, 0, 0,
  728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 0, 0, 0,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 581592883525, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 582407558230, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700637866375, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 700637866360, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23211909921, 27793175105, 32369885745, 36899734065,
  40926265905, 45507564577, 0, 0, 15728006162, 18630681362, 23211909906, 27793174850, 32369885490,
  36899733810, 40926265650, 45507564562, 0, 0, 0, 0, 0, 0,
  32369885715, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212995092,
  27793175060, 0, 36349555220, 0, 0, 0, 0, 0, 0,
  0, 27810537797, 31837069637, 36400472389, 0, 0, 0, 0, 0,
  0, 0, 0, 32651744342, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 43776305543, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866617, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609655345, 982930465, 0, 0, 0, 0,
  0, 0, 2843104289, 0, 0, 982930450, 0, 0, 0,
  0, 0, 0, 2843104274, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2841985555
]⟩

private def group16_seed13 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17927328776735, group16_pathWords13, 3, [0, 1, 2, 9]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group16_pathWords13.checked 17927328776735 = true from checked_of_cells (cells := group16_pathCells13) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells14 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w100, none, some w990, none, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w67, none, none, none, none, none, some w4, none, some w68,
  none, none, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, some w2096, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w14, some w448, some w902, some w914,
  some w80, some w982, none, none, some w17, some w377, some w15, some w373, some w917, some w988, some w85, some w1015,
  none, none, none, none, none, none, some w297, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, some w1792, some w2500, some w162, some w2507, none, none, none, none,
  none, some w638, some w532, some w649, none, none, none, none, none, none, none, none,
  some w693, some w23, none, none, none, none, none, none, none, none, none, some w115,
  some w35, some w1747, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, some w2798, none, some w955,
  none, none, none, none, none, some w1537, none, none, none, some w2109, none, none,
  none, none, none, some w4322, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2590
]
private def group16_pathWords14 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 444690813985, 0, 581592896545, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386208120, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23211909921, 27793175585, 32369885985, 36899734305,
  40926266145, 45489668897, 0, 0, 15729124674, 18630681362, 23211909906, 27793175874, 32369885970,
  36899734290, 40926266130, 45489668882, 0, 0, 0, 0, 0, 0,
  32369885715, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 32369881380, 36899729700, 40926261540, 45489664292, 0, 0, 0, 0,
  0, 27810533957, 31837065797, 36400468549, 0, 0, 0, 0, 0,
  0, 0, 0, 32651682902, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43793082759, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609655345, 0, 1164550945, 0, 0, 0,
  0, 0, 2841985825, 0, 0, 0, 1164550930, 0, 0,
  0, 0, 0, 2841985810, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2841981220
]⟩

private def group16_seed14 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17927328777015, group16_pathWords14, 3, [0, 1, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group16_pathWords14.checked 17927328777015 = true from checked_of_cells (cells := group16_pathCells14) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells15 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, none, some w990, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  none, some w1039, none, some w67, none, none, none, none, none, some w4, none, some w68,
  none, none, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, some w2096, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w14, some w4336, some w4343, some w5269,
  some w79, some w141, none, none, some w17, some w377, some w15, some w373, none, some w2756, none, some w142,
  none, none, none, some w522, none, none, some w297, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, some w1792, some w2500, some w162, some w2507, none, none, none, none,
  none, some w146, some w532, some w1819, none, none, none, none, none, none, none, none,
  some w159, some w3666, none, none, none, none, none, none, none, none, none, some w200,
  some w35, some w3855, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w955,
  none, none, none, some w4315, none, some w3134, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1476, none, some w2590,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1581
]
private def group16_pathWords15 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 0, 581592896545, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 581592879700, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386208120, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23211909921, 27810550817, 31837082657, 36400485409,
  40926265905, 45507564321, 0, 0, 15729124674, 18630681362, 23211909906, 27793175874, 0,
  36349556034, 0, 45507564306, 0, 0, 0, 17807411619, 0, 0,
  32369885715, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 32369881380, 36899729700, 40926261540, 45489664292, 0, 0, 0, 0,
  0, 27793174821, 31837065797, 36349554981, 0, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36400468566, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 43774208391, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164550945, 0, 0, 0,
  2306233121, 0, 2843104033, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271555876, 0, 2841981220, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2735887992
]⟩

private def group16_seed15 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17927328777111, group16_pathWords15, 3, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group16_pathWords15.checked 17927328777111 = true from checked_of_cells (cells := group16_pathCells15) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells16 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w100, none, some w990, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, some w1510, none, some w67, none, none, none, none, none, some w4, none, some w68,
  none, none, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, some w2096, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w14, some w4336, some w4343, some w5269,
  some w79, some w141, none, none, some w17, some w377, some w15, some w373, none, some w2756, none, some w142,
  none, none, none, none, some w319, none, some w297, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, some w1792, some w2500, some w162, some w2507, none, none, none, none,
  none, some w638, some w532, some w649, none, some w919, none, none, none, none, none, none,
  some w1283, some w12998, none, none, none, none, none, none, none, none, none, some w1468,
  some w35, some w11581, none, none, none, none, none, none, none, none, some w1711, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w24178, some w1476, none, some w2590,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1230, none, some w351, none, none, none, none, none, none,
  none, none, none, some w12672
]
private def group16_pathWords16 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 444690813985, 0, 581592896545, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 582407497300, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386208120, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23211909921, 27810550817, 31837082657, 36400485409,
  40926265905, 45507564321, 0, 0, 15729124674, 18630681362, 23211909906, 27793175874, 0,
  36349556034, 0, 45507564306, 0, 0, 0, 0, 22588918179, 0,
  32369885715, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 32369881380, 36899729700, 40926261540, 45489664292, 0, 0, 0, 0,
  0, 27810533957, 31837065797, 36400468549, 0, 45507551541, 0, 0, 0,
  0, 0, 0, 32373953574, 36400485414, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946920039, 41390589287, 43843217799, 0,
  0, 0, 0, 0, 0, 0, 0, 41394906744, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2036674852, 2271555876, 0, 2841981220, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309165671, 0, 2735883623,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2740201080
]⟩

private def group16_seed16 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17927328779031, group16_pathWords16, 3, [3, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group16_pathWords16.checked 17927328779031 = true from checked_of_cells (cells := group16_pathCells16) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells17 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, none, some w59, some w1424, none, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, some w68,
  none, some w18, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, some w2096, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w14, some w448, some w902, some w914,
  some w80, some w982, none, none, some w17, some w377, some w15, none, some w917, some w988, some w85, some w1015,
  none, none, none, none, none, none, some w297, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, none, some w503, none, some w165, none, none, none, none,
  none, some w638, some w2078, some w1691, some w160, some w1950, none, none, none, none, none, none,
  some w693, some w23, none, none, none, none, none, none, none, none, none, some w115,
  some w35, some w1747, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w9129, some w250, none, some w1537, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w3958, none, some w351, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group16_pathWords17 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 0, 517983327265, 582407836705, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386208120, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23211909921, 27793175585, 32369885985, 36899734305,
  40926266145, 45489668897, 0, 0, 15729124674, 18630681362, 23211909906, 0, 32369885970,
  36899734290, 40926266130, 45489668882, 0, 0, 0, 0, 0, 0,
  32369885715, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 0, 36349554980, 0, 45507555620, 0, 0, 0, 0,
  0, 27810533957, 32369742405, 36899590725, 40926122565, 45489525317, 0, 0, 0,
  0, 0, 0, 32651682902, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43793082759, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2036679457,
  2271560481, 0, 2841985825, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309178727, 0, 2735883623,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group16_seed17 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17927328780855, group16_pathWords17, 3, [0, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group16_pathWords17.checked 17927328780855 = true from checked_of_cells (cells := group16_pathCells17) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells18 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w59, some w1424, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  none, some w1039, none, some w801, none, none, none, none, none, some w4, none, some w68,
  none, some w18, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, some w2096, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w14, none, some w2390, some w188,
  some w79, some w41, none, none, some w17, some w377, some w15, none, some w254, some w2757, none, none,
  none, none, none, some w522, none, none, some w297, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, some w1541, some w503, some w2214, some w165, none, none, none, none,
  none, some w146, some w2078, some w1819, some w160, some w897, none, none, none, none, none, none,
  some w159, some w3666, none, none, none, none, none, none, none, none, none, some w200,
  some w35, some w3855, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w955,
  none, none, none, some w1296, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w4752, none, some w4760,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1581
]
private def group16_pathWords18 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 517983327265, 582407836705, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 581592879700, 0, 728120889940, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386208120, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23211909921, 0, 32652022817, 36946990113,
  40926265905, 45507564577, 0, 0, 15729124674, 18630681362, 23211909906, 0, 32373957954,
  36400489794, 0, 0, 0, 0, 0, 17807411619, 0, 0,
  32369885715, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 32373957924, 36349554980, 40926122580, 45507555620, 0, 0, 0, 0,
  0, 27793174821, 32369742405, 36349554981, 40926122565, 45507555621, 0, 0, 0,
  0, 0, 0, 32373936726, 36400468566, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 43774208391, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164550945, 0, 0, 0,
  2271847201, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2306224420, 0, 2843095332, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2735887992
]⟩

private def group16_seed18 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17927328780951, group16_pathWords18, 3, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group16_pathWords18.checked 17927328780951 = true from checked_of_cells (cells := group16_pathCells18) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells19 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, some w59, some w990, none, some w542, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w67, none, none, none, none, none, some w4, none, some w68,
  none, some w18, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, some w2096, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w14, some w4336, some w15116, some w9307,
  some w1448, some w141, none, none, some w17, some w377, some w15, some w373, some w254, some w2756, none, some w142,
  none, none, none, none, none, none, some w297, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, some w1792, some w2500, some w162, some w2507, none, none, none, none,
  none, some w638, some w2078, some w1691, some w160, some w1950, none, none, none, none, none, none,
  some w693, some w23, none, none, none, none, none, none, none, none, none, some w115,
  some w35, some w1747, none, none, none, none, none, none, none, none, some w140, some w37,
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
private def group16_pathWords19 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 517983327265, 581592896545, 0,
  728120906785, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386208120, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23211909921, 27810550817, 32369759265, 36899607585,
  40926139425, 45507564321, 0, 0, 15729124674, 18630681362, 23211909906, 27793175874, 32373957954,
  36349556034, 0, 45507564306, 0, 0, 0, 0, 0, 0,
  32369885715, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 32369881380, 36899729700, 40926261540, 45489664292, 0, 0, 0, 0,
  0, 27810533957, 32369742405, 36899590725, 40926122565, 45489525317, 0, 0, 0,
  0, 0, 0, 32651682902, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43793082759, 0,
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

private def group16_seed19 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17927328781079, group16_pathWords19, 3, [0, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group16_pathWords19.checked 17927328781079 = true from checked_of_cells (cells := group16_pathCells19) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells20 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, some w59, some w1424, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, some w1510, none, none, none, none, none, none, none, some w4, none, some w68,
  none, some w18, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, some w2096, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w14, none, some w2390, some w188,
  some w79, some w41, none, none, some w17, some w377, some w15, none, some w254, some w2757, none, none,
  none, none, none, none, some w319, none, some w297, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, some w2675, some w503, none, some w165, none, none, none, none,
  none, some w638, some w2078, some w1691, some w160, some w1950, none, none, none, none, none, none,
  some w693, some w23, none, none, none, none, none, none, none, none, none, some w115,
  some w35, some w1747, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w955,
  none, none, some w2142, some w1296, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w8407, some w4752, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1230
]
private def group16_pathWords20 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 517983327265, 582407836705, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 582407497300, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386208120, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23211909921, 0, 32652022817, 36946990113,
  40926265905, 45507564577, 0, 0, 15729124674, 18630681362, 23211909906, 0, 32373957954,
  36400489794, 0, 0, 0, 0, 0, 0, 22588918179, 0,
  32369885715, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 32651683412, 36349554980, 0, 45507555620, 0, 0, 0, 0,
  0, 27810533957, 32369742405, 36899590725, 40926122565, 45489525317, 0, 0, 0,
  0, 0, 0, 32651682902, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43793082759, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164550945, 0, 0, 2023117857,
  2271847201, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2023108900, 2306224420, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309165671
]⟩

private def group16_seed20 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17927328782871, group16_pathWords20, 3, [0, 3, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group16_pathWords20.checked 17927328782871 = true from checked_of_cells (cells := group16_pathCells20) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells21 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, none, none, none, some w11, none, none,
  none, some w2, some w136, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, some w1510, none, none, none, none, none, none, none, some w4, some w1244, some w68,
  none, none, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, some w2096, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w2883, none, some w1297, some w1366,
  some w79, some w41, none, none, some w17, some w377, some w3825, none, none, none, none, none,
  none, none, none, none, some w319, none, some w297, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, some w2675, some w503, none, none, none, none, none, none,
  none, some w638, some w532, some w649, none, none, none, none, none, none, none, none,
  some w321, some w4593, none, none, none, none, none, none, none, none, none, some w376,
  some w35, some w4618, none, none, none, none, none, none, none, none, some w509, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w2586, none, some w2428, some w2162, none, none,
  none, none, none, none, none, none, some w6058, some w631, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1230
]
private def group16_pathWords21 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 0, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 582407497300, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987845, 581592879685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386208120, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 22657213217, 0, 32369885745, 36899734065,
  40926265905, 45507564577, 0, 0, 15729124674, 18630681362, 22657213202, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 22588918179, 0,
  32369885715, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 32651683412, 36349554980, 0, 0, 0, 0, 0, 0,
  0, 27810533957, 31837065797, 36400468549, 0, 0, 0, 0, 0,
  0, 0, 0, 32373936710, 36400468550, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 43774142855, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1452945700, 0, 1989816612, 2275029284, 0, 0, 0, 0, 0,
  0, 0, 0, 2040730181, 2309165637, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309165671
]⟩

private def group16_seed21 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17927328786967, group16_pathWords21, 3, [3, 4, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group16_pathWords21.checked 17927328786967 = true from checked_of_cells (cells := group16_pathCells21) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells22 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, some w59, some w1424, none, some w11, none, none,
  none, some w2, some w136, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w211, some w68,
  none, some w18, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, some w2096, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w2883, none, some w2390, some w188,
  none, some w41, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w2078, some w1691, none, some w1950, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w376,
  none, some w4618, none, none, none, none, none, none, none, none, none, some w37,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w3509, none, some w2142, some w1296, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w24177, some w2429, none, some w6429, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w4119, none, some w351, none, none, none, none, none, none,
  none, none, none, some w2589
]
private def group16_pathWords22 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 517983327265, 582407836705, 0,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 581592879685, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386208120, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 22657213217, 0, 32652022817, 36946990113,
  0, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 32369742405, 36899590725, 0, 45489525317, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 0, 43774142855, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1416209185, 0, 2023117857,
  2271847201, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2036535877, 2271416901, 0, 2841842245, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309170279, 0, 2735883623,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2735883896
]⟩

private def group16_seed22 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17927328789015, group16_pathWords22, 2, [0, 4, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group16_pathWords22.checked 17927328789015 = true from checked_of_cells (cells := group16_pathCells22) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells23 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, none, some w990, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w97, none, some w67, none, none, none, none, none, some w4, none, some w68,
  none, none, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, some w2096, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w14, some w4336, some w4343, some w5269,
  some w79, some w141, none, none, some w17, some w377, some w15, some w373, none, some w2756, none, some w142,
  none, none, none, some w2743, none, some w277, some w297, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, some w1792, some w2500, some w162, some w2507, none, none, none, none,
  none, some w638, some w532, some w649, none, some w5858, none, none, none, none, none, none,
  some w693, some w23, none, some w1195, none, none, none, none, none, none, none, some w115,
  some w35, some w1747, none, none, none, none, none, none, none, none, some w140, some w13229,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w955,
  none, none, none, some w4315, none, some w3134, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1476, none, some w2590,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w25616
]
private def group16_pathWords23 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 0, 581592896545, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386208120, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23211909921, 27810550817, 31837082657, 36400485409,
  40926265905, 45507564321, 0, 0, 15729124674, 18630681362, 23211909906, 27793175874, 0,
  36349556034, 0, 45507564306, 0, 0, 0, 18632700435, 0, 27181681059,
  32369885715, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 32369881380, 36899729700, 40926261540, 45489664292, 0, 0, 0, 0,
  0, 27810533957, 31837065797, 36400468549, 0, 43774347621, 0, 0, 0,
  0, 0, 0, 32651682902, 36946650198, 0, 45507285846, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43793082759, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 45471699576,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164550945, 0, 0, 0,
  2306233121, 0, 2843104033, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271555876, 0, 2841981220, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2841981560
]⟩

private def group16_seed23 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17927328842519, group16_pathWords23, 3, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 43
  validPaths := (show group16_pathWords23.checked 17927328842519 = true from checked_of_cells (cells := group16_pathCells23) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells24 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w182, none, some w2911, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, some w1510, none, some w2007, none, none, none, none, none, some w4, none, some w68,
  none, none, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, some w2096, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w14, some w4146, some w1297, some w1366,
  some w79, some w41, none, none, some w17, some w377, some w15, none, none, none, none, none,
  none, none, none, some w2743, some w319, some w277, some w297, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, some w2675, some w503, some w343, some w19067, none, none, none, none,
  none, some w638, some w532, some w649, none, some w5858, none, none, none, none, none, none,
  some w693, some w23, none, none, none, none, none, none, none, none, none, some w115,
  some w35, some w1747, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w955,
  none, none, none, some w1296, none, some w1181, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w2162, none, some w17954,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w6430
]
private def group16_pathWords24 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 434906896945, 0, 580430240305, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 582407497300, 0, 700389561940, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386208120, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23211909921, 27181685297, 32369885745, 36899734065,
  40926265905, 45507564577, 0, 0, 15729124674, 18630681362, 23211909906, 0, 0,
  0, 0, 0, 0, 0, 0, 18632700435, 22588918179, 27181681059,
  32369885715, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 32651683412, 36349554980, 41390601812, 43774350932, 0, 0, 0, 0,
  0, 27810533957, 31837065797, 36400468549, 0, 43774347621, 0, 0, 0,
  0, 0, 0, 32651682902, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43793082759, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164550945, 0, 0, 0,
  2271847201, 0, 2843104289, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2275029284, 0, 2844206676, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2841985656
]⟩

private def group16_seed24 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17927328844311, group16_pathWords24, 3, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group16_pathWords24.checked 17927328844311 = true from checked_of_cells (cells := group16_pathCells24) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells25 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w182, some w59, some w1424, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w97, none, some w790, none, none, none, none, none, some w4, none, some w68,
  none, some w18, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, some w2096, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w14, some w4146, some w2390, some w188,
  some w79, some w41, none, none, some w17, some w377, some w15, none, some w254, some w2757, none, none,
  none, none, none, some w2743, none, some w277, some w297, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, some w4580, some w503, some w1403, some w165, none, none, none, none,
  none, some w638, some w2078, some w1691, some w160, some w1950, none, none, none, none, none, none,
  some w693, some w23, none, none, none, none, none, none, none, none, none, some w1355,
  some w35, some w1747, none, none, none, none, none, none, none, none, some w1449, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w955,
  none, none, none, some w1296, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w4752, none, some w4760,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w17911
]
private def group16_pathWords25 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434906896945, 517983327265, 582407836705, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 0, 728116573780, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386208120, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23211909921, 27181685297, 32652022817, 36946990113,
  40926265905, 45507564577, 0, 0, 15729124674, 18630681362, 23211909906, 0, 32373957954,
  36400489794, 0, 0, 0, 0, 0, 18632700435, 0, 27181681059,
  32369885715, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 30622258772, 36349554980, 40921806420, 45507555620, 0, 0, 0, 0,
  0, 27810533957, 32369742405, 36899590725, 40926122565, 45489525317, 0, 0, 0,
  0, 0, 0, 32651682902, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946990119, 41390589287, 43793082759, 0,
  0, 0, 0, 0, 0, 0, 0, 41396028024, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164550945, 0, 0, 0,
  2271847201, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2306224420, 0, 2843095332, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2841842296
]⟩

private def group16_seed25 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17927328846359, group16_pathWords25, 3, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group16_pathWords25.checked 17927328846359 = true from checked_of_cells (cells := group16_pathCells25) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells26 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w646, some w5896, some w38, some w6225, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, some w68,
  none, some w194, none, none, none, none, none, none, some w5, some w173, none, some w5633,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w5379, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w25774, some w6438, some w26177, some w14, none, some w1297, some w2809,
  some w79, some w283, none, none, some w17, some w26176, some w15, none, some w4152, some w8528, some w267, some w9389,
  none, none, none, none, none, none, some w297, some w362, some w16, some w381, none, none,
  none, none, some w26501, some w22, none, some w503, none, some w2902, none, none, none, none,
  none, some w26980, some w2497, some w649, some w2503, some w6530, none, none, none, none, none, none,
  some w6925, some w23, some w6489, some w192, none, none, none, none, none, none, none, some w115,
  some w170, some w619, none, none, none, none, none, none, none, none, some w5563, some w2257,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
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
private def group16_pathWords26 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 516379005985, 565483820065, 662372242465,
  702385902625, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 727586116165, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 727865959510, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 727834698040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754474545, 15191135265, 18632639265, 23211909921, 0, 32369885745, 35342668833,
  40926265905, 43896951841, 0, 0, 15729124674, 18632639250, 23211909906, 0, 32273687874,
  35342738754, 41398265154, 43899118914, 0, 0, 0, 0, 0, 0,
  32369885715, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23244321060,
  27793174820, 0, 36349554980, 0, 45474132260, 0, 0, 0, 0,
  0, 28311753285, 31834968645, 36400468549, 40391348805, 45491622469, 0, 0, 0,
  0, 0, 0, 32618128470, 36946650198, 40671192150, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 40639930680, 45471768888,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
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

private def group16_seed26 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17927337165335, group16_pathWords26, 3, [0, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 39
  validPaths := (show group16_pathWords26.checked 17927337165335 = true from checked_of_cells (cells := group16_pathCells26) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells27 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, none, some w464, none, none,
  some w26, some w2, none, some w477, none, some w453, none, some w50, none, none, none, none,
  none, none, none, some w279, none, some w56, none, none, none, none, some w27, none,
  none, some w2183, none, some w397, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w1058, none, some w3886,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w3384, some w691, some w369, some w14, some w3153, none, some w1421,
  none, some w141, none, none, some w1740, some w377, some w15, some w18365, some w851, some w15195, some w124, some w142,
  none, none, none, some w134, none, some w3152, some w1166, some w2758, some w123, some w93, none, none,
  none, none, some w1900, some w82, some w3060, some w13024, some w684, some w11607, none, none, none, none,
  none, some w2019, some w86, some w1978, none, some w588, none, none, none, none, none, none,
  some w2121, some w90, none, some w29306, none, none, none, none, none, none, none, some w904,
  some w113, some w838, none, none, none, none, none, none, none, none, some w1002, some w1485,
  none, none, none, none, none, none, none, none, none, some w1647, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w312,
  none, some w14657, none, some w9182, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w24319, none, some w1738, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w5790
]
private def group16_pathWords27 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 0, 444690813970, 0, 581519358610,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 581518922260, 0, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 582407558230, 0, 701490174070, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9572934977, 13581641025, 18630681377, 23211909921, 27792651585, 0, 36344932641,
  0, 45507564321, 0, 0, 15728006162, 18630681362, 23211909906, 27810550802, 32373953554,
  36400485394, 40926265650, 45507564306, 0, 0, 0, 18630611475, 0, 27792643155,
  31763540387, 36899733795, 40926265635, 45507564563, 0, 0, 0, 0, 23212995092,
  27793175060, 31763108372, 36899729940, 40926261780, 45489664532, 0, 0, 0, 0,
  0, 27810537797, 32373940549, 36400472389, 0, 43774478181, 0, 0, 0,
  0, 0, 0, 32651744342, 36946711638, 0, 43843135862, 0, 0,
  0, 0, 0, 0, 0, 36812440935, 41391572327, 45402375527, 0,
  0, 0, 0, 0, 0, 0, 0, 39243241080, 45400413816,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866617, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1737073426,
  0, 2306233106, 0, 2843104018, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2274497366, 0, 2837648470, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2837665400
]⟩

private def group16_seed27 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17919275713295, group16_pathWords27, 3, [1, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 41
  validPaths := (show group16_pathWords27.checked 17919275713295 = true from checked_of_cells (cells := group16_pathCells27) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells28 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, none, some w990, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w67, none, none, none, none, none, some w4, none, some w68,
  none, none, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, some w2096, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w14, some w4336, some w4343, some w5269,
  some w79, some w141, none, none, some w17, some w377, some w15, some w373, none, some w2756, none, some w142,
  none, none, none, some w134, none, none, some w297, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, some w1792, some w2500, some w162, some w2507, none, none, none, none,
  none, some w638, some w532, some w649, none, some w588, none, none, none, none, none, none,
  some w693, some w23, none, some w3414, none, none, none, none, none, none, none, some w115,
  some w35, some w1747, none, none, none, none, none, none, none, none, some w140, some w1485,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w4315, none, some w3134, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w5790
]
private def group16_pathWords28 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 0, 581592896545, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386208120, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23211909921, 27810550817, 31837082657, 36400485409,
  40926265905, 45507564321, 0, 0, 15729124674, 18630681362, 23211909906, 27793175874, 0,
  36349556034, 0, 45507564306, 0, 0, 0, 18630611475, 0, 0,
  32369885715, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 32369881380, 36899729700, 40926261540, 45489664292, 0, 0, 0, 0,
  0, 27810533957, 31837065797, 36400468549, 0, 43774478181, 0, 0, 0,
  0, 0, 0, 32651682902, 36946650198, 0, 43843229814, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43793082759, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 45400413816,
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
  2837665400
]⟩

private def group16_seed28 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17927865647895, group16_pathWords28, 3, [0, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group16_pathWords28.checked 17927865647895 = true from checked_of_cells (cells := group16_pathCells28) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells29 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, none, some w148, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, some w1510, none, some w135, none, none, none, none, none, some w4, none, some w68,
  none, none, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, some w2096, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w14, none, some w1297, some w1366,
  some w79, some w41, none, none, some w17, some w377, some w15, none, none, none, none, none,
  none, none, none, some w134, some w319, none, some w297, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, some w2675, some w503, none, some w474, none, none, none, none,
  none, some w638, some w532, some w649, none, some w588, none, none, none, none, none, none,
  some w693, some w23, none, none, none, none, none, none, none, none, none, some w115,
  some w35, some w1747, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w955,
  some w2280, none, none, some w1296, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w2586, none, none, some w2162, none, none,
  none, none, none, none, none, none, none, some w631
]
private def group16_pathWords29 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 0, 581519448625, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 582407497300, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386208120, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23211909921, 0, 32369885745, 36899734065,
  40926265905, 45507564577, 0, 0, 15729124674, 18630681362, 23211909906, 0, 0,
  0, 0, 0, 0, 0, 0, 18630611475, 22588918179, 0,
  32369885715, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 32651683412, 36349554980, 0, 43798525524, 0, 0, 0, 0,
  0, 27810533957, 31837065797, 36400468549, 0, 43774478181, 0, 0, 0,
  0, 0, 0, 32651682902, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43793082759, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164550945, 1450812193, 0, 0,
  2271847201, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1452945700, 0, 0, 2275029284, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309165637
]⟩

private def group16_seed29 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17927865649687, group16_pathWords29, 3, [0, 3, 4, 7]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group16_pathWords29.checked 17927865649687 = true from checked_of_cells (cells := group16_pathCells29) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells30 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w59, some w1424, none, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, some w68,
  none, some w18, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, none, some w1313, some w11422,
  some w79, some w41, none, none, some w17, some w121, some w15, none, some w254, some w2757, none, some w456,
  none, none, none, none, none, none, some w297, some w362, some w16, some w381, none, none,
  none, none, some w156, some w22, none, some w503, none, some w165, none, none, none, none,
  none, some w191, some w2078, some w1691, some w160, some w1950, none, none, none, none, none, none,
  some w222, some w3537, none, none, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w24174, some w1296, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2244, none, some w351, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group16_pathWords30 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 517983327265, 582407836705, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 0, 32366810145, 36393341985,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 0, 32373957954,
  36400489794, 0, 43914847554, 0, 0, 0, 0, 0, 0,
  32369885715, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 36349554980, 0, 45507555620, 0, 0, 0, 0,
  0, 27792708165, 32369742405, 36899590725, 40926122565, 45489525317, 0, 0, 0,
  0, 0, 0, 32366470230, 36393002070, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2033603617,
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

private def group16_seed30 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17928402522647, group16_pathWords30, 3, [0, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group16_pathWords30.checked 17928402522647 = true from checked_of_cells (cells := group16_pathCells30) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells31 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, none, none, some w70, none, some w13, none, none,
  none, some w2, none, none, none, some w69, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, some w68,
  none, some w178, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, some w2096, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w1156, some w448, some w902, some w914,
  some w80, some w982, none, none, some w17, some w377, some w1174, none, some w917, some w988, some w85, some w1015,
  none, none, none, none, some w280, none, some w297, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, none, some w503, none, none, none, none, none, none,
  none, some w638, some w532, some w649, none, some w1168, none, none, none, none, none, none,
  some w693, some w23, none, some w918, none, none, none, none, none, none, none, some w115,
  some w35, some w1747, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w11075, none, none, some w250, none, some w1537, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w631, none, some w5504, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group16_pathWords31 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 0, 0, 581519909665, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 581519909650,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386208120, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23211885345, 27793175585, 32369885985, 36899734305,
  40926266145, 45489668897, 0, 0, 15729124674, 18630681362, 23211885330, 0, 32369885970,
  36899734290, 40926266130, 45489668882, 0, 0, 0, 0, 23211885075, 0,
  32369885715, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 0, 36349554980, 0, 0, 0, 0, 0, 0,
  0, 27810533957, 31837065797, 36400468549, 0, 43793352549, 0, 0, 0,
  0, 0, 0, 32651682902, 36946650198, 0, 43774154870, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43793082759, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450787617, 0, 0,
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

private def group16_seed31 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17929476260407, group16_pathWords31, 3, [0, 4, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group16_pathWords31.checked 17929476260407 = true from checked_of_cells (cells := group16_pathCells31) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells32 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w59, some w70, none, some w11, none, none,
  none, some w2, none, none, none, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, some w68,
  none, some w18, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, some w2096, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w1597, none, some w1444, some w9295,
  some w79, some w41, none, none, some w17, some w377, some w1616, none, some w1465, some w9294, none, none,
  none, none, none, none, some w280, none, some w297, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, none, some w503, none, some w165, none, none, none, none,
  none, some w638, some w2078, some w1691, some w160, some w1950, none, none, none, none, none, none,
  some w693, some w23, none, some w918, none, none, none, none, none, none, none, some w115,
  some w35, some w1747, none, none, none, none, none, none, none, none, some w140, some w1999,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w24175, some w3262, none, some w1993, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w6855, none, some w6426, none, none, none, none, none, none,
  none, none, none, some w6428
]
private def group16_pathWords32 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 517983327265, 581519909665, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386208120, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 22708445985, 0, 32367797025, 36394328865,
  40926265905, 45507564577, 0, 0, 15729124674, 18630681362, 22708445970, 0, 32367797010,
  36394328850, 0, 0, 0, 0, 0, 0, 23211885075, 0,
  32369885715, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 0, 36349554980, 0, 45507555620, 0, 0, 0, 0,
  0, 27810533957, 32369742405, 36899590725, 40926122565, 45489525317, 0, 0, 0,
  0, 0, 0, 32651682902, 36946650198, 0, 43774154870, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43793082759, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 45434877560,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2034590497,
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

private def group16_seed32 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17929476264471, group16_pathWords32, 3, [0, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group16_pathWords32.checked 17929476264471 = true from checked_of_cells (cells := group16_pathCells32) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells33 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, none, some w70, none, some w11, none, none,
  none, some w2, some w136, none, none, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w211, some w68,
  none, some w178, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, some w2096, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w2883, none, some w320, some w3536,
  some w79, some w41, none, none, some w17, some w377, some w3825, none, some w328, some w3535, none, none,
  none, none, none, none, some w280, none, some w297, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, none, some w503, none, none, none, none, none, none,
  none, some w638, some w532, some w649, none, some w1168, none, none, none, none, none, none,
  some w321, some w4593, none, some w918, none, none, none, none, none, none, none, some w376,
  some w35, some w4618, none, none, none, none, none, none, none, none, some w509, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w6058, some w631, none, some w12661, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w4119, none, some w351, none, none, none, none, none, none,
  none, none, none, some w2589
]
private def group16_pathWords33 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 0, 581519909665, 0,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 0, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 581592879685, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386208120, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 22657213217, 0, 31764095777, 36344275745,
  40926265905, 45507564577, 0, 0, 15729124674, 18630681362, 22657213202, 0, 31764095762,
  36344275730, 0, 0, 0, 0, 0, 0, 23211885075, 0,
  32369885715, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 0, 36349554980, 0, 0, 0, 0, 0, 0,
  0, 27810533957, 31837065797, 36400468549, 0, 43793352549, 0, 0, 0,
  0, 0, 0, 32373936710, 36400468550, 0, 43774154870, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 43774142855, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2040730181, 2309165637, 0, 2737084261, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309170279, 0, 2735883623,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2735883896
]⟩

private def group16_seed33 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17929476268567, group16_pathWords33, 3, [4, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group16_pathWords33.checked 17929476268567 = true from checked_of_cells (cells := group16_pathCells33) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells34 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, none, none, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  none, some w172, none, none, none, none, none, none, none, some w4, none, some w68,
  none, none, none, none, none, none, none, none, some w5, some w173, none, some w301,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, some w3571, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w14, some w1233, some w1297, some w350,
  some w79, some w41, none, none, some w17, some w377, some w15, none, none, some w360, none, none,
  none, none, none, some w522, none, some w368, some w297, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, some w622, some w503, none, none, none, none, none, none,
  none, some w146, some w532, some w1819, none, none, none, none, none, none, none, none,
  some w159, some w3666, none, some w3170, none, none, none, none, none, none, none, some w200,
  some w35, some w6168, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w2586, some w1684, none, some w2162, none, none,
  none, none, none, none, none, some w11094, none, some w12572, none, none, none, none,
  none, none, none, none, none, some w2143
]
private def group16_pathWords34 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 0, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 581525188900, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386219640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23211909921, 27792851505, 32369885745, 36345324321,
  40926265905, 45507564577, 0, 0, 15729124674, 18630681362, 23211909906, 0, 0,
  36345324306, 0, 0, 0, 0, 0, 17807411619, 0, 27792851475,
  32369885715, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 31769375012, 36349554980, 0, 0, 0, 0, 0, 0,
  0, 27793174821, 31837065797, 36349554981, 0, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36400468566, 0, 43774220406, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 43774138727, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1452945700, 1704603940, 0, 2275029284, 0, 0, 0, 0, 0,
  0, 0, 1738158373, 0, 2275029285, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309165654
]⟩

private def group16_seed34 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17931623744151, group16_pathWords34, 3, [3, 4, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group16_pathWords34.checked 17931623744151 = true from checked_of_cells (cells := group16_pathCells34) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells35 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, none, none, none, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w172, none, none, none, none, none, none, none, some w4, none, some w68,
  none, none, none, none, none, none, none, none, some w5, some w173, none, some w301,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w1233, some w1297, some w350,
  some w79, some w41, none, none, some w17, some w121, some w15, none, none, some w360, none, some w456,
  none, none, none, none, none, some w368, some w297, some w362, some w16, some w381, none, none,
  none, none, some w156, some w22, some w622, some w2336, none, none, none, none, none, none,
  none, some w191, some w532, some w2337, none, none, none, none, none, none, none, none,
  some w222, some w3537, none, some w1377, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w12558, some w1942, none, some w926, none, none, none, none,
  none, none, none, some w2244, none, some w351, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group16_pathWords35 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 0, 0, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 581525188900, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27792851505, 32369885745, 36345324321,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 0, 0,
  36345324306, 0, 43914847554, 0, 0, 0, 0, 0, 27792851475,
  32369885715, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23211880740,
  27793174820, 31769375012, 36345295140, 0, 0, 0, 0, 0, 0,
  0, 27792708165, 31837065797, 36349088325, 0, 0, 0, 0, 0,
  0, 0, 0, 32366470230, 36393002070, 0, 43793094774, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2033263702, 2301699158, 0, 2838570070, 0,
  0, 0, 0, 0, 0, 0, 2301773159, 0, 2735883623,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group16_seed35 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17932697485847, group16_pathWords35, 3, [5, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group16_pathWords35.checked 17932697485847 = true from checked_of_cells (cells := group16_pathCells35) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells36 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, none, some w70, none, some w11, none, none,
  none, some w2, none, none, none, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w172, none, none, none, none, none, none, none, some w4, none, some w68,
  none, some w178, none, none, none, none, none, none, some w5, some w173, none, some w301,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, some w2404, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w14, some w1233, some w320, some w350,
  some w79, some w41, none, none, some w17, some w377, some w15, none, some w328, some w360, none, none,
  none, none, none, none, some w280, some w368, some w297, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, some w622, some w503, none, none, none, none, none, none,
  none, some w638, some w532, some w649, none, some w1168, none, none, none, none, none, none,
  some w693, some w23, none, some w918, none, none, none, none, none, none, none, some w115,
  some w35, some w5040, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w14564, none, some w631, none, some w12661, none, none,
  none, none, none, none, none, some w1140, none, some w11177, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group16_pathWords36 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 0, 581519909665, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 581525188900, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386465400, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23211909921, 27792851505, 31764095777, 36345324321,
  40926265905, 45507564577, 0, 0, 15729124674, 18630681362, 23211909906, 0, 31764095762,
  36345324306, 0, 0, 0, 0, 0, 0, 23211885075, 27792851475,
  32369885715, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 31769375012, 36349554980, 0, 0, 0, 0, 0, 0,
  0, 27810533957, 31837065797, 36400468549, 0, 43793352549, 0, 0, 0,
  0, 0, 0, 32651682902, 36946650198, 0, 43774154870, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774154087, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1772294725, 0, 2309165637, 0, 2737084261, 0, 0,
  0, 0, 0, 0, 0, 2309170262, 0, 2735884630, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group16_seed36 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17933771227671, group16_pathWords36, 3, [4, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group16_pathWords36.checked 17933771227671 = true from checked_of_cells (cells := group16_pathCells36) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells37 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, some w2691, none, none, none, none, none,
  some w26, some w2, some w730, none, some w422, none, some w228, some w50, none, none, none, some w25,
  some w1589, none, some w2614, none, some w227, some w56, none, none, none, none, some w27, some w344,
  some w13349, none, some w10443, some w7026, none, none, none, none, none, some w31, some w11698, none,
  some w2700, some w374, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w436, none, some w15, none, none, none, some w124, some w88,
  none, none, none, none, some w111, none, none, none, some w123, some w93, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w11485, some w2766, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w2202, none, some w829, none,
  none, none, some w5784, some w806, none, none, none, none, some w2736, none, none, none,
  some w611, some w2166, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w11157, some w14857, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2486
]
private def group16_pathWords37 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 517982086465, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 361154255410, 0, 517983327250, 0,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 361154255395, 0, 517981947235,
  0, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 444690800980,
  517982086420, 0, 654818550100, 728120893780, 0, 0, 0, 0, 0,
  444690800965, 517982085445, 0, 654818550085, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 15729124626, 0, 23211909906, 0, 0,
  0, 40926265650, 45507564562, 0, 0, 0, 0, 23211909651, 0,
  0, 0, 40926265635, 45507564563, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 40926159381, 45507555861, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 983070226, 0, 1450744370, 0,
  0, 0, 2587251730, 2844222226, 0, 0, 0, 0, 1450744355,
  0, 0, 0, 2557891603, 2844222739, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2557882901, 2844222229, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736875401
]⟩

private def group16_seed37 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038997931599, group16_pathWords37, 2, [1, 2, 4, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 32
  validPaths := (show group16_pathWords37.checked 18038997931599 = true from checked_of_cells (cells := group16_pathCells37) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells38 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w4394, some w989, some w4199, none, some w110, some w13, none, none,
  none, some w2, some w4396, none, some w3562, none, none, some w12, none, none, none, some w25,
  none, none, some w3872, none, none, some w33009, none, none, none, none, some w77, some w109,
  some w31136, none, some w31928, some w1113, none, none, none, none, none, some w66, none, none,
  some w4652, some w3332, none, none, none, none, none, none, some w31142, none, none, none,
  none, none, none, none, none, none, none, some w31668, none, none, none, none,
  none, none, none, none, none, none, some w32139, none, none, none, none, none,
  none, none, none, none, none, some w32572, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w209, some w14, none, none, none,
  some w80, some w1037, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w264, none, none, none, some w1554, some w5599, none, none, none, none,
  none, none, none, none, some w18892, some w4387, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w9966,
  some w1786, none, none, none, some w10040, some w1119, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1724, none, none, none, some w24775, some w11239,
  none, none, none, none, none, none, none, none, some w17669, some w7839, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2486
]
private def group16_pathWords38 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 361627223905, 444690810145, 517982078305, 0, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 361760323090, 0, 517983196690, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 517981955395,
  0, 0, 728120763715, 0, 0, 0, 0, 371390554420, 444690797140,
  517982216500, 0, 654816027220, 728121024820, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 654815961925, 728120763205, 0, 0, 0, 0,
  0, 0, 517983195670, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591149736295, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662302758520, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 701239486345,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613537, 23211909921, 0, 0, 0,
  40926266145, 45507564081, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211909684,
  0, 0, 0, 40926257460, 45507547700, 0, 0, 0, 0,
  0, 0, 0, 0, 40926001701, 45507547941, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1135183713, 1450744353, 0, 0,
  0, 2557891121, 2844222753, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450744372, 0, 0, 0, 2586140980, 2844221748, 0, 0, 0,
  0, 0, 0, 0, 0, 2557874981, 2844221733, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736875401
]⟩

private def group16_seed38 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038997927591, group16_pathWords38, 2, [0, 3, 4, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group16_pathWords38.checked 18038997927591 = true from checked_of_cells (cells := group16_pathCells38) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells39 : List (Option (WordWitness 10)) := [
  none, some w11629, some w1, some w3, some w137, some w100, some w3873, none, some w15668, some w2624, none, none,
  none, some w2, some w136, none, none, none, none, some w2623, none, none, none, some w25,
  some w744, none, none, none, none, some w0, none, none, none, none, some w7, some w490,
  some w5071, none, none, some w67, none, none, none, none, none, some w4, some w211, none,
  none, some w3012, none, none, none, none, none, none, some w4852, none, none, none,
  none, none, none, none, none, none, none, some w5342, none, none, none, none,
  none, none, none, none, none, none, some w5351, none, none, none, none, none,
  none, none, none, none, none, some w5364, none, none, none, none, none, none,
  none, none, none, none, none, some w942, some w599, some w340, some w14, none, some w281, some w7379,
  some w5032, some w141, none, none, some w17, some w359, some w15, some w373, some w6922, none, some w4807, some w142,
  none, none, none, some w1463, some w111, some w2597, some w18498, none, some w16, some w445, none, none,
  none, none, some w73, some w22, some w1322, some w9308, some w162, some w365, none, none, none, none,
  none, some w752, some w21, some w871, some w5031, some w4388, none, none, none, none, none, none,
  some w321, some w7922, none, none, none, none, none, none, none, none, none, some w376,
  some w10283, none, none, none, none, none, none, none, none, none, some w509, some w8593,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w7771,
  some w1786, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w4308
]
private def group16_pathWords39 : PathTable 10 := ⟨#[
  0, 182946514225, 251665994785, 298089816865, 362514326305, 444690813985, 517983265825, 0, 654819277345,
  728120972065, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 728120972050, 0, 0, 0, 298089816595, 362514326035, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690731860,
  517981943140, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 0, 0, 728120959285, 0, 0, 0, 0,
  0, 0, 517981943110, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129695335, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982103160, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696109000585,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157361, 15729124385, 18916942625, 23211909921, 0, 32373953569, 36946928673,
  40926204705, 45507564321, 0, 0, 15729124674, 18916942610, 23211909906, 27793175874, 32373954114,
  0, 40926204690, 45507564306, 0, 0, 0, 18916942355, 23211909651, 27793171539,
  32373884499, 0, 40926265875, 45507559955, 0, 0, 0, 0, 23211909924,
  27793174820, 32373871444, 36945605988, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793170741, 32373936709, 36946650213, 40926191925, 45507559989, 0, 0, 0,
  0, 0, 0, 32373936710, 36945605958, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41373881447, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 43506812536,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1182308897, 1450744353, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450744356
]⟩

private def group16_seed39 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038997934871, group16_pathWords39, 3, [0, 3, 4]⟩
  ears := ⟨#[

]⟩
  edges := 39
  validPaths := (show group16_pathWords39.checked 18038997934871 = true from checked_of_cells (cells := group16_pathCells39) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells40 : List (Option (WordWitness 10)) := [
  none, some w24, some w4628, some w3, some w137, some w989, some w15607, none, some w110, some w13, none, none,
  none, some w2, some w136, none, none, none, none, some w12, none, none, none, some w25,
  some w744, none, none, none, none, some w4664, none, none, none, none, some w77, some w109,
  some w1699, none, none, some w1113, none, none, none, none, none, some w66, some w1405, none,
  none, some w15779, none, none, none, none, none, none, some w1454, none, none, none,
  none, none, none, none, none, none, none, some w1529, none, none, none, none,
  none, none, none, none, none, none, some w1512, none, none, none, none, none,
  none, none, none, none, none, some w1532, none, none, none, none, none, none,
  none, none, none, none, none, some w2071, some w213, some w340, some w14, none, some w1644, some w28098,
  some w80, some w1275, none, none, some w11257, some w359, some w15, some w1763, some w27396, none, some w85, some w1349,
  none, none, none, some w1463, some w111, some w3273, some w27389, none, some w7944, some w176, none, none,
  none, none, some w264, some w168, some w352, some w4599, some w1554, some w2175, none, none, none, none,
  none, some w146, some w169, some w4161, some w28600, some w30064, none, none, none, none, none, none,
  some w1847, some w2759, none, none, none, none, none, none, none, none, none, some w1979,
  some w2896, none, none, none, none, none, none, none, none, none, some w2171, some w3292,
  none, none, none, none, none, none, none, none, none, some w2396, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w7771,
  some w1786, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1724
]
private def group16_pathWords40 : PathTable 10 := ⟨#[
  0, 182946518065, 251665990945, 298089816865, 362514326305, 444690810145, 517983200545, 0, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 362514326035, 0, 0,
  0, 0, 728120971795, 0, 0, 0, 0, 371390554420, 444690797140,
  517982987620, 0, 0, 728121024820, 0, 0, 0, 0, 0,
  444690731845, 517981942885, 0, 0, 728120963365, 0, 0, 0, 0,
  0, 0, 517982987590, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146407015, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249490040, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700387190665,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157105, 15729124641, 18916942625, 23211909921, 0, 32373949729, 36946863393,
  40926266145, 45507560225, 0, 0, 15729124434, 18916942610, 23211909906, 27793175634, 32373950034,
  0, 40926266130, 45507560210, 0, 0, 0, 18916942355, 23211909651, 27793171779,
  32373888579, 0, 40926204435, 45507564051, 0, 0, 0, 0, 23211909684,
  27793170740, 32373936724, 36946650468, 40926257460, 45507564084, 0, 0, 0, 0,
  0, 27793174821, 32373871429, 36945605733, 40926196005, 45507560229, 0, 0, 0,
  0, 0, 0, 32373871430, 36946650438, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945605735, 41390593127, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373877880, 43774199416,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506755465, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1182308897, 1450744353, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450744372
]⟩

private def group16_seed40 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038997934759, group16_pathWords40, 3, [0, 3, 4]⟩
  ears := ⟨#[

]⟩
  edges := 39
  validPaths := (show group16_pathWords40.checked 18038997934759 = true from checked_of_cells (cells := group16_pathCells40) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells41 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, some w137, none, some w2691, none, none, none, none, none,
  some w26, some w2, some w136, none, some w422, none, some w228, some w50, none, none, none, some w25,
  some w744, none, some w2614, none, some w227, some w56, none, none, none, none, some w27, none,
  some w401, none, none, none, none, none, none, none, none, some w31, some w11698, none,
  some w2700, some w374, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1478, none, some w15, none, none, none, some w124, some w88,
  none, none, none, none, some w111, none, none, none, some w123, some w93, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w564, some w1274, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1624, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w2202, none, some w829, none,
  none, none, some w5784, some w806, none, none, none, none, some w2736, none, none, none,
  some w611, some w6087, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w5498, some w6434, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2486
]
private def group16_pathWords41 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 362514326305, 0, 517982086465, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 362514326290, 0, 517983327250, 0,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 362514326035, 0, 517981947235,
  0, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517983049300, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 517982085445, 0, 654818550085, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 15729124370, 0, 23211909906, 0, 0,
  0, 40926265650, 45507564562, 0, 0, 0, 0, 23211909651, 0,
  0, 0, 40926265635, 45507564563, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 40926126405, 45507555653, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789870985, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 983070226, 0, 1450744370, 0,
  0, 0, 2587251730, 2844222226, 0, 0, 0, 0, 1450744355,
  0, 0, 0, 2557891603, 2844222483, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2557882693, 2844221765, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736875401
]⟩

private def group16_seed41 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038997939727, group16_pathWords41, 2, [1, 2, 4, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group16_pathWords41.checked 18038997939727 = true from checked_of_cells (cells := group16_pathCells41) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells42 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w137, none, some w431, none, some w110, some w13, none, none,
  none, some w2, some w136, none, none, none, none, some w12, none, none, none, some w25,
  some w744, none, none, none, none, none, none, none, none, none, some w77, none,
  some w72, none, none, none, none, none, none, none, none, some w66, some w1244, none,
  none, some w154, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w2071, some w2439, some w340, some w14, none, some w18502, some w1286,
  some w80, some w1275, none, none, some w183, some w359, some w15, none, some w1387, none, some w85, some w1349,
  none, none, none, some w1463, some w111, none, some w2290, none, none, none, none, none,
  none, none, some w264, some w168, some w582, some w266, none, some w1196, none, none, none, none,
  none, some w308, some w169, some w2813, some w1182, some w2128, none, none, none, none, none, none,
  some w1847, some w174, none, none, none, none, none, none, none, none, none, some w1979,
  some w167, none, none, none, none, none, none, none, none, none, some w2171, some w161,
  none, none, none, none, none, none, none, none, none, some w2396, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w7771,
  some w1786, none, some w3130, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1724, none, some w1788, none, none, none,
  none, none, none, none, none, none, some w4542
]
private def group16_pathWords42 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 362514326305, 0, 517983196705, 0, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 362514326035, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  517982987860, 0, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 517982987845, 0, 0, 728120824645, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157105, 14067210785, 18916942625, 23211909921, 0, 32373949985, 36946859553,
  40926266145, 45507560225, 0, 0, 14049315234, 18916942610, 23211909906, 0, 32373949794,
  0, 40926266130, 45507560210, 0, 0, 0, 18916942355, 23211909651, 0,
  32373892419, 0, 0, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 32373941844, 36946650708, 0, 45507551540, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36946650693, 40926057285, 45507552069, 0, 0, 0,
  0, 0, 0, 32373871430, 36945605718, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945605735, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373877880, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506755465, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1182308897, 1450744353, 0, 1985231393,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450744372, 0, 2023366964, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2023367493
]⟩

private def group16_seed42 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038997936679, group16_pathWords42, 3, [0, 3, 4, 6]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group16_pathWords42.checked 18038997936679 = true from checked_of_cells (cells := group16_pathCells42) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells43 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, some w2691, none, none, none, none, none,
  some w26, some w2, some w4016, some w845, some w422, none, some w228, some w50, none, none, none, some w25,
  some w3077, some w1527, some w2614, none, some w227, some w56, none, none, none, none, some w27, some w344,
  some w13349, some w31613, some w10443, some w7026, none, none, none, none, none, some w31, none, some w11715,
  some w2700, some w374, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w11714, none, none, none, none,
  none, none, none, none, none, none, some w11745, none, none, none, none, none,
  none, none, none, none, none, some w11753, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w209, some w14, none, some w1503, some w4162,
  none, none, none, none, some w436, some w5797, some w15, some w5530, some w3836, some w607, some w124, some w88,
  none, none, none, some w12783, some w111, some w11314, some w18495, some w3994, some w123, some w93, none, none,
  none, none, some w563, some w82, some w10193, some w18716, some w4369, some w546, none, none, none, none,
  none, some w400, some w86, some w28038, some w11485, some w2766, none, none, none, none, none, none,
  some w479, some w90, none, none, none, none, none, none, none, none, none, some w9322,
  some w11506, none, none, none, none, none, none, none, none, none, some w10300, some w11554,
  none, none, none, none, none, none, none, none, none, some w6520, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w14477, none, some w1385, some w5771, none,
  none, none, none, none, none, none, none, some w5211, some w1685, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w11112
]
private def group16_pathWords43 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 517982086465, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 361102805410, 434890119730, 517983327250, 0,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 361090352995, 434890119715, 517981947235,
  0, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 444690800980,
  517982086420, 591131996500, 654818550100, 728120893780, 0, 0, 0, 0, 0,
  444690800965, 0, 591131996485, 654818550085, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591131989015, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662018802040, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696696182665,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630613537, 23211909921, 0, 32373957953, 36945749313,
  0, 0, 0, 0, 15729124626, 18546727474, 23211909906, 27136662066, 32373957906,
  36946990098, 40926265650, 45507564562, 0, 0, 0, 18546727459, 23211909651, 27136662051,
  32373871971, 36945610083, 40926265635, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 32373957908, 36945749268, 40926159380, 45507555860, 0, 0, 0, 0,
  0, 27793175061, 32373940549, 36945749781, 40926159381, 45507555861, 0, 0, 0,
  0, 0, 0, 32373940566, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946990103, 41376175127, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41396027768, 43543511416,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43861153673, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1098422819, 0,
  1737073171, 1985221283, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073172, 2023371284, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023366966
]⟩

private def group16_seed43 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038997963343, group16_pathWords43, 3, [2, 3, 5, 6]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group16_pathWords43.checked 18038997963343 = true from checked_of_cells (cells := group16_pathCells43) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells44 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w989, none, some w2697, some w110, some w13, none, none,
  none, some w2, none, some w1982, none, some w1880, none, some w12, none, none, none, some w25,
  none, none, none, some w2512, none, none, none, none, none, none, some w77, some w30535,
  none, some w31623, none, some w1113, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, some w31669, some w3567, some w2406,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w226, none, some w209, none, some w8485, none, none,
  none, some w1037, none, none, none, some w51, none, some w1763, none, none, none, some w204,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w168, none, none, none, some w2175, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w5597, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w12446, none, some w23511,
  none, some w149, none, none, none, some w1119, none, none, none, some w9092, none, some w312,
  none, none, none, some w6868, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1841, none, none, none, some w25017,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w10098
]
private def group16_pathWords44 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 444690810145, 0, 591131858545, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 434926880530, 0, 591149754130,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  591129961795, 0, 0, 0, 0, 0, 0, 371390554420, 434506330420,
  0, 591134093620, 0, 728121024820, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 591149736310, 654733620310, 728115590230, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 0, 18630613537, 0, 27149375601, 0, 0,
  0, 45507564081, 0, 0, 0, 18630613554, 0, 27793175634, 0,
  0, 0, 45507564594, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  27793170740, 0, 0, 0, 45507564084, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 45507228246, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 708073073, 0, 1134712433, 0, 1737073441, 0,
  0, 0, 2844222753, 0, 0, 0, 1135183634, 0, 1737073426,
  0, 0, 0, 2739234578, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073204, 0, 0, 0, 2723574068, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844201558
]⟩

private def group16_seed44 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038997959335, group16_pathWords44, 2, [0, 1, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group16_pathWords44.checked 18038997959335 = true from checked_of_cells (cells := group16_pathCells44) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells45 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w823, some w3182, some w431, some w2697, some w110, some w13, none, none,
  none, some w2, none, some w1982, none, some w1880, none, some w12, none, none, none, some w25,
  none, none, none, some w2512, none, some w13495, none, none, none, none, some w77, none,
  some w72, some w311, some w13405, some w2706, none, none, none, none, none, some w66, none, some w11716,
  none, some w154, none, none, none, none, none, none, some w74, none, some w3567, some w2406,
  none, none, none, none, none, none, none, some w9463, none, none, none, none,
  none, none, none, none, none, none, some w13430, none, none, none, none, none,
  none, none, none, none, none, some w13460, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1501, some w14, some w7320, none, some w1286,
  some w80, some w449, none, none, some w183, some w51, some w15, none, some w1387, none, some w85, some w204,
  none, none, none, some w158, some w111, none, some w2290, none, some w13098, none, none, none,
  none, none, some w264, some w168, some w582, some w11443, some w3409, some w1196, none, none, none, none,
  none, some w308, some w169, some w958, some w1182, some w3691, none, none, none, none, none, none,
  some w336, some w174, some w3164, some w3176, none, none, none, none, none, none, none, some w385,
  some w10294, none, none, none, none, none, none, none, none, none, some w455, some w13186,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w12464,
  none, none, none, none, some w5501, some w1815, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w3380, some w9189,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1231
]
private def group16_pathWords45 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 361760323105, 434918561905, 517983196705, 591131858545, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 434926880530, 0, 591149754130,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  591129961795, 0, 728115602755, 0, 0, 0, 0, 371390554420, 0,
  517982987860, 591147398740, 654734665300, 728115652180, 0, 0, 0, 0, 0,
  444690731845, 0, 591135183685, 0, 728120824645, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 654733620310, 728115590230, 0, 0, 0,
  0, 0, 0, 0, 591149752855, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662303023480, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 701243725705,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18162939425, 23211909921, 27182930033, 0, 36946859553,
  40926266145, 45507564593, 0, 0, 14049315234, 18630613554, 23211909906, 0, 32373949794,
  0, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 0,
  32373892419, 0, 40920835395, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 32373941844, 36945948980, 40920884820, 45507551540, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36946712421, 40926057285, 45507224389, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 40920822870, 45507228758, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41393938967, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43827732856,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1126865009, 0, 0, 0,
  0, 2587121185, 2844222001, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2557878580, 2844201524, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735892361
]⟩

private def group16_seed45 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038997961255, group16_pathWords45, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group16_pathWords45.checked 18038997961255 = true from checked_of_cells (cells := group16_pathCells45) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells46 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, some w137, none, some w2691, none, none, none, none, none,
  some w26, some w2, some w136, some w845, some w422, none, some w228, some w50, none, none, none, some w25,
  some w744, some w1527, some w2614, none, some w227, some w56, none, none, none, none, some w27, none,
  some w265, some w311, some w7004, some w3204, none, none, none, none, none, some w31, some w6555, some w11715,
  some w2700, some w374, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w11714, none, none, none, none,
  none, none, none, none, none, none, some w11745, none, none, none, none, none,
  none, none, none, none, none, some w11753, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w340, some w14, none, some w1503, some w4162,
  none, none, none, none, some w1478, some w359, some w15, some w11311, some w7358, some w607, some w124, some w88,
  none, none, none, some w1463, some w111, some w14993, some w18493, some w3994, some w123, some w93, none, none,
  none, none, some w563, some w82, some w1374, some w13029, some w4369, some w546, none, none, none, none,
  none, some w675, some w86, some w4354, some w564, some w1274, none, none, none, none, none, none,
  some w1420, some w90, none, none, none, none, none, none, none, none, none, some w9322,
  some w11506, none, none, none, none, none, none, none, none, none, some w10300, some w11554,
  none, none, none, none, none, none, none, none, none, some w6520, none, none,
  none, none, none, none, none, none, none, none, none, none, some w9958, none,
  some w1786, none, some w17474, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w2736, none, some w5771, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w8401
]
private def group16_pathWords46 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 362514326305, 0, 517982086465, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 362514326290, 434890119730, 517983327250, 0,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 362514326035, 434890119715, 517981947235,
  0, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517981943380, 591147398740, 654733620820, 728115590740, 0, 0, 0, 0, 0,
  444690800965, 517981943365, 591131996485, 654818550085, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591131989015, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662018802040, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696696182665,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18916942625, 23211909921, 0, 32373957953, 36945749313,
  0, 0, 0, 0, 15729124370, 18916942610, 23211909906, 26868226610, 32373957650,
  36946990098, 40926265650, 45507564562, 0, 0, 0, 18916942355, 23211909651, 26868226595,
  32373871715, 36945610083, 40926265635, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 32373880404, 36945749780, 40926159380, 45507555860, 0, 0, 0, 0,
  0, 27793170757, 32373940549, 36343259461, 40926126405, 45507555653, 0, 0, 0,
  0, 0, 0, 32373940550, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946990103, 41376175127, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41396027768, 43543511416,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43861153673, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 913873441, 0, 1450744353, 0, 2023372353,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1450744355,
  0, 1985221283, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 1983521093
]⟩

private def group16_seed46 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038997971471, group16_pathWords46, 3, [0, 2, 4, 6]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group16_pathWords46.checked 18038997971471 = true from checked_of_cells (cells := group16_pathCells46) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells47 : List (Option (WordWitness 10)) := [
  none, some w24, some w1, some w3, some w78, some w989, none, some w107, some w110, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  none, some w426, none, some w1113, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w209, some w14, some w448, some w1644, some w1586,
  some w80, some w41, none, none, some w17, some w51, some w15, some w1763, none, some w246, some w85, some w204,
  none, none, none, some w158, some w111, some w3273, none, some w2149, some w16, some w176, none, none,
  none, none, some w73, some w22, some w352, some w1388, some w1554, some w2175, none, none, none, none,
  none, some w146, some w21, some w1218, none, some w189, none, none, none, none, none, none,
  some w159, some w23, some w181, some w1003, none, none, none, none, none, none, none, some w200,
  some w35, none, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2140,
  none, some w149, none, none, none, some w2532, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472, none, none, none, some w642,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2144
]
private def group16_pathWords47 : PathTable 10 := ⟨#[
  0, 182946518065, 251665994785, 298089816865, 371390559265, 444690810145, 0, 591152960545, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 591129704020, 0, 728121024820, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630613537, 23211909921, 27793175585, 32373949729, 36947060001,
  40926266145, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27793175634, 0,
  36947060034, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 27793171779,
  0, 36945811059, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32373936724, 36947060004, 40926257460, 45507564084, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36945606501, 0, 45507351109, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 40922850390, 45507351126, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164392993, 0, 1737073441, 0,
  0, 0, 2844210209, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073444, 0, 0, 0, 2844209444, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844209750
]⟩

private def group16_seed47 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038998057655, group16_pathWords47, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 45
  validPaths := (show group16_pathWords47.checked 18038998057655 = true from checked_of_cells (cells := group16_pathCells47) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells48 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, some w529, none, none, none, none, none, none,
  some w26, some w2, none, some w600, none, none, some w228, some w50, none, none, none, some w25,
  none, some w8021, none, none, some w227, some w56, none, none, none, none, some w27, some w6985,
  none, none, some w8721, some w580, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w209, some w14, some w15046, some w1572, none,
  some w8577, some w1037, none, none, some w436, some w51, some w15, some w3274, some w1270, some w913, some w124, some w88,
  none, none, none, some w158, some w111, some w26898, some w8518, some w881, some w123, some w176, none, none,
  none, none, some w563, some w82, some w7356, some w9290, some w1116, some w920, none, none, none, none,
  none, some w400, some w86, none, none, none, none, none, none, none, none, none,
  some w479, some w90, none, none, none, none, none, none, none, none, none, some w662,
  some w113, none, none, none, none, none, none, none, none, none, some w711, some w114,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w4114, none, none, none,
  none, none, some w398, some w1641, none, none, none, none, none, none, none, none,
  some w6410, some w2166, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w7812
]
private def group16_pathWords48 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 444690801985, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 444690797650, 0, 0,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 0, 444690748435, 0,
  0, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 444690801940,
  0, 0, 654820156180, 728121025300, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630613537, 23211909921, 27793171777, 32373941569, 0,
  40926259761, 45507564081, 0, 0, 15729124626, 18630613554, 23211909906, 27793174866, 32373937234,
  36344959906, 40926265650, 45507564562, 0, 0, 0, 18630613539, 23211909651, 27793171731,
  32373888019, 36344959651, 40926265635, 45507564051, 0, 0, 0, 0, 23211909652,
  27793175060, 32373941524, 36344865556, 40926257940, 45507564052, 0, 0, 0, 0,
  0, 27793175061, 32373940549, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373940566, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 983070290, 0, 0, 0,
  0, 0, 2557891602, 2844222738, 0, 0, 0, 0, 0,
  0, 0, 0, 2557891091, 2844222739, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2719311753
]⟩

private def group16_seed48 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038997926607, group16_pathWords48, 3, [1, 2, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group16_pathWords48.checked 18038997926607 = true from checked_of_cells (cells := group16_pathCells48) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells49 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w4835, some w9420, some w994, none, some w13382, none, some w13, none, none,
  none, none, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, some w0, none, none, none, none, some w77, some w490,
  none, some w426, none, some w67, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, none, none, some w91,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w942, some w1090, some w5236, some w5523, some w5248, some w27385, none,
  some w80, some w141, none, none, some w183, some w11263, none, some w1725, none, none, some w85, some w142,
  none, none, none, some w158, some w111, some w2597, none, some w2149, some w16, some w92, none, none,
  none, none, some w264, some w26664, some w1322, some w1522, some w162, some w365, none, none, none, none,
  none, some w752, some w169, some w1218, none, some w189, none, none, none, none, none, none,
  some w862, some w174, some w181, some w523, none, none, none, none, none, none, none, some w1053,
  some w167, none, none, none, none, none, none, none, none, none, some w1129, some w161,
  none, none, none, none, none, none, none, none, none, some w1202, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w12465,
  none, some w6049, none, none, none, some w2532, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1841, none, none, none, some w642,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w8462
]
private def group16_pathWords49 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 289213553185, 371390555185, 434923674145, 0, 591132976945, 0,
  728121033505, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390554420, 444690731860,
  0, 591129704020, 0, 728121028900, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157361, 14335646241, 18580281889, 22606813729, 27170216481, 32373884209, 0,
  40926266145, 45507564321, 0, 0, 14049315234, 18075847074, 0, 27182729634, 0,
  0, 40926266130, 45507564306, 0, 0, 0, 18630613539, 23211909651, 27793171539,
  0, 36945811059, 40926265875, 45507564579, 0, 0, 0, 0, 23211909684,
  27170216484, 32373871444, 36945753684, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793170741, 32373871429, 36945606501, 0, 45507351109, 0, 0, 0,
  0, 0, 0, 32373871446, 36945605718, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36945605991, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373881976, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506821001, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1131977249, 0, 1737073201, 0,
  0, 0, 2844210209, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073204, 0, 0, 0, 2844209444, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844210262
]⟩

private def group16_seed49 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17764120150839, group16_pathWords49, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group16_pathWords49.checked 17764120150839 = true from checked_of_cells (cells := group16_pathCells49) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells50 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, some w4636, none, some w2402, none, none, none, none,
  some w26, some w2, none, some w477, none, some w473, some w228, some w50, none, none, none, some w25,
  none, some w4635, none, some w2560, some w227, some w56, none, none, none, none, some w27, some w11661,
  none, some w426, some w4424, some w397, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w11712, some w2461, some w457,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w942, some w1090, some w5236, some w14, some w5248, some w5549, some w1902,
  some w2504, some w141, none, none, none, some w51, some w15, none, some w851, some w913, some w1091, some w142,
  none, none, none, some w158, some w111, none, some w5260, some w881, some w123, some w93, none, none,
  none, none, some w11288, some w82, some w1322, some w5265, some w684, some w1276, none, none, none, none,
  none, some w752, some w86, some w1218, some w3676, some w739, none, none, none, none, none, none,
  some w862, some w90, some w761, some w1434, none, none, none, none, none, none, none, some w11439,
  some w113, none, none, none, none, none, none, none, none, none, some w15314, some w114,
  none, none, none, none, none, none, none, none, none, some w15367, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w5211, none, none, some w12616, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1165
]
private def group16_pathWords50 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 444690740545, 0, 591132058945, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 444690813970, 0, 591152960530,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 0, 444690732115, 0,
  591129761395, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 434723463700,
  0, 591129704020, 654820221460, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591129760630, 654775030870, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157361, 14335646241, 18580281889, 23211909921, 27170216481, 32373880129, 36947060033,
  40926263841, 45507564321, 0, 0, 0, 18630613554, 23211909906, 0, 32373953554,
  36344959906, 41397146642, 45507564306, 0, 0, 0, 18630613539, 23211909651, 0,
  32373871699, 36344959651, 40926265635, 45507564563, 0, 0, 0, 0, 22406603284,
  27793175060, 32373871444, 36344930836, 40926261780, 45507564308, 0, 0, 0, 0,
  0, 27793170741, 32373940549, 36945606501, 40923439429, 45507354949, 0, 0, 0,
  0, 0, 0, 32373871446, 36946711638, 40922911830, 45507351638, 0, 0,
  0, 0, 0, 0, 0, 36945610039, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373946744, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507857289, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073172, 0, 0, 2557714964, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2586973270
]⟩

private def group16_seed50 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038998057743, group16_pathWords50, 3, [3, 5, 8]⟩
  ears := ⟨#[

]⟩
  edges := 32
  validPaths := (show group16_pathWords50.checked 18038998057743 = true from checked_of_cells (cells := group16_pathCells50) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells51 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, none, some w107, some w614, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w25,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  none, some w426, none, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w942, some w213, some w5236, some w14, some w1972, some w281, some w1586,
  some w418, some w141, none, none, some w17, some w51, some w15, some w373, none, some w246, none, some w142,
  none, none, none, some w158, some w111, some w2597, none, some w2149, some w16, some w176, none, none,
  none, none, some w73, some w22, some w352, some w1388, some w162, some w365, none, none, none, none,
  none, some w146, some w21, some w1218, none, some w189, none, none, none, none, none, none,
  some w159, some w23, some w181, some w1003, none, none, none, none, none, none, none, some w200,
  some w35, none, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2140,
  none, some w149, none, none, none, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472, none, none, none, some w642,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2144
]
private def group16_pathWords51 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 0, 591152960545, 654820256305,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 591129704020, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157361, 15729124641, 18580281889, 23211909921, 27793175841, 32373953569, 36947060001,
  41397146657, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27793175874, 0,
  36947060034, 0, 45507564306, 0, 0, 0, 18630613539, 23211909651, 27793171539,
  0, 36945811059, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32373936724, 36947060004, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36945606501, 0, 45507351109, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 40922850390, 45507351126, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164392993, 0, 1737073441, 0,
  0, 0, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073444, 0, 0, 0, 2844209444, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844209750
]⟩

private def group16_seed51 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038998057879, group16_pathWords51, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 41
  validPaths := (show group16_pathWords51.checked 18038998057879 = true from checked_of_cells (cells := group16_pathCells51) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells52 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, some w2402, none, none, none, none,
  some w26, some w2, some w730, some w3867, none, some w473, some w228, some w50, none, none, none, some w25,
  some w1589, some w2996, none, some w2560, some w227, some w56, none, none, none, none, some w27, some w344,
  some w401, some w15645, some w8719, some w3741, none, none, none, none, none, some w31, none, some w9461,
  none, none, none, none, none, none, none, none, some w34, none, some w2461, some w457,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w436, none, none, some w12848, none, none, some w1091, some w88,
  none, none, none, none, none, some w10137, none, none, some w123, some w93, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w10272, some w3416, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w2202, none, none, some w312,
  none, none, some w398, some w1418, none, none, none, none, none, some w1385, none, none,
  some w611, some w2166, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w10034, some w10099, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2486
]
private def group16_pathWords52 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 591132058945, 0,
  0, 0, 0, 251665994770, 298089816850, 361154255410, 434885855650, 0, 591152960530,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 361154255395, 434885007475, 0,
  591129761395, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 444690800980,
  517983049300, 591132058900, 654775031380, 728117679700, 0, 0, 0, 0, 0,
  444690800965, 0, 591132057925, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 654775030870, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 15729124626, 0, 0, 27132397986, 0,
  0, 41397146642, 45507564562, 0, 0, 0, 0, 0, 27131549811,
  0, 0, 40926265635, 45507564563, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 40923439446, 45507354966, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 983070226, 0, 0, 1737073426,
  0, 0, 2557891602, 2742440978, 0, 0, 0, 0, 0,
  1737073171, 0, 0, 2557891603, 2844222739, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2557714966, 2844209686, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736875401
]⟩

private def group16_seed52 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038998058575, group16_pathWords52, 2, [1, 2, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 32
  validPaths := (show group16_pathWords52.checked 18038998058575 = true from checked_of_cells (cells := group16_pathCells52) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells53 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, some w529, none, some w2402, none, none, none, none,
  some w26, some w2, some w730, some w600, none, some w473, some w228, some w50, none, none, none, some w25,
  some w1589, some w8021, none, some w31622, some w227, some w56, none, none, none, none, some w27, some w13318,
  some w8039, some w2459, some w8721, some w580, none, none, none, none, none, some w31, none, some w9461,
  none, none, none, none, none, none, none, none, some w6993, some w13383, some w31913, some w19979,
  none, none, none, none, none, none, none, some w7001, none, none, none, none,
  none, none, none, none, none, none, some w7009, none, none, none, none, none,
  none, none, none, none, none, some w7016, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w209, some w14, some w6109, some w1572, some w1586,
  some w8577, some w1037, none, none, none, some w1540, some w15, none, some w1270, some w913, some w1091, some w88,
  none, none, none, some w5518, some w111, none, some w8518, some w881, some w123, some w176, none, none,
  none, none, some w563, some w82, some w27388, some w9290, some w5035, some w920, none, none, none, none,
  none, some w146, some w86, some w13044, some w18892, some w4387, none, none, none, none, none, none,
  some w27386, some w6931, some w18881, some w1003, none, none, none, none, none, none, none, some w13032,
  some w6945, none, none, none, none, none, none, none, none, none, some w18939, some w6960,
  none, none, none, none, none, none, none, none, none, some w19059, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w24261, some w10034, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w4755
]
private def group16_pathWords53 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 444690801985, 0, 591132058945, 0,
  0, 0, 0, 251665994770, 298089816850, 361154255410, 444690797650, 0, 591152960530,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 361154255395, 444690748435, 0,
  591133939315, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 434506330900,
  517983065620, 591152960020, 654820156180, 728121025300, 0, 0, 0, 0, 0,
  444690800965, 0, 591132057925, 0, 0, 0, 0, 0, 0,
  0, 0, 517983065110, 591133938550, 654775047190, 728117695510, 0, 0, 0,
  0, 0, 0, 0, 591147647335, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662269335160, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700704712585,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630613537, 23211909921, 27156645681, 32373941569, 36947060001,
  40926259761, 45507564081, 0, 0, 0, 17556871730, 23211909906, 0, 32373937234,
  36344959906, 41397146642, 45507564562, 0, 0, 0, 17556871715, 23211909651, 0,
  32373888019, 36344959651, 40926265635, 45507564051, 0, 0, 0, 0, 23211909652,
  27793175060, 32373888532, 36344865556, 41397146132, 45507564052, 0, 0, 0, 0,
  0, 27793174821, 32373940549, 36947058981, 40926001701, 45507547941, 0, 0, 0,
  0, 0, 0, 32373888022, 36946727958, 40922928150, 45507351126, 0, 0,
  0, 0, 0, 0, 0, 36945871159, 41391833447, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41378124664, 43794044536,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43574704009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2268222486, 2557714966, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586973816
]⟩

private def group16_seed53 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038998058639, group16_pathWords53, 3, [5, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 32
  validPaths := (show group16_pathWords53.checked 18038998058639 = true from checked_of_cells (cells := group16_pathCells53) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells54 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, some w4636, none, some w2402, none, none, none, none,
  some w26, some w2, some w730, some w477, none, some w473, some w228, some w50, none, none, none, some w25,
  some w1589, some w4635, none, some w2560, some w227, some w56, none, none, none, none, some w27, some w11661,
  some w19586, some w31594, some w4424, some w397, none, none, none, none, none, some w31, none, some w9461,
  none, none, none, none, none, none, none, none, some w19585, some w11712, some w2461, some w457,
  none, none, none, none, none, none, none, some w19679, none, none, none, none,
  none, none, none, none, none, none, some w19787, none, none, none, none, none,
  none, none, none, none, none, some w19848, none, none, none, none, none, none,
  none, none, none, none, none, some w942, some w1090, some w5236, some w14, some w5248, some w5549, some w1902,
  some w2504, some w141, none, none, none, some w1540, some w15, none, some w851, some w913, some w1091, some w142,
  none, none, none, some w5518, some w111, none, some w5260, some w881, some w123, some w93, none, none,
  none, none, some w11288, some w82, some w9277, some w5265, some w684, some w1276, none, none, none, none,
  none, some w752, some w86, some w28030, some w13108, some w4186, none, none, none, none, none, none,
  some w7894, some w18715, some w761, some w19315, none, none, none, none, none, none, none, some w11439,
  some w18934, none, none, none, none, none, none, none, none, none, some w15314, some w19055,
  none, none, none, none, none, none, none, none, none, some w15367, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w24454, some w10034, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w4755
]
private def group16_pathWords54 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 444690740545, 0, 591132058945, 0,
  0, 0, 0, 251665994770, 298089816850, 361154255410, 444690813970, 0, 591152960530,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 361154255395, 444690732115, 0,
  591129761395, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 434723463700,
  517982082580, 591129899860, 654820221460, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 0, 591132057925, 0, 0, 0, 0, 0, 0,
  0, 0, 517982082070, 591129760630, 654775030870, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591131918695, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662017676920, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696678180745,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157361, 14335646241, 18580281889, 23211909921, 27170216481, 32373880129, 36947060033,
  40926263841, 45507564321, 0, 0, 0, 17556871730, 23211909906, 0, 32373953554,
  36344959906, 41397146642, 45507564306, 0, 0, 0, 17556871715, 23211909651, 0,
  32373871699, 36344959651, 40926265635, 45507564563, 0, 0, 0, 0, 22406603284,
  27793175060, 32373954068, 36344930836, 40926261780, 45507564308, 0, 0, 0, 0,
  0, 27793170741, 32373940549, 36945618741, 40925997621, 45507547701, 0, 0, 0,
  0, 0, 0, 32373953558, 36945744918, 40922911830, 45507367958, 0, 0,
  0, 0, 0, 0, 0, 36945610039, 41376104807, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373946744, 43542386296,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507857289, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309182486, 2557714966, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586973816
]⟩

private def group16_seed54 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038998058767, group16_pathWords54, 3, [5, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 32
  validPaths := (show group16_pathWords54.checked 18038998058767 = true from checked_of_cells (cells := group16_pathCells54) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells55 : List (Option (WordWitness 10)) := [
  none, some w24, some w1, some w3, some w78, some w994, some w431, some w107, some w110, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, some w426, none, some w705, none, none, none, none, none, some w4, none, none,
  none, some w154, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1501, some w14, some w448, none, some w1286,
  some w80, some w41, none, none, some w17, some w51, some w15, some w1725, some w1387, some w246, some w85, some w204,
  none, none, none, some w158, some w111, some w2537, some w2290, some w2149, some w16, some w92, none, none,
  none, none, some w73, some w22, some w582, some w266, some w1239, some w1196, none, none, none, none,
  none, some w87, some w21, some w1447, some w1182, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w523, none, none, none, none, none, none, none, some w5835,
  some w35, none, none, none, none, none, none, none, none, none, some w6496, some w37,
  none, none, none, none, none, none, none, none, none, some w6166, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2140,
  some w1786, none, none, none, none, some w2532, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w4308, none, none, none, none, some w642,
  none, none, none, none, none, none, none, none, none, some w1539
]
private def group16_pathWords55 : PathTable 10 := ⟨#[
  0, 182946518065, 251665994785, 298089816865, 371390559265, 434923674145, 517983196705, 591152960545, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 591129704020, 0, 728117618260, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120824645, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18162939425, 23211909921, 27793175585, 0, 36946859553,
  40926266145, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27182729634, 32373949794,
  36947060034, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 27181881459,
  32373892419, 36945811059, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32373941844, 36946650708, 40922850900, 45507551540, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36947059269, 40926057285, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36945941559, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41379251064, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43592726409, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164392993, 1450744353, 0, 0,
  0, 0, 2844210209, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450744356, 0, 0, 0, 0, 2844209444, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844209733
]⟩

private def group16_seed55 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038998059575, group16_pathWords55, 3, [0, 3, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group16_pathWords55.checked 18038998059575 = true from checked_of_cells (cells := group16_pathCells55) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells56 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w1981, none, some w107, some w614, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w25,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w72, some w426, none, some w705, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w209, some w14, some w6109, none, some w1586,
  some w418, some w41, none, none, some w17, some w51, some w15, none, none, some w246, none, none,
  none, none, none, some w158, some w111, some w2537, none, some w2149, some w16, some w176, none, none,
  none, none, some w73, some w22, some w352, some w1388, some w1239, some w2993, none, none, none, none,
  none, some w146, some w21, some w1447, none, some w189, none, none, none, none, none, none,
  some w159, some w23, some w181, some w1003, none, none, none, none, none, none, none, some w200,
  some w35, none, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2140,
  some w1786, some w149, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w4308, some w472, none, none, none, none,
  none, none, none, none, none, some w1787
]
private def group16_pathWords56 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 434910103345, 0, 591152960545, 654820256305,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  517982987860, 591129704020, 0, 728117618260, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630613537, 23211909921, 27156645681, 0, 36947060001,
  41397146657, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  36947060034, 0, 0, 0, 0, 0, 18630613539, 23211909651, 27181881459,
  0, 36945811059, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32373936724, 36947060004, 40922850900, 45507351124, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36947059269, 0, 45507351109, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 40922850390, 45507351126, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164392993, 1450744353, 1737073441, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450744356, 1737073444, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737073445
]⟩

private def group16_seed56 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038998059671, group16_pathWords56, 3, [0, 3, 4, 5]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group16_pathWords56.checked 18038998059671 = true from checked_of_cells (cells := group16_pathCells56) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells57 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w823, some w989, some w431, none, some w110, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w109,
  some w72, some w426, none, some w1113, none, none, none, none, none, some w66, none, none,
  none, some w154, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w1501, some w14, some w6109, some w1644, some w1586,
  some w80, some w7996, none, none, some w183, some w51, some w15, some w1763, some w1387, none, some w85, some w204,
  none, none, none, some w158, some w111, some w3273, some w2290, none, none, some w176, none, none,
  none, none, some w264, some w168, some w352, some w9309, some w1554, some w1196, none, none, none, none,
  none, some w146, some w169, some w7375, some w1182, some w2128, none, none, none, none, none, none,
  some w8522, some w174, none, some w19314, none, none, none, none, none, none, none, some w5835,
  some w167, none, none, none, none, none, none, none, none, none, some w6496, some w161,
  none, none, none, none, none, none, none, none, none, some w6166, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2140,
  some w1786, none, none, none, none, some w1119, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w23643, none, none, none, none, some w2875,
  none, none, none, none, none, none, none, none, none, some w3137
]
private def group16_pathWords57 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 361760323105, 444690810145, 517983196705, 0, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 444690797140,
  517982987860, 591129704020, 0, 728121024820, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 728120824645, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18162939425, 23211909921, 27156645681, 32373949729, 36947060001,
  40926266145, 45507364129, 0, 0, 14049315234, 18630613554, 23211909906, 27793175634, 32373949794,
  0, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 27793171779,
  32373892419, 0, 0, 45507564051, 0, 0, 0, 0, 23211909684,
  27793170740, 32373936724, 36945880884, 40926257460, 45507551540, 0, 0, 0, 0,
  0, 27793174821, 32373871429, 36945949509, 40926057285, 45507552069, 0, 0, 0,
  0, 0, 0, 32373949734, 36945605718, 0, 45507364134, 0, 0,
  0, 0, 0, 0, 0, 36945941559, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41379251064, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43592726409, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164392993, 1450744353, 0, 0,
  0, 0, 2844222753, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1386841908, 0, 0, 0, 0, 2844222004, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844209445
]⟩

private def group16_seed57 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038998059687, group16_pathWords57, 3, [0, 3, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 43
  validPaths := (show group16_pathWords57.checked 18038998059687 = true from checked_of_cells (cells := group16_pathCells57) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells58 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w100, none, some w107, some w614, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w25,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w490,
  some w72, some w426, none, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w942, some w1090, some w5236, some w14, some w5248, some w281, some w1375,
  some w418, some w141, none, none, some w17, some w51, some w15, some w373, none, some w246, none, some w142,
  none, none, none, some w158, some w111, some w2597, none, some w2149, some w16, some w92, none, none,
  none, none, some w73, some w22, some w1620, some w18722, some w162, some w365, none, none, none, none,
  none, some w752, some w21, some w1447, none, some w919, none, none, none, none, none, none,
  some w1283, some w23, some w181, some w5598, none, none, none, none, none, none, none, some w1468,
  some w35, none, none, none, none, none, none, none, none, none, some w1711, some w37,
  none, none, none, none, none, none, none, none, none, some w1874, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2140,
  none, some w149, none, none, none, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472, none, none, none, some w642,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2874
]
private def group16_pathWords58 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 444690813985, 0, 591152960545, 654820256305,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690731860,
  517982987860, 591129704020, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157361, 14335646241, 18580281889, 23211909921, 27170216481, 32373953569, 36344965681,
  41397146657, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27793175874, 0,
  36947060034, 0, 45507564306, 0, 0, 0, 18630613539, 23211909651, 27793171539,
  0, 36945811059, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32373954084, 36945949524, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793170741, 32373936709, 36947059269, 0, 45507551541, 0, 0, 0,
  0, 0, 0, 32373953574, 36946650198, 40922850390, 45507367974, 0, 0,
  0, 0, 0, 0, 0, 36946920039, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41394906744, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43843217289, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164392993, 0, 1737073441, 0,
  0, 0, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073444, 0, 0, 0, 2844209444, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844209446
]⟩

private def group16_seed58 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038998059799, group16_pathWords58, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 49
  validPaths := (show group16_pathWords58.checked 18038998059799 = true from checked_of_cells (cells := group16_pathCells58) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells59 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w823, some w994, some w431, none, some w110, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w490,
  some w72, some w426, none, some w4041, none, none, none, none, none, some w66, none, none,
  none, some w154, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w942, some w1090, some w1501, some w14, some w5248, some w2751, some w1286,
  some w80, some w141, none, none, some w183, some w51, some w15, some w1725, some w1387, none, some w85, some w142,
  none, none, none, some w158, some w111, none, some w2290, none, none, none, none, none,
  none, none, some w264, some w168, some w7893, some w18722, some w5566, some w1196, none, none, none, none,
  none, some w752, some w169, some w7375, some w1182, some w919, none, none, none, none, none, none,
  some w862, some w174, none, none, none, none, none, none, none, none, none, some w5835,
  some w167, none, none, none, none, none, none, none, none, none, some w6496, some w161,
  none, none, none, none, none, none, none, none, none, some w6166, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2140,
  some w17290, none, none, none, none, some w1815, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1724, none, none, none, none, some w2875,
  none, none, none, none, none, none, none, none, none, some w3520
]
private def group16_pathWords59 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 361760323105, 434923674145, 517983196705, 0, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 444690731860,
  517982987860, 591129704020, 0, 728120824660, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 728120824645, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157361, 14335646241, 18162939425, 23211909921, 27170216481, 32373954081, 36946859553,
  40926266145, 45507564321, 0, 0, 14049315234, 18630613554, 23211909906, 27182729634, 32373949794,
  0, 40926266130, 45507564306, 0, 0, 0, 18630613539, 23211909651, 0,
  32373892419, 0, 0, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 32373892404, 36945949524, 40926057300, 45507551540, 0, 0, 0, 0,
  0, 27793170741, 32373871429, 36945949509, 40926057285, 45507551541, 0, 0, 0,
  0, 0, 0, 32373871446, 36945605718, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945941559, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41379251064, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43592726409, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164392993, 1400412705, 0, 0,
  0, 0, 2844222001, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450744372, 0, 0, 0, 0, 2844222004, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844222005
]⟩

private def group16_seed59 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038998059815, group16_pathWords59, 3, [0, 3, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group16_pathWords59.checked 18038998059815 = true from checked_of_cells (cells := group16_pathCells59) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells60 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w15514, some w704, some w994, some w31134, some w13382, none, some w13, none, none,
  none, none, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, some w0, none, none, none, none, some w77, none,
  some w265, some w426, none, none, none, none, none, none, none, some w66, none, none,
  none, some w18, none, none, none, none, none, none, some w74, none, none, some w91,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3821, some w5523, some w15044, none, some w28042,
  some w80, some w3073, none, none, some w183, some w26167, some w4329, some w1725, none, none, some w85, some w204,
  none, none, none, some w158, some w111, some w2537, some w2674, some w2149, some w16, some w92, none, none,
  none, none, some w26449, some w168, some w1374, some w1143, some w1226, some w165, none, none, none, none,
  none, some w26627, some w169, some w1218, some w160, some w189, none, none, none, none, none, none,
  some w336, some w174, some w181, some w523, none, none, none, none, none, none, none, some w7925,
  some w167, none, none, none, none, none, none, none, none, none, some w10287, some w161,
  none, none, none, none, none, none, none, none, none, some w10313, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w1786, some w23802, none, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w7783, none, none, none, some w1539, none, none,
  none, none, none, none, none, none, none, some w8462
]
private def group16_pathWords60 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298021591585, 361691126305, 434923674145, 517982148145, 591132976945, 0,
  728121033505, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390554420, 0,
  517981943380, 591129704020, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18093742625, 22606813729, 27793171505, 0, 36945810993,
  40926266145, 45507556385, 0, 0, 14049315234, 18626349474, 22605695394, 27182729634, 0,
  0, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 27181881459,
  32373884259, 36945811059, 40926265875, 45507564579, 0, 0, 0, 0, 23143684644,
  27793170740, 32373880404, 36945606228, 41373890132, 45507555620, 0, 0, 0, 0,
  0, 26701570629, 32373871429, 36945606501, 40926122565, 45507351109, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36945810999, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41377162104, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43559303049, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450744353, 1668848161, 0,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737073221, 0, 0, 0, 2844209733, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844210262
]⟩

private def group16_seed60 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17764120154679, group16_pathWords60, 3, [0, 4, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group16_pathWords60.checked 17764120154679 = true from checked_of_cells (cells := group16_pathCells60) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells61 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w974, some w1981, some w59, some w107, some w614, some w1046, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w25,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w265, some w426, none, some w801, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w209, some w14, some w6109, none, none,
  none, some w41, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w73, some w22, none, none, none, some w165, none, none, none, none,
  none, some w146, none, none, none, some w897, none, none, none, none, none, none,
  none, none, none, some w1003, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2140,
  some w1786, some w149, none, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w4308, some w472, none, none, none, some w642,
  none, none, none, none, none, some w1787, none, none, none, some w3137, none, none,
  none, none, none, none, none, none, none, some w2144
]
private def group16_pathWords61 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361491887665, 434910103345, 517983327265, 591152960545, 654820256305,
  728117957665, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  517981943380, 591129704020, 0, 728120889940, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613537, 23211909921, 27156645681, 0, 0,
  0, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 0, 45507555620, 0, 0, 0, 0,
  0, 27793174821, 0, 0, 0, 45507555621, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 45507351126, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164392993, 1450744353, 1737073441, 0,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450744356, 1737073444, 0, 0, 0, 2844209444, 0, 0, 0,
  0, 0, 1737073445, 0, 0, 0, 2844209445, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844209750
]⟩

private def group16_seed61 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038998061719, group16_pathWords61, 2, [0, 3, 4, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group16_pathWords61.checked 18038998061719 = true from checked_of_cells (cells := group16_pathCells61) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells62 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w704, some w989, none, none, some w110, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w109,
  some w265, some w426, none, some w1113, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w3821, some w14, some w6109, some w1644, some w1586,
  some w80, some w7996, none, none, some w183, some w51, some w15, some w1763, none, none, some w85, some w204,
  none, none, none, some w158, some w111, some w3273, none, none, none, some w176, none, none,
  none, none, some w264, some w168, some w15119, some w9309, some w1554, some w2175, none, none, none, none,
  none, some w146, some w169, some w1218, none, some w897, none, none, none, none, none, none,
  some w10189, some w174, none, some w1003, none, none, none, none, none, none, none, some w11442,
  some w167, none, none, none, none, none, none, none, none, none, some w11508, some w161,
  none, none, none, none, none, none, none, none, none, some w11561, none, none,
  none, none, none, none, none, none, none, none, none, some w5479, none, some w2140,
  none, none, none, none, none, some w244, none, none, none, some w23506, none, none,
  none, none, none, some w806, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w25737
]
private def group16_pathWords62 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 361691126305, 444690810145, 0, 0, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 444690797140,
  517981943380, 591129704020, 0, 728121024820, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18093742625, 23211909921, 27156645681, 32373949729, 36947060001,
  40926266145, 45507364129, 0, 0, 14049315234, 18630613554, 23211909906, 27793175634, 0,
  0, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 27793171779,
  0, 0, 0, 45507564051, 0, 0, 0, 0, 23211909684,
  27793170740, 32373888564, 36945880884, 40926257460, 45507564084, 0, 0, 0, 0,
  0, 27793174821, 32373871429, 36945606501, 0, 45507555621, 0, 0, 0,
  0, 0, 0, 32373888054, 36945605718, 0, 45507351126, 0, 0,
  0, 0, 0, 0, 0, 36945871719, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41378133624, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43574847369, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 714634801, 0, 1164392993, 0, 0, 0,
  0, 0, 2844222241, 0, 0, 0, 1130858914, 0, 0,
  0, 0, 0, 2844222226, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2844209748
]⟩

private def group16_seed62 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038998061735, group16_pathWords62, 3, [0, 1, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 43
  validPaths := (show group16_pathWords62.checked 18038998061735 = true from checked_of_cells (cells := group16_pathCells62) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells63 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w974, some w100, some w59, some w107, some w614, some w542, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w25,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w490,
  some w265, some w426, none, some w67, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w942, some w1090, some w5236, some w14, some w5248, some w281, some w188,
  some w1448, some w141, none, none, some w17, some w51, some w15, some w373, some w254, some w246, none, some w142,
  none, none, none, some w158, some w111, some w2597, some w2674, some w2149, some w16, some w92, none, none,
  none, none, some w73, some w22, some w1322, some w1143, some w162, some w165, none, none, none, none,
  none, some w752, some w21, some w1218, some w160, some w189, none, none, none, none, none, none,
  some w11381, some w23, some w181, some w523, none, none, none, none, none, none, none, some w7925,
  some w35, none, none, none, none, none, none, none, none, none, some w10287, some w37,
  none, none, none, none, none, none, none, none, none, some w10313, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2140,
  some w17290, none, none, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w23649, none, none, none, none, some w642,
  none, none, none, none, none, none, none, none, none, some w1539
]
private def group16_pathWords63 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361491887665, 444690813985, 517983327265, 591152960545, 654820256305,
  728120906785, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690731860,
  517981943380, 591129704020, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157361, 14335646241, 18580281889, 23211909921, 27170216481, 32373953569, 36946990113,
  40926139425, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27793175874, 32373957954,
  36947060034, 0, 45507564306, 0, 0, 0, 18630613539, 23211909651, 27793171539,
  32373884259, 36945811059, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32373871444, 36945606228, 40926261540, 45507555620, 0, 0, 0, 0,
  0, 27793170741, 32373936709, 36945606501, 40926122565, 45507351109, 0, 0, 0,
  0, 0, 0, 32373884214, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36945810999, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41377162104, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43559303049, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164392993, 1400412705, 0, 0,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1400412708, 0, 0, 0, 0, 2844209444, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844209733
]⟩

private def group16_seed63 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038998061847, group16_pathWords63, 3, [0, 3, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 43
  validPaths := (show group16_pathWords63.checked 18038998061847 = true from checked_of_cells (cells := group16_pathCells63) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

def batch64 : Array (CliqueBoxSeed 10 3 7 8 (by decide)) :=
  #[group16_seed0, group16_seed1, group16_seed2, group16_seed3, group16_seed4, group16_seed5, group16_seed6, group16_seed7, group16_seed8, group16_seed9, group16_seed10, group16_seed11, group16_seed12, group16_seed13, group16_seed14, group16_seed15, group16_seed16, group16_seed17, group16_seed18, group16_seed19, group16_seed20, group16_seed21, group16_seed22, group16_seed23, group16_seed24, group16_seed25, group16_seed26, group16_seed27, group16_seed28, group16_seed29, group16_seed30, group16_seed31, group16_seed32, group16_seed33, group16_seed34, group16_seed35, group16_seed36, group16_seed37, group16_seed38, group16_seed39, group16_seed40, group16_seed41, group16_seed42, group16_seed43, group16_seed44, group16_seed45, group16_seed46, group16_seed47, group16_seed48, group16_seed49, group16_seed50, group16_seed51, group16_seed52, group16_seed53, group16_seed54, group16_seed55, group16_seed56, group16_seed57, group16_seed58, group16_seed59, group16_seed60, group16_seed61, group16_seed62, group16_seed63]

end RamseyC11.CliqueProfiles.Ear3Length8
end
