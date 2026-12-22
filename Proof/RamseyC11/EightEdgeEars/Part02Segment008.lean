module
import all RamseyC11.EightEdgeEars.Part01
import all RamseyC11.CliqueEarChecking

import all RamseyC11.EightEdgeEars.Part02Segment007


section
namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 8192
set_option maxHeartbeats 0

open ExactPathReplay TrianglePathBank

private def group15_pathCells0 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w415, some w2689, none, some w2093, some w152, some w11, none, none,
  none, some w2, none, none, none, some w2092, some w151, none, none, none, none, none,
  some w195, some w2034, none, some w2045, none, some w0, none, none, none, none, some w7, none,
  none, some w97, none, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w173, some w2266, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w14, some w3974, none, some w290,
  some w3674, some w41, none, none, some w17, some w377, some w15, none, none, some w292, some w3673, none,
  none, none, none, none, some w6103, some w554, none, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, none, some w407, some w343, none, none, none, none, none,
  none, some w638, some w21, some w649, some w4366, none, none, none, none, none, none, none,
  some w693, some w23, some w18840, none, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, some w9959, none,
  none, some w149, none, some w1089, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w23911, none, some w1223,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1140
]
private def group15_pathWords0 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390562865, 435043201585, 0, 590395777825, 654820287265,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 590395777810,
  654820287250, 0, 0, 0, 0, 0, 371390562835, 435043201555, 0,
  591167648275, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 654748918870, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23211909921, 27190200097, 0, 36344996641,
  40639963937, 45507564577, 0, 0, 15729124674, 18630681362, 23211909906, 0, 0,
  36344996626, 40639963922, 0, 0, 0, 0, 0, 23212999187, 27793179155,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 0, 36946736724, 41390601812, 0, 0, 0, 0, 0,
  0, 27810533957, 32373936709, 36400468549, 40921807429, 0, 0, 0, 0,
  0, 0, 0, 32651682902, 36946650198, 40568595542, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 977626913, 0, 0, 1737073441, 0,
  2306233377, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1738162707, 0, 2271560211, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309170262
]⟩

private def group15_seed0 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18468494721559, group15_pathWords0, 3, [0, 2, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group15_pathWords0.checked 18468494721559 = true from checked_of_cells (cells := group15_pathCells0) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells1 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w415, some w1927, none, some w1752, some w152, some w11, none, none,
  none, some w2, none, some w1926, none, some w1751, some w151, none, none, none, none, none,
  some w195, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, some w2265,
  none, none, none, none, none, none, none, none, some w5, some w173, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w2250, some w26756, none, some w290,
  some w3167, some w41, none, none, some w17, some w377, some w2331, some w26755, none, some w292, some w3290, none,
  none, none, none, none, some w6103, some w554, none, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, none, none, none, none, none, none, none, none,
  none, some w638, some w21, some w649, some w5853, some w189, none, none, none, none, none, none,
  some w693, some w2295, some w181, some w2350, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w23695, some w149, none, some w1089, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w5487, none, some w7796, none, none, none, none,
  none, none, none, none, none, some w1372
]
private def group15_pathWords1 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390562865, 435043201825, 0, 591167648545, 654820287265,
  728121033265, 0, 0, 0, 298089816850, 0, 435043201810, 0, 591167648530,
  654820287250, 0, 0, 0, 0, 0, 371390562835, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591164159845, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 22726341409, 27190194977, 0, 36344996641,
  41411834657, 45507564577, 0, 0, 15729124674, 18630681362, 22726341394, 27190194962, 0,
  36344996626, 41411834642, 0, 0, 0, 0, 0, 23212999187, 27793179155,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27810533957, 32373936709, 36400468549, 41408345957, 45507351109, 0, 0, 0,
  0, 0, 0, 32651682902, 36896318550, 40922850390, 45486253142, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1420391201, 1737073441, 0,
  2306233377, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1738158661, 0, 2306019909, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2268144726
]⟩

private def group15_seed1 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18468494787095, group15_pathWords1, 3, [0, 4, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group15_pathWords1.checked 18468494787095 = true from checked_of_cells (cells := group15_pathCells1) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells2 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w415, some w84, none, some w2093, some w152, some w11, none, none,
  none, some w2, none, some w83, none, some w2092, some w151, none, none, none, none, none,
  some w195, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, some w127,
  none, none, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w202, some w2442, none, some w290,
  some w3674, some w41, none, none, some w17, some w377, some w203, some w2494, none, some w292, some w3673, none,
  none, none, none, none, some w6103, some w554, none, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, none, none, none, none, none, none, none, none,
  none, some w638, some w21, some w649, some w896, none, none, none, none, none, none, none,
  some w693, some w23, none, none, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w5207, some w149, none, some w24427, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w5487, none, some w631, none, none, none, none,
  none, none, none, none, none, some w1140
]
private def group15_pathWords2 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390562865, 434991899425, 0, 590395777825, 654820287265,
  728121033265, 0, 0, 0, 298089816850, 0, 434991899410, 0, 590395777810,
  654820287250, 0, 0, 0, 0, 0, 371390562835, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 22675039009, 27187061537, 0, 36344996641,
  40639963937, 45507564577, 0, 0, 15729124674, 18630681362, 22675038994, 27187061522, 0,
  36344996626, 40639963922, 0, 0, 0, 0, 0, 23212999187, 27793179155,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27810533957, 32373936709, 36400468549, 41390589797, 0, 0, 0, 0,
  0, 0, 0, 32651682902, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450484513, 1737073441, 0,
  2306122529, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1738158661, 0, 2309165637, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309170262
]⟩

private def group15_seed2 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18468494918167, group15_pathWords2, 3, [0, 4, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group15_pathWords2.checked 18468494918167 = true from checked_of_cells (cells := group15_pathCells2) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells3 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w30436, some w4191, some w132, some w2093, some w152, some w11, none, none,
  none, some w2, some w30435, some w4190, some w131, some w2092, some w151, none, none, none, none, none,
  some w195, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, some w5615,
  some w196, some w6221, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, none, none, some w2805, none, none, some w290,
  none, none, none, none, none, none, some w2884, none, none, some w292, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w649, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w14449, none, none,
  some w2280, none, none, some w1089, none, none, none, none, none, none, some w4309, none,
  none, some w7793, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w631
]
private def group15_pathWords3 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371405923105, 435007628065, 508224447265, 590395777825, 654820287265,
  728121033265, 0, 0, 0, 298089816850, 371405923090, 435007628050, 508224447250, 590395777810,
  654820287250, 0, 0, 0, 0, 0, 371390562835, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 567493171045, 662249441125, 700386416485, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 0, 0, 23211582241, 0, 0, 36344996641,
  0, 0, 0, 0, 0, 0, 23211582226, 0, 0,
  36344996626, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 36400468549, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 612866609, 0, 0, 1450812193, 0, 0,
  2306233377, 0, 0, 0, 0, 0, 0, 1450812178, 0,
  0, 2271562290, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309165637
]⟩

private def group15_seed3 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18468511433239, group15_pathWords3, 2, [0, 1, 4, 7]⟩
  ears := ⟨#[

]⟩
  edges := 18
  validPaths := (show group15_pathWords3.checked 18468511433239 = true from checked_of_cells (cells := group15_pathCells3) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells4 : List (Option (WordWitness 10)) := [
  none, some w2351, some w1, some w2086, some w30446, none, some w19605, some w2093, some w152, some w11, none, none,
  none, some w2085, none, none, some w19604, some w2092, some w151, none, none, none, none, none,
  some w30445, none, none, none, none, some w0, none, none, none, none, some w2609, none,
  none, none, none, none, none, none, none, none, none, some w2610, some w198, some w2773,
  none, none, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, some w247, some w3324, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w2566, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w4142, some w26964, some w3399, some w290,
  some w3674, some w41, none, none, some w17, some w377, some w4141, none, some w3664, some w292, some w3673, none,
  none, none, none, none, some w6103, some w26963, some w4156, some w362, some w16, some w381, none, none,
  none, none, some w553, some w4999, some w484, some w6475, none, none, none, none, none, none,
  none, some w638, some w21, some w649, none, none, none, none, none, none, none, none,
  some w693, some w23, none, none, none, none, none, none, none, none, none, some w115,
  some w35, some w1054, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w24245, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w5222
]
private def group15_pathWords4 : PathTable 10 := ⟨#[
  0, 156070550065, 251665994785, 298105545505, 371642221105, 0, 521944736545, 590395777825, 654820287265,
  728121033265, 0, 0, 0, 298105545490, 0, 0, 521944736530, 590395777810,
  654820287250, 0, 0, 0, 0, 0, 371642221075, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371642216740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  448717328965, 509115306565, 577566347845, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 700386207895, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23227638561, 28044837425, 32318464801, 36344996641,
  40639963937, 45507564577, 0, 0, 15729124674, 18630681362, 23227638546, 0, 32318464786,
  36344996626, 40639963922, 0, 0, 0, 0, 0, 23212999187, 28044837395,
  32621543955, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  28044833060, 31819706660, 36097896740, 0, 0, 0, 0, 0, 0,
  0, 27810533957, 32373936709, 36400468549, 0, 0, 0, 0, 0,
  0, 0, 0, 32651682902, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774137991, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2253693729, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586985832
]⟩

private def group15_seed4 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18468561764887, group15_pathWords4, 3, [0, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group15_pathWords4.checked 18468561764887 = true from checked_of_cells (cells := group15_pathCells4) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells5 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w4400, none, none, some w2091, some w152, some w2620, none, none,
  none, some w2, none, none, none, some w2090, some w151, some w2619, none, none, none, none,
  some w195, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, none,
  none, some w3327, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, none, none, none, none, none, some w290,
  some w3674, some w29460, none, none, none, none, none, none, none, some w292, some w3673, some w29459,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, some w7757, none, none,
  none, none, none, some w1089, some w193, some w1181, none, none, none, none, none, none,
  none, some w7793, some w17635, some w25264, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1991, some w427, none, none, none, none, none, none, none, none,
  none, some w2382
]
private def group15_pathWords5 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390129185, 0, 0, 581519971105, 654820287265,
  705825379105, 0, 0, 0, 298089816850, 0, 0, 0, 581519971090,
  654820287250, 705825379090, 0, 0, 0, 0, 371390562835, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 704932054885, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 0, 0, 0, 0, 0, 36344996641,
  40639963937, 44114088737, 0, 0, 0, 0, 0, 0, 0,
  36344996626, 40639963922, 44114088722, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609646897, 0, 0, 0, 0, 0,
  2306233377, 2557891617, 2843104289, 0, 0, 0, 0, 0, 0,
  0, 2271562290, 2539997746, 2757130546, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2468632184,
  2737067640, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737067641
]⟩

private def group15_seed5 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18469568397847, group15_pathWords5, 2, [0, 1, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 18
  validPaths := (show group15_pathWords5.checked 18469568397847 = true from checked_of_cells (cells := group15_pathCells5) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells6 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w415, some w2004, none, some w2093, some w152, some w11, none, none,
  none, some w2, none, some w2003, none, some w2092, some w151, none, none, none, none, none,
  some w195, none, none, some w2401, none, some w0, none, none, none, none, some w7, none,
  none, some w172, none, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w173, none, some w301,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w14, some w26911, some w4349, some w290,
  some w3674, some w41, none, none, some w17, some w377, some w15, some w26910, some w4348, some w292, some w3673, none,
  none, none, none, none, some w6103, some w368, some w4784, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, some w622, some w1284, none, none, none, none, none, none,
  none, some w638, some w21, some w649, none, none, none, none, none, none, none, none,
  some w693, some w23, none, some w1377, none, none, none, none, none, none, none, some w115,
  some w35, some w1161, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w10019, none, some w1181, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group15_pathWords6 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390562865, 444685656865, 0, 590395777825, 654820287265,
  728121033265, 0, 0, 0, 298089816850, 0, 444685656850, 0, 590395777810,
  654820287250, 0, 0, 0, 0, 0, 371390562835, 0, 0,
  581525193235, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 581525188900, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23211909921, 27805393697, 32368796449, 36344996641,
  40639963937, 45507564577, 0, 0, 15729124674, 18630681362, 23211909906, 27805393682, 32368796434,
  36344996626, 40639963922, 0, 0, 0, 0, 0, 23212999187, 27792851475,
  31769379347, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 31769375012, 36345324324, 0, 0, 0, 0, 0, 0,
  0, 27810533957, 32373936709, 36400468549, 0, 0, 0, 0, 0,
  0, 0, 0, 32651682902, 36946650198, 0, 43793094774, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774138759, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2304025377, 0, 2843104289, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group15_seed6 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18472789623319, group15_pathWords6, 3, [0, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group15_pathWords6.checked 18472789623319 = true from checked_of_cells (cells := group15_pathCells6) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells7 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w415, none, some w2089, some w2093, some w152, some w11, none, none,
  none, some w2, none, none, some w2088, some w2092, some w151, none, none, none, none, none,
  some w195, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, some w68,
  none, none, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, some w2096, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w14, some w1764, some w18527, some w290,
  some w3674, some w41, none, none, some w17, some w377, some w15, none, some w18526, some w292, some w3673, none,
  none, none, none, none, some w6103, some w554, some w297, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, none, some w503, none, none, none, none, none, none,
  none, some w638, some w532, some w649, none, none, none, none, none, none, none, none,
  some w693, some w23, none, none, none, none, none, none, none, none, none, some w115,
  some w35, some w1747, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w2280, none, none, some w1296, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w631
]
private def group15_pathWords7 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390562865, 0, 517918204705, 590395777825, 654820287265,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 517918204690, 590395777810,
  654820287250, 0, 0, 0, 0, 0, 371390562835, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386208120, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23211909921, 27793179185, 32586900257, 36344996641,
  40639963937, 45507564577, 0, 0, 15729124674, 18630681362, 23211909906, 0, 32586900242,
  36344996626, 40639963922, 0, 0, 0, 0, 0, 23212999187, 27793179155,
  32369885715, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 0, 36349554980, 0, 0, 0, 0, 0, 0,
  0, 27810533957, 31837065797, 36400468549, 0, 0, 0, 0, 0,
  0, 0, 0, 32651682902, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43793082759, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450812193, 0, 0,
  2271847201, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309165637
]⟩

private def group15_seed7 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18477084590615, group15_pathWords7, 3, [0, 4, 7]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group15_pathWords7.checked 18477084590615 = true from checked_of_cells (cells := group15_pathCells7) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells8 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w697, some w592, some w2906, none, none, some w2615, some w13, none, none,
  some w30142, some w30265, some w591, some w5610, none, none, some w31947, some w12, none, none, none, some w25,
  none, some w5889, none, none, some w541, none, none, none, none, none, some w77, some w8678,
  none, none, some w13410, some w1781, none, none, none, none, none, some w30743, none, none,
  none, none, none, none, none, none, none, none, some w31153, none, none, none,
  none, none, none, none, none, none, none, some w31694, none, none, none, none,
  none, none, none, none, none, none, some w32215, none, none, none, none, none,
  none, none, none, none, none, some w32653, none, none, none, none, none, none,
  none, none, none, none, none, none, some w4764, some w209, some w1282, some w1142, some w6126, some w7364,
  some w80, some w449, none, none, some w14875, some w6892, some w5525, some w1128, some w15123, some w27763, some w85, some w1132,
  none, none, none, some w5801, some w111, some w6461, some w15122, some w957, some w2079, some w1251, none, none,
  none, none, some w264, some w168, some w12944, some w27762, some w3545, some w3550, none, none, none, none,
  none, some w10157, some w27405, none, none, none, none, none, none, none, none, none,
  some w9272, some w28141, none, none, none, none, none, none, none, none, none, some w11441,
  some w28835, none, none, none, none, none, none, none, none, none, some w11504, some w29433,
  none, none, none, none, none, none, none, none, none, some w11553, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w5205, none, none,
  none, none, some w17674, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w5220
]
private def group15_pathWords8 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816625, 371390563105, 444690740305, 0, 0, 654820287025,
  728121033505, 0, 0, 226182522130, 320385470770, 371390563090, 444690878770, 0, 0,
  654820062370, 728121033490, 0, 0, 0, 298089816595, 0, 444690878755, 0,
  0, 654820286995, 0, 0, 0, 0, 0, 371390554420, 444690739540,
  0, 0, 654820061860, 728121020980, 0, 0, 0, 0, 0,
  444690870805, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517984166230, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591165265255, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662551221880, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 705214900105,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13599536721, 18630613537, 23211909681, 27793179425, 32373879889, 36344996401,
  40926266145, 45507564593, 0, 0, 13244008866, 20024091922, 23211910194, 27793179410, 32374018354,
  36344771746, 40926266130, 45507563826, 0, 0, 0, 20024091923, 23211909651, 27793179923,
  32374018339, 36344996371, 40926267939, 45507563811, 0, 0, 0, 0, 23211909684,
  27793170740, 32373879124, 36344771236, 40926253620, 45507563828, 0, 0, 0, 0,
  0, 27793171221, 32374010389, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373879126, 36947829078, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945728871, 41409451367, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41375848056, 44075931256,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43538278281, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1164413346, 0, 0,
  0, 0, 2557890866, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2557890868
]⟩

private def group15_seed8 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18313875833447, group15_pathWords8, 3, [1, 3, 8]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group15_pathWords8.checked 18313875833447 = true from checked_of_cells (cells := group15_pathCells8) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells9 : List (Option (WordWitness 10)) := [
  none, some w1488, some w1, some w1235, some w415, some w1262, none, none, some w152, some w11, none, none,
  none, some w1234, none, some w1261, none, none, some w151, none, none, none, none, some w25,
  some w195, none, none, none, some w541, some w0, none, none, none, none, some w7, some w490,
  none, none, some w6570, some w67, none, none, none, none, none, some w1471, none, none,
  none, none, none, none, none, none, none, none, some w1492, none, none, none,
  none, none, none, none, none, none, none, some w1493, none, none, none, none,
  none, none, none, none, none, none, some w1530, none, none, none, none, none,
  none, none, none, none, none, some w1563, none, none, none, none, none, none,
  none, none, none, none, none, some w942, some w1090, some w209, some w14, some w1764, some w1976, some w290,
  some w2504, some w141, none, none, some w17, some w2249, some w15, some w4998, some w1975, some w292, some w1201, some w142,
  none, none, none, some w158, some w111, some w554, none, some w957, some w16, some w92, none, none,
  none, none, some w73, some w22, some w1322, some w15180, some w162, some w365, none, none, none, none,
  none, some w752, some w2445, none, none, none, none, none, none, none, none, none,
  some w862, some w2602, none, none, none, none, none, none, none, none, none, some w1053,
  some w2345, none, none, none, none, none, none, none, none, none, some w1129, some w2347,
  none, none, none, none, none, none, none, none, none, some w1202, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w5205, none, none,
  none, none, some w1615, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w2432
]
private def group15_pathWords9 : PathTable 10 := ⟨#[
  0, 157463045425, 251665994785, 320385471265, 371390562865, 444690879265, 0, 0, 654820287265,
  728121033265, 0, 0, 0, 320385471250, 0, 444690879250, 0, 0,
  654820287250, 0, 0, 0, 0, 298089816595, 371390562835, 0, 0,
  0, 654820286995, 728121033235, 0, 0, 0, 0, 371390558500, 444690731860,
  0, 0, 654820184740, 728121028900, 0, 0, 0, 0, 0,
  444690866485, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517984097110, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591164159335, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662533527160, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 704931784585,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157361, 14335646241, 18630613537, 23211909921, 27793179185, 32374018849, 36344996641,
  40926263841, 45507564321, 0, 0, 15729124674, 20024091954, 23211909906, 27793179954, 32374018834,
  36344996626, 40926267954, 45507564306, 0, 0, 0, 18630613539, 23211909651, 27793179155,
  0, 36344996371, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32373871444, 36344894116, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793170741, 32374006069, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373871446, 36947759958, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945605991, 41408345447, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373881976, 44058236536,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506821001, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1164413346, 0, 0,
  0, 0, 2557891346, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2557891364
]⟩

private def group15_seed9 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18588753740567, group15_pathWords9, 3, [1, 3, 8]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group15_pathWords9.checked 18588753740567 = true from checked_of_cells (cells := group15_pathCells9) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells10 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w1235, some w592, some w1262, none, none, some w152, some w13, none, none,
  none, some w1234, some w591, some w1261, none, none, some w151, some w12, none, none, none, some w25,
  none, none, none, none, some w541, none, none, none, none, none, some w77, some w490,
  none, none, some w6570, none, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w942, some w1090, some w209, some w14, some w1142, some w1976, some w290,
  some w80, some w141, none, none, some w183, some w2249, some w15, some w1128, some w1975, some w292, some w85, some w142,
  none, none, none, some w158, some w111, none, none, some w957, some w2079, none, none, none,
  none, none, some w264, some w168, some w1322, some w15180, some w13113, none, none, none, none, none,
  none, some w752, some w169, none, none, none, none, none, none, none, none, none,
  some w862, some w174, none, none, none, none, none, none, none, none, none, some w1053,
  some w167, none, none, none, none, none, none, none, none, none, some w1129, some w161,
  none, none, none, none, none, none, none, none, none, some w1202, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w5205, some w829, some w312,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1724, some w1841, none, none, none, none,
  none, none, none, none, none, some w5486
]
private def group15_pathWords10 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 320385471265, 371390563105, 444690879265, 0, 0, 654820287265,
  728121033505, 0, 0, 0, 320385471250, 371390563090, 444690879250, 0, 0,
  654820287250, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 654820286995, 0, 0, 0, 0, 0, 371390554420, 444690731860,
  0, 0, 654820184740, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157361, 14335646241, 18630613537, 23211909921, 27793179425, 32374018849, 36344996641,
  40926266145, 45507564321, 0, 0, 14049315234, 20024091954, 23211909906, 27793179410, 32374018834,
  36344996626, 40926266130, 45507564306, 0, 0, 0, 18630613539, 23211909651, 0,
  0, 36344996371, 40926267939, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 32373871444, 36344894116, 40926261924, 0, 0, 0, 0, 0,
  0, 27793170741, 32373871429, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373871446, 36945605718, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945605991, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373881976, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506821001, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1164413346, 1450744370, 1737073426,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450744372, 1737073204, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737073205
]⟩

private def group15_seed10 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18588753740583, group15_pathWords10, 3, [1, 3, 4, 5]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group15_pathWords10.checked 18588753740583 = true from checked_of_cells (cells := group15_pathCells10) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells11 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w697, some w592, none, some w4199, none, some w2615, some w13, none, none,
  none, none, some w591, none, some w6200, none, none, some w12, none, none, none, some w25,
  some w19400, none, some w5893, none, some w541, none, none, none, none, none, some w77, none,
  some w15604, none, none, none, none, none, none, none, none, some w66, some w31154, none,
  some w13407, some w3332, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w25752, none, some w209, some w1282, some w1142, none, some w7364,
  some w80, some w449, none, none, some w25957, some w7853, some w26434, some w1128, some w6472, some w28146, some w85, some w204,
  none, none, none, some w6891, some w111, none, some w6127, some w957, some w2079, none, none, none,
  none, none, some w264, some w168, some w2890, some w18713, some w15299, some w5599, none, none, none, none,
  none, some w308, some w169, some w18604, some w4806, some w5052, none, none, none, none, none, none,
  some w27406, some w174, none, none, none, none, none, none, none, none, none, some w28142,
  some w167, none, none, none, none, none, none, none, none, none, some w28836, some w161,
  none, none, none, none, none, none, none, none, none, some w29434, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w1786, none, none, none, some w2163, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w8429
]
private def group15_pathWords11 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816625, 371390563105, 0, 517982078305, 0, 654820287025,
  728121033505, 0, 0, 0, 0, 371390563090, 0, 517984313650, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 363621474595, 0, 517984313635,
  0, 654820286995, 0, 0, 0, 0, 0, 371390554420, 0,
  517982066260, 0, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 517984166245, 0, 654815996485, 728120763205, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9473460065, 0, 18630613537, 23211909681, 27793179425, 0, 36344996401,
  40926266145, 45507564593, 0, 0, 14136407570, 20024090930, 22726342162, 27793179410, 32374019602,
  36947976498, 40926266130, 45507564594, 0, 0, 0, 20024090915, 23211909651, 0,
  32374019603, 36344996371, 40926267939, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 32373872212, 36945729108, 40925999780, 45507547700, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36340705861, 40925995845, 45507547973, 0, 0, 0,
  0, 0, 0, 32374010390, 36945605718, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36947829095, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41409451640, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44075935625, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450744353, 0, 0,
  0, 2557891633, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2557875013
]⟩

private def group15_seed11 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18313875834407, group15_pathWords11, 3, [0, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group15_pathWords11.checked 18313875834407 = true from checked_of_cells (cells := group15_pathCells11) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells12 : List (Option (WordWitness 10)) := [
  none, none, some w166, some w697, some w3555, none, some w2361, none, some w2615, none, none, none,
  some w5600, none, some w3554, none, some w2360, none, none, some w50, none, none, none, some w25,
  some w1010, none, some w2614, none, some w541, some w56, none, none, none, none, some w5058, none,
  some w265, none, none, none, none, none, none, none, none, some w4841, some w19593, none,
  some w4860, some w374, none, none, none, none, none, none, some w4853, none, none, none,
  none, none, none, none, none, none, none, some w4856, none, none, none, none,
  none, none, none, none, none, none, some w5352, none, none, none, none, none,
  none, none, none, none, none, some w5629, none, none, none, none, none, none,
  none, none, none, none, none, some w430, none, some w2881, some w1282, none, some w6923, some w2983,
  some w3850, none, none, none, some w18045, some w2880, some w12825, some w2076, some w4585, some w2982, some w124, some w88,
  none, none, none, some w158, some w111, some w2288, none, some w957, some w123, some w93, none, none,
  none, none, some w563, some w5537, some w1374, some w1143, some w8576, some w546, none, none, none, none,
  none, some w675, some w5548, some w7904, some w564, some w1274, none, none, none, none, none, none,
  some w18504, some w5834, none, none, none, none, none, none, none, none, none, some w28133,
  some w6495, none, none, none, none, none, none, none, none, none, some w28823, some w6508,
  none, none, none, none, none, none, none, none, none, some w29407, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w2736, none, none, none,
  some w611, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w5498
]
private def group15_pathWords12 : PathTable 10 := ⟨#[
  0, 0, 217592587585, 298089816625, 363621475105, 0, 517984314145, 0, 654820287025,
  0, 0, 0, 211617810850, 0, 363621475090, 0, 517984314130, 0,
  0, 728121033010, 0, 0, 0, 298089816595, 371390562595, 0, 517981947235,
  0, 654820286995, 728121032995, 0, 0, 0, 0, 371390554900, 0,
  517981943380, 0, 0, 0, 0, 0, 0, 0, 0,
  444690739525, 517984035685, 0, 654817962565, 728120893765, 0, 0, 0, 0,
  0, 0, 517982065750, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591131657575, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662013499000, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696611334025,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 0, 20024091425, 23211909681, 0, 32374019633, 36947976993,
  40926267937, 0, 0, 0, 14621975570, 20024091410, 23211910162, 27793178930, 32374019634,
  36947976978, 40926265650, 45507564562, 0, 0, 0, 18630613539, 23211909651, 27793178915,
  0, 36344996371, 40926265635, 45507564563, 0, 0, 0, 0, 23211909652,
  27793171220, 32373880404, 36945606228, 40926122660, 45507555860, 0, 0, 0, 0,
  0, 27793170757, 32373879109, 36342671941, 40926126405, 45507555653, 0, 0, 0,
  0, 0, 0, 32374002230, 36945728598, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36947698535, 41375843687, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41407362680, 43538208376,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44042512265, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1450744355,
  0, 0, 0, 2557891603, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2557882693
]⟩

private def group15_seed12 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18313875837455, group15_pathWords12, 3, [2, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group15_pathWords12.checked 18313875837455 = true from checked_of_cells (cells := group15_pathCells12) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells13 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w3555, none, some w2361, none, some w152, some w11, none, none,
  none, some w2, some w3554, none, some w2360, none, some w151, none, none, none, none, some w25,
  some w195, none, none, none, some w541, some w0, none, none, none, none, some w7, none,
  some w265, none, none, none, none, none, none, none, none, some w4, some w4643, none,
  some w4860, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w4560, none, some w2881, some w14, none, some w6923, none,
  none, none, none, none, none, some w2880, some w15, none, some w4585, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w73, none, some w1374, none, none, none, none, none, none, none,
  none, none, some w21, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w5479, none, some w17286,
  some w1786, none, some w1814, none, none, none, none, none, none, some w12478, some w829, none,
  some w3260, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w4308, none, some w515, none, none, none,
  none, none, none, none, none, none, some w1139
]
private def group15_pathWords13 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 363621475105, 0, 517984314145, 0, 654820287265,
  728121033265, 0, 0, 0, 298089816850, 363621475090, 0, 517984314130, 0,
  654820287250, 0, 0, 0, 0, 298089816595, 371390562835, 0, 0,
  0, 654820286995, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517981943380, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517984097125, 0, 654817962565, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9841440305, 0, 20024091425, 23211909921, 0, 32374019633, 0,
  0, 0, 0, 0, 0, 20024091410, 23211909906, 0, 32374019634,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211909924,
  0, 32373880404, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 32373936709, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 714634801, 0, 1251505713, 1450744353, 0, 1985258273,
  0, 0, 0, 0, 0, 0, 1251505714, 1450744370, 0,
  1985258258, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450744356, 0, 2023371044, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2023371333
]⟩

private def group15_seed13 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18588753744407, group15_pathWords13, 2, [0, 1, 3, 4, 6]⟩
  ears := ⟨#[

]⟩
  edges := 18
  validPaths := (show group15_pathWords13.checked 18588753744407 = true from checked_of_cells (cells := group15_pathCells13) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells14 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w592, some w3182, none, some w2697, some w152, some w13, none, none,
  none, some w2, some w591, some w1982, none, some w1880, some w151, some w12, none, none, none, some w25,
  none, some w5608, none, some w5901, some w541, none, none, none, none, none, some w77, none,
  none, some w311, none, none, none, none, none, none, none, some w66, none, some w31695,
  none, none, none, none, none, none, none, none, some w74, none, some w3567, some w2406,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w209, some w14, some w1142, none, some w290,
  some w80, some w449, none, none, some w183, some w51, some w15, some w1128, none, some w292, some w85, some w204,
  none, none, none, some w158, some w111, some w7865, none, some w957, some w15346, none, none, none,
  none, none, some w264, some w168, none, some w2296, some w928, none, none, none, none, none,
  none, some w308, some w169, some w958, some w13099, some w3691, none, none, none, none, none, none,
  some w336, some w174, some w3164, some w3176, none, none, none, none, none, none, none, some w385,
  some w167, none, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1021, some w24870, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w24862
]
private def group15_pathWords14 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 371390563105, 434918561905, 0, 591131858545, 654820287265,
  728121033505, 0, 0, 0, 298089816850, 371390563090, 434926880530, 0, 591149754130,
  654820287250, 728121033490, 0, 0, 0, 298089816595, 0, 435043201315, 0,
  591167648035, 654820286995, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 591147398740, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 591165265765, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 654733620310, 728115590230, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613537, 23211909921, 27793179425, 0, 36344996641,
  40926266145, 45507564593, 0, 0, 14049315234, 18630613554, 23211909906, 27793179410, 0,
  36344996626, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 27190200083,
  0, 36344996371, 41411834147, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 0, 36945622612, 41391584852, 0, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36946712421, 40920851269, 45507224389, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 40920822870, 45507228758, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2271560466, 2588239634, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2588090744
]⟩

private def group15_seed14 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18588753773095, group15_pathWords14, 3, [1, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group15_pathWords14.checked 18588753773095 = true from checked_of_cells (cells := group15_pathCells14) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells15 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, some w1927, none, some w1752, some w152, none, none, none,
  some w26, some w2, some w769, some w1926, none, some w1751, some w151, some w50, none, none, none, some w25,
  some w1010, some w2996, none, some w2560, some w541, some w56, none, none, none, none, some w27, none,
  none, some w426, none, none, none, none, none, none, none, some w31, none, some w31689,
  none, none, none, none, none, none, none, none, some w34, none, some w2461, some w457,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w209, some w2250, some w18288, none, some w290,
  some w3167, none, none, none, none, some w51, some w2331, some w2076, none, some w292, some w3290, some w88,
  none, none, none, some w158, some w111, some w2288, none, some w957, some w123, some w93, none, none,
  none, none, some w563, some w82, none, some w1522, some w1226, none, none, none, none, none,
  none, some w675, some w86, some w1218, some w3676, some w739, none, none, none, none, none, none,
  some w725, some w90, some w761, some w1434, none, none, none, none, none, none, none, some w781,
  some w113, none, none, none, none, none, none, none, none, none, some w768, some w114,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1295,
  some w611, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w24858
]
private def group15_pathWords15 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 435043201825, 0, 591167648545, 654820287265,
  0, 0, 0, 251665994770, 298089816850, 371390562610, 435043201810, 0, 591167648530,
  654820287250, 728121033010, 0, 0, 0, 298089816595, 371390562595, 434885007475, 0,
  591129761395, 654820286995, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 591129704020, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 591163176805, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 654775030870, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630613537, 22726341409, 27190200113, 0, 36344996641,
  41411834657, 0, 0, 0, 0, 18630613554, 22726341394, 27793178930, 0,
  36344996626, 41411834642, 45507564562, 0, 0, 0, 18630613539, 23211909651, 27793178915,
  0, 36344996371, 40926265635, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 0, 36945753684, 41373890132, 0, 0, 0, 0, 0,
  0, 27793170757, 32373940549, 36945606501, 40923439429, 45507354949, 0, 0, 0,
  0, 0, 0, 32373871702, 36946711638, 40922911830, 45507351638, 0, 0,
  0, 0, 0, 0, 0, 36945610087, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373947512, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507869577, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2271559971, 2557891603, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2587960184
]⟩

private def group15_seed15 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18588753871375, group15_pathWords15, 3, [2, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group15_pathWords15.checked 18588753871375 = true from checked_of_cells (cells := group15_pathCells15) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells16 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w415, some w1927, none, some w1752, some w152, some w11, none, none,
  none, some w2, none, some w1926, none, some w1751, some w151, none, none, none, none, some w25,
  some w195, none, none, none, some w541, some w0, none, none, none, none, some w7, none,
  none, some w426, none, none, none, none, none, none, none, some w4, none, some w2265,
  none, none, none, none, none, none, none, none, some w5, none, some w5626, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w209, some w2250, some w1764, none, some w290,
  some w3167, some w41, none, none, some w17, some w51, some w2331, some w7323, none, some w292, some w3290, none,
  none, none, none, some w158, some w111, some w554, none, some w957, some w16, some w92, none, none,
  none, none, some w73, some w22, none, some w1522, some w1226, none, none, none, none, none,
  none, some w87, some w21, some w1218, some w7940, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w523, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w12477,
  some w9104, none, none, some w14634, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w4308, none, none, some w6063, none, none,
  none, none, none, none, none, none, none, some w631
]
private def group15_pathWords16 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390562865, 435043201825, 0, 591167648545, 654820287265,
  728121033265, 0, 0, 0, 298089816850, 0, 435043201810, 0, 591167648530,
  654820287250, 0, 0, 0, 0, 298089816595, 371390562835, 0, 0,
  0, 654820286995, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591129704020, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591164159845, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 654765630550, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613537, 22726341409, 27793179185, 0, 36344996641,
  41411834657, 45507564577, 0, 0, 15729124674, 18630613554, 22726341394, 27190200114, 0,
  36344996626, 41411834642, 0, 0, 0, 0, 18630613539, 23211909651, 27793179155,
  0, 36344996371, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36945753684, 41373890132, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36945606501, 40922851909, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1251504929, 1450419233, 0, 0,
  2271562273, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450744356, 0, 0, 2309191252, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309165637
]⟩

private def group15_seed16 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18588753871383, group15_pathWords16, 3, [0, 3, 4, 7]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group15_pathWords16.checked 18588753871383 = true from checked_of_cells (cells := group15_pathCells16) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells17 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w592, some w1927, none, some w1752, some w152, some w13, none, none,
  none, some w2, some w591, some w1926, none, some w1751, some w151, some w12, none, none, none, some w25,
  none, none, none, none, some w541, none, none, none, none, none, some w77, none,
  none, some w426, none, none, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, none, some w5626, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w209, some w2250, some w1142, none, some w290,
  some w80, some w449, none, none, some w183, some w51, some w2331, some w1128, none, some w292, some w85, some w204,
  none, none, none, some w158, some w111, none, none, some w957, some w2079, none, none, none,
  none, none, some w264, some w168, none, some w1522, some w1226, none, none, none, none, none,
  none, some w308, some w169, some w1218, some w7940, none, none, none, none, none, none, none,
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
private def group15_pathWords17 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 371390563105, 435043201825, 0, 591167648545, 654820287265,
  728121033505, 0, 0, 0, 298089816850, 371390563090, 435043201810, 0, 591167648530,
  654820287250, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 654820286995, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 591129704020, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 654765630550, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613537, 22726341409, 27793179425, 0, 36344996641,
  40926266145, 45507564593, 0, 0, 14049315234, 18630613554, 22726341394, 27793179410, 0,
  36344996626, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 0,
  0, 36344996371, 40926267939, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 0, 36945753684, 41373890132, 0, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36945606501, 40922851909, 0, 0, 0, 0,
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

private def group15_seed17 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18588753871399, group15_pathWords17, 3, [1, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 16
  validPaths := (show group15_pathWords17.checked 18588753871399 = true from checked_of_cells (cells := group15_pathCells17) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells18 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, some w152, none, none, none,
  some w26, some w2, some w769, none, some w6552, none, some w151, some w50, none, none, none, none,
  some w1010, none, some w6199, none, some w6217, some w56, none, none, none, none, some w27, none,
  none, none, some w598, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w6211, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w9193, some w130, some w139, some w14, none, none, some w290,
  some w2985, none, none, none, some w7304, some w51, some w15, some w2076, some w7344, some w292, some w6950, some w88,
  none, none, none, none, some w1598, some w2288, some w6465, none, some w6160, some w93, none, none,
  none, none, some w201, some w82, none, none, some w2986, some w1009, none, none, none, none,
  none, some w239, some w86, none, some w1057, none, none, none, none, none, none, none,
  some w232, some w90, some w7392, none, none, none, none, none, none, none, none, some w268,
  some w113, none, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w3260, none, some w398, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2871
]
private def group15_pathWords18 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 654820287265,
  0, 0, 0, 251665994770, 298089816850, 371390562610, 0, 508226535730, 0,
  654820287250, 728121033010, 0, 0, 0, 0, 371390562595, 0, 508226535715,
  0, 662589374755, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 662265427540, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 653140837735, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9567561601, 15729124673, 18630613553, 23211909921, 0, 0, 36344996641,
  40926267953, 0, 0, 0, 15642032146, 18630613554, 23211909906, 27793178930, 31764158482,
  36344996626, 41411835922, 45507564562, 0, 0, 0, 0, 23211910163, 27793178915,
  31764158483, 0, 41411835923, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 0, 0, 41390995028, 43790136916, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 0, 41391589221, 0, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 40821302358, 0, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 0, 0,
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

private def group15_seed18 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451316883983, group15_pathWords18, 3, [1, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group15_pathWords18.checked 18451316883983 = true from checked_of_cells (cells := group15_pathCells18) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells19 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w415, none, some w2180, none, some w2228, some w11, none, none,
  none, some w2, none, none, some w2179, none, some w2227, none, none, none, none, some w25,
  some w195, none, none, none, some w541, some w0, none, none, none, none, some w7, none,
  none, none, some w215, none, none, none, none, none, none, some w4, none, none,
  some w2366, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w15664, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, some w14886, some w1318, some w14, none, none, none,
  some w3850, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w158, some w111, none, none, none, some w16, none, none, none,
  none, none, some w73, none, none, none, some w1587, none, none, none, none, none,
  none, none, none, none, some w1160, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w8378, some w295,
  some w11067, none, none, none, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2063, some w2736, none, none, none,
  some w4546, none, none, none, none, none, some w1990, none, none, none, some w3133, none,
  none, none, none, none, none, none, none, none, some w24655
]
private def group15_pathWords19 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390562865, 0, 508226536225, 0, 662589375265,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 508226536210, 0,
  662589375250, 0, 0, 0, 0, 298089816595, 371390562835, 0, 0,
  0, 654820286995, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 661982312020, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662533539685, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 653659882855, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15156464161, 18630588961, 23211909921, 0, 0, 0,
  40926267937, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 18630613539, 23211909651, 0,
  0, 0, 40926265875, 0, 0, 0, 0, 0, 23211909924,
  0, 0, 0, 41376314964, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 41373894501, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 947278881, 1164411681, 1420395297, 0, 0,
  0, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1164413347, 1450744355,
  0, 0, 0, 2557891619, 0, 0, 0, 0, 0,
  1450717476, 0, 0, 0, 2587391572, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2553358917
]⟩

private def group15_seed19 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18588762128919, group15_pathWords19, 2, [0, 2, 3, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 18
  validPaths := (show group15_pathWords19.checked 18588762128919 = true from checked_of_cells (cells := group15_pathCells19) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells20 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w592, none, some w2180, none, some w2228, some w13, none, none,
  none, some w2, some w591, none, some w2179, none, some w2227, some w12, none, none, none, some w25,
  none, none, none, none, some w541, none, none, none, none, none, some w77, none,
  none, none, some w215, none, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, some w15664, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w18014, some w14886, some w1318, some w14, some w1142, some w7883, some w290,
  some w80, some w3296, none, none, some w183, some w51, some w15, some w1128, some w5542, some w292, some w85, some w3295,
  none, none, none, some w158, some w111, none, none, some w957, some w2079, none, none, none,
  none, none, some w264, some w168, none, none, some w1587, some w1130, none, none, none, none,
  none, some w308, some w169, none, some w1160, none, none, none, none, none, none, none,
  some w336, some w174, some w18852, none, none, none, none, none, none, none, none, some w385,
  some w167, none, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1498, none, none,
  none, none, some w3810, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w3133
]
private def group15_pathWords20 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 371390563105, 0, 508226536225, 0, 662589375265,
  728121033505, 0, 0, 0, 298089816850, 371390563090, 0, 508226536210, 0,
  662589375250, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 654820286995, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 0, 661982312020, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 653659882855, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11347064881, 15156464161, 18630588961, 23211909921, 27793179425, 31764158513, 36344996641,
  40926266145, 44114084641, 0, 0, 14049315234, 18630613554, 23211909906, 27793179410, 31764158514,
  36344996626, 40926266130, 44114084626, 0, 0, 0, 18630613539, 23211909651, 0,
  0, 36344996371, 40926267939, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 0, 0, 41376314964, 43507021396, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 0, 41373894501, 0, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 40853742678, 0, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1164411666, 0, 0,
  0, 0, 2557891634, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2587391572
]⟩

private def group15_seed20 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18588762128935, group15_pathWords20, 3, [1, 3, 8]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group15_pathWords20.checked 18588762128935 = true from checked_of_cells (cells := group15_pathCells20) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells21 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, none, some w152, none, none, none,
  some w26, some w2, some w769, none, some w8684, none, some w151, some w50, none, none, none, some w25,
  some w1010, none, some w11688, none, some w541, some w56, none, none, none, none, some w27, none,
  some w699, none, none, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, some w813, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w209, some w14, some w3059, some w275, some w290,
  some w3850, none, none, none, none, some w51, some w15, some w3151, some w289, some w292, some w124, some w88,
  none, none, none, some w158, some w111, some w5810, some w1158, some w957, some w123, some w93, none, none,
  none, none, some w563, some w986, some w3662, none, none, none, none, none, none, none,
  none, some w675, some w86, none, none, none, none, none, none, none, none, none,
  some w725, some w90, some w4811, some w2081, none, none, none, none, none, none, none, some w781,
  some w113, none, none, none, none, none, none, none, none, none, some w768, some w114,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, none, some w17215, none,
  none, none, none, none, some w7803, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w14689
]
private def group15_pathWords21 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 0, 654820287265,
  0, 0, 0, 251665994770, 298089816850, 371390562610, 0, 508292645170, 0,
  654820287250, 728121033010, 0, 0, 0, 298089816595, 371390562595, 0, 508292645155,
  0, 654820286995, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  508292641300, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662265157750, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630613537, 23211909921, 27788616481, 31768290081, 36344996641,
  40926267937, 0, 0, 0, 0, 18630613554, 23211909906, 27788616466, 31768290066,
  36344996626, 40926265650, 45507564562, 0, 0, 0, 18630613539, 23211909651, 27788616211,
  31768289811, 36344996371, 40926265635, 45507564563, 0, 0, 0, 0, 23211909652,
  27256304148, 31768289812, 0, 0, 0, 0, 0, 0, 0,
  0, 27793170757, 32373940549, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373871702, 36946711638, 41373948022, 43789867126, 0, 0,
  0, 0, 0, 0, 0, 36945610087, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373947512, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507869577, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 849970497, 0, 0, 0, 0,
  0, 2555683617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2555683347
]⟩

private def group15_seed21 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18588787294735, group15_pathWords21, 3, [0, 2, 8]⟩
  ears := ⟨#[

]⟩
  edges := 14
  validPaths := (show group15_pathWords21.checked 18588787294735 = true from checked_of_cells (cells := group15_pathCells21) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells22 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w697, some w592, none, none, some w1733, some w2615, some w13, none, none,
  some w30118, none, some w591, none, none, some w5078, none, some w12, none, none, none, some w25,
  some w30424, none, none, some w5077, some w541, some w19897, none, none, none, none, some w77, none,
  none, none, none, some w5367, none, none, none, none, none, some w66, none, none,
  none, some w32654, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, some w1406, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w2591, none, some w209, some w1282, some w1142, some w3980, some w7364,
  some w80, some w449, none, none, some w1898, some w683, some w5525, some w1128, some w10176, some w27781, some w85, some w15413,
  none, none, none, some w678, some w111, some w26874, some w10175, some w957, some w2079, some w15414, none, none,
  none, none, some w2593, some w168, none, none, none, some w1588, none, none, none, none,
  none, some w3393, some w169, none, none, some w7966, none, none, none, none, none, none,
  some w3400, some w174, none, some w29435, none, none, none, none, none, none, none, some w2811,
  some w167, some w2349, none, none, none, none, none, none, none, none, some w2761, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w14635,
  none, some w5795, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1595
]
private def group15_pathWords22 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816625, 371390563105, 0, 0, 581519485585, 654820287025,
  728121033505, 0, 0, 213011289250, 0, 371390563090, 0, 0, 581519970610,
  0, 728121033490, 0, 0, 0, 298089816595, 371389966915, 0, 0,
  581519970595, 654820286995, 705825378595, 0, 0, 0, 0, 371390554420, 0,
  0, 0, 0, 696616777300, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 705215170405, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 726154892920, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9468016785, 0, 18630613537, 23211909681, 27793179425, 31763671697, 36344996401,
  40926266145, 45507564593, 0, 0, 14049315090, 18630611250, 23211910194, 27793179410, 31764156722,
  36344998162, 40926266130, 44114086162, 0, 0, 0, 18630611235, 23211909651, 27792583235,
  31764156707, 36344996371, 40926267939, 44114086163, 0, 0, 0, 0, 23211872820,
  27793170740, 0, 0, 0, 43513312852, 0, 0, 0, 0,
  0, 27792581445, 32373871429, 0, 0, 43538548581, 0, 0, 0,
  0, 0, 0, 32364442710, 36945605718, 0, 44075948150, 0, 0,
  0, 0, 0, 0, 0, 36794746215, 41373877607, 45384680807, 0,
  0, 0, 0, 0, 0, 0, 0, 38960125560, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2271562275, 0, 2844222787, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2721339000
]⟩

private def group15_seed22 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18314144268839, group15_pathWords22, 3, [2, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group15_pathWords22.checked 18314144268839 = true from checked_of_cells (cells := group15_pathCells22) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells23 : List (Option (WordWitness 10)) := [
  none, some w10370, some w4834, some w697, some w30427, none, none, some w2091, some w2615, some w2620, none, none,
  some w5600, none, some w769, none, none, some w2090, none, some w2619, none, none, none, some w25,
  some w1010, none, none, some w2837, some w541, some w56, none, none, none, none, some w5058, none,
  none, none, none, some w419, none, none, none, none, none, some w4841, none, none,
  none, some w19890, none, none, none, none, none, none, some w4853, none, none, none,
  none, none, none, none, none, none, none, some w4856, none, none, none, none,
  none, none, none, none, none, none, some w5352, some w446, none, none, none, none,
  none, none, none, none, none, some w5629, none, none, none, none, none, none,
  none, none, none, none, none, some w1309, none, some w116, some w1282, some w26882, some w3833, some w7364,
  some w3850, some w29457, none, none, some w613, some w121, some w12825, some w2076, some w3661, some w18623, some w124, some w88,
  none, none, none, some w158, some w111, some w2288, some w6118, some w957, some w123, some w93, none, none,
  none, none, some w656, some w5537, none, none, none, some w1036, none, none, none, none,
  none, some w773, some w5548, none, none, some w1110, none, none, none, none, none, none,
  some w832, some w5834, none, some w29408, none, none, none, none, none, none, none, some w870,
  some w6495, some w795, none, none, none, none, none, none, none, none, some w972, some w6508,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1295,
  none, some w12682, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2529
]
private def group15_pathWords23 : PathTable 10 := ⟨#[
  0, 181553039665, 247084698145, 298089816625, 371390097985, 0, 0, 581519971105, 654820287025,
  705825379105, 0, 0, 211617810850, 0, 371390562610, 0, 0, 581519971090,
  0, 705825379090, 0, 0, 0, 298089816595, 371390562595, 0, 0,
  581519354515, 654820286995, 728121032995, 0, 0, 0, 0, 371390554900, 0,
  0, 0, 0, 696113460820, 0, 0, 0, 0, 0,
  444690739525, 0, 0, 0, 704680396645, 0, 0, 0, 0,
  0, 0, 517982065750, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591131657575, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662013499000, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696611334025,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9555109185, 0, 18630611745, 23211909681, 27792714305, 31764157217, 36344996401,
  40926267937, 44114086193, 0, 0, 15442793490, 18630611730, 23211910162, 27793178930, 31764157202,
  36344998194, 40926265650, 45507564562, 0, 0, 0, 18630613539, 23211909651, 27793178915,
  31763540627, 36344996371, 40926265635, 45507564563, 0, 0, 0, 0, 23211880980,
  27793171220, 0, 0, 0, 43546867284, 0, 0, 0, 0,
  0, 27792712005, 32373879109, 0, 0, 43507091301, 0, 0, 0,
  0, 0, 0, 32366531670, 36945728598, 0, 44042524790, 0, 0,
  0, 0, 0, 0, 0, 36828169575, 41375843687, 45418104167, 0,
  0, 0, 0, 0, 0, 0, 0, 39494899320, 43538208376,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507869577, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2271559971, 0, 2757130387, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2719241848
]⟩

private def group15_seed23 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18314949575183, group15_pathWords23, 3, [2, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group15_pathWords23.checked 18314949575183 = true from checked_of_cells (cells := group15_pathCells23) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells24 : List (Option (WordWitness 10)) := [
  none, some w10370, some w1, some w3, some w4400, none, none, some w2091, some w152, some w2620, none, none,
  none, some w2, none, none, none, some w2090, some w151, some w2619, none, none, none, some w25,
  some w195, none, none, none, some w541, some w0, none, none, none, none, some w7, none,
  none, none, none, some w419, none, none, none, none, none, some w4, none, none,
  none, some w3327, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w8497, some w3833, some w290,
  some w3850, some w41, none, none, some w17, some w121, some w15, none, some w3661, some w292, some w1201, some w5292,
  none, none, none, some w158, some w111, some w554, none, some w957, some w16, some w92, none, none,
  none, none, some w156, some w22, none, none, none, some w1036, none, none, none, none,
  none, some w191, some w21, none, none, some w1110, none, none, none, none, none, none,
  some w222, some w23, none, some w6177, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w7793, none, some w1760, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group15_pathWords24 : PathTable 10 := ⟨#[
  0, 181553039665, 251665994785, 298089816865, 371390129185, 0, 0, 581519971105, 654820287265,
  705825379105, 0, 0, 0, 298089816850, 0, 0, 0, 581519971090,
  654820287250, 705825379090, 0, 0, 0, 298089816595, 371390562835, 0, 0,
  0, 654820286995, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 696113460820, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 704932054885, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27792745505, 31764157217, 36344996641,
  40926267937, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 0, 31764157202,
  36344996626, 40926267954, 44114086194, 0, 0, 0, 18630613539, 23211909651, 27793179155,
  0, 36344996371, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 0, 0, 43546867284, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 0, 0, 43507091301, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 0, 44058253430, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2271562290, 0, 2844222786, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group15_seed24 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18589827482135, group15_pathWords24, 3, [1, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group15_pathWords24.checked 18589827482135 = true from checked_of_cells (cells := group15_pathCells24) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells25 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1629, some w231, some w1558, none, none, some w11, none, none,
  some w30114, some w2, none, none, some w1117, none, some w31929, none, none, none, none, some w9414,
  some w1252, some w63, none, none, some w31925, some w0, none, none, none, none, some w7, none,
  some w31167, none, some w122, none, none, none, none, none, none, some w4, none, none,
  none, some w1177, none, none, none, none, none, none, some w31162, none, none, none,
  none, none, none, none, none, none, none, some w31709, none, none, none, none,
  none, none, none, none, none, none, some w32239, none, none, none, none, none,
  none, none, none, none, none, some w32676, none, none, none, none, none, none,
  none, none, none, none, none, some w25786, none, some w139, some w14, some w987, some w1466, some w2123,
  some w353, some w41, none, none, some w17, some w7310, some w15, none, some w27416, some w1693, some w363, none,
  none, none, none, some w7851, some w14989, some w1321, some w424, some w27716, some w16, some w92, none, none,
  none, none, some w26597, some w22, some w27415, some w502, some w1325, some w1506, none, none, none, none,
  none, some w87, some w21, none, some w1709, some w1676, none, none, none, none, none, none,
  some w27412, some w28159, none, none, none, none, none, none, none, none, none, some w28158,
  some w28864, none, none, none, none, none, none, none, none, none, some w28863, some w29494,
  none, none, none, none, none, none, none, none, none, some w29493, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2063, none, none, none, none,
  some w4546, none, none, none, none, none, none, none, none, none, some w24896
]
private def group15_pathWords25 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361375565665, 444690940465, 517983061345, 0, 0,
  728121033265, 0, 0, 212190471490, 298089816850, 0, 0, 517983003970, 0,
  654816027970, 0, 0, 0, 0, 299196965155, 361337686435, 444690940435, 0,
  0, 654815937955, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517985407780, 0, 654820651300, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120767045, 0, 0, 0, 0,
  0, 0, 517985280790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591183098215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662836549240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 709780137865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9758672737, 0, 18630613553, 23211909921, 27793183777, 32374080049, 36946724193,
  40926290721, 45507564577, 0, 0, 15729124674, 18699810322, 23211909906, 0, 32374087986,
  36946666818, 40926290706, 0, 0, 0, 0, 18699810323, 24319058211, 27793183779,
  32374080019, 36340647331, 40926265875, 45507564579, 0, 0, 0, 0, 24319058212,
  27793174820, 32374087972, 36345360676, 40926290724, 45507547940, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 40925999685, 45507547717, 0, 0, 0,
  0, 0, 0, 32374080022, 36948943638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36948943207, 41427284327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41427277432, 44361258616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44361148297, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1164413347, 0,
  0, 0, 0, 2557891619, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2589332260
]⟩

private def group15_seed25 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001070601751, group15_pathWords25, 3, [2, 3, 8]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group15_pathWords25.checked 19001070601751 = true from checked_of_cells (cells := group15_pathCells25) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells26 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, some w231, none, some w499, some w3720, some w11, none, none,
  some w26, some w2, some w285, some w788, none, some w549, some w3719, some w50, none, none, none, none,
  none, some w63, none, some w31716, none, some w0, none, none, none, none, some w27, some w6193,
  none, some w6209, some w550, none, none, none, none, none, none, some w31, none, some w4414,
  none, none, none, none, none, none, none, none, some w34, some w7477, some w31901, some w506,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w51, none, some w1343, none, some w8538, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w82, none, some w997, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w90, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w14476, none, some w312,
  none, some w4314, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1569, none, some w6403, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1866
]
private def group15_pathWords26 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 444690940465, 0, 591147787585, 654820651585,
  728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 444690940210, 0, 591146538610,
  654820651330, 728121033010, 0, 0, 0, 0, 0, 444690940435, 0,
  591185519635, 0, 728121033235, 0, 0, 0, 0, 371390558740, 436635902740,
  0, 591185519380, 654820651540, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 591146526565, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591183032950, 654751906390, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 18630613554, 0, 27793183762, 0,
  36345360706, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  27793175060, 0, 36345360916, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1094342258, 0, 1737073426,
  0, 2271585042, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073428, 0, 2271585044, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2267223126
]⟩

private def group15_seed26 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001070666271, group15_pathWords26, 2, [1, 3, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group15_pathWords26.checked 19001070666271 = true from checked_of_cells (cells := group15_pathCells26) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells27 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w120, none, some w721, none, some w13, none, none,
  some w26, some w2, some w824, some w119, none, some w549, some w4425, some w12, none, none, none, none,
  none, some w731, none, some w31715, none, some w56, none, none, none, none, some w27, some w6193,
  none, some w6209, some w550, none, none, none, none, none, none, some w31, none, some w4649,
  none, none, none, none, none, none, none, none, some w34, some w13392, some w31894, some w506,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w51, none, some w1845, none, some w15184, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w82, none, some w997, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w90, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w14476, none, some w312,
  none, some w1021, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1569, none, some w6403, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1866
]
private def group15_pathWords27 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 444690940705, 0, 591149754145, 0,
  728121033505, 0, 0, 251665994770, 298089816850, 371390559250, 444690940690, 0, 591146538610,
  654820652050, 728121033490, 0, 0, 0, 0, 0, 444690940195, 0,
  591185518915, 0, 728121032995, 0, 0, 0, 0, 371390558740, 436635902740,
  0, 591185519380, 654820651540, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 591149475685, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591183155830, 654748957270, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 18630613554, 0, 27793175570, 0,
  36345361426, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  27793175060, 0, 36345360916, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1094342258, 0, 1737073426,
  0, 2271560466, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073428, 0, 2271585044, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2267223126
]⟩

private def group15_seed27 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001070666287, group15_pathWords27, 2, [1, 3, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group15_pathWords27.checked 19001070666287 = true from checked_of_cells (cells := group15_pathCells27) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells28 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w120, none, some w721, some w423, some w13, none, none,
  none, some w2, none, some w119, none, none, none, some w12, none, none, none, none,
  none, some w63, none, none, none, some w0, none, none, none, none, some w7, some w15556,
  none, some w15655, some w122, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w13392, none, some w758,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w14867, some w14879, some w6443, some w14, some w448, some w1260, some w5828,
  some w80, some w41, none, none, some w17, some w51, some w15, some w4779, some w1259, some w1199, some w85, some w204,
  none, none, none, some w2286, none, some w2886, some w424, some w2760, some w16, some w92, none, none,
  none, none, some w73, some w22, none, some w502, some w1325, none, none, none, none, none,
  none, some w87, some w21, some w284, none, some w1100, none, none, none, none, none, none,
  some w96, some w23, some w1175, some w1875, none, none, none, none, none, none, none, some w15238,
  some w35, none, none, none, none, none, none, none, none, none, some w15350, some w37,
  none, none, none, none, none, none, none, none, none, some w15417, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, none, some w250, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1140
]
private def group15_pathWords28 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 444690940705, 0, 591149754145, 654820652065,
  728121033505, 0, 0, 0, 298089816850, 0, 444690940690, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 444690940435, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 436635902260,
  0, 591185518900, 654820651300, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591183155830, 0, 728116573270, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10613314609, 14053639969, 18699809329, 23211909921, 27793175585, 32374080289, 36345361441,
  40926266145, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27793183794, 32374080274,
  36946859634, 40926266130, 45507564594, 0, 0, 0, 18699809299, 0, 27289743891,
  32374080019, 36949094931, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36345360676, 40926290724, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650981, 0, 45507285829, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40921805910, 45507294294, 0, 0,
  0, 0, 0, 0, 0, 36948947239, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41427341944, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44362180489, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 0,
  2271560481, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309170262
]⟩

private def group15_seed28 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001070666295, group15_pathWords28, 3, [0, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group15_pathWords28.checked 19001070666295 = true from checked_of_cells (cells := group15_pathCells28) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells29 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, some w499, none, none, none, none,
  some w26, some w2, none, some w788, none, some w549, none, some w50, none, none, none, none,
  none, some w731, none, none, none, some w56, none, none, none, none, some w27, some w6193,
  none, some w6209, some w550, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w7477, none, some w506,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w971, some w130, some w6443, some w14, some w11328, none, some w8558,
  some w353, none, none, none, some w436, some w51, some w15, some w1343, some w1920, some w3842, some w363, some w88,
  none, none, none, some w2286, some w767, some w2886, some w2169, some w2760, some w123, some w93, none, none,
  none, none, some w12843, some w82, some w895, some w997, some w13151, some w9409, none, none, none, none,
  none, some w400, some w86, some w284, none, some w929, none, none, none, none, none, none,
  some w479, some w90, some w774, some w2903, none, none, none, none, none, none, none, some w10246,
  some w113, none, none, none, none, none, none, none, none, none, some w9363, some w114,
  none, none, none, none, none, none, none, none, none, some w10337, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1569, none, some w6403, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w6407
]
private def group15_pathWords29 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 591147787585, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 444690940210, 0, 591146538610,
  0, 728121033010, 0, 0, 0, 0, 0, 444690940195, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 436635902740,
  0, 591185519380, 654820651540, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591183032950, 0, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004881, 15729124673, 18699809329, 23211909921, 27289743921, 0, 36949094961,
  40926290721, 0, 0, 0, 15729124626, 18630613554, 23211909906, 27793183762, 32374079794,
  36946663026, 40926290706, 45507564562, 0, 0, 0, 18699809299, 22567946659, 27289743891,
  32374079779, 36949094931, 40926265635, 45507564563, 0, 0, 0, 0, 24319042324,
  27793175060, 32373940564, 36345360916, 41429705492, 45507293524, 0, 0, 0, 0,
  0, 27793175061, 32373940549, 36946650981, 0, 45507293509, 0, 0, 0,
  0, 0, 0, 32373940566, 36946711638, 40921928790, 45507293526, 0, 0,
  0, 0, 0, 0, 0, 36948939559, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41427219064, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44360214409, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073428, 0, 2271585044, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309169494
]⟩

private def group15_seed29 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001070666319, group15_pathWords29, 3, [3, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group15_pathWords29.checked 19001070666319 = true from checked_of_cells (cells := group15_pathCells29) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells30 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, some w499, none, none, none, none,
  some w26, some w2, none, some w477, none, some w549, none, some w50, none, none, none, none,
  none, some w731, none, none, none, some w56, none, none, none, none, some w27, some w4637,
  none, some w2774, some w550, some w397, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w3877, none, some w506,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w3522, some w130, some w1443, some w14, some w1601, none, some w1575,
  some w353, some w141, none, none, some w11248, some w51, some w15, some w1600, some w851, none, some w363, some w142,
  none, none, none, some w2286, some w767, some w2886, some w2169, some w2760, some w123, some w93, none, none,
  none, none, some w3652, some w82, some w9278, some w997, some w684, some w1276, none, none, none, none,
  none, some w239, some w86, some w284, none, some w929, none, none, none, none, none, none,
  some w232, some w90, some w774, some w1195, none, none, none, none, none, none, none, some w3539,
  some w113, none, none, none, none, none, none, none, none, none, some w3851, some w114,
  none, none, none, none, none, none, none, none, none, some w4383, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1569, none, some w4971, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1866
]
private def group15_pathWords30 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 591147787585, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 444690813970, 0, 591146538610,
  0, 728121033010, 0, 0, 0, 0, 0, 444690940195, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690936340,
  0, 591150871060, 654820651540, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591150715510, 0, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10613306689, 15729124673, 18583488289, 23211909921, 27793183521, 0, 36946929441,
  40926290721, 45507564321, 0, 0, 13226383474, 18630613554, 23211909906, 27793183506, 32373953554,
  0, 40926290706, 45507564306, 0, 0, 0, 18699809299, 22567946659, 27289743891,
  32374079779, 36949094931, 40926265635, 45507564563, 0, 0, 0, 0, 22457905684,
  27793175060, 32374075924, 36345360916, 40926261780, 45507564308, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36946650981, 0, 45507293509, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 40921928790, 45507285846, 0, 0,
  0, 0, 0, 0, 0, 36946919719, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41394901624, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43843135369, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073428, 0, 2271556116, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2267223126
]⟩

private def group15_seed30 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001070666511, group15_pathWords30, 3, [3, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group15_pathWords30.checked 19001070666511 = true from checked_of_cells (cells := group15_pathCells30) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells31 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, some w499, none, none, none, none,
  some w26, some w2, some w730, some w788, none, some w549, some w8059, some w50, none, none, none, some w9414,
  none, some w731, none, some w31708, none, some w56, none, none, none, none, some w27, some w6193,
  some w401, some w6209, some w550, some w2570, none, none, none, none, none, some w31, none, some w3436,
  none, none, none, none, none, none, none, none, some w34, some w7477, some w31899, some w506,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w7310, none, some w1343, none, some w11406, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w82, none, some w997, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w27650, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w23556, none, some w312,
  none, some w4314, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1569, none, some w6403, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1866
]
private def group15_pathWords31 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 591147787585, 0,
  0, 0, 0, 251665994770, 298089816850, 361154255410, 444690940210, 0, 591146538610,
  654816074290, 728121033010, 0, 0, 0, 299196965155, 0, 444690940195, 0,
  591183046435, 0, 728121032995, 0, 0, 0, 0, 371390558740, 436635902740,
  517983049300, 591185519380, 654820651540, 728116696660, 0, 0, 0, 0, 0,
  444690800965, 0, 591147786565, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591183032950, 654751454230, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 18699810322, 0, 27793183762, 0,
  36340783666, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  27793175060, 0, 36345360916, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 36276163606, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1168316018, 0, 1737073426,
  0, 2271585042, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073428, 0, 2271585044, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2267223126
]⟩

private def group15_seed31 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001070667279, group15_pathWords31, 2, [1, 3, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group15_pathWords31.checked 19001070667279 = true from checked_of_cells (cells := group15_pathCells31) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells32 : List (Option (WordWitness 10)) := [
  none, some w2305, none, some w241, none, some w30511, none, some w499, none, some w2707, none, none,
  some w26, some w240, none, some w788, some w422, some w31707, some w8060, some w50, none, none, none, some w30182,
  none, some w731, none, some w31705, none, some w56, none, none, none, none, some w5884, some w6193,
  some w5894, some w6209, some w550, some w790, none, none, none, none, none, some w31, none, some w2264,
  none, some w374, none, none, none, none, none, none, some w8041, some w7477, some w31896, some w506,
  none, none, none, none, none, none, none, some w2094, none, none, none, none,
  none, none, none, none, none, none, some w2268, none, none, none, none, none,
  none, none, none, none, none, some w2269, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w3823, none, some w1343, none, none, none, some w88,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w82, none, none, none, some w546, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w943, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w14476, none, some w312,
  none, none, none, some w806, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1569, none, none, none, some w12683,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2329
]
private def group15_pathWords32 : PathTable 10 := ⟨#[
  0, 169812911425, 0, 299196965665, 0, 425865094465, 0, 591147787585, 0,
  728116716865, 0, 0, 251665994770, 299196965650, 0, 444690940210, 517983327250, 591183033970,
  654818563090, 728121033010, 0, 0, 0, 279836206435, 0, 444690940195, 0,
  591183030115, 0, 728121032995, 0, 0, 0, 0, 389104939540, 436635902740,
  517985415700, 591185519380, 654820651540, 728116573780, 0, 0, 0, 0, 0,
  444690800965, 0, 591151964485, 0, 728120893765, 0, 0, 0, 0,
  0, 0, 517985276470, 591183032950, 654748965430, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591151841575, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662336443000, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 701778438025,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 18699810354, 0, 27793183762, 0,
  0, 0, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  27793175060, 0, 0, 0, 45507555860, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 45507286102, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1094342258, 0, 1737073426,
  0, 0, 0, 2844222226, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073428, 0, 0, 0, 2774999828, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844205366
]⟩

private def group15_seed32 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001070670351, group15_pathWords32, 2, [1, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group15_pathWords32.checked 19001070670351 = true from checked_of_cells (cells := group15_pathCells32) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells33 : List (Option (WordWitness 10)) := [
  none, some w632, some w1, some w241, none, some w231, some w59, some w31711, some w1380, some w11, none, none,
  none, some w240, none, none, none, none, none, none, none, none, none, none,
  none, some w63, none, none, none, some w0, none, none, none, none, some w125, some w30508,
  some w145, some w97, some w122, some w790, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w225, none, none, none,
  none, none, none, none, none, none, none, some w331, none, none, none, none,
  none, none, none, none, none, none, some w567, none, none, none, none, none,
  none, none, none, none, none, some w909, none, none, none, none, none, none,
  none, none, none, none, none, some w25850, some w25979, some w6443, some w2492, some w987, some w3161, some w188,
  some w353, some w41, none, none, some w17, some w3823, some w2491, none, some w3160, none, some w363, none,
  none, none, none, some w2286, none, some w2886, some w424, some w2760, some w16, some w92, none, none,
  none, none, some w4772, some w22, some w7359, some w3845, some w1325, some w165, none, none, none, none,
  none, some w87, some w21, some w1553, some w160, some w475, none, none, none, none, none, none,
  some w5008, some w3406, some w28556, none, none, none, none, none, none, none, none, some w28167,
  some w3168, none, none, none, none, none, none, none, none, none, some w28871, some w2990,
  none, none, none, none, none, none, none, none, none, some w29508, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w23557,
  none, none, none, none, some w2017, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w6416
]
private def group15_pathWords33 : PathTable 10 := ⟨#[
  0, 156138763825, 251665994785, 299196965665, 0, 444690940465, 517983327265, 591183115825, 654818563105,
  728121033265, 0, 0, 0, 299196965650, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 444690940435, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 389104939300, 425511656020,
  517985415460, 591146415700, 654820651300, 728116573780, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517985280310, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591183090535, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662836426360, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 709778171785,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10613315121, 14590510881, 18699809329, 24319058721, 27793183777, 32374088481, 36946990113,
  40926290721, 45507564577, 0, 0, 15729124674, 18699810354, 24319058706, 0, 32374088466,
  0, 40926290706, 0, 0, 0, 0, 18699809299, 0, 27289743891,
  32374080019, 36949094931, 40926265875, 45507564579, 0, 0, 0, 0, 24319058724,
  27793174820, 32374088484, 36949078308, 40926290724, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946997829, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32374080054, 36948943158, 40922012214, 0, 0, 0,
  0, 0, 0, 0, 0, 36949078311, 41427276647, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41429439096, 44361135736,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44395734921, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1168336673, 0, 0, 0,
  0, 2587251745, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2589339940
]⟩

private def group15_seed33 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001070670359, group15_pathWords33, 3, [0, 3, 8]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group15_pathWords33.checked 19001070670359 = true from checked_of_cells (cells := group15_pathCells33) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells34 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w231, none, some w1125, none, some w11, none, none,
  none, some w2, none, none, none, some w745, none, none, none, none, none, none,
  none, some w63, none, none, none, some w0, none, none, none, none, some w7, some w13324,
  none, some w13393, some w122, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w2263, none, some w789,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, some w18031, some w6443, some w14, some w987, some w1466, some w8558,
  some w353, some w41, none, none, some w17, some w8475, some w15, some w18308, none, some w9328, some w363, none,
  none, none, none, some w2286, some w1741, some w2886, some w424, some w2760, some w16, some w92, none, none,
  none, none, some w18242, some w22, none, some w502, some w18999, none, none, none, none, none,
  none, some w87, some w21, some w3669, none, some w1241, none, none, none, none, none, none,
  some w96, some w23, some w1200, some w1390, none, none, none, none, none, none, none, some w18751,
  some w35, none, none, none, none, none, none, none, none, none, some w18996, some w37,
  none, none, none, none, none, none, none, none, none, some w19150, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, none, some w2659, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2658
]
private def group15_pathWords34 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690940465, 0, 591147587185, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 591146739010,
  0, 0, 0, 0, 0, 0, 0, 444690940435, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 436635898660,
  0, 591185515300, 654820651300, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146722390, 0, 728115651670, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13494818929, 18699809329, 23211909921, 27793183777, 32374080049, 36949094961,
  40926290721, 45507564577, 0, 0, 15729124674, 18699809074, 23211909906, 27289743666, 0,
  36949094706, 40926290706, 0, 0, 0, 0, 18699809299, 22583675299, 27289743891,
  32374080019, 36949094931, 40926265875, 45507564579, 0, 0, 0, 0, 24319038244,
  27793174820, 0, 36345360676, 41429701412, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946670149, 0, 45507228229, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40920884310, 45507224662, 0, 0,
  0, 0, 0, 0, 0, 36948943639, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41427284344, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44361258889, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 0,
  2271585057, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2266178646
]⟩

private def group15_seed34 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001070699031, group15_pathWords34, 3, [0, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group15_pathWords34.checked 19001070699031 = true from checked_of_cells (cells := group15_pathCells34) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells35 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, some w231, none, some w107, some w3720, some w11, none, none,
  some w26, some w2, some w285, some w788, none, some w473, some w3719, some w50, none, none, none, none,
  none, some w63, none, none, none, some w0, none, none, none, none, some w27, some w10396,
  none, some w10437, some w550, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w3314, none, some w457,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w3967, some w3820, some w2248, some w14, some w2388, some w1466, some w2446,
  some w353, some w41, none, none, some w12769, some w2247, some w15, some w2495, some w1920, some w2543, some w363, some w88,
  none, none, none, none, none, some w1354, some w424, none, some w16, some w93, none, none,
  none, none, some w14988, some w82, none, some w997, some w11533, none, none, none, none, none,
  none, some w239, some w86, none, none, some w739, none, none, none, none, none, none,
  some w232, some w90, some w761, some w1434, none, none, none, none, none, none, none, some w3671,
  some w113, none, none, none, none, none, none, none, none, none, some w4005, some w114,
  none, none, none, none, none, none, none, none, none, some w4622, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w312,
  none, none, none, some w1418, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w9167
]
private def group15_pathWords35 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 444690940465, 0, 591152960545, 654820651585,
  728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 444690940210, 0, 591152960530,
  654820651330, 728121033010, 0, 0, 0, 0, 0, 444690940435, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 436635906580,
  0, 591185523220, 654820651540, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591183090550, 0, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9758672689, 14908281889, 18699809569, 23211909921, 27289744161, 32374080049, 36949095201,
  40926290721, 45507564577, 0, 0, 14908281874, 18699809554, 23211909906, 27289744146, 32374079794,
  36949095186, 40926290706, 45507564562, 0, 0, 0, 0, 0, 27793183763,
  32374080019, 0, 40926265875, 45507564563, 0, 0, 0, 0, 24319046164,
  27793175060, 0, 36345360916, 41429709332, 0, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 0, 0, 45507354949, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 40922911830, 45507351638, 0, 0,
  0, 0, 0, 0, 0, 36948943159, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41427276664, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44361136009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1737073426,
  0, 0, 0, 2742440978, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2772570998
]⟩

private def group15_seed35 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001070731807, group15_pathWords35, 3, [1, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group15_pathWords35.checked 19001070731807 = true from checked_of_cells (cells := group15_pathCells35) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells36 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w120, none, some w31717, some w423, some w13, none, none,
  none, some w2, none, some w119, none, none, none, some w12, none, none, none, none,
  none, some w63, none, none, none, some w0, none, none, none, none, some w7, some w3184,
  none, some w3087, some w122, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w3314, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w3967, some w3820, some w2248, some w14, some w2388, some w1260, some w2446,
  some w80, some w41, none, none, some w17, some w2247, some w15, some w2495, some w1259, some w2543, some w85, some w204,
  none, none, none, none, none, some w1321, some w424, none, some w16, some w92, none, none,
  none, none, some w3827, some w22, none, some w502, some w4006, none, none, none, none, none,
  none, some w87, some w21, none, none, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w523, none, none, none, none, none, none, none, some w3671,
  some w35, none, none, none, none, none, none, none, none, none, some w4005, some w37,
  none, none, none, none, none, none, none, none, none, some w4622, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w9970,
  none, some w149, none, some w250, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472, none, some w3808, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1372
]
private def group15_pathWords36 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 444690940705, 0, 591185523745, 654820652065,
  728121033505, 0, 0, 0, 298089816850, 0, 444690940690, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 444690940435, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 436635906340,
  0, 591185522980, 654820651300, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591183090550, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9758672689, 14908281889, 18699809569, 23211909921, 27289744161, 32374080289, 36949095201,
  40926266145, 45507564577, 0, 0, 15729124674, 18699809554, 23211909906, 27289744146, 32374080274,
  36949095186, 40926266130, 45507564594, 0, 0, 0, 0, 0, 27793183779,
  32374080019, 0, 40926265875, 45507564579, 0, 0, 0, 0, 24319045924,
  27793174820, 0, 36345360676, 41429709092, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 0, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36948943159, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41427276664, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44361136009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1168738097, 0, 1737073441, 0,
  2271560481, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073444, 0, 2271585060, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2268144726
]⟩

private def group15_seed36 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001070731831, group15_pathWords36, 3, [0, 3, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group15_pathWords36.checked 19001070731831 = true from checked_of_cells (cells := group15_pathCells36) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells37 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w529, none, none, none, none, none, none,
  some w26, some w2, none, some w788, none, some w473, none, some w50, none, none, none, some w476,
  none, some w731, none, none, none, some w56, none, none, none, none, some w27, some w10396,
  none, some w10437, some w550, some w580, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w15654, none, some w457,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w12769, some w2247, none, some w2495, none, none, none, some w88,
  none, none, none, some w26108, none, some w2749, none, none, none, some w176, none, none,
  none, none, none, some w82, none, none, none, some w920, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1003, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w4114, some w17273, none, some w312,
  none, none, none, some w1418, none, none, none, some w2063, none, some w17384, none, none,
  none, some w4558, none, none, none, none, none, some w23870, none, none, none, some w17835,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2144
]
private def group15_pathWords37 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 444690801985, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 444690940210, 0, 591152960530,
  0, 728121033010, 0, 0, 0, 279800416675, 0, 444690940195, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 436635906580,
  0, 591185523220, 654820651540, 728121025300, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591183029110, 0, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 14908281874, 18699809554, 0, 27289744146, 0,
  0, 0, 45507564562, 0, 0, 0, 17487796339, 0, 27793183251,
  0, 0, 0, 45507564051, 0, 0, 0, 0, 0,
  27793175060, 0, 0, 0, 45507564052, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 45507351126, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 983070290, 1168738098, 0, 1737073426,
  0, 0, 0, 2742440978, 0, 0, 0, 1164413347, 0,
  1737073955, 0, 0, 0, 2844222755, 0, 0, 0, 0,
  0, 1731875348, 0, 0, 0, 2775003668, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844209750
]⟩

private def group15_seed37 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001070731919, group15_pathWords37, 2, [1, 2, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group15_pathWords37.checked 19001070731919 = true from checked_of_cells (cells := group15_pathCells37) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells38 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w231, none, some w107, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, some w63, none, none, none, some w0, none, none, none, none, some w7, some w3184,
  none, some w3087, some w122, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w3314, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w3967, some w3820, some w2248, some w14, some w2388, some w1466, some w2446,
  some w353, some w41, none, none, some w17, some w2247, some w15, some w2495, none, some w2543, some w363, none,
  none, none, none, some w522, none, some w2749, some w424, none, some w16, some w176, none, none,
  none, none, some w3827, some w22, some w352, some w502, some w4006, some w2993, none, none, none, none,
  none, some w146, some w21, none, none, some w189, none, none, none, none, none, none,
  some w159, some w23, some w181, some w1003, none, none, none, none, none, none, none, some w3671,
  some w35, none, none, none, none, none, none, none, none, none, some w4005, some w37,
  none, none, none, none, none, none, none, none, none, some w4622, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w9970,
  none, some w149, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472
]
private def group15_pathWords38 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690940465, 0, 591152960545, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 444690940435, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 436635906340,
  0, 591185522980, 654820651300, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591183090550, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9758672689, 14908281889, 18699809569, 23211909921, 27289744161, 32374080049, 36949095201,
  40926290721, 45507564577, 0, 0, 15729124674, 18699809554, 23211909906, 27289744146, 0,
  36949095186, 40926290706, 0, 0, 0, 0, 17807411619, 0, 27793183251,
  32374080019, 0, 40926265875, 45507564051, 0, 0, 0, 0, 24319045924,
  27793174820, 32373936724, 36345360676, 41429709092, 45507351124, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 0, 45507351109, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 40922850390, 45507351126, 0, 0,
  0, 0, 0, 0, 0, 36948943159, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41427276664, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44361136009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1168738097, 0, 1737073441, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073444
]⟩

private def group15_seed38 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001070731927, group15_pathWords38, 3, [0, 3, 5]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group15_pathWords38.checked 19001070731927 = true from checked_of_cells (cells := group15_pathCells38) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells39 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, none, some w107, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, some w63, none, none, none, some w0, none, none, none, none, some w7, some w852,
  none, some w3087, some w122, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w3314, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w3967, some w3820, some w2248, some w14, some w1601, some w281, some w2446,
  some w353, some w141, none, none, some w17, some w2247, some w15, some w1600, none, some w2543, some w363, some w142,
  none, none, none, none, none, some w1321, some w424, none, some w16, some w92, none, none,
  none, none, some w3827, some w22, some w2021, some w502, some w162, some w365, none, none, none, none,
  none, some w87, some w21, none, none, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w523, none, none, none, none, none, none, none, some w3671,
  some w35, none, none, none, none, none, none, none, none, none, some w4005, some w37,
  none, none, none, none, none, none, none, none, none, some w4622, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w9970,
  none, some w149, none, none, none, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472, none, none, none, some w11199,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w9167
]
private def group15_pathWords39 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 0, 591152960545, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 444690940435, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690936100,
  0, 591185522980, 654820651300, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591183090550, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9758672689, 14908281889, 18699809569, 23211909921, 27793183521, 32373953569, 36949095201,
  40926290721, 45507564321, 0, 0, 15729124674, 18699809554, 23211909906, 27793183506, 0,
  36949095186, 40926290706, 45507564306, 0, 0, 0, 0, 0, 27793183779,
  32374080019, 0, 40926265875, 45507564579, 0, 0, 0, 0, 24319045924,
  27793174820, 32374075684, 36345360676, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 0, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36948943159, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41427276664, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44361136009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1168738097, 0, 1737073441, 0,
  0, 0, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073444, 0, 0, 0, 2775003428, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2772570998
]⟩

private def group15_seed39 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001070732055, group15_pathWords39, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group15_pathWords39.checked 19001070732055 = true from checked_of_cells (cells := group15_pathCells39) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells40 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w231, none, some w107, some w1253, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w310,
  none, some w63, none, none, none, some w0, none, none, none, none, some w7, some w3184,
  some w72, some w3087, some w122, some w705, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w3314, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w3967, some w3820, some w2248, some w14, some w2388, some w1466, some w2446,
  some w353, some w41, none, none, some w17, some w2247, some w15, some w2495, none, some w2543, some w363, none,
  none, none, none, some w4564, some w2667, some w1321, some w424, some w28160, some w16, some w92, none, none,
  none, none, some w3827, some w22, some w582, some w502, some w4006, some w4184, none, none, none, none,
  none, some w87, some w21, some w1447, some w6149, some w189, none, none, none, none, none, none,
  some w96, some w23, some w28566, some w523, none, none, none, none, none, none, none, some w3671,
  some w35, none, none, none, none, none, none, none, none, none, some w4005, some w37,
  none, none, none, none, none, none, none, none, none, some w4622, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w14495,
  none, none, none, none, some w6417, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w14724
]
private def group15_pathWords40 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 444690940465, 0, 591152960545, 654817122865,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 299196965395, 0, 444690940435, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 436635906340,
  517982987860, 591185522980, 654820651300, 728117618260, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591183090550, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9758672689, 14908281889, 18699809569, 23211909921, 27289744161, 32374080049, 36949095201,
  40926290721, 45507564577, 0, 0, 15729124674, 18699809554, 23211909906, 27289744146, 0,
  36949095186, 40926290706, 0, 0, 0, 0, 18699810339, 24319058451, 27793183779,
  32374080019, 36948944499, 40926265875, 45507564579, 0, 0, 0, 0, 24319045924,
  27793174820, 32373941844, 36345360676, 41429709092, 45507356244, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36947059269, 40926057381, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40923452454, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36948943159, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41427276664, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44361136009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1168340513, 0, 0, 0,
  0, 2589356833, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2589356836
]⟩

private def group15_seed40 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001070733847, group15_pathWords40, 3, [0, 3, 8]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group15_pathWords40.checked 19001070733847 = true from checked_of_cells (cells := group15_pathCells40) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells41 : List (Option (WordWitness 10)) := [
  none, some w632, some w1, some w241, none, some w30513, some w59, some w107, some w1380, some w1046, none, none,
  none, some w240, none, none, none, none, none, none, none, none, none, none,
  none, some w63, none, none, none, some w0, none, none, none, none, some w125, some w3184,
  some w145, some w3087, some w122, none, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w225, some w3314, none, some w91,
  none, none, none, none, none, none, none, some w331, none, none, none, none,
  none, none, none, none, none, none, some w567, none, none, none, none, none,
  none, none, none, none, none, some w909, none, none, none, none, none, none,
  none, none, none, none, none, some w3967, some w3820, some w2248, some w2492, some w2388, some w3161, some w2446,
  some w353, some w41, none, none, some w17, some w2247, some w2491, some w2495, some w3160, some w2543, some w363, some w1695,
  none, none, none, none, none, some w1321, some w424, none, some w16, some w92, none, none,
  none, none, some w3827, some w22, some w7359, some w3845, some w4006, some w165, none, none, none, none,
  none, some w87, some w21, none, some w160, some w189, none, none, none, none, none, none,
  some w5008, some w3406, some w181, some w523, none, none, none, none, none, none, none, some w3671,
  some w3168, none, none, none, none, none, none, none, none, none, some w4005, some w2990,
  none, none, none, none, none, none, none, none, none, some w4622, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, none, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w9167
]
private def group15_pathWords41 : PathTable 10 := ⟨#[
  0, 156138763825, 251665994785, 299196965665, 0, 427225142305, 517983327265, 591152960545, 654818563105,
  728117957665, 0, 0, 0, 299196965650, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 444690940435, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 389104939300, 436635906340,
  517985415460, 591185522980, 654820651300, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517985280310, 591183090550, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591183090535, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662836426360, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 709778171785,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9758672689, 14908281889, 18699809569, 24319058721, 27289744161, 32374088481, 36949095201,
  40926290721, 45507564577, 0, 0, 15729124674, 18699809554, 24319058706, 27289744146, 32374088466,
  36949095186, 40926290706, 45507372354, 0, 0, 0, 0, 0, 27793183779,
  32374080019, 0, 40926265875, 45507564579, 0, 0, 0, 0, 24319045924,
  27793174820, 32374088484, 36949078308, 41429709092, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 40926122565, 45507351109, 0, 0, 0,
  0, 0, 0, 32374080054, 36948943158, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36948943159, 41427276647, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41427276664, 44361135736,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44361136009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 0,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2772570998
]⟩

private def group15_seed41 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001070735895, group15_pathWords41, 3, [0, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group15_pathWords41.checked 19001070735895 = true from checked_of_cells (cells := group15_pathCells41) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells42 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, some w499, none, none, none, none,
  some w26, some w2, none, some w788, none, some w473, none, some w50, none, none, none, none,
  none, some w731, none, none, none, some w56, none, none, none, none, some w27, some w10396,
  none, some w10437, some w550, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w2698, none, some w457,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w17966, some w130, some w2248, some w14, some w2388, none, some w2446,
  some w353, none, none, none, some w12769, some w2247, some w15, some w2495, some w1920, some w2543, some w363, some w88,
  none, none, none, some w2286, some w767, some w2886, some w2169, some w2760, some w123, some w93, none, none,
  none, none, some w14988, some w82, none, some w997, some w11533, none, none, none, none, none,
  none, some w239, some w86, some w4166, none, some w739, none, none, none, none, none, none,
  some w232, some w90, some w761, some w943, none, none, none, none, none, none, none, some w10246,
  some w113, none, none, none, none, none, none, none, none, none, some w9363, some w114,
  none, none, none, none, none, none, none, none, none, some w10337, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w312,
  none, some w4314, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w3261
]
private def group15_pathWords42 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 591147787585, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 444690940210, 0, 591152960530,
  0, 728121033010, 0, 0, 0, 0, 0, 444690940195, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 436635906580,
  0, 591185523220, 654820651540, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591152682070, 0, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9521702209, 15729124673, 18699809569, 23211909921, 27289744161, 0, 36949095201,
  40926290721, 0, 0, 0, 14908281874, 18699809554, 23211909906, 27289744146, 32374079794,
  36949095186, 40926290706, 45507564562, 0, 0, 0, 18699809299, 22567946659, 27289743891,
  32374079779, 36949094931, 40926265635, 45507564563, 0, 0, 0, 0, 24319046164,
  27793175060, 0, 36345360916, 41429709332, 0, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36947042629, 0, 45507354949, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 40922911830, 45507286102, 0, 0,
  0, 0, 0, 0, 0, 36948939559, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41427219064, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44360214409, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1737073426,
  0, 2271585042, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2268206166
]⟩

private def group15_seed42 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001070797327, group15_pathWords42, 3, [1, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group15_pathWords42.checked 19001070797327 = true from checked_of_cells (cells := group15_pathCells42) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells43 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w231, none, some w107, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, some w63, none, none, none, some w0, none, none, none, none, some w7, some w3184,
  none, some w3087, some w122, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w3314, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w3967, some w3820, some w2248, some w14, some w2388, some w1466, some w2446,
  some w353, some w41, none, none, some w17, some w2247, some w15, some w2495, none, some w2543, some w363, none,
  none, none, none, some w2286, none, some w2886, some w424, some w2760, some w16, some w92, none, none,
  none, none, some w3827, some w22, none, some w502, some w4006, none, none, none, none, none,
  none, some w87, some w21, some w284, none, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w523, none, none, none, none, none, none, none, some w3671,
  some w35, none, none, none, none, none, none, none, none, none, some w4005, some w37,
  none, none, none, none, none, none, none, none, none, some w4622, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w6839,
  none, some w149, none, some w2659, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472, none, some w3808, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1372
]
private def group15_pathWords43 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690940465, 0, 591152960545, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 444690940435, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 436635906340,
  0, 591185522980, 654820651300, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591183090550, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9758672689, 14908281889, 18699809569, 23211909921, 27289744161, 32374080049, 36949095201,
  40926290721, 45507564577, 0, 0, 15729124674, 18699809554, 23211909906, 27289744146, 0,
  36949095186, 40926290706, 0, 0, 0, 0, 18699809299, 0, 27289743891,
  32374080019, 36949094931, 40926265875, 45507564579, 0, 0, 0, 0, 24319045924,
  27793174820, 0, 36345360676, 41429709092, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650981, 0, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36948943159, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41427276664, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44361136009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1168738081, 0, 1737073441, 0,
  2271585057, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073444, 0, 2271585060, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2268144726
]⟩

private def group15_seed43 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001070797335, group15_pathWords43, 3, [0, 3, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group15_pathWords43.checked 19001070797335 = true from checked_of_cells (cells := group15_pathCells43) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells44 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, some w84, none, some w2699, some w3720, some w11, none, none,
  some w26, some w2, some w285, some w83, none, some w11726, some w3719, some w50, none, none, none, none,
  none, some w63, none, some w572, none, some w0, none, none, none, none, some w27, none,
  none, none, some w550, none, none, none, none, none, none, some w31, none, some w694,
  none, none, none, none, none, none, none, none, some w34, none, some w2095, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w202, some w987, some w1466, some w8559,
  some w4805, some w41, none, none, some w17, some w51, some w203, some w1343, some w1920, some w13051, some w5029, some w88,
  none, none, none, none, some w6104, some w1354, some w424, some w15241, some w16, some w93, none, none,
  none, none, some w201, some w82, none, some w997, some w3286, none, none, none, none, none,
  none, some w239, some w86, some w2601, some w1948, none, none, none, none, none, none, none,
  some w232, some w90, some w28571, none, none, none, none, none, none, none, none, some w268,
  some w113, none, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w24270, some w398, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w6070
]
private def group15_pathWords44 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 434991899425, 0, 591185527345, 654820651585,
  728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 434991899410, 0, 591185527090,
  654820651330, 728121033010, 0, 0, 0, 0, 0, 444690940435, 0,
  591185527315, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 654820651540, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 591147386725, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 654783363670, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 22675039009, 27793183777, 32374080049, 36949095457,
  40924193569, 45507564577, 0, 0, 15729124674, 18630613554, 22675038994, 27793183762, 32374079794,
  36949095442, 40924193554, 45507564562, 0, 0, 0, 0, 24319050259, 27793183763,
  32374080019, 36949095443, 40926265875, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 0, 36345360916, 40926290708, 0, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36946659173, 41391572837, 0, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 40923904598, 0, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2269487890, 2557891602, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586973304
]⟩

private def group15_seed44 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001070862879, group15_pathWords44, 3, [1, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group15_pathWords44.checked 19001070862879 = true from checked_of_cells (cells := group15_pathCells44) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells45 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w84, none, some w2699, none, some w11, none, none,
  none, some w2, none, some w83, none, none, none, none, none, none, none, none,
  none, some w63, none, some w572, none, some w0, none, none, none, none, some w7, some w109,
  none, some w4032, some w122, none, none, none, none, none, none, some w4, none, some w127,
  none, none, none, none, none, none, none, none, some w5, some w4201, some w2095, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w5231, some w6440, some w26252, some w202, some w987, some w1466, some w8559,
  some w4805, some w41, none, none, some w17, some w51, some w203, some w692, none, none, some w5029, none,
  none, none, none, some w26251, some w6104, some w2749, some w424, some w13052, some w16, some w6188, none, none,
  none, none, some w73, some w22, some w352, some w502, some w1325, none, none, none, none, none,
  none, some w146, some w21, some w1066, some w896, none, none, none, none, none, none, none,
  some w159, some w23, some w11482, none, none, none, none, none, none, none, none, some w5275,
  some w35, none, none, none, none, none, none, none, none, none, some w5281, some w37,
  none, none, none, none, none, none, none, none, none, some w6510, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472, none, some w3808, some w14711, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2143, some w612, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1867
]
private def group15_pathWords45 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434991899425, 0, 591185527345, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 444690940435, 0,
  591185527315, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 591146407540, 654820651300, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146407030, 654783363670, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10007124529, 15729116449, 19203248689, 22675039009, 27793183777, 32374080049, 36949095457,
  40924193569, 45507564577, 0, 0, 15729124674, 18630613554, 22675038994, 27186993714, 0,
  0, 40924193554, 0, 0, 0, 0, 19203248659, 24319050259, 27793183251,
  32374080019, 36949095459, 40926265875, 45507432979, 0, 0, 0, 0, 23211909924,
  27793174820, 32373936724, 36345360676, 40926290724, 0, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36946724709, 41390589797, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 40923970134, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650439, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593144, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774199689, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073444, 0, 2271585060, 2586990196, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309165654, 2586911830, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586911864
]⟩

private def group15_seed45 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001070862999, group15_pathWords45, 3, [3, 5, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group15_pathWords45.checked 19001070862999 = true from checked_of_cells (cells := group15_pathCells45) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells46 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w84, none, some w1189, none, some w11, none, none,
  none, some w2, none, some w83, none, none, none, none, none, none, none, none,
  none, some w63, none, some w572, none, some w0, none, none, none, none, some w7, some w852,
  none, none, some w122, some w67, none, none, none, none, none, some w4, none, some w127,
  none, none, none, none, none, none, none, none, some w5, some w31704, some w2095, some w700,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w25797, some w25974, some w26254, some w202, some w1601, some w281, some w8559,
  some w4805, some w1335, none, none, some w17, some w26253, some w203, some w1600, none, some w2340, some w5029, some w1348,
  none, none, none, none, some w6104, some w1321, some w424, some w13052, some w16, some w92, none, none,
  none, none, some w73, some w22, some w2021, some w502, some w162, some w365, none, none, none, none,
  none, some w87, some w21, some w1066, some w896, some w1675, none, none, none, none, none, none,
  some w96, some w23, some w1708, some w2551, none, none, none, none, none, none, none, some w28155,
  some w35, none, none, none, none, none, none, none, none, none, some w28858, some w37,
  none, none, none, none, none, none, none, none, none, some w29485, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w9112, none, some w9131, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w5491
]
private def group15_pathWords46 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434991899425, 0, 591150871585, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 444690940435, 0,
  591185527315, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690936100,
  0, 0, 654820651300, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591181980790, 654783363670, 728118727510, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9790137649, 14404842529, 19203248929, 22675039009, 27793183521, 32373953569, 36949095457,
  40924193569, 45507433249, 0, 0, 15729124674, 19203248914, 22675038994, 27793183506, 0,
  36946929474, 40924193554, 45507433234, 0, 0, 0, 0, 24319050259, 27793183779,
  32374080019, 36949095459, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32374075684, 36345360676, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946724709, 41390589797, 45507420469, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40923960150, 45507421014, 0, 0,
  0, 0, 0, 0, 0, 36948873799, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41426166904, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44343379849, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1732616993, 0,
  2269487905, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2269254486
]⟩

private def group15_seed46 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001070863127, group15_pathWords46, 3, [0, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group15_pathWords46.checked 19001070863127 = true from checked_of_cells (cells := group15_pathCells46) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells47 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w84, none, some w499, none, none, none, none,
  some w26, some w2, none, some w83, none, some w11726, none, some w50, none, none, none, none,
  none, some w731, none, some w13394, none, some w56, none, none, none, none, some w27, some w6193,
  none, some w6209, some w550, none, none, none, none, none, none, some w31, none, some w694,
  none, none, none, none, none, none, none, none, some w34, some w905, some w19755, some w506,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w6443, some w202, some w11328, none, some w28166,
  some w4805, none, none, none, some w11248, some w51, some w203, some w1343, some w1920, some w13051, some w5029, some w88,
  none, none, none, some w2286, some w18244, some w2886, some w2169, some w15239, some w123, some w93, none, none,
  none, none, some w12843, some w82, none, some w997, some w13151, none, none, none, none, none,
  none, some w239, some w86, some w1692, some w1948, some w929, none, none, none, none, none, none,
  some w232, some w90, some w774, some w943, none, none, none, none, none, none, none, some w10246,
  some w113, none, none, none, none, none, none, none, none, none, some w9363, some w114,
  none, none, none, none, none, none, none, none, none, some w10337, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1866, some w1165, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w14720
]
private def group15_pathWords47 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 434991899425, 0, 591147787585, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 434991899410, 0, 591185527090,
  0, 728121033010, 0, 0, 0, 0, 0, 444690940195, 0,
  591185527075, 0, 728121032995, 0, 0, 0, 0, 371390558740, 436635902740,
  0, 591185519380, 654820651540, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 591147386725, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591146415190, 654782380630, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18699809329, 22675039009, 27289743921, 0, 36948963889,
  40924193569, 0, 0, 0, 13226383474, 18630613554, 22675038994, 27793183762, 32374079794,
  36949095442, 40924193554, 45507564562, 0, 0, 0, 18699809299, 24319050019, 27289743891,
  32374079779, 36948963859, 40926265635, 45507564563, 0, 0, 0, 0, 24319042324,
  27793175060, 0, 36345360916, 41429705492, 0, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36946650949, 41391572837, 45507293509, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 40921928790, 45507286102, 0, 0,
  0, 0, 0, 0, 0, 36948939559, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41427219064, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44360214409, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2267223126, 2586973270, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2589201016
]⟩

private def group15_seed47 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001070928399, group15_pathWords47, 3, [5, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group15_pathWords47.checked 19001070928399 = true from checked_of_cells (cells := group15_pathCells47) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells48 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w84, none, some w107, none, some w11, none, none,
  none, some w2, none, some w83, none, none, none, none, none, none, none, none,
  none, some w63, none, some w572, none, some w0, none, none, none, none, some w7, some w3184,
  none, some w3087, some w122, none, none, none, none, none, none, some w4, none, some w127,
  none, none, none, none, none, none, none, none, some w5, some w3314, some w2095, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w3967, some w3820, some w2248, some w202, some w2388, some w1466, some w18754,
  some w4805, some w41, none, none, some w17, some w2247, some w203, some w2495, none, some w18753, some w5029, none,
  none, none, none, none, some w6104, some w1321, some w424, some w13052, some w16, some w92, none, none,
  none, none, some w3827, some w22, none, some w502, some w4006, none, none, none, none, none,
  none, some w87, some w21, some w1066, some w896, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w523, none, none, none, none, none, none, none, some w3671,
  some w35, none, none, none, none, none, none, none, none, none, some w4005, some w37,
  none, none, none, none, none, none, none, none, none, some w4622, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w9112, none, some w9131, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1372
]
private def group15_pathWords48 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434991899425, 0, 591152960545, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 444690940435, 0,
  591185527315, 0, 728121033235, 0, 0, 0, 0, 371390558500, 436635906340,
  0, 591185522980, 654820651300, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591183090550, 654783363670, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9758672689, 14908281889, 18699809569, 22675039009, 27289744161, 32374080049, 36948964129,
  40924193569, 45507564577, 0, 0, 15729124674, 18699809554, 22675038994, 27289744146, 0,
  36948964114, 40924193554, 0, 0, 0, 0, 0, 24319050259, 27793183779,
  32374080019, 36949095459, 40926265875, 45507564579, 0, 0, 0, 0, 24319045924,
  27793174820, 0, 36345360676, 41429709092, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946724709, 41390589797, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36948943159, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41427276664, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44361136009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1732616993, 0,
  2269487905, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2268144726
]⟩

private def group15_seed48 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001070993943, group15_pathWords48, 3, [0, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group15_pathWords48.checked 19001070993943 = true from checked_of_cells (cells := group15_pathCells48) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells49 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w120, none, none, some w423, some w13, none, none,
  none, some w2, none, some w119, none, none, none, some w12, none, none, none, none,
  none, some w63, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, none, some w122, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w14, some w302, some w1260, some w5828,
  some w80, some w973, none, none, some w17, some w273, some w15, some w303, some w1259, none, some w85, some w993,
  none, none, none, none, none, some w1321, some w424, none, some w16, some w333, none, none,
  none, none, some w432, some w22, none, some w502, some w4367, none, none, none, none, none,
  none, some w87, some w21, none, none, none, none, none, none, none, none, none,
  some w96, some w23, some w1250, none, none, none, none, none, none, none, none, some w286,
  some w35, none, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2485,
  some w3806, some w149, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w3510, some w7260, none, none, none, none,
  none, none, none, none, none, some w1614
]
private def group15_pathWords49 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 444690940705, 0, 0, 654820652065,
  728121033505, 0, 0, 0, 298089816850, 0, 444690940690, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 444690940435, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 654820651300, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23211909921, 27238441761, 32374080289, 36345361441,
  40926266145, 45507494689, 0, 0, 15729124674, 18648507154, 23211909906, 27238441746, 32374080274,
  0, 40926266130, 45507494674, 0, 0, 0, 0, 0, 27793183779,
  32374080019, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 0, 36345360676, 40925540644, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390589302, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1165531697, 1468637985, 1737073441, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1468637988, 1733964068, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737073477
]⟩

private def group15_seed49 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001071125047, group15_pathWords49, 3, [0, 3, 4, 5]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group15_pathWords49.checked 19001071125047 = true from checked_of_cells (cells := group15_pathCells49) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells50 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w84, none, some w2699, none, some w11, none, none,
  none, some w2, none, some w83, none, none, none, none, none, none, none, none,
  none, some w63, none, some w572, none, some w0, none, none, none, none, some w7, some w155,
  none, none, some w122, none, none, none, none, none, none, some w4, none, some w127,
  none, none, none, none, none, none, none, none, some w5, some w1560, some w2095, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w202, some w302, some w1466, some w8559,
  some w4805, some w41, none, none, some w17, some w273, some w203, some w303, none, none, some w5029, none,
  none, none, none, none, some w6104, some w1321, some w424, some w28170, some w16, some w333, none, none,
  none, none, some w432, some w22, none, some w502, some w4367, none, none, none, none, none,
  none, some w87, some w21, some w1066, some w896, none, none, none, none, none, none, none,
  some w96, some w23, some w5567, none, none, none, none, none, none, none, none, some w286,
  some w35, none, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, some w12455, none,
  none, some w9112, none, some w9131, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w17356, none, some w1223,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1140
]
private def group15_pathWords50 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434991899425, 0, 591185527345, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 444690940435, 0,
  591185527315, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 654820651300, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403670, 654783363670, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 22675039009, 27238441761, 32374080049, 36949095457,
  40924193569, 45507564577, 0, 0, 15729124674, 18648507154, 22675038994, 27238441746, 0,
  0, 40924193554, 0, 0, 0, 0, 0, 24319050259, 27793183779,
  32374080019, 36949148179, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 0, 36345360676, 40925540644, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946724709, 41390589797, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390589782, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 978744353, 0, 0, 1732616993, 0,
  2269487905, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1699187107, 0, 2271560211, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309170262
]⟩

private def group15_seed50 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001071387159, group15_pathWords50, 3, [0, 2, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group15_pathWords50.checked 19001071387159 = true from checked_of_cells (cells := group15_pathCells50) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells51 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, some w231, some w143, none, some w3720, some w11, none, none,
  some w26, some w2, some w285, some w788, some w624, none, some w3719, some w50, none, none, none, none,
  none, some w63, some w30952, none, some w32248, some w0, none, none, none, none, some w27, none,
  some w7457, none, some w550, none, none, none, none, none, none, some w31, none, none,
  some w4205, none, none, none, none, none, none, none, some w34, none, some w8732, none,
  none, none, none, none, none, none, none, some w39, some w31840, some w604, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w17, none, none, none, some w1920, none, some w363, none,
  none, none, none, none, none, none, some w424, none, some w16, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w113, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w7761, none, none, none,
  some w12556, none, some w398, none, none, none, none, none, none, none, some w10009, none,
  some w611, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2112
]
private def group15_pathWords51 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 444690940465, 508218087985, 0, 654820651585,
  728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 444690940210, 508216715650, 0,
  654820651330, 728121033010, 0, 0, 0, 0, 0, 444690940435, 508326061075,
  0, 662875677715, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  508326060820, 0, 654820651540, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 662251407205, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662835505270, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 653440296295, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 15729124674, 0, 0, 0, 32374079794,
  0, 40926290706, 0, 0, 0, 0, 0, 0, 0,
  32374080019, 0, 40926265875, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 826632066, 0, 0, 0,
  2023379986, 0, 2557891602, 0, 0, 0, 0, 0, 0,
  0, 2023379987, 0, 2557891603, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2552317287
]⟩

private def group15_seed51 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001074795039, group15_pathWords51, 2, [1, 2, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group15_pathWords51.checked 19001074795039 = true from checked_of_cells (cells := group15_pathCells51) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells52 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w120, some w627, none, some w485, some w13, none, none,
  some w26, some w2, some w824, some w119, some w624, none, some w4425, some w12, none, none, none, none,
  none, some w731, some w30951, none, some w32247, some w56, none, none, none, none, some w27, none,
  some w7457, none, some w550, none, none, none, none, none, none, some w31, none, none,
  some w5086, none, none, none, none, none, none, none, some w34, none, some w1045, none,
  none, none, none, none, none, none, none, some w39, some w31835, some w604, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w25857, none, none, none, none, some w1260, none,
  some w80, some w2764, none, none, none, none, none, none, some w1259, none, some w85, some w88,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w113, some w1144, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, some w12445, none, none,
  none, none, some w24048, none, some w17722, some w17837, none, none, none, none, none, none,
  some w24044, none, some w398, some w10067, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2112, some w936, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w14787
]
private def group15_pathWords52 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 444690940705, 508219267105, 0, 662303045665,
  728121033505, 0, 0, 251665994770, 298089816850, 371390559250, 444690940690, 508216715650, 0,
  654820652050, 728121033490, 0, 0, 0, 0, 0, 444690940195, 508326060355,
  0, 662875676995, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  508326060820, 0, 654820651540, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 662298593125, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662837471350, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 653393110375, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10861519681, 0, 0, 0, 0, 32374080289, 0,
  40926266145, 43827755041, 0, 0, 0, 0, 0, 0, 32374080274,
  0, 40926266130, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 41391572327, 45501990247, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 678843441, 0, 0, 0, 0, 1985648673,
  0, 2589358113, 2775024177, 0, 0, 0, 0, 0, 0,
  1985623058, 0, 2557891602, 2739234690, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2552317287, 2736866663,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2772636297
]⟩

private def group15_seed52 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001074795055, group15_pathWords52, 2, [0, 1, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group15_pathWords52.checked 19001074795055 = true from checked_of_cells (cells := group15_pathCells52) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells53 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, some w443, none, none, none,
  some w26, some w2, none, some w788, some w624, none, some w527, some w50, none, none, none, none,
  none, some w731, some w417, none, none, some w56, none, none, none, none, some w27, some w344,
  some w7457, none, some w550, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, some w8732, none,
  none, none, none, none, none, none, none, some w39, none, some w604, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w971, some w130, some w139, some w14, some w12870, some w15080, none,
  some w353, some w1204, none, none, some w436, some w51, some w15, some w1343, some w1920, none, some w363, some w88,
  none, none, none, some w11259, none, some w1354, some w6916, none, some w7961, some w93, none, none,
  none, none, some w201, some w82, some w12915, some w997, some w11534, some w10338, none, none, none, none,
  none, some w400, some w86, none, some w282, none, none, none, none, none, none, none,
  some w479, some w90, some w13148, some w1055, none, none, none, none, none, none, none, some w662,
  some w113, some w2605, none, none, none, none, none, none, none, none, some w711, some w114,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w14545, none, none, some w24649, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1165
]
private def group15_pathWords53 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 662272697665,
  0, 0, 0, 251665994770, 298089816850, 0, 444690940210, 508216715650, 0,
  662251595650, 728121033010, 0, 0, 0, 0, 0, 444690940195, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690800980,
  508326060820, 0, 654820651540, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662835505270, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004881, 15729124673, 18630613553, 23211909921, 27785405761, 31770378801, 0,
  40926290721, 43797407041, 0, 0, 15729124626, 18630613554, 23211909906, 27793183762, 32374079794,
  0, 40926290706, 45507564562, 0, 0, 0, 17490732451, 0, 27793183763,
  31770378771, 0, 41429729811, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 31770378772, 36345360916, 41429729812, 44400386836, 0, 0, 0, 0,
  0, 27793175061, 32373940549, 0, 41390606181, 0, 0, 0, 0,
  0, 0, 0, 32373940566, 36946711638, 41427216502, 45502108758, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 41391572327, 45502109031, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1705607700, 0, 0, 2552472852, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2586973270
]⟩

private def group15_seed53 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001074795087, group15_pathWords53, 3, [3, 5, 8]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group15_pathWords53.checked 19001074795087 = true from checked_of_cells (cells := group15_pathCells53) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells54 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w231, some w143, none, none, some w11, none, none,
  none, some w2, none, some w661, none, none, none, none, none, none, none, some w1026,
  none, some w63, none, none, none, some w0, none, none, none, none, some w7, some w3303,
  some w3707, none, some w122, some w667, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w3090, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w971, none, some w11262, some w14, some w987, some w1466, none,
  some w353, some w41, none, none, some w436, some w51, some w15, some w11336, some w1413, none, some w363, some w1132,
  none, none, none, none, none, some w12879, some w424, none, some w16, some w1251, none, none,
  none, none, some w73, some w22, some w18509, some w502, some w1225, some w1131, none, none, none, none,
  none, some w400, some w21, none, some w282, none, none, none, none, none, none, none,
  some w479, some w23, some w28856, some w6172, none, none, none, none, none, none, none, some w662,
  some w35, some w2605, none, none, none, none, none, none, none, none, some w711, some w37,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1281,
  none, some w149, some w10010, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472, some w3807, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w6850
]
private def group15_pathWords54 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690940465, 508218087985, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 444690797890, 0, 0,
  0, 0, 0, 0, 0, 283826948515, 0, 444690940435, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690928420,
  508168935460, 0, 654820651300, 728121021220, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662252562550, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004881, 0, 17858714161, 23211909921, 27793183777, 32374080049, 0,
  40926290721, 45507564577, 0, 0, 15729124626, 18630613554, 23211909906, 27793183026, 32373937474,
  0, 40926290706, 45507563826, 0, 0, 0, 0, 0, 27793183011,
  32374080019, 0, 40926265875, 45507563811, 0, 0, 0, 0, 23211909924,
  27793174820, 32374068004, 36345360676, 40926253860, 45507563812, 0, 0, 0, 0,
  0, 27793175061, 32373936709, 0, 41390606181, 0, 0, 0, 0,
  0, 0, 0, 32373940566, 36946650198, 41424201846, 43777271926, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 41390589287, 45502109031, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411441, 0, 1737073441, 2023380001,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073444, 1985622308, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023371094
]⟩

private def group15_seed54 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001074795095, group15_pathWords54, 3, [0, 3, 5, 6]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group15_pathWords54.checked 19001074795095 = true from checked_of_cells (cells := group15_pathCells54) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells55 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, some w443, none, none, none,
  some w26, some w2, none, some w477, some w624, none, some w527, some w50, none, none, none, none,
  none, some w731, some w417, none, none, some w56, none, none, none, none, some w27, some w4637,
  some w3708, none, some w550, some w397, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, some w4036, none,
  none, none, none, none, none, none, none, some w39, none, some w604, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w14, some w1601, some w4341, none,
  some w353, some w141, none, none, none, some w51, some w15, some w1600, some w851, none, some w363, some w142,
  none, none, none, some w11259, none, some w1354, some w6916, none, some w7961, some w93, none, none,
  none, none, some w201, some w82, some w9278, some w997, some w684, some w4824, none, none, none, none,
  none, some w239, some w86, none, some w282, none, none, none, none, none, none, none,
  some w232, some w90, some w10306, some w1055, none, none, none, none, none, none, none, some w268,
  some w113, some w1389, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w6068, some w17836,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4127
]
private def group15_pathWords55 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 662272697665,
  0, 0, 0, 251665994770, 298089816850, 0, 444690813970, 508216715650, 0,
  662251595650, 728121033010, 0, 0, 0, 0, 0, 444690940195, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690936340,
  508209758740, 0, 654820651540, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662318426230, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211909921, 27793183521, 31763109921, 0,
  40926290721, 45507564321, 0, 0, 0, 18630613554, 23211909906, 27793183506, 32373953554,
  0, 40926290706, 45507564306, 0, 0, 0, 17490732451, 0, 27793183763,
  31770378771, 0, 41429729811, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 32374075924, 36345360916, 40926261780, 43845648916, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 0, 41390606181, 0, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 41426167926, 45502108758, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 45501986151, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2557891348, 2775024148, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2740195977
]⟩

private def group15_seed55 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001074795279, group15_pathWords55, 3, [3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group15_pathWords55.checked 19001074795279 = true from checked_of_cells (cells := group15_pathCells55) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells56 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, some w443, none, none, none,
  some w26, some w2, some w730, some w788, some w624, none, some w8059, some w50, none, none, none, some w9414,
  none, some w731, some w30866, none, some w32235, some w56, none, none, none, none, some w27, none,
  some w7457, none, some w550, none, none, none, none, none, none, some w31, none, none,
  some w3005, none, none, none, none, none, none, none, some w34, none, some w8732, none,
  none, none, none, none, none, none, none, some w39, some w31839, some w604, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w26052, none, none, none, some w1920, none, some w363, some w88,
  none, none, none, none, none, none, some w6916, none, some w7961, some w93, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w113, some w1144, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w2202, none, none, none,
  some w12556, none, some w398, some w2963, none, none, none, none, none, none, some w10009, none,
  some w611, some w14789, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2112, some w5229, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w10074
]
private def group15_pathWords56 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 662272697665,
  0, 0, 0, 251665994770, 298089816850, 361154255410, 444690940210, 508216715650, 0,
  654816074290, 728121033010, 0, 0, 0, 299196965155, 0, 444690940195, 507147622435,
  0, 662835722275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  508326060820, 0, 654820651540, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 662272696645, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662835505270, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 653433061735, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 15657428866, 0, 0, 0, 32374079794,
  0, 40926290706, 45507564562, 0, 0, 0, 0, 0, 0,
  31770378771, 0, 41429729811, 45507564563, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 41391572327, 45501990247, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 983070226, 0, 0, 0,
  2023379986, 0, 2557891602, 2844221746, 0, 0, 0, 0, 0,
  0, 2023379987, 0, 2557891603, 2775024147, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2552317287, 2843881831,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2772513417
]⟩

private def group15_seed56 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001074796047, group15_pathWords56, 2, [1, 2, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group15_pathWords56.checked 19001074796047 = true from checked_of_cells (cells := group15_pathCells56) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells57 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w241, none, none, some w30875, none, some w443, none, none, none,
  some w26, some w240, none, some w788, some w422, none, some w8060, some w50, none, none, none, none,
  none, some w731, some w417, none, some w32232, some w56, none, none, none, none, some w5884, none,
  some w5894, none, some w550, none, none, none, none, none, none, some w31, some w3304, none,
  some w3199, some w374, none, none, none, none, none, none, some w8041, none, some w8732, none,
  none, none, none, none, none, none, none, some w8706, some w31837, some w604, none, none,
  none, none, none, none, none, none, some w8731, none, none, none, none, none,
  none, none, none, none, none, some w8750, none, none, none, none, none, none,
  none, none, none, none, none, some w4134, none, some w14931, none, none, some w3161, none,
  some w353, none, none, none, none, some w3823, none, none, some w3160, none, some w363, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w4340, none, some w4375, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w15349, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w23369, none, some w1281,
  none, none, some w17409, none, some w7809, none, none, none, none, some w23558, none, none,
  some w23999, none, some w5784, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w9122, none, some w14722, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w24885
]
private def group15_pathWords57 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 299196965665, 0, 0, 507654022465, 0, 662272697665,
  0, 0, 0, 251665994770, 299196965650, 0, 444690940210, 517983327250, 0,
  654818563090, 728121033010, 0, 0, 0, 0, 0, 444690940195, 508216641955,
  0, 662835464035, 728121032995, 0, 0, 0, 0, 389104939540, 0,
  517985415700, 0, 654820651540, 0, 0, 0, 0, 0, 0,
  444690800965, 507789189445, 0, 662338806085, 728120893765, 0, 0, 0, 0,
  0, 0, 517985276470, 0, 662835505270, 0, 0, 0, 0,
  0, 0, 0, 0, 591183029095, 653393240935, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662835443320, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 709762443145,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10899121473, 0, 18693388321, 0, 0, 32374088481, 0,
  40926290721, 0, 0, 0, 0, 18699810354, 0, 0, 32374088466,
  0, 40926290706, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 31736824340, 0, 41396175380, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 41427215207, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 681203249, 0, 1164411441, 0, 0, 1983551521,
  0, 2587260961, 0, 0, 0, 0, 1168336770, 0, 0,
  1983534098, 0, 2587251730, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1985622548, 0, 2589340180, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2589201255
]⟩

private def group15_seed57 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001074799119, group15_pathWords57, 2, [0, 1, 3, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group15_pathWords57.checked 19001074799119 = true from checked_of_cells (cells := group15_pathCells57) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells58 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, some w443, none, none, none,
  some w26, some w2, none, some w788, some w624, none, some w527, some w50, none, none, none, some w30192,
  none, some w731, some w417, none, none, some w56, none, none, none, none, some w27, some w30642,
  some w7457, some w311, some w550, some w2134, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, some w3004, none,
  none, none, none, none, none, none, none, some w39, none, some w604, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w25917, some w8475, none, some w1343, some w1920, none, none, none,
  none, none, none, some w8474, none, some w1354, some w6916, none, none, none, none, none,
  none, none, none, some w82, some w12915, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w232, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w23436, some w17272, none, some w312,
  some w12556, none, none, none, none, none, none, some w5764, none, some w17368, some w10009, none,
  none, none, none, none, none, none, none, some w14545, some w9122, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w5489
]
private def group15_pathWords58 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 662272697665,
  0, 0, 0, 251665994770, 298089816850, 0, 444690940210, 508216715650, 0,
  662251595650, 728121033010, 0, 0, 0, 281158522915, 0, 444690940195, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 442703059540,
  508326060820, 591147398740, 654820651540, 728033752660, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662272676950, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 13277440386, 18699809074, 0, 27793183762, 32374079794,
  0, 0, 0, 0, 0, 0, 18699809059, 0, 27793183763,
  31770378771, 0, 0, 0, 0, 0, 0, 0, 0,
  27793175060, 31770378772, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373937238, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 978589570, 1168738066, 0, 1737073426,
  2023379986, 0, 0, 0, 0, 0, 0, 1164411411, 0,
  1705607699, 2023379987, 0, 0, 0, 0, 0, 0, 0,
  0, 1705607700, 1985622548, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2015564886
]⟩

private def group15_seed58 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001074827791, group15_pathWords58, 2, [1, 2, 3, 5, 6]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group15_pathWords58.checked 19001074827791 = true from checked_of_cells (cells := group15_pathCells58) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells59 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w231, some w143, some w1125, none, some w11, none, none,
  none, some w2, none, none, none, some w745, none, none, none, none, none, some w30199,
  none, some w63, none, none, none, some w0, none, none, none, none, some w7, some w13324,
  none, some w13393, some w122, some w2134, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w31710, some w2132, some w789,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w1987, none, none, none, none, none,
  none, none, none, none, none, some w2053, none, none, none, none, none, none,
  none, none, none, none, none, none, some w25924, some w11262, none, some w987, none, none,
  none, some w41, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w8474, none, some w26788, none, none, none, some w92, none, none,
  none, none, none, some w22, none, none, none, some w3549, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1390, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w14464, some w1281,
  none, some w149, none, none, none, some w17837, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w5764, none, some w17368, none, none,
  none, some w14789, none, none, none, none, none, some w472, none, none, none, some w17834,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w17829
]
private def group15_pathWords59 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690940465, 508218087985, 591147587185, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 591146739010,
  0, 0, 0, 0, 0, 285777159955, 0, 444690940435, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 436635898660,
  0, 591185515300, 654820651300, 728033752660, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591183098230, 662254920790, 728115651670, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662254801960, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700472181385,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13566105201, 17858714161, 0, 27793183777, 0, 0,
  0, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 18699809059, 0, 27289743651,
  0, 0, 0, 45507564579, 0, 0, 0, 0, 0,
  27793174820, 0, 0, 0, 45502002772, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 45507224662, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 978745377, 1164411441, 0, 1737073441, 0,
  0, 0, 2775024177, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1164411411, 0,
  1705607699, 0, 0, 0, 2775024147, 0, 0, 0, 0,
  0, 1737073444, 0, 0, 0, 2774995748, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2772578678
]⟩

private def group15_seed59 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001074827799, group15_pathWords59, 2, [0, 2, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group15_pathWords59.checked 19001074827799 = true from checked_of_cells (cells := group15_pathCells59) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells60 : List (Option (WordWitness 10)) := [
  none, some w3861, none, some w3, none, some w30655, none, none, some w443, some w4662, none, none,
  some w26, some w2, none, some w788, some w624, some w473, some w527, some w50, none, none, none, some w30185,
  none, some w731, some w417, none, none, some w56, none, none, none, none, some w27, some w10396,
  some w7457, some w10437, some w550, some w1191, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w15654, some w3441, some w457,
  none, none, none, none, none, none, none, some w39, none, some w604, none, none,
  none, none, none, none, none, none, some w3440, none, none, none, none, none,
  none, none, none, none, none, some w3887, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w82, none, none, some w11533, some w10338, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w761, some w4620, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w15418, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w14545, none, none, some w12630, some w17835,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1165, some w3135, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w10074
]
private def group15_pathWords60 : PathTable 10 := ⟨#[
  0, 174386013505, 0, 298089816865, 0, 443229513025, 0, 0, 662272697665,
  728034141505, 0, 0, 251665994770, 298089816850, 0, 444690940210, 508216715650, 591152960530,
  662251595650, 728121033010, 0, 0, 0, 279854077555, 0, 444690940195, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 436635906580,
  508326060820, 591185523220, 654820651540, 728031786580, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591183029110, 662356235350, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662354346280, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 702064890505,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  27793175060, 0, 0, 41429709332, 44400386836, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 40922911830, 43880944726, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44400054921, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1705607700, 0, 0, 2587329044, 2775003668, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2586973270, 2843874390, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2772513417
]⟩

private def group15_seed60 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001074926095, group15_pathWords60, 2, [3, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group15_pathWords60.checked 19001074926095 = true from checked_of_cells (cells := group15_pathCells60) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells61 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w231, some w143, some w107, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, some w63, none, none, none, some w0, none, none, none, none, some w7, some w3184,
  none, some w3087, some w122, some w1191, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w3314, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w18006, some w3820, some w2248, some w14, some w2388, some w1466, some w2446,
  some w353, some w41, none, none, some w17, some w2247, some w15, some w2495, none, some w2543, some w363, none,
  none, none, none, some w26136, none, some w1321, some w424, none, some w16, some w92, none, none,
  none, none, some w3827, some w22, some w27070, some w502, some w4006, some w2399, none, none, none, none,
  none, some w87, some w21, none, some w282, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w523, none, none, none, none, none, none, none, some w3671,
  some w35, none, none, none, none, none, none, none, none, none, some w19001, some w37,
  none, none, none, none, none, none, none, none, none, some w15418, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w23559,
  none, some w149, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472
]
private def group15_pathWords61 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690940465, 508218087985, 591152960545, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 444690940435, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 436635906340,
  0, 591185522980, 654820651300, 728031786580, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591183090550, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10899253041, 14908281889, 18699809569, 23211909921, 27289744161, 32374080049, 36949095201,
  40926290721, 45507564577, 0, 0, 15729124674, 18699809554, 23211909906, 27289744146, 0,
  36949095186, 40926290706, 0, 0, 0, 0, 17861072499, 0, 27793183779,
  32374080019, 0, 40926265875, 45507564579, 0, 0, 0, 0, 24319045924,
  27793174820, 30889515604, 36345360676, 41429709092, 45502133844, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 41390606181, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36948943159, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41429709096, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44400054921, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1168341025, 0, 1737073441, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073444
]⟩

private def group15_seed61 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001074926103, group15_pathWords61, 3, [0, 3, 5]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group15_pathWords61.checked 19001074926103 = true from checked_of_cells (cells := group15_pathCells61) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells62 : List (Option (WordWitness 10)) := [
  none, some w65, some w30126, some w3, none, some w84, none, none, some w443, none, none, none,
  some w26, some w2, some w5880, some w83, some w624, some w11726, some w527, some w50, none, none, none, some w1876,
  some w4398, some w6194, some w417, some w13394, some w31838, some w56, none, none, none, none, some w27, none,
  some w7457, none, some w550, none, none, none, none, none, none, some w31, none, some w694,
  none, some w5381, none, none, none, none, none, none, some w34, none, some w260, none,
  none, none, none, none, none, none, none, some w39, none, some w604, none, none,
  none, none, none, none, none, none, some w32246, none, none, none, none, none,
  none, none, none, none, none, some w32685, none, none, none, none, none, none,
  none, none, none, none, none, some w25862, some w130, some w18142, some w202, some w26823, some w27112, some w27530,
  some w4805, some w1204, none, none, none, some w51, some w203, some w1343, some w1920, some w13051, some w5029, some w88,
  none, none, none, some w26242, some w18244, some w1354, some w27111, some w15241, some w28869, some w93, none, none,
  none, none, some w201, some w82, some w12915, some w997, some w11534, some w10338, none, none, none, none,
  none, some w239, some w86, some w2601, some w1922, some w11610, none, none, none, none, none, none,
  some w232, some w90, some w3288, some w1055, none, none, none, none, none, none, none, some w268,
  some w18847, some w1144, none, none, none, none, none, none, none, none, some w28875, some w29515,
  none, none, none, none, none, none, none, none, none, some w29514, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w611, some w25301, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w10074
]
private def group15_pathWords62 : PathTable 10 := ⟨#[
  0, 153168078145, 217057683265, 298089816865, 0, 434991899425, 0, 0, 662272697665,
  0, 0, 0, 251665994770, 298089816850, 371314633090, 434991899410, 508216715650, 591185527090,
  662251595650, 728121033010, 0, 0, 0, 306648285715, 371314559395, 443550368275, 508216641955,
  591185527075, 653393356195, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  508326060820, 0, 654820651540, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 591147386725, 0, 728033740645, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662249698390, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662875411240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 710401929865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10899253057, 15729124673, 19165517857, 22675039009, 27721898017, 31233507889, 34957780801,
  40924193569, 43797407041, 0, 0, 0, 18630613554, 22675038994, 27793183762, 32374079794,
  36949095442, 40924193554, 45507564562, 0, 0, 0, 19165517859, 24319050019, 27793183763,
  31233507859, 36949095443, 41427632659, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 31770378772, 36345360916, 41429729812, 44400386836, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36946659173, 41390606149, 45501990757, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 41392043094, 45502108758, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 40837031239, 45501990247, 0,
  0, 0, 0, 0, 0, 0, 0, 41429713192, 44400120616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44400120457, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2557891603, 2772926995, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2772513417
]⟩

private def group15_seed62 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001075057167, group15_pathWords62, 3, [2, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group15_pathWords62.checked 19001075057167 = true from checked_of_cells (cells := group15_pathCells62) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells63 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w231, some w143, none, some w1561, some w11, none, none,
  none, some w2, none, none, none, none, some w1396, none, none, none, none, none,
  none, some w63, some w1528, none, none, some w0, none, none, none, none, some w7, none,
  some w19555, none, some w122, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w19827, none,
  none, none, none, none, none, none, none, some w6, some w3322, some w1610, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w11262, some w14, some w987, some w1466, none,
  some w353, some w41, none, none, some w17, some w51, some w15, some w26840, some w27236, none, some w363, some w2026,
  none, none, none, some w26126, none, some w1321, some w424, none, some w16, some w92, none, none,
  none, none, some w73, some w22, some w18447, some w502, some w28876, some w19156, none, none, none, none,
  none, some w87, some w21, none, some w1057, none, none, none, none, none, none, none,
  some w96, some w23, some w4176, some w2219, none, none, none, none, none, none, none, some w115,
  some w35, some w2398, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w5217, some w351, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w25294
]
private def group15_pathWords63 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690940465, 508218087985, 0, 662268372865,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  662255920450, 0, 0, 0, 0, 0, 0, 444690940435, 508217624995,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  508326056740, 0, 654820651300, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662836549750, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662255584615, 728017028455, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 17858714161, 23211909921, 27793183777, 32374080049, 0,
  40926290721, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27784357186, 31770378546,
  0, 40926290706, 43780629826, 0, 0, 0, 17742390691, 0, 27793183779,
  32374080019, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 31770378532, 36345360676, 41429729572, 44400382756, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 41391589221, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390974038, 45501064278, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 45501007207, 0,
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
  0, 0, 0, 0, 0, 0, 0, 2551334247, 2735883623,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2772578697
]⟩

private def group15_seed63 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001076892183, group15_pathWords63, 3, [6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group15_pathWords63.checked 19001076892183 = true from checked_of_cells (cells := group15_pathCells63) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

def batch30 : Array (CliqueBoxSeed 10 3 7 8 (by decide)) :=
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
  none, some w9, some w1, some w3, some w296, some w231, some w19557, none, some w38, some w11, none, none,
  some w26, some w2, some w285, some w788, some w19556, none, some w354, some w50, none, none, none, none,
  none, some w63, none, none, none, some w0, none, none, none, none, some w27, none,
  some w10414, none, some w10454, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, some w690, none,
  none, none, none, none, none, none, none, some w39, none, some w408, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w14, some w7329, some w4342, some w9291,
  some w4007, some w283, none, none, some w17, some w51, some w15, some w10151, some w4785, some w8538, some w4819, some w771,
  none, none, none, none, none, some w1354, some w424, none, some w16, some w93, none, none,
  none, none, some w201, some w10146, some w18449, some w997, some w19004, some w10339, none, none, none, none,
  none, some w239, some w86, none, none, none, none, none, none, none, none, none,
  some w232, some w90, some w18995, some w679, none, none, none, none, none, none, none, some w268,
  some w657, some w1357, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w398, some w11200, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w6422
]
private def group16_pathWords0 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 444690940465, 508326064705, 0, 662372242465,
  728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 444690940210, 508326064450, 0,
  662372242450, 728121033010, 0, 0, 0, 0, 0, 444690940435, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  508326064660, 0, 662875681300, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662836426870, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211909921, 27786892321, 31770379041, 36345360961,
  41429730081, 43896951841, 0, 0, 15729124674, 18630613554, 23211909906, 27786892306, 31770379026,
  36345360706, 41429730066, 43896951826, 0, 0, 0, 0, 0, 27793183763,
  32374080019, 0, 40926265875, 45507564563, 0, 0, 0, 0, 23211909908,
  27289727508, 31770379028, 36345360916, 41429730068, 44400390676, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 41427220598, 45503091798, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 40854701415, 45503038823, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2557891602, 2775024402, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2772571017
]⟩

private def group16_seed0 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001078989343, group16_pathWords0, 3, [1, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group16_pathWords0.checked 19001078989343 = true from checked_of_cells (cells := group16_pathCells0) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells1 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w529, none, none, none, none, none, none,
  some w26, some w2, none, some w788, none, none, some w354, some w50, none, none, none, some w476,
  none, some w731, none, none, none, some w56, none, none, none, none, some w27, some w5064,
  some w10414, none, some w10454, some w580, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, some w19825, none,
  none, none, none, none, none, none, none, some w39, none, some w408, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w139, some w14, some w11337, some w4342, none,
  some w4007, some w1037, none, none, none, some w51, some w15, some w10151, some w4785, none, some w4819, some w771,
  none, none, none, none, none, some w2749, some w2169, none, some w123, some w176, none, none,
  none, none, some w201, some w10146, some w12948, some w997, some w1116, some w10339, none, none, none, none,
  none, some w146, some w86, none, none, none, none, none, none, none, none, none,
  some w159, some w90, some w18994, some w679, none, none, none, none, none, none, none, some w200,
  some w657, some w1184, none, none, none, none, none, none, none, none, some w234, some w114,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1498, none, none,
  none, none, some w398, some w11200, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w3132, some w17838,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w25289
]
private def group16_pathWords1 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 444690801985, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 444690940210, 0, 0,
  662372242450, 728121033010, 0, 0, 0, 279800416675, 0, 444690940195, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690932500,
  508326064660, 0, 662875681300, 728121025300, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662835443830, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630613553, 23211909921, 27793183281, 31770379041, 0,
  41429730081, 45507564081, 0, 0, 0, 18630613554, 23211909906, 27786892306, 31770379026,
  0, 41429730066, 43896951826, 0, 0, 0, 0, 0, 27793183251,
  32374079779, 0, 40926265635, 45507564051, 0, 0, 0, 0, 23211909908,
  27289727508, 32374072084, 36345360916, 40926257940, 44400390676, 0, 0, 0, 0,
  0, 27793174821, 32373940549, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36946711638, 41425123446, 45503091798, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 40854701415, 45503030631, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1164411666, 0, 0,
  0, 0, 2557891602, 2775024402, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2557891092, 2775024404, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2772509577
]⟩

private def group16_seed1 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001078989455, group16_pathWords1, 3, [1, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group16_pathWords1.checked 19001078989455 = true from checked_of_cells (cells := group16_pathCells1) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells2 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w231, none, none, some w38, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, some w63, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w384, none, some w210, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w690, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w139, some w14, some w7329, some w4342, none,
  some w4007, some w283, none, none, some w17, some w51, some w15, none, some w4785, none, some w4819, none,
  none, none, none, some w522, none, some w2749, some w424, none, some w16, some w176, none, none,
  none, none, some w73, some w5252, some w12916, some w502, some w11535, some w5586, none, none, none, none,
  none, some w146, some w21, none, none, none, none, none, none, none, none, none,
  some w159, some w23, some w18994, some w192, none, none, none, none, none, none, none, some w200,
  some w170, some w1184, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, some w6844, none, none, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w14546, none, none, some w3133, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1386
]
private def group16_pathWords2 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690940465, 0, 0, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 444690940435, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  508326064420, 0, 662875681060, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662836426870, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630613553, 23211909921, 27786892321, 31770379041, 0,
  41429730081, 43896951841, 0, 0, 15729124674, 18630613554, 23211909906, 0, 31770379026,
  0, 41429730066, 0, 0, 0, 0, 17807411619, 0, 27793183251,
  32374080019, 0, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27289727268, 31770379044, 36345360676, 41429730084, 44400390436, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 41425123446, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 40853718375, 45503030631, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 1705607969, 0,
  0, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1705607972, 0, 0, 2587391572, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2553357398
]⟩

private def group16_seed2 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001078989463, group16_pathWords2, 3, [0, 3, 5, 8]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group16_pathWords2.checked 19001078989463 = true from checked_of_cells (cells := group16_pathCells2) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells3 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, none, none, some w38, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, some w63, none, none, none, some w0, none, none, none, none, some w7, some w852,
  some w384, none, some w210, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w690, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w139, some w14, some w1601, some w4342, none,
  some w4007, some w141, none, none, some w17, some w51, some w15, some w1600, some w4785, none, some w4819, some w142,
  none, none, none, none, none, some w1321, some w424, none, some w16, some w92, none, none,
  none, none, some w73, some w5252, some w2021, some w502, some w162, some w5586, none, none, none, none,
  none, some w87, some w21, none, none, none, none, none, none, none, none, none,
  some w96, some w23, some w7409, some w192, none, none, none, none, none, none, none, some w115,
  some w170, some w619, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, some w6844, none, none, some w772, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w14546, none, none, some w2432, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1386
]
private def group16_pathWords3 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 0, 0, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 444690940435, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690936100,
  508326064420, 0, 662875681060, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662836426870, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 23211909921, 27793183521, 31770379041, 0,
  41429730081, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27793183506, 31770379026,
  0, 41429730066, 45507564306, 0, 0, 0, 0, 0, 27793183779,
  32374080019, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27289727268, 32374075684, 36345360676, 40926261540, 44400390436, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41427286134, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 1705607969, 0,
  0, 2557891361, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1705607972, 0, 0, 2557891364, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2553357398
]⟩

private def group16_seed3 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001078989591, group16_pathWords3, 3, [0, 3, 5, 8]⟩
  ears := ⟨#[

]⟩
  edges := 14
  validPaths := (show group16_pathWords3.checked 19001078989591 = true from checked_of_cells (cells := group16_pathCells3) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells4 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w30649, none, some w499, none, some w3097, none, none,
  some w26, some w2, none, some w788, none, some w549, some w354, some w50, none, none, none, some w30179,
  none, some w731, none, none, none, some w56, none, none, none, none, some w27, some w6193,
  some w10414, some w6209, some w10454, some w814, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w7477, some w2185, some w506,
  none, none, none, none, none, none, none, some w39, none, some w408, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w51, none, some w10151, none, none, none, some w771,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w10146, none, none, none, some w10339, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w679, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1498, none, some w12519,
  none, none, none, some w11200, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w23858, none, none, none, some w12683,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3966
]
private def group16_pathWords4 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 442977854785, 0, 591147787585, 0,
  728049870145, 0, 0, 251665994770, 298089816850, 0, 444690940210, 0, 591146538610,
  662372242450, 728121033010, 0, 0, 0, 279833848195, 0, 444690940195, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 436635902740,
  508326064660, 591185519380, 662875681300, 728048498260, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591183032950, 662371963990, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 18630613554, 0, 27786892306, 0,
  0, 0, 43896951826, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  27289727508, 0, 0, 0, 44400390676, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 45503091798, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1164411666, 0, 1705607954,
  0, 0, 0, 2775024402, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1705607956, 0, 0, 0, 2774999828, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2843939926
]⟩

private def group16_seed4 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001079054863, group16_pathWords4, 2, [1, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group16_pathWords4.checked 19001079054863 = true from checked_of_cells (cells := group16_pathCells4) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells5 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w231, none, none, some w38, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, some w63, none, none, none, some w0, none, none, none, none, some w7, some w30646,
  some w384, some w97, some w210, some w814, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w690, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w25844, some w26022, some w6443, some w14, some w7329, some w4342, some w8558,
  some w4007, some w283, none, none, some w17, some w51, some w15, none, some w4785, none, some w4819, none,
  none, none, none, some w2286, none, some w2886, some w424, some w2760, some w16, some w92, none, none,
  none, none, some w73, some w5252, some w12916, some w502, some w11535, some w5586, none, none, none, none,
  none, some w87, some w21, some w284, none, some w2127, none, none, none, none, none, none,
  some w96, some w23, some w1423, some w192, none, none, none, none, none, none, none, some w115,
  some w170, some w619, none, none, none, none, none, none, none, none, some w28874, some w37,
  none, none, none, none, none, none, none, none, none, some w29512, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, none, none, some w193, some w6077, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w8425, some w11201,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w6422
]
private def group16_pathWords5 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690940465, 0, 0, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 444690940435, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 442938989140,
  508326064420, 591146415700, 662875681060, 728048498260, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662836426870, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10575583281, 15194220321, 18699809329, 23211909921, 27786892321, 31770379041, 36949094961,
  41429730081, 43896951841, 0, 0, 15729124674, 18630613554, 23211909906, 0, 31770379026,
  0, 41429730066, 0, 0, 0, 0, 18699809299, 0, 27289743891,
  32374080019, 36949094931, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27289727268, 31770379044, 36345360676, 41429730084, 44400390436, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650981, 0, 45503031141, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41398248534, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 41429705016, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44399989641, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 0,
  0, 2557891617, 2775024417, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2553443924, 2775024420, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2772571017
]⟩

private def group16_seed5 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001079054871, group16_pathWords5, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 36
  validPaths := (show group16_pathWords5.checked 19001079054871 = true from checked_of_cells (cells := group16_pathCells5) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells6 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w30658, none, some w107, some w38, some w750, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, some w63, none, none, none, some w0, none, none, none, none, some w7, some w3184,
  some w384, some w3087, some w210, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w3314, some w690, some w91,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2248, none, some w2388, none, some w2446,
  some w4007, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w5252, none, some w502, some w4006, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w23, some w181, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w4005, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, some w6844, none, some w2659, some w6417, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w14546, none, some w3808, some w14724, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1372, some w1386, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w24888
]
private def group16_pathWords6 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 443331269665, 0, 591152960545, 662372242465,
  728055043105, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 444690940435, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 436635906340,
  508326064420, 591185522980, 662875681060, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591183090550, 662836426870, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18699809569, 0, 27289744161, 0, 36949095201,
  41429730081, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  27289727268, 0, 36345360676, 41429709092, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 36946650198, 40922850390, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41427276664, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 1705607969, 0,
  2271585057, 2589356833, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1705607972, 0, 2271585060, 2589356836, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2268144726, 2553357398, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2589204792
]⟩

private def group16_seed6 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001079120407, group16_pathWords6, 2, [0, 3, 5, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group16_pathWords6.checked 19001079120407 = true from checked_of_cells (cells := group16_pathCells6) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells7 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w231, none, none, some w38, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, some w63, none, none, none, some w0, none, none, none, none, some w7, some w30681,
  some w384, none, some w210, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, some w690, some w1474,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w14, some w18331, some w4342, none,
  some w4007, some w283, none, none, some w17, some w273, some w15, some w18330, some w4785, none, some w4819, none,
  none, none, none, none, none, some w1321, some w424, none, some w16, some w333, none, none,
  none, none, some w432, some w5252, some w27140, some w502, some w28879, some w5586, none, none, none, none,
  none, some w87, some w21, none, none, none, none, none, none, none, none, none,
  some w96, some w23, some w5839, some w192, none, none, none, none, none, none, none, some w286,
  some w170, some w1486, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w6844, none, none, some w24909, some w6077, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1386, some w1308, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w6422
]
private def group16_pathWords7 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690940465, 0, 0, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 444690940435, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 443901554980,
  508326064420, 0, 662875681060, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 662836426870, 728048485750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23211909921, 27743847201, 31770379041, 0,
  41429730081, 43896951841, 0, 0, 15729124674, 18648507154, 23211909906, 27743847186, 31770379026,
  0, 41429730066, 0, 0, 0, 0, 0, 0, 27793183779,
  32374080019, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27289727268, 31584694564, 36345360676, 41430823204, 44400390436, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40853718390, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 40853718375, 45503030359, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1705607969, 0,
  0, 2589426465, 2775024417, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2553357398, 2843944022, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2772571017
]⟩

private def group16_seed7 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001079513623, group16_pathWords7, 3, [0, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group16_pathWords7.checked 19001079513623 = true from checked_of_cells (cells := group16_pathCells7) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells8 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, some w443, none, none, none,
  some w26, some w2, none, some w788, some w624, none, some w354, some w50, none, none, none, none,
  none, some w731, some w417, none, none, some w56, none, none, none, none, some w27, none,
  some w10414, none, some w10454, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, some w8732, none,
  none, none, none, none, none, none, none, some w39, some w2564, some w408, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w14, some w12870, some w4342, none,
  some w4007, some w1204, none, none, none, some w51, some w15, some w10151, some w4785, none, some w4819, some w771,
  none, none, none, some w11259, none, some w1354, some w6916, none, some w7961, some w93, none, none,
  none, none, some w201, some w10146, some w27233, some w997, some w11534, some w10339, none, none, none, none,
  none, some w239, some w86, none, some w282, none, none, none, none, none, none, none,
  some w232, some w90, some w2987, some w679, none, none, none, none, none, none, none, some w268,
  some w657, some w5862, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2112, some w936, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w10074
]
private def group16_pathWords8 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 662272697665,
  0, 0, 0, 251665994770, 298089816850, 0, 444690940210, 508216715650, 0,
  662372242450, 728121033010, 0, 0, 0, 0, 0, 444690940195, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  508326064660, 0, 662875681300, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662835505270, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662366668135, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211909921, 27785405761, 31770379041, 0,
  41429730081, 43797407041, 0, 0, 0, 18630613554, 23211909906, 27786892306, 31770379026,
  0, 41429730066, 43896951826, 0, 0, 0, 17490732451, 0, 27793183763,
  31770378771, 0, 41429729811, 45507564563, 0, 0, 0, 0, 23211909908,
  27289727508, 31769985556, 36345360916, 41429729812, 44400390676, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 0, 41390606181, 0, 0, 0, 0,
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
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2552317287, 2736866663,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2772513417
]⟩

private def group16_seed8 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001083183631, group16_pathWords8, 3, [6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group16_pathWords8.checked 19001083183631 = true from checked_of_cells (cells := group16_pathCells8) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells9 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, some w231, some w132, none, some w6218, some w11, none, none,
  some w26, some w2, some w285, some w788, some w131, none, some w9487, some w50, none, none, none, none,
  none, some w63, some w4025, none, some w4038, some w0, none, none, none, none, some w27, none,
  none, none, some w550, none, none, none, none, none, none, some w31, none, none,
  some w650, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w4420, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w9195, some w5232, some w5522, some w14, some w4776, some w7347, some w9291,
  some w353, some w41, none, none, some w7305, some w5800, some w15, some w5809, some w10177, some w8538, some w363, some w88,
  none, none, none, none, none, some w5808, some w424, none, some w16, some w5587, none, none,
  none, none, some w201, some w82, none, some w997, some w3286, none, none, none, none, none,
  none, some w239, some w86, none, some w4814, some w1542, none, none, none, none, none, none,
  some w232, some w90, some w7937, none, none, none, none, none, none, none, none, some w268,
  some w113, none, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w9998, none, some w7802, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2871
]
private def group16_pathWords9 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 444690940465, 508224447265, 0, 662875685425,
  728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 444690940210, 508224447250, 0,
  662875685170, 728121033010, 0, 0, 0, 0, 0, 444690940435, 508326068755,
  0, 662875685395, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 654820651540, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 662265169765, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 653943612775, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9805650481, 15659926561, 19451454241, 23211909921, 27787633441, 31770379297, 36345360961,
  40926290721, 45507564577, 0, 0, 15659926546, 19451454226, 23211909906, 27787633426, 31770379282,
  36345360706, 40926290706, 45507564562, 0, 0, 0, 0, 0, 27289731603,
  32374080019, 0, 40926265875, 44400394771, 0, 0, 0, 0, 23211909908,
  27793175060, 0, 36345360916, 40926290708, 0, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 0, 41390737253, 43789879141, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 40871475798, 0, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2017829650, 0, 2554700562, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586920295
]⟩

private def group16_seed9 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001087377951, group16_pathWords9, 3, [1, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group16_pathWords9.checked 19001087377951 = true from checked_of_cells (cells := group16_pathCells9) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells10 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w120, some w8687, none, some w8736, some w13, none, none,
  none, some w2, none, some w119, some w8686, none, some w8735, some w12, none, none, none, none,
  none, some w63, some w4025, none, some w4038, some w0, none, none, none, none, some w7, none,
  none, none, some w122, none, none, none, none, none, none, some w4, none, none,
  some w196, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w4420, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w9195, some w5232, some w5522, some w14, some w8491, some w1260, some w5828,
  some w80, some w7983, none, none, some w17, some w5800, some w15, some w8490, some w1259, none, some w85, some w7982,
  none, none, none, none, none, some w5808, some w424, none, some w16, some w5587, none, none,
  none, none, some w73, some w22, none, some w502, some w1325, none, none, none, none, none,
  none, some w87, some w21, none, some w1484, some w734, none, none, none, none, none, none,
  some w96, some w23, some w7937, none, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w5218, some w12685, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1549
]
private def group16_pathWords10 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 444690940705, 508326069025, 0, 662875685665,
  728121033505, 0, 0, 0, 298089816850, 0, 444690940690, 508326069010, 0,
  662875685650, 728121033490, 0, 0, 0, 0, 0, 444690940435, 508326068755,
  0, 662875685395, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 654820651300, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 653943612775, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9805650481, 15659926561, 19451454241, 23211909921, 27289731873, 32374080289, 36345361441,
  40926266145, 44400395041, 0, 0, 15729124674, 19451454226, 23211909906, 27289731858, 32374080274,
  0, 40926266130, 44400395026, 0, 0, 0, 0, 0, 27289731603,
  32374080019, 0, 40926265875, 44400394771, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36345360676, 40926290724, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 41391785829, 43774150501, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40871475798, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2554700577, 2775024673, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2739234697
]⟩

private def group16_seed10 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001087377975, group16_pathWords10, 3, [0, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group16_pathWords10.checked 19001087377975 = true from checked_of_cells (cells := group16_pathCells10) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells11 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w231, some w132, none, some w6218, some w11, none, none,
  none, some w2, none, none, some w131, none, none, none, none, none, none, none,
  none, some w63, some w4025, none, some w4038, some w0, none, none, none, none, some w7, some w109,
  some w3186, none, some w122, none, none, none, none, none, none, some w4, none, none,
  some w196, none, none, none, none, none, none, none, some w5, none, some w3198, none,
  none, none, none, none, none, none, none, some w6, some w4420, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, some w5232, none, none, some w4776, some w7347, none,
  some w353, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w5808, some w424, none, some w16, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w159, none, some w7937, none, none, none, none, none, none, none, none, none,
  some w35, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w17233, none,
  none, some w149, some w6849, none, some w5218, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w17374, some w17477, none,
  some w6410, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1865, none, some w612, none, none, none, none, none,
  none, none, none, none, some w3263
]
private def group16_pathWords11 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690940465, 508224447265, 0, 662875685425,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  0, 0, 0, 0, 0, 0, 0, 444690940435, 508326068755,
  0, 662875685395, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  508183161220, 0, 654820651300, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249490550, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 653943612775, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15659926561, 0, 0, 27787633441, 31770379297, 0,
  40926290721, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 27289731603,
  32374080019, 0, 40926265875, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 0, 40871475798, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 983057697, 0, 0, 1737073441, 2017829665,
  0, 2554700577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1736725011, 2023379475, 0, 2557891091, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023371350, 0, 2586911830, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586912103
]⟩

private def group16_seed11 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001087378071, group16_pathWords11, 2, [0, 2, 5, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group16_pathWords11.checked 19001087378071 = true from checked_of_cells (cells := group16_pathCells11) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells12 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, some w132, none, some w2466, some w11, none, none,
  none, some w2, none, none, some w131, none, none, none, none, none, none, none,
  none, some w63, some w4025, none, some w4038, some w0, none, none, none, none, some w7, some w852,
  none, none, some w122, some w67, none, none, none, none, none, some w4, none, none,
  some w196, none, none, none, none, none, none, none, some w5, none, some w32231, none,
  none, none, none, none, none, none, none, some w6, some w4420, some w1833, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, some w5232, none, none, none, some w281, none,
  some w353, some w141, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w424, none, some w16, some w5587, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w2984, some w4626, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, some w17218, none,
  none, none, some w24151, none, some w772, some w3053, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w11116, none,
  some w4546, some w17840, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w11148, some w351, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w25288
]
private def group16_pathWords12 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 508224447265, 0, 662320940065,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  0, 0, 0, 0, 0, 0, 0, 444690940435, 508326068755,
  0, 662875685395, 728121033235, 0, 0, 0, 0, 371390558500, 444690936100,
  0, 0, 654820651300, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662818670710, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 653943612775, 728066241895, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15659926561, 0, 0, 0, 32373953569, 0,
  40926290721, 45507564321, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  32374080019, 0, 40926265875, 44400394771, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 40871474535, 45504148839, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 895976481, 0, 0, 0, 2023379745,
  0, 2557891361, 2844021537, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2023380003, 0, 2557891619, 2775024675, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2554475879, 2735883623,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2771461257
]⟩

private def group16_seed12 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001087378199, group16_pathWords12, 2, [0, 2, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group16_pathWords12.checked 19001087378199 = true from checked_of_cells (cells := group16_pathCells12) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells13 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w231, some w132, none, some w6218, some w11, none, none,
  none, some w2, none, none, some w131, none, none, none, none, none, none, some w310,
  none, some w63, some w4025, none, some w4038, some w0, none, none, none, none, some w7, none,
  some w72, none, some w122, none, none, none, none, none, none, some w4, some w2455, none,
  some w2226, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w31857, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w5522, some w14, none, some w7347, none,
  some w353, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w73, none, some w582, none, some w1325, none, none, none, none, none,
  none, none, some w21, none, some w5850, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w28503, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w23590,
  some w1702, none, some w6849, none, some w5218, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w12507, none, some w3807, none, some w3381, none,
  none, none, none, none, none, none, some w1139, none, some w24666, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1307
]
private def group16_pathWords13 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 444690940465, 508224447265, 0, 662875685425,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  0, 0, 0, 0, 0, 299196965395, 0, 444690940435, 508326068755,
  0, 662875685395, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 654820651300, 0, 0, 0, 0, 0, 0,
  444690797125, 507363629125, 0, 662249568325, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 654003343975, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 19451454241, 23211909921, 0, 31770379297, 0,
  40926290721, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211909924,
  0, 32373941844, 0, 40926290724, 0, 0, 0, 0, 0,
  0, 0, 32373936709, 0, 41391913029, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 40875209319, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1218074145, 1418306337, 0, 2017829665,
  0, 2554700577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1519941156, 0, 1985622308, 0, 2586912340, 0, 0, 0, 0,
  0, 0, 0, 2023371333, 0, 2554467237, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586985831
]⟩

private def group16_seed13 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001087379991, group16_pathWords13, 2, [0, 3, 4, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group16_pathWords13.checked 19001087379991 = true from checked_of_cells (cells := group16_pathCells13) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells14 : List (Option (WordWitness 10)) := [
  none, some w632, some w1, some w241, none, some w231, some w132, none, some w32244, some w11, none, none,
  none, some w240, none, none, some w131, none, some w32243, none, none, none, none, none,
  none, some w63, some w4025, none, some w4038, some w0, none, none, none, none, some w125, none,
  some w145, none, some w122, none, none, none, none, none, none, some w4, some w30873, none,
  some w196, some w18, none, none, none, none, none, none, some w225, none, none, none,
  none, none, none, none, none, none, none, some w331, some w4420, none, none, none,
  none, none, none, none, none, none, some w567, none, none, none, none, none,
  none, none, none, none, none, some w909, none, none, none, none, none, none,
  none, none, none, none, none, some w25806, some w5232, some w26279, some w2492, some w4776, some w3161, some w188,
  some w353, some w1750, none, none, some w17, some w26278, some w2491, some w5809, some w3160, none, some w363, some w1749,
  none, none, none, none, none, some w5808, some w424, none, some w16, some w5587, none, none,
  none, none, some w4772, some w22, some w7359, some w3845, some w1325, some w165, none, none, none, none,
  none, some w87, some w21, none, some w160, some w475, none, none, none, none, none, none,
  some w5008, some w3406, some w7937, none, none, none, none, none, none, none, none, some w5022,
  some w3168, some w1796, none, none, none, none, none, none, none, none, some w28870, some w2990,
  none, none, none, none, none, none, none, none, none, some w29507, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w4544, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w25302
]
private def group16_pathWords14 : PathTable 10 := ⟨#[
  0, 156138763825, 251665994785, 299196965665, 0, 444690940465, 508224447265, 0, 662843122465,
  728121033265, 0, 0, 0, 299196965650, 0, 0, 508224447250, 0,
  662843122450, 0, 0, 0, 0, 0, 0, 444690940435, 508326068755,
  0, 662875685395, 728121033235, 0, 0, 0, 0, 389104939300, 0,
  517985415460, 0, 654820651300, 0, 0, 0, 0, 0, 0,
  444690797125, 507630619045, 0, 662249441125, 728120889925, 0, 0, 0, 0,
  0, 0, 517985280310, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591183090535, 653943612775, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662836426360, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 709778171785,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9808008753, 15659926561, 19489186593, 24319058721, 27787633441, 32374088481, 36946990113,
  40926290721, 45504357153, 0, 0, 15729124674, 19489186578, 24319058706, 27787633426, 32374088466,
  0, 40926290706, 45504357138, 0, 0, 0, 0, 0, 27289731603,
  32374080019, 0, 40926265875, 44400394771, 0, 0, 0, 0, 24319058724,
  27793174820, 32374088484, 36949078308, 40926290724, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32374080054, 36948943158, 40871475798, 0, 0, 0,
  0, 0, 0, 0, 0, 36948943719, 41427276647, 45504140135, 0,
  0, 0, 0, 0, 0, 0, 0, 41429439048, 44361135736,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44395734153, 0, 0, 0, 0, 0, 0, 0, 0,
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
  0, 2774738057
]⟩

private def group16_seed14 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001087382039, group16_pathWords14, 3, [0, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group16_pathWords14.checked 19001087382039 = true from checked_of_cells (cells := group16_pathCells14) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells15 : List (Option (WordWitness 10)) := [
  none, some w1489, some w1, some w3, some w3701, some w231, some w132, none, some w6218, some w11, none, none,
  none, some w2, none, none, some w131, none, none, none, none, none, none, some w30255,
  none, some w63, some w4025, none, some w4038, some w0, none, none, none, none, some w7, none,
  none, some w97, some w122, none, none, none, none, none, none, some w4, none, none,
  some w196, none, none, none, none, none, none, none, some w5, none, some w1513, none,
  none, none, none, none, none, none, none, some w6, some w4420, none, none, none,
  none, none, none, none, none, none, some w1494, none, none, none, none, none,
  none, none, none, none, none, some w1562, none, none, none, none, none, none,
  none, none, none, none, none, none, some w5232, none, none, some w4776, some w7347, none,
  some w353, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w5808, some w424, none, some w16, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w96, none, some w5571, none, none, none, none, none, none, none, none, none,
  some w28502, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w23437, none,
  none, some w149, some w6849, none, some w5218, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w12513, some w11116, none,
  some w24901, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w12546, none, some w612, none, none, none, none, none,
  none, none, none, none, some w24679
]
private def group16_pathWords15 : PathTable 10 := ⟨#[
  0, 169202981425, 251665994785, 298089816865, 371284548145, 444690940465, 508224447265, 0, 662875685425,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  0, 0, 0, 0, 0, 311827001875, 0, 444690940435, 508326068755,
  0, 662875685395, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 654820651300, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249636950, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 653943612775, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249629000, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700389414025,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15659926561, 0, 0, 27787633441, 31770379297, 0,
  40926290721, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 27289731603,
  32374080019, 0, 40926265875, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 0, 41391981654, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 40875208999, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 978618145, 0, 0, 1737073441, 2017829665,
  0, 2554700577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1699246611, 2023380003, 0, 2589356563, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2017606230, 0, 2586911830, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2554700583
]⟩

private def group16_seed15 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001087443479, group16_pathWords15, 2, [0, 2, 5, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group16_pathWords15.checked 19001087443479 = true from checked_of_cells (cells := group16_pathCells15) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells16 : List (Option (WordWitness 10)) := [
  none, some w19328, some w1, some w19368, some w2306, some w231, some w132, some w107, some w6218, some w1516, none, none,
  none, some w19367, none, none, some w131, none, none, some w1515, none, none, none, none,
  none, some w63, some w4025, none, some w4038, some w0, none, none, none, none, some w7, some w3184,
  none, some w3087, some w122, none, none, none, none, none, none, some w4, none, none,
  some w196, some w1937, none, none, none, none, none, none, some w5, some w3314, none, some w91,
  none, none, none, none, none, none, none, some w6, some w4420, none, none, none,
  none, none, none, none, none, none, some w19828, none, none, none, none, none,
  none, none, none, none, none, some w19906, none, none, none, none, none, none,
  none, none, none, none, none, some w3967, some w3820, some w2248, some w14, some w2388, some w7347, some w2446,
  some w2023, some w41, none, none, some w17, some w2247, some w15, some w2495, some w708, some w2543, some w2298, some w5876,
  none, none, none, none, none, some w5808, some w424, none, some w16, some w5587, none, none,
  none, none, some w3827, some w22, none, some w502, some w4006, none, none, none, none, none,
  none, some w87, some w21, none, some w3408, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w523, none, none, none, none, none, none, none, some w3671,
  some w35, none, none, none, none, none, none, none, none, none, some w19002, some w19154,
  none, none, none, none, none, none, none, none, none, some w19155, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w6417, some w17831, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4128
]
private def group16_pathWords16 : PathTable 10 := ⟨#[
  0, 156928141105, 251665994785, 311827002145, 371307676705, 444690940465, 508224447265, 591152960545, 662875685425,
  728069731105, 0, 0, 0, 311827002130, 0, 0, 508224447250, 0,
  0, 728069731090, 0, 0, 0, 0, 0, 444690940435, 508326068755,
  0, 662875685395, 728121033235, 0, 0, 0, 0, 371390558500, 436635906340,
  0, 591185522980, 654820651300, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 728066242405, 0, 0, 0, 0,
  0, 0, 517982987350, 591183090550, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 653943612775, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662875345480, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 710400877705,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9758672689, 14908281889, 18699809569, 23211909921, 27289744161, 31770379297, 36949095201,
  40874963745, 45507564577, 0, 0, 15729124674, 18699809554, 23211909906, 27289744146, 31764027954,
  36949095186, 40874963730, 45504358194, 0, 0, 0, 0, 0, 27289731603,
  32374080019, 0, 40926265875, 44400394771, 0, 0, 0, 0, 24319045924,
  27793174820, 0, 36345360676, 41429709092, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 40871475045, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36948943159, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41429709384, 44400054856,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44400059529, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2589356833, 2772988705, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2742441097
]⟩

private def group16_seed16 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001087509015, group16_pathWords16, 3, [0, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group16_pathWords16.checked 19001087509015 = true from checked_of_cells (cells := group16_pathCells16) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells17 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1301, some w84, some w132, some w2699, some w31860, some w11, none, none,
  none, some w2, some w1300, some w83, some w131, none, some w31859, none, none, none, none, none,
  none, some w63, some w4025, some w572, some w4038, some w0, none, none, none, none, some w7, none,
  none, none, some w122, none, none, none, none, none, none, some w4, none, some w127,
  some w196, none, none, none, none, none, none, none, some w5, none, some w2095, none,
  none, none, none, none, none, none, none, some w6, some w4420, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, some w5232, none, none, none, none, none,
  some w4805, some w41, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w16, some w5587, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, some w12455, none,
  none, none, none, none, some w5218, some w12685, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w4546, some w14788, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1842
]
private def group16_pathWords17 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371322364705, 434991899425, 508224447265, 591185527345, 654032872225,
  728121033265, 0, 0, 0, 298089816850, 371322364690, 434991899410, 508224447250, 0,
  654032872210, 0, 0, 0, 0, 0, 0, 444690940435, 508326068755,
  591185527315, 662875685395, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 654820651300, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 662249441125, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 654783363670, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 653943612775, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15659926561, 0, 0, 0, 0, 0,
  40924193569, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 44400394771, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 978744353, 0, 0, 0, 0,
  0, 2554700577, 2775024673, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2557891619, 2775007763, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735884169
]⟩

private def group16_seed17 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001087640087, group16_pathWords17, 2, [0, 2, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group16_pathWords17.checked 19001087640087 = true from checked_of_cells (cells := group16_pathCells17) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells18 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w1591, some w132, none, some w6218, some w11, none, none,
  none, some w2, none, some w1590, some w131, none, none, none, none, none, none, none,
  none, some w63, some w4025, none, some w4038, some w0, none, none, none, none, some w7, some w155,
  none, none, some w122, none, none, none, none, none, none, some w4, none, none,
  some w196, none, none, none, none, none, none, none, some w5, some w185, some w1986, none,
  none, none, none, none, none, none, none, some w6, some w4420, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, some w414, none, none, some w4776, some w2750, none,
  some w353, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w5808, some w424, none, some w16, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w96, none, some w6156, none, none, none, none, none, none, none, none, none,
  some w28491, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w23441, none,
  none, some w149, some w6849, none, some w5218, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w23834, some w11116, none,
  some w11154, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w12546, none, some w612, none, none, none, none, none,
  none, none, none, none, some w3647
]
private def group16_pathWords18 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 443799937825, 508224447265, 0, 662875685425,
  728121033265, 0, 0, 0, 298089816850, 0, 443799937810, 508224447250, 0,
  0, 0, 0, 0, 0, 0, 0, 444690940435, 508326068755,
  0, 662875685395, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 654820651300, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 662249441110, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 653943612775, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729120289, 0, 0, 27787633441, 31483077409, 0,
  40926290721, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 27289731603,
  32374080019, 0, 40926265875, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 0, 41391785814, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 40871475799, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 978813985, 0, 0, 1737073441, 2017829665,
  0, 2554700577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1702380051, 2023380003, 0, 2557821459, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2017606230, 0, 2586911830, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586911831
]⟩

private def group16_seed18 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001087902231, group16_pathWords18, 2, [0, 2, 5, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group16_pathWords18.checked 19001087902231 = true from checked_of_cells (cells := group16_pathCells18) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells19 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, some w132, none, some w443, none, none, none,
  some w26, some w2, none, some w788, some w131, none, some w9487, some w50, none, none, none, none,
  none, some w731, some w8685, none, some w8077, some w56, none, none, none, none, some w27, none,
  some w7457, none, some w550, none, none, none, none, none, none, some w31, none, none,
  some w650, none, none, none, none, none, none, none, some w34, none, some w8732, none,
  none, none, none, none, none, none, none, some w39, some w1163, some w604, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w7305, none, none, none, some w10177, none, some w363, some w88,
  none, none, none, none, none, none, some w6916, none, some w7961, some w93, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w113, some w1144, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w7761, none, none, none,
  some w9998, none, some w7802, some w12684, none, none, none, none, none, none, some w24031, none,
  some w24894, some w14789, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2112, some w936, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w10074
]
private def group16_pathWords19 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 508224447265, 0, 662272697665,
  0, 0, 0, 251665994770, 298089816850, 0, 444690940210, 508224447250, 0,
  662875685170, 728121033010, 0, 0, 0, 0, 0, 444690940195, 508326068515,
  0, 662875685155, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  508326060820, 0, 654820651540, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 662265169765, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662835505270, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662249686375, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 15659926546, 0, 0, 0, 31770379282,
  0, 40926290706, 45507564562, 0, 0, 0, 0, 0, 0,
  31770378771, 0, 41429729811, 45507564563, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 41391572327, 45501990247, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 826632066, 0, 0, 0,
  2017829650, 0, 2554700562, 2775024658, 0, 0, 0, 0, 0,
  0, 1985249811, 0, 2589229587, 2775024147, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2552317287, 2736866663,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2772513417
]⟩

private def group16_seed19 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001091572239, group16_pathWords19, 2, [1, 2, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group16_pathWords19.checked 19001091572239 = true from checked_of_cells (cells := group16_pathCells19) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells20 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w231, some w132, none, some w6218, some w11, none, none,
  none, some w2, none, none, some w131, none, none, none, none, none, none, none,
  none, some w63, some w4025, none, some w4038, some w0, none, none, none, none, some w7, none,
  none, none, some w122, none, none, none, none, none, none, some w4, none, none,
  some w196, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w1163, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w9195, some w5232, some w5522, some w14, some w4776, some w7347, none,
  some w353, some w41, none, none, some w17, some w5800, some w15, some w5809, some w708, none, some w363, none,
  none, none, none, none, none, some w5808, some w424, none, some w16, some w5587, none, none,
  none, none, some w73, some w22, some w27231, some w502, some w1325, some w326, none, none, none, none,
  none, some w87, some w21, none, some w282, some w734, none, none, none, none, none, none,
  some w96, some w23, some w1623, none, none, none, none, none, none, none, none, some w115,
  some w35, some w4379, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w6849, none, some w5218, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1307
]
private def group16_pathWords20 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690940465, 508224447265, 0, 662875685425,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  0, 0, 0, 0, 0, 0, 0, 444690940435, 508326068755,
  0, 662875685395, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 654820651300, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249686375, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9805650481, 15659926561, 19451454241, 23211909921, 27787633441, 31770379297, 0,
  40926290721, 45507564577, 0, 0, 15729124674, 19451454226, 23211909906, 27787633426, 31764027954,
  0, 40926290706, 0, 0, 0, 0, 0, 0, 27289731603,
  32374080019, 0, 40926265875, 44400394771, 0, 0, 0, 0, 23211909924,
  27793174820, 31769956996, 36345360676, 40926290724, 43774408276, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 41390606181, 43774150501, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390605398, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774395751, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2017829665,
  0, 2554700577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586985831
]⟩

private def group16_seed20 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001091572247, group16_pathWords20, 3, [0, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group16_pathWords20.checked 19001091572247 = true from checked_of_cells (cells := group16_pathCells20) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells21 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w231, some w132, none, some w38, some w11, none, none,
  none, some w2, none, none, some w131, none, none, none, none, none, none, none,
  none, some w63, some w4025, none, some w4038, some w0, none, none, none, none, some w7, none,
  some w384, none, some w210, none, none, none, none, none, none, some w4, none, none,
  some w196, none, none, none, none, none, none, none, some w5, none, some w690, none,
  none, none, none, none, none, none, none, some w6, some w4420, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, some w5232, none, none, none, some w4342, none,
  some w4007, some w283, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w424, none, some w16, some w5587, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w170, some w619, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, some w8378, none,
  none, none, some w2737, none, some w17721, some w6077, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w11116, none,
  some w4546, some w17840, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2113, some w351, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w6422
]
private def group16_pathWords21 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690940465, 508224447265, 0, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  0, 0, 0, 0, 0, 0, 0, 444690940435, 508326068755,
  0, 662875685395, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  508326064420, 0, 662875681060, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662836426870, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 653943612775, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15659926561, 0, 0, 0, 31770379041, 0,
  41429730081, 43896951841, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  32374080019, 0, 40926265875, 44400394771, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 947278881, 0, 0, 0, 1985250081,
  0, 2589229857, 2775024417, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2023380003, 0, 2557891619, 2775024675, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2553431399, 2735883623,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2772571017
]⟩

private def group16_seed21 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001095766551, group16_pathWords21, 2, [0, 2, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group16_pathWords21.checked 19001095766551 = true from checked_of_cells (cells := group16_pathCells21) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells22 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, some w231, some w2907, none, some w3720, some w11, none, none,
  some w26, some w2, some w285, some w788, some w2834, none, some w3719, some w50, none, none, none, none,
  none, some w63, none, none, none, some w0, none, none, none, none, some w27, none,
  some w699, none, some w550, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, some w813, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w14, some w987, some w275, some w9291,
  some w353, some w41, none, none, some w17, some w51, some w15, some w1343, some w289, some w8538, some w363, some w88,
  none, none, none, none, none, some w1354, some w424, none, some w16, some w93, none, none,
  none, none, some w201, some w9234, some w2148, some w997, some w3286, none, none, none, none, none,
  none, some w239, some w86, none, none, none, none, none, none, none, none, none,
  some w232, some w90, some w4612, some w2081, none, none, none, none, none, none, none, some w268,
  some w113, none, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w9988,
  none, none, some w398, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1165
]
private def group16_pathWords22 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 444690940465, 508292641345, 0, 654820651585,
  728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 444690940210, 508292641090, 0,
  654820651330, 728121033010, 0, 0, 0, 0, 0, 444690940435, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  508292641300, 0, 654820651540, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662265157750, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211909921, 27793183777, 31768290081, 36345360961,
  40926290721, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27793183762, 31768290066,
  36345360706, 40926290706, 45507564562, 0, 0, 0, 0, 0, 27793183763,
  32374080019, 0, 40926265875, 45507564563, 0, 0, 0, 0, 23211909908,
  27788980756, 31768290068, 36345360916, 40926290708, 0, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 41390725238, 43789867126, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1736811282,
  0, 0, 2557891602, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2586973270
]⟩

private def group16_seed22 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001104155167, group16_pathWords22, 3, [1, 5, 8]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group16_pathWords22.checked 19001104155167 = true from checked_of_cells (cells := group16_pathCells22) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells23 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w529, none, none, none, none, none, none,
  some w26, some w2, none, some w788, none, none, none, some w50, none, none, none, some w476,
  none, some w731, none, none, none, some w56, none, none, none, none, some w27, some w5064,
  some w699, none, some w550, some w580, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, some w813, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w139, some w14, some w11337, some w275, none,
  some w353, some w1037, none, none, none, some w51, some w15, some w1343, some w289, none, some w363, some w88,
  none, none, none, none, none, some w2749, some w2169, none, some w123, some w176, none, none,
  none, none, some w201, some w9234, some w12948, some w997, some w1116, some w920, none, none, none, none,
  none, some w146, some w86, none, none, none, none, none, none, none, none, none,
  some w159, some w90, some w2151, some w2081, none, none, none, none, none, none, none, some w200,
  some w113, none, none, none, none, none, none, none, none, none, some w234, some w114,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, some w11034, none, some w1008,
  none, some w6393, none, none, none, none, none, none, none, some w2064, none, some w9988,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w9113
]
private def group16_pathWords23 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 444690801985, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 444690940210, 0, 0,
  0, 728121033010, 0, 0, 0, 279800416675, 0, 444690940195, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690932500,
  508292641300, 0, 654820651540, 728121025300, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662265157750, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630613553, 23211909921, 27793183281, 31768290081, 0,
  40926290721, 45507564081, 0, 0, 0, 18630613554, 23211909906, 27793183762, 31768290066,
  0, 40926290706, 45507564562, 0, 0, 0, 0, 0, 27793183251,
  32374079779, 0, 40926265635, 45507564051, 0, 0, 0, 0, 23211909908,
  27788980756, 32374072084, 36345360916, 40926257940, 45507564052, 0, 0, 0, 0,
  0, 27793174821, 32373940549, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36946711638, 41390594166, 43789867126, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 598312257, 0, 1166648097, 0, 1736811297, 0,
  0, 0, 0, 0, 0, 0, 1166648082, 0, 1736811282,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1736778516
]⟩

private def group16_seed23 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001104155279, group16_pathWords23, 3, [0, 1, 3, 5]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group16_pathWords23.checked 19001104155279 = true from checked_of_cells (cells := group16_pathCells23) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells24 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w5887, none, some w499, none, none, none, none,
  some w26, some w2, none, some w788, none, some w549, none, some w50, none, none, none, some w4393,
  none, some w731, none, none, none, some w56, none, none, none, none, some w27, some w6193,
  some w699, some w6209, some w550, some w5102, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w7477, some w813, some w506,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w11248, some w51, none, some w1343, none, none, none, some w88,
  none, none, none, some w2286, none, some w2886, none, none, none, some w2682, none, none,
  none, none, none, some w9234, none, none, none, some w5299, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w943, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w3644, some w2064, none, some w9988,
  none, none, none, some w3816, none, none, none, some w23567, none, some w9987, none, none,
  none, some w5511, none, none, none, none, none, some w6392, none, none, none, some w12683,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w8441
]
private def group16_pathWords24 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 442979943745, 0, 591147787585, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 444690940210, 0, 591146538610,
  0, 728121033010, 0, 0, 0, 279833840035, 0, 444690940195, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 436635902740,
  508292641300, 591185519380, 654820651540, 728087601940, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591183032950, 662265157750, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 13226383474, 18630613554, 0, 27793183762, 0,
  0, 0, 45507564562, 0, 0, 0, 18699809299, 0, 27289743891,
  0, 0, 0, 45505475091, 0, 0, 0, 0, 0,
  27788980756, 0, 0, 0, 45505475092, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 45507286102, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 983061522, 1166648082, 0, 1736811282,
  0, 0, 0, 2844082482, 0, 0, 0, 1168738083, 0,
  1736786211, 0, 0, 0, 2844082467, 0, 0, 0, 0,
  0, 1703355156, 0, 0, 0, 2774999828, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2735896662
]⟩

private def group16_seed24 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001104220687, group16_pathWords24, 2, [1, 2, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group16_pathWords24.checked 19001104220687 = true from checked_of_cells (cells := group16_pathCells24) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells25 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w2002, none, some w107, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, some w63, none, none, none, some w0, none, none, none, none, some w7, some w3184,
  some w112, some w3087, some w122, some w1220, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w3314, some w129, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w3967, some w3820, some w2248, some w14, some w2388, some w275, some w2446,
  some w353, some w2153, none, none, some w17, some w2247, some w15, some w2495, some w289, some w2543, some w363, some w2173,
  none, none, none, none, none, some w1321, some w424, none, some w16, some w92, none, none,
  none, none, some w3827, some w3657, some w956, some w502, some w2679, some w3690, none, none, none, none,
  none, some w87, some w21, none, none, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w523, none, none, none, none, none, none, none, some w3671,
  some w35, some w2606, none, none, none, none, none, none, none, none, some w4005, some w37,
  none, none, none, none, none, none, none, none, none, some w4622, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w7779, none, none, some w7804, some w11199,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w612, some w9167, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1107
]
private def group16_pathWords25 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 443364693025, 0, 591152960545, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 444690940435, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 436635906340,
  508292641060, 591185522980, 654820651300, 728087605540, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591183090550, 662249429110, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9758672689, 14908281889, 18699809569, 23211909921, 27289744161, 31768290081, 36949095201,
  40926290721, 45505475361, 0, 0, 15729124674, 18699809554, 23211909906, 27289744146, 31768290066,
  36949095186, 40926290706, 45505475346, 0, 0, 0, 0, 0, 27793183779,
  32374080019, 0, 40926265875, 45507564579, 0, 0, 0, 0, 24319045924,
  27788980516, 31768290084, 36345360676, 40892838180, 45505475364, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 0, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36948943159, 41390589287, 45505323319, 0,
  0, 0, 0, 0, 0, 0, 0, 41427276664, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44361136009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1703358756, 0, 0, 2556047652, 2775003428, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2586911830, 2772570998, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735883657
]⟩

private def group16_seed25 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001104286231, group16_pathWords25, 3, [3, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group16_pathWords25.checked 19001104286231 = true from checked_of_cells (cells := group16_pathCells25) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells26 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w231, some w132, none, some w6218, some w11, none, none,
  none, some w2, none, none, some w131, none, none, none, none, none, none, none,
  none, some w63, some w4025, none, some w4038, some w0, none, none, none, none, some w7, none,
  some w112, none, some w122, none, none, none, none, none, none, some w4, none, none,
  some w196, none, none, none, none, none, none, none, some w5, none, some w129, none,
  none, none, none, none, none, none, none, some w6, some w2617, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, some w5232, none, none, some w4776, some w275, none,
  some w353, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w5808, some w424, none, some w16, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w96, none, some w4608, none, none, none, none, none, none, none, none, none,
  some w35, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w4746, none,
  none, some w6393, some w6849, none, some w5218, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w7781, some w24037, none,
  some w24910, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w12546, none, some w612, none, none, none, none, none,
  none, none, none, none, some w1307
]
private def group16_pathWords26 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690940465, 508224447265, 0, 662875685425,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  0, 0, 0, 0, 0, 0, 0, 444690940435, 508326068755,
  0, 662875685395, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  508292641060, 0, 654820651300, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249440615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15659926561, 0, 0, 27787633441, 31768290081, 0,
  40926290721, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 27289731603,
  32374080019, 0, 40926265875, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 0, 41390590038, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 983061537, 0, 0, 1736811297, 2017829665,
  0, 2554700577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1736786451, 1985495571, 0, 2589475347, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2017606230, 0, 2586911830, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586985831
]⟩

private def group16_seed26 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001120932375, group16_pathWords26, 2, [0, 2, 5, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group16_pathWords26.checked 19001120932375 = true from checked_of_cells (cells := group16_pathCells26) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells27 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, some w231, some w3429, none, some w3720, some w11, none, none,
  some w26, some w2, some w285, some w788, some w7458, none, some w3719, some w50, none, none, none, none,
  none, some w63, some w2690, none, none, some w0, none, none, none, none, some w27, none,
  none, none, some w550, none, none, none, none, none, none, some w31, some w944, none,
  none, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w1102, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w14, some w987, some w7886, some w9291,
  some w353, some w41, none, none, some w1570, some w349, some w15, some w1343, some w9258, some w8538, some w363, some w88,
  none, none, none, none, none, some w3275, some w424, none, some w16, some w392, none, none,
  none, none, some w1687, some w82, some w7351, some w997, some w7939, none, none, none, none, none,
  none, some w1816, some w86, none, none, none, none, none, none, none, none, none,
  some w232, some w90, none, none, none, none, none, none, none, none, none, some w268,
  some w113, some w2452, none, none, none, none, none, none, none, none, some w1576, some w114,
  none, none, none, none, none, none, none, none, none, some w1525, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w12548, none, some w11152, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2871
]
private def group16_pathWords27 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 444690940465, 509115449905, 0, 654820651585,
  728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 444690940210, 509115449650, 0,
  654820651330, 728121033010, 0, 0, 0, 0, 0, 444690940435, 509115449875,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 654820651540, 0, 0, 0, 0, 0, 0,
  444690800965, 509115310405, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662265157255, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23211909921, 27793183777, 31819715617, 36345360961,
  40926290721, 45507564577, 0, 0, 15729054738, 18631729938, 23211909906, 27793183762, 31819715602,
  36345360706, 40926290706, 45507564562, 0, 0, 0, 0, 0, 28079112723,
  32374080019, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23229772308,
  27793175060, 32318829076, 36345360916, 40908763668, 0, 0, 0, 0, 0,
  0, 28078973253, 32373940549, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 43789866631, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572328, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866633, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2019926802, 0, 2556797714, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586920295
]⟩

private def group16_seed27 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001137709599, group16_pathWords27, 3, [1, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group16_pathWords27.checked 19001137709599 = true from checked_of_cells (cells := group16_pathCells27) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells28 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w120, some w9439, none, some w423, some w13, none, none,
  none, some w2, none, some w119, some w9438, none, none, some w12, none, none, none, none,
  none, some w63, some w2690, none, none, some w0, none, none, none, none, some w7, none,
  none, none, some w122, none, none, none, none, none, none, some w4, some w198, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w14, some w8501, some w1260, some w5828,
  some w80, some w1334, none, none, some w17, some w349, some w15, some w8500, some w1259, none, some w85, some w1358,
  none, none, none, none, none, some w3275, some w424, none, some w16, some w392, none, none,
  none, none, some w510, some w22, some w3278, some w502, some w3543, none, none, none, none, none,
  none, some w671, some w21, none, none, none, none, none, none, none, none, none,
  some w96, some w23, none, none, none, none, none, none, none, none, none, some w115,
  some w35, some w1054, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1499, none, some w2430, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1307
]
private def group16_pathWords28 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 444690940705, 509115450145, 0, 654820652065,
  728121033505, 0, 0, 0, 298089816850, 0, 444690940690, 509115450130, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 444690940435, 509115449875,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 654820651300, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23211909921, 28079112993, 32374080289, 36345361441,
  40926266145, 45506446113, 0, 0, 15729124674, 18631729938, 23211909906, 28079112978, 32374080274,
  0, 40926266130, 45506446098, 0, 0, 0, 0, 0, 28079112723,
  32374080019, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27793174820, 32318828836, 36345360676, 40908763428, 0, 0, 0, 0, 0,
  0, 28078969413, 32373936709, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774137991, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2019902241,
  0, 2556773153, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586985831
]⟩

private def group16_seed28 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001137709623, group16_pathWords28, 3, [0, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group16_pathWords28.checked 19001137709623 = true from checked_of_cells (cells := group16_pathCells28) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells29 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, some w1656, none, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, some w63, some w2690, none, none, some w0, none, none, none, none, some w7, some w852,
  some w15588, none, some w122, some w67, none, none, none, none, none, some w4, some w198, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w14, some w1601, some w15083, none,
  some w353, some w141, none, none, some w17, some w349, some w15, some w1600, some w15082, none, some w363, some w142,
  none, none, none, none, none, some w3275, some w424, none, some w16, some w392, none, none,
  none, none, some w510, some w15054, some w2021, some w502, some w162, some w2174, none, none, none, none,
  none, some w671, some w21, none, none, none, none, none, none, none, none, none,
  some w96, some w23, none, none, none, none, none, none, none, none, none, some w115,
  some w35, some w1054, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w5774, none, some w11151, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1307
]
private def group16_pathWords29 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 509115323425, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 444690940435, 509115449875,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690936100,
  509115445540, 0, 654820651300, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23211909921, 27793183521, 31819715361, 0,
  40926290721, 45507564321, 0, 0, 15729124674, 18631729938, 23211909906, 27793183506, 31819715346,
  0, 40926290706, 45507564306, 0, 0, 0, 0, 0, 28079112723,
  32374080019, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  28079108388, 32374075684, 36345360676, 40926261540, 45506441508, 0, 0, 0, 0,
  0, 28078969413, 32373936709, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774137991, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2019897636, 0, 2556768548, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586985831
]⟩

private def group16_seed29 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001137709847, group16_pathWords29, 3, [3, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group16_pathWords29.checked 19001137709847 = true from checked_of_cells (cells := group16_pathCells29) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells30 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w231, some w3429, none, some w1253, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w310,
  none, some w63, some w2690, none, none, some w0, none, none, none, none, some w7, none,
  some w72, none, some w122, none, none, none, none, none, none, some w4, some w198, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w14, some w987, some w7886, some w7902,
  some w353, some w41, none, none, some w17, some w349, some w15, none, none, none, some w363, none,
  none, none, none, some w18120, some w2667, some w3275, some w424, none, some w16, some w392, none, none,
  none, none, some w510, some w22, some w3278, some w502, some w3543, none, none, none, none, none,
  none, some w671, some w21, none, some w6149, none, none, none, none, none, none, none,
  some w96, some w23, none, none, none, none, none, none, none, none, none, some w115,
  some w35, some w1054, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w6398, none, some w7275, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1307
]
private def group16_pathWords30 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 444690940465, 509115449905, 0, 654817122865,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 299196965395, 0, 444690940435, 509115449875,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 654820651300, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23211909921, 27793183777, 31819715617, 36341832241,
  40926290721, 45507564577, 0, 0, 15729124674, 18631729938, 23211909906, 0, 0,
  0, 40926290706, 0, 0, 0, 0, 18699805203, 24319058451, 28079112723,
  32374080019, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27793174820, 32318828836, 36345360676, 40908763428, 0, 0, 0, 0, 0,
  0, 28078969413, 32373936709, 0, 40926057381, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774137991, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2019926817,
  0, 2556797729, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586985831
]⟩

private def group16_seed30 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001137711639, group16_pathWords30, 3, [0, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group16_pathWords30.checked 19001137711639 = true from checked_of_cells (cells := group16_pathCells30) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells31 : List (Option (WordWitness 10)) := [
  none, some w632, some w1, some w241, none, some w231, some w59, none, some w1380, some w11, none, none,
  none, some w240, none, none, none, none, none, none, none, none, none, none,
  none, some w63, some w2690, none, none, some w0, none, none, none, none, some w125, none,
  some w145, none, some w122, none, none, none, none, none, none, some w4, some w198, none,
  none, some w18, none, none, none, none, none, none, some w225, none, none, none,
  none, none, none, none, none, none, none, some w331, some w32236, none, none, none,
  none, none, none, none, none, none, some w567, none, none, none, none, none,
  none, none, none, none, none, some w909, none, none, none, none, none, none,
  none, none, none, none, none, some w25785, some w489, some w18122, some w2492, some w987, some w3161, some w188,
  some w353, some w41, none, none, some w17, some w18121, some w2491, none, some w3160, none, some w363, none,
  none, none, none, none, none, some w3275, some w424, none, some w16, some w392, none, none,
  none, none, some w26593, some w22, some w3278, some w3845, some w3543, some w165, none, none, none, none,
  none, some w671, some w21, none, some w160, some w2084, none, none, none, none, none, none,
  some w5008, some w3406, none, none, none, none, none, none, none, none, none, some w5022,
  some w3168, some w29490, none, none, none, none, none, none, none, none, some w28862, some w2990,
  none, none, none, none, none, none, none, none, none, some w29491, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w6398, none, some w7275, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w14721
]
private def group16_pathWords31 : PathTable 10 := ⟨#[
  0, 156138763825, 251665994785, 299196965665, 0, 444690940465, 517983327265, 0, 654818563105,
  728121033265, 0, 0, 0, 299196965650, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 444690940435, 509115449875,
  0, 0, 728121033235, 0, 0, 0, 0, 389104939300, 0,
  517985415460, 0, 654820651300, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517985280310, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591183090535, 662836426375, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662836426360, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 709778171785,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9758672433, 15729054753, 18699805473, 24319058721, 27793183777, 32374088481, 36946990113,
  40926290721, 45507564577, 0, 0, 15729124674, 18699805458, 24319058706, 0, 32374088466,
  0, 40926290706, 0, 0, 0, 0, 0, 0, 28079112723,
  32374080019, 0, 40926265875, 45506445843, 0, 0, 0, 0, 24318980388,
  27793174820, 32318828836, 36949078308, 40908763428, 45507555620, 0, 0, 0, 0,
  0, 28078969413, 32373936709, 0, 40926122565, 45506302533, 0, 0, 0,
  0, 0, 0, 32374080054, 36948943158, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36948943719, 41427276647, 44361135751, 0,
  0, 0, 0, 0, 0, 0, 0, 41427276648, 44361135736,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44361135753, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2019926817,
  0, 2556797729, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2589205351
]⟩

private def group16_seed31 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001137713687, group16_pathWords31, 3, [0, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group16_pathWords31.checked 19001137713687 = true from checked_of_cells (cells := group16_pathCells31) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells32 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w4187, some w231, some w3429, none, some w31879, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w30232,
  none, some w63, some w2690, none, none, some w0, none, none, none, none, some w7, none,
  some w3869, some w97, some w122, none, none, none, none, none, none, some w4, some w198, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w14, some w987, some w7886, some w8558,
  some w353, some w41, none, none, some w17, some w349, some w15, none, none, none, some w363, none,
  none, none, none, some w2286, some w26594, some w3275, some w424, some w2760, some w16, some w392, none, none,
  none, none, some w510, some w22, some w3278, some w502, some w3543, some w7416, none, none, none, none,
  none, some w671, some w21, some w284, some w7402, none, none, none, none, none, none, none,
  some w96, some w23, some w5027, none, none, none, none, none, none, none, none, some w115,
  some w28536, some w1054, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w14621, some w10031, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w5222
]
private def group16_pathWords32 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361438419505, 444690940465, 509115449905, 0, 654565464625,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 299196903955, 0, 444690940435, 509115449875,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  489956148820, 591146415700, 654820651300, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23211909921, 27793183777, 31819715617, 36949094961,
  40926290721, 45507564577, 0, 0, 15729124674, 18631729938, 23211909906, 0, 0,
  0, 40926290706, 0, 0, 0, 0, 18699809299, 24318997011, 28079112723,
  32374080019, 36949094931, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27793174820, 32318828836, 36345360676, 40908763428, 43774346836, 0, 0, 0, 0,
  0, 28078969413, 32373936709, 36946650981, 41390602341, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40921807446, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40908763431, 43774137991, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2254057764, 2556797732, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586985832
]⟩

private def group16_seed32 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001137775127, group16_pathWords32, 3, [3, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 18
  validPaths := (show group16_pathWords32.checked 19001137775127 = true from checked_of_cells (cells := group16_pathCells32) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells33 : List (Option (WordWitness 10)) := [
  none, some w30074, some w30151, some w30234, none, some w231, some w3429, none, none, some w11, none, none,
  none, some w30233, none, none, none, none, none, none, none, none, none, none,
  none, some w63, some w2690, none, none, some w0, none, none, none, none, some w30489, some w3184,
  none, some w3087, some w32249, none, none, none, none, none, none, none, none, none,
  none, some w3739, none, none, none, none, none, none, some w30825, some w3314, some w32238, some w91,
  none, none, none, none, none, none, none, none, none, some w3331, none, none,
  none, none, none, none, none, none, some w32237, none, none, none, none, none,
  none, none, none, none, none, some w32674, none, none, none, none, none, none,
  none, none, none, none, none, some w3967, some w3820, some w2248, some w26596, some w2388, some w7886, some w2446,
  some w28878, some w41, none, none, some w25998, some w2247, some w26595, some w2495, none, some w2543, some w28877, none,
  none, none, none, none, none, some w3275, some w424, none, some w16, some w392, none, none,
  none, none, some w3827, some w26789, none, some w28169, some w4006, some w5595, none, none, none, none,
  none, none, none, none, some w5026, some w189, none, none, none, none, none, none,
  some w27071, some w18752, some w181, some w523, none, none, none, none, none, none, none, some w3671,
  some w3675, some w5050, none, none, none, none, none, none, none, none, some w28865, some w29492,
  none, none, none, none, none, none, none, none, none, some w29496, none, none,
  none, none, none, none, none, none, none, none, none, none, some w23421, none,
  none, some w23934, none, none, none, some w6433, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w23935, none, none,
  none, some w14849, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w9167
]
private def group16_pathWords33 : PathTable 10 := ⟨#[
  0, 156138759985, 237978145825, 299196904225, 0, 444690940465, 509115449905, 0, 0,
  728121033265, 0, 0, 0, 299196904210, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 444690940435, 509115449875,
  0, 0, 728121033235, 0, 0, 0, 0, 389103956260, 436635906340,
  0, 591185522980, 662876664100, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 728105161285, 0, 0, 0, 0,
  0, 0, 494227794310, 591183090550, 662836426630, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 728103133495, 0, 0,
  0, 0, 0, 0, 0, 0, 662836426600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 709778175625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9758672689, 14908281889, 18699809569, 24318997281, 27289744161, 31819715617, 36949095201,
  41429791521, 45507564577, 0, 0, 14873634114, 18699809554, 24318997266, 27289744146, 0,
  36949095186, 41429791506, 0, 0, 0, 0, 0, 0, 28079112723,
  32374080019, 0, 40926265875, 45506445843, 0, 0, 0, 0, 24319045924,
  27289744164, 0, 36949095204, 41429709092, 45506572580, 0, 0, 0, 0,
  0, 0, 0, 0, 40910393925, 45507351109, 0, 0, 0,
  0, 0, 0, 30908197254, 36948943734, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36948943159, 40908366135, 45506445879, 0,
  0, 0, 0, 0, 0, 0, 0, 41427285864, 44361135976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44361283209, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 931550241, 0, 0, 1754944545, 0,
  0, 0, 2844160801, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1754944547, 0, 0, 0, 2844152867, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2772570998
]⟩

private def group16_seed33 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18726259933719, group16_pathWords33, 3, [0, 2, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group16_pathWords33.checked 18726259933719 = true from checked_of_cells (cells := group16_pathCells33) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells34 : List (Option (WordWitness 10)) := [
  none, some w2508, some w1, some w2131, none, some w231, some w3429, none, none, some w11, none, none,
  none, some w2130, none, none, none, none, none, none, none, none, none, none,
  none, some w63, some w2690, none, none, some w0, none, none, none, none, some w2688, some w155,
  some w2770, none, some w122, none, none, none, none, none, none, some w4, some w198, none,
  none, none, none, none, none, none, none, none, some w5, some w185, some w3320, none,
  none, none, none, none, none, none, none, some w6, some w247, none, none, none,
  none, none, none, none, none, none, some w2616, none, none, none, none, none,
  none, none, none, none, none, some w2702, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w3973, some w302, some w3977, none,
  some w353, some w41, none, none, some w17, some w349, some w4143, some w303, some w5002, none, some w363, none,
  none, none, none, none, none, some w3275, some w424, none, some w16, some w392, none, none,
  none, none, some w510, some w15053, some w3278, some w502, some w3543, none, none, none, none, none,
  none, some w671, some w21, none, none, none, none, none, none, none, none, none,
  some w96, some w23, some w1250, some w9374, none, none, none, none, none, none, none, some w286,
  some w35, some w1054, none, none, none, none, none, none, none, none, some w348, some w5577,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w3807, none, some w10031, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w3647
]
private def group16_pathWords34 : PathTable 10 := ⟨#[
  0, 156085295665, 251665994785, 298341475105, 0, 444690940465, 509115449905, 0, 0,
  728121033265, 0, 0, 0, 298341475090, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 444690940435, 509115449875,
  0, 0, 728121033235, 0, 0, 0, 0, 375417090340, 435815067940,
  504266109220, 0, 654820651300, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 662249428870, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428840, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386211465,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23463568161, 27238441761, 31516631841, 0,
  40926290721, 45507564577, 0, 0, 15729124674, 18631729938, 23463568146, 27238441746, 31516631826,
  0, 40926290706, 0, 0, 0, 0, 0, 0, 28079112723,
  32374080019, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  28040638756, 32318828836, 36345360676, 40908763428, 0, 0, 0, 0, 0,
  0, 28078969413, 32373936709, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390589302, 43774138246, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 43774137991, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774138216,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1985622308, 0, 2556797732, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586911831
]⟩

private def group16_seed34 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001138233879, group16_pathWords34, 3, [3, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group16_pathWords34.checked 19001138233879 = true from checked_of_cells (cells := group16_pathCells34) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells35 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, some w443, none, none, none,
  some w26, some w2, none, some w788, some w7458, none, some w527, some w50, none, none, none, none,
  none, some w731, some w8031, none, none, some w56, none, none, none, none, some w27, none,
  some w7457, none, some w550, none, none, none, none, none, none, some w31, some w944, none,
  none, none, none, none, none, none, none, none, some w34, none, some w8732, none,
  none, none, none, none, none, none, none, some w39, some w32234, some w604, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w2965, some w130, some w342, some w14, some w12870, some w15080, none,
  some w353, some w1204, none, none, some w1570, some w349, some w15, some w1343, some w9258, none, some w363, some w88,
  none, none, none, some w11259, none, some w1354, some w6916, none, some w7961, some w93, none, none,
  none, none, some w1687, some w82, some w7351, some w997, some w7939, some w10338, none, none, none, none,
  none, some w1816, some w86, none, some w282, none, none, none, none, none, none, none,
  some w232, some w90, some w13148, some w1055, none, none, none, none, none, none, none, some w268,
  some w113, some w1144, none, none, none, none, none, none, none, none, some w1576, some w114,
  none, none, none, none, none, none, none, none, none, some w1525, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2112, some w936, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w10074
]
private def group16_pathWords35 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 662272697665,
  0, 0, 0, 251665994770, 298089816850, 0, 444690940210, 509115449650, 0,
  662251595650, 728121033010, 0, 0, 0, 0, 0, 444690940195, 509115449635,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  508326060820, 0, 654820651540, 0, 0, 0, 0, 0, 0,
  444690800965, 509115310405, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662835505270, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662835505255, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573000513, 15729124673, 18631729953, 23211909921, 27785405761, 31770378801, 0,
  40926290721, 43797407041, 0, 0, 15729054738, 18631729938, 23211909906, 27793183762, 31819715602,
  0, 40926290706, 45507564562, 0, 0, 0, 17490732451, 0, 27793183763,
  31770378771, 0, 41429729811, 45507564563, 0, 0, 0, 0, 23229772308,
  27793175060, 32318829076, 36345360916, 40908763668, 44400386836, 0, 0, 0, 0,
  0, 28078973253, 32373940549, 0, 41390606181, 0, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 41427216502, 45502108758, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 45501990247, 0,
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
  0, 0, 0, 0, 0, 0, 0, 2552317287, 2736866663,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2772513417
]⟩

private def group16_seed35 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001141903887, group16_pathWords35, 3, [6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group16_pathWords35.checked 19001141903887 = true from checked_of_cells (cells := group16_pathCells35) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells36 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w231, some w3429, none, some w38, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, some w63, some w2690, none, none, some w0, none, none, none, none, some w7, none,
  some w384, none, some w210, none, none, none, none, none, none, some w4, some w198, none,
  none, none, none, none, none, none, none, none, some w5, none, some w690, none,
  none, none, none, none, none, none, none, some w6, some w19826, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w14, some w7329, some w4342, none,
  some w4007, some w283, none, none, some w17, some w349, some w15, none, some w4785, none, some w4819, none,
  none, none, none, none, none, some w3275, some w424, none, some w16, some w392, none, none,
  none, none, some w510, some w5252, some w3278, some w502, some w19005, some w5586, none, none, none, none,
  none, some w671, some w21, none, none, none, none, none, none, none, none, none,
  some w96, some w23, some w7409, some w192, none, none, none, none, none, none, none, some w115,
  some w170, some w619, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w3807, none, some w24908, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2113
]
private def group16_pathWords36 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690940465, 509115449905, 0, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 444690940435, 509115449875,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  508326064420, 0, 662875681060, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662836426870, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662836426855, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23211909921, 27786892321, 31770379041, 0,
  41429730081, 43896951841, 0, 0, 15729124674, 18631729938, 23211909906, 0, 31770379026,
  0, 41429730066, 0, 0, 0, 0, 0, 0, 28079112723,
  32374080019, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27289727268, 32318828836, 36345360676, 41429774628, 44400390436, 0, 0, 0, 0,
  0, 28078969413, 32373936709, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41427286134, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1985622308, 0, 2589360932, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2553431399
]⟩

private def group16_seed36 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001146098199, group16_pathWords36, 3, [3, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group16_pathWords36.checked 19001146098199 = true from checked_of_cells (cells := group16_pathCells36) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells37 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w231, some w132, none, some w6218, some w11, none, none,
  none, some w2, none, none, some w131, none, none, none, none, none, none, none,
  none, some w63, some w2690, none, some w4038, some w0, none, none, none, none, some w7, none,
  none, none, some w122, none, none, none, none, none, none, some w4, some w198, none,
  some w196, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w4420, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w9195, some w489, some w5522, some w14, some w4776, some w27238, none,
  some w353, some w41, none, none, some w17, some w5800, some w15, some w5809, some w27237, none, some w363, none,
  none, none, none, none, none, some w3275, some w424, none, some w16, some w392, none, none,
  none, none, some w510, some w22, some w3278, some w502, some w3543, none, none, none, none, none,
  none, some w671, some w21, none, some w1484, some w734, none, none, none, none, none, none,
  some w96, some w23, some w7937, none, none, none, none, none, none, none, none, some w115,
  some w35, some w1054, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w6849, none, some w5218, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1307
]
private def group16_pathWords37 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690940465, 508224447265, 0, 662875685425,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  0, 0, 0, 0, 0, 0, 0, 444690940435, 509115449875,
  0, 662875685395, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 654820651300, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 662249441125, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 653943612775, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9805650481, 15729054753, 19451454241, 23211909921, 27787633441, 31814165281, 0,
  40926290721, 45507564577, 0, 0, 15729124674, 19451454226, 23211909906, 27787633426, 31814165266,
  0, 40926290706, 0, 0, 0, 0, 0, 0, 28079112723,
  32374080019, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27793174820, 32318828836, 36345360676, 40908763428, 0, 0, 0, 0, 0,
  0, 28078969413, 32373936709, 0, 41391785829, 43774150501, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40871475798, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774137991, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2017829665,
  0, 2554700577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586985831
]⟩

private def group16_seed37 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001154486807, group16_pathWords37, 3, [0, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group16_pathWords37.checked 19001154486807 = true from checked_of_cells (cells := group16_pathCells37) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells38 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w231, some w3429, none, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, some w63, some w2690, none, none, some w0, none, none, none, none, some w7, none,
  some w112, none, some w122, none, none, none, none, none, none, some w4, some w198, none,
  none, none, none, none, none, none, none, none, some w5, none, some w129, none,
  none, none, none, none, none, none, none, some w6, some w2267, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w14, some w987, some w275, none,
  some w353, some w41, none, none, some w17, some w349, some w15, none, some w289, none, some w363, none,
  none, none, none, none, none, some w3275, some w424, none, some w16, some w392, none, none,
  none, none, some w510, some w3657, some w3278, some w502, some w3543, none, none, none, none, none,
  none, some w671, some w21, none, none, none, none, none, none, none, none, none,
  some w96, some w23, some w1710, some w1069, none, none, none, none, none, none, none, some w115,
  some w35, some w5578, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w3807, none, some w7804, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1307
]
private def group16_pathWords38 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690940465, 509115449905, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 444690940435, 509115449875,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  508292641060, 0, 654820651300, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249429095, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23211909921, 27793183777, 31768290081, 0,
  40926290721, 45507564577, 0, 0, 15729124674, 18631729938, 23211909906, 0, 31768290066,
  0, 40926290706, 0, 0, 0, 0, 0, 0, 28079112723,
  32374080019, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27788980516, 32318828836, 36345360676, 40908763428, 0, 0, 0, 0, 0,
  0, 28078969413, 32373936709, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41391773814, 43774138486, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774138471, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1985622308, 0, 2556047652, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586985831
]⟩

private def group16_seed38 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001171264023, group16_pathWords38, 3, [3, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group16_pathWords38.checked 19001171264023 = true from checked_of_cells (cells := group16_pathCells38) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells39 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w120, none, some w1472, some w423, some w13, none, none,
  none, some w2, none, some w119, none, none, none, some w12, none, none, none, none,
  none, some w63, none, none, none, some w0, none, none, none, none, some w7, some w2157,
  none, some w31421, some w122, some w32689, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w8086,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w1804, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w291, none, none, none, some w5828,
  some w80, some w41, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w502, some w1325, some w29521, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w786,
  none, none, none, some w250, some w193, some w7288, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w3808, some w10042, some w7822,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w10024, some w427, none, none, none, none, none, none, none, none,
  none, some w1549
]
private def group16_pathWords39 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 444690940705, 0, 581519517985, 654820652065,
  728121033505, 0, 0, 0, 298089816850, 0, 444690940690, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 444690940435, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444682287700,
  0, 581526167860, 654820651300, 710406644020, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 709794895990, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726406551160, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611505, 0, 0, 0, 36345361441,
  40926266145, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 36345360676, 40926290724, 44400415284, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164413217, 0, 0, 0,
  2271560481, 2557891617, 2775025953, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271585060, 2557893172, 2775025956, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2452903544,
  2737067640, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2739234697
]⟩

private def group16_seed39 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001607471671, group16_pathWords39, 2, [0, 3, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group16_pathWords39.checked 19001607471671 = true from checked_of_cells (cells := group16_pathCells39) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells40 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w6196, none, none, none, some w464, none, none,
  some w26, some w2, none, some w788, none, some w453, none, some w50, none, none, none, some w3551,
  none, some w731, none, some w279, none, some w56, none, none, none, none, some w27, some w30726,
  none, some w4645, some w550, some w4660, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, none, some w5095,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w436, some w51, none, none, none, some w2753, none, some w88,
  none, none, none, some w134, none, none, none, some w3404, none, some w3070, none, none,
  none, none, none, none, none, some w997, none, some w7423, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2506,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w11039, some w11051, none, none,
  none, some w4314, none, some w1641, none, none, none, some w6384, none, none, none, some w1295,
  none, some w2166, none, none, none, none, none, none, none, some w6403, none, some w3521,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w3962
]
private def group16_pathWords40 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 444682446145, 0, 0, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 0, 444690940210, 0, 581519358610,
  0, 728121033010, 0, 0, 0, 279869613475, 0, 444690940195, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444682446100,
  0, 581526168340, 654820651540, 710406644500, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 709763438710, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 15729124626, 18630613554, 0, 0, 0,
  36344773266, 0, 45507564562, 0, 0, 0, 18630611475, 0, 0,
  0, 36345385491, 0, 44400415251, 0, 0, 0, 0, 0,
  0, 0, 36345360916, 0, 44400415252, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 45402379896,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 827750546, 1096186002, 0, 0,
  0, 2271585042, 0, 2844222738, 0, 0, 0, 1164413219, 0,
  0, 0, 2271559971, 0, 2844222739, 0, 0, 0, 0,
  0, 0, 0, 2271585044, 0, 2844222740, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2736871032
]⟩

private def group16_seed40 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001607471695, group16_pathWords40, 2, [1, 2, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group16_pathWords40.checked 19001607471695 = true from checked_of_cells (cells := group16_pathCells40) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells41 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w231, none, some w148, none, some w11, none, none,
  none, some w2, none, some w661, none, none, none, none, none, none, none, some w1026,
  none, some w63, none, none, none, some w0, none, none, none, none, some w7, some w3303,
  none, some w3433, some w122, some w667, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w3444,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, some w4562, some w291, none, some w987, none, none,
  none, some w41, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w134, none, some w3528, none, none, none, some w3070, none, none,
  none, none, none, some w22, none, none, none, some w1131, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w29482, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w17213, some w786,
  none, some w149, none, none, none, some w7288, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w6384, none, some w23900, none, none,
  none, some w2166, none, none, none, none, none, some w472, none, none, none, some w7822,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w10061
]
private def group16_pathWords41 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690940465, 0, 581519448625, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 444690797890, 0, 0,
  0, 0, 0, 0, 0, 283826948515, 0, 444690940435, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690928420,
  0, 581516372260, 654820651300, 728121021220, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 700436355190, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15659927841, 18630611505, 0, 27793183777, 0, 0,
  0, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 18630611475, 0, 27792655635,
  0, 0, 0, 44400415251, 0, 0, 0, 0, 0,
  27793174820, 0, 0, 0, 45507563812, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 44311943286, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 848852561, 1164413217, 0, 1737073441, 0,
  0, 0, 2775025953, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1164413219, 0,
  1737073939, 0, 0, 0, 2844222739, 0, 0, 0, 0,
  0, 1737073444, 0, 0, 0, 2775025956, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2735904886
]⟩

private def group16_seed41 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001607471703, group16_pathWords41, 2, [0, 2, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group16_pathWords41.checked 19001607471703 = true from checked_of_cells (cells := group16_pathCells41) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells42 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w6196, none, none, none, some w464, none, none,
  some w26, some w2, none, some w477, none, some w453, none, some w50, none, none, none, some w3551,
  none, some w731, none, some w279, none, some w56, none, none, none, none, some w27, some w4637,
  none, some w2183, some w550, some w397, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, none, some w3886,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w4135, some w4562, some w291, some w14, some w1601, some w27340, some w1421,
  some w353, some w141, none, none, some w950, some w51, some w15, some w1600, some w851, none, some w363, some w142,
  none, none, none, some w134, none, some w1354, some w2169, some w3404, some w123, some w3070, none, none,
  none, none, some w787, some w82, some w9278, some w997, some w684, some w7423, none, none, none, none,
  none, some w992, some w86, none, none, some w588, none, none, none, none, none, none,
  some w1022, some w90, none, some w13199, none, none, none, none, none, none, none, some w904,
  some w113, some w838, none, none, none, none, none, none, none, none, some w1002, some w1485,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w14465, none, none, some w312,
  none, none, none, some w2207, none, none, none, none, none, some w12512, none, none,
  none, some w12686, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1738
]
private def group16_pathWords42 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 444682446145, 0, 0, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 0, 444690813970, 0, 581519358610,
  0, 728121033010, 0, 0, 0, 279869613475, 0, 444690940195, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690936340,
  0, 581518922260, 654820651540, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 701490174070, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11147827761, 15659927841, 18630611505, 23211909921, 27793183521, 32365585729, 36344932641,
  40926290721, 45507564321, 0, 0, 13226113170, 18630613554, 23211909906, 27793183506, 32373953554,
  0, 40926290706, 45507564306, 0, 0, 0, 18630611475, 0, 27793183763,
  32374079779, 36345385491, 40926265635, 44400415251, 0, 0, 0, 0, 23211877140,
  27793175060, 32374075924, 36345360916, 40926261780, 44400415252, 0, 0, 0, 0,
  0, 27792650565, 32373940549, 0, 0, 43774478181, 0, 0, 0,
  0, 0, 0, 32365548630, 36946711638, 0, 44343400566, 0, 0,
  0, 0, 0, 0, 0, 36812440935, 41391572327, 45402375527, 0,
  0, 0, 0, 0, 0, 0, 0, 39243241080, 45400413816,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 978745490, 0, 0, 1737073426,
  0, 0, 0, 2844222770, 0, 0, 0, 0, 0,
  1698769315, 0, 0, 0, 2775025955, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2837648470
]⟩

private def group16_seed42 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001607471887, group16_pathWords42, 3, [1, 2, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group16_pathWords42.checked 19001607471887 = true from checked_of_cells (cells := group16_pathCells42) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells43 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w6196, none, none, none, some w464, none, none,
  some w26, some w2, some w730, some w788, none, some w453, some w8059, some w50, none, none, none, some w9414,
  none, some w731, none, some w31366, none, some w56, none, none, none, none, some w27, some w2157,
  some w31073, some w4645, some w550, some w4660, none, none, none, none, none, some w31, none, none,
  none, some w2775, none, none, none, none, none, none, some w31072, none, none, some w5095,
  none, none, none, none, none, none, none, some w31510, none, none, none, none,
  none, none, none, none, none, none, some w31774, some w411, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w7310, none, none, none, some w11406, none, some w88,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w997, none, some w7423, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w114,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w11054, none, none,
  none, some w4314, none, some w2963, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w6403, none, some w10081,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w4555
]
private def group16_pathWords43 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 444682446145, 0, 0, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 361154255410, 444690940210, 0, 581519358610,
  654816074290, 728121033010, 0, 0, 0, 299196965155, 0, 444690940195, 0,
  581452540195, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444682287700,
  517849372180, 581526168340, 654820651540, 710406644500, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 700776407365, 0, 0, 0, 0,
  0, 0, 517849371670, 0, 0, 709763438710, 0, 0, 0,
  0, 0, 0, 0, 589008552295, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 628043814520, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 18699810322, 0, 0, 0,
  36340783666, 0, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 36345360916, 0, 44400415252, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1163999890, 0, 0,
  0, 2271585042, 0, 2844221746, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271585044, 0, 2837648980, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2837649016
]⟩

private def group16_seed43 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001607472655, group16_pathWords43, 2, [1, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group16_pathWords43.checked 19001607472655 = true from checked_of_cells (cells := group16_pathCells43) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells44 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w231, none, some w148, some w1253, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w310,
  none, some w63, none, none, none, some w0, none, none, none, none, some w7, some w2157,
  some w72, none, some w122, some w135, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w4135, some w4562, some w3822, some w14, some w987, some w1466, some w7913,
  some w353, some w41, none, none, some w17, some w51, some w15, none, none, none, some w363, none,
  none, none, none, some w134, some w2667, some w1321, some w424, some w3404, some w16, some w3070, none, none,
  none, none, some w73, some w22, some w582, some w502, some w1325, some w474, none, none, none, none,
  none, some w87, some w21, none, some w6149, some w588, none, none, none, none, none, none,
  some w96, some w23, none, none, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w786,
  none, none, none, none, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w3381
]
private def group16_pathWords44 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 444690940465, 0, 581519448625, 654817122865,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 299196965395, 0, 444690940435, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444682287700,
  517982987860, 0, 654820651300, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11147827761, 15659927841, 18699810337, 23211909921, 27793183777, 32374080049, 36345385521,
  40926290721, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  0, 40926290706, 0, 0, 0, 0, 18630611475, 24319058451, 27793183779,
  32374080019, 36345385491, 40926265875, 44400415251, 0, 0, 0, 0, 23211909924,
  27793174820, 32373941844, 36345360676, 40926290724, 43798525524, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 40926057381, 43774478181, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164413217, 0, 0, 0,
  0, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2586912340
]⟩

private def group16_seed44 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001607473687, group16_pathWords44, 3, [0, 3, 8]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group16_pathWords44.checked 19001607473687 = true from checked_of_cells (cells := group16_pathCells44) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells45 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w241, none, some w6196, none, some w31389, none, some w464, none, none,
  some w26, some w240, none, some w788, some w422, some w453, some w8060, some w50, none, none, none, some w3551,
  none, some w731, none, some w279, none, some w56, none, none, none, none, some w5884, some w2157,
  some w5894, some w4645, some w550, some w4660, none, none, none, none, none, some w31, none, some w2310,
  none, some w374, none, none, none, none, none, none, some w8041, none, none, some w5095,
  none, none, none, none, none, none, none, some w8706, none, some w2926, none, none,
  none, none, none, none, none, none, some w8731, some w411, none, none, none, none,
  none, none, none, none, none, some w8750, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w3823, none, none, none, some w607, none, some w88,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w10247, none, some w546, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w15415,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w14475, none, none,
  none, some w24477, none, some w806, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w24478, none, some w4762,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2961
]
private def group16_pathWords45 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 299196965665, 0, 444682446145, 0, 581484258625, 0,
  700776408385, 0, 0, 251665994770, 299196965650, 0, 444690940210, 517983327250, 581519358610,
  654818563090, 728121033010, 0, 0, 0, 279869613475, 0, 444690940195, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 389104939540, 444682287700,
  517985415700, 581526168340, 654820651540, 710406644500, 0, 0, 0, 0, 0,
  444690800965, 0, 581492613445, 0, 728120893765, 0, 0, 0, 0,
  0, 0, 517985276470, 0, 0, 709763438710, 0, 0, 0,
  0, 0, 0, 0, 591183029095, 0, 701778438535, 0, 0,
  0, 0, 0, 0, 0, 0, 662835443320, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 709762443145,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 18699810354, 0, 0, 0,
  36946990098, 0, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 36949078548, 0, 45507555860, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 44360152696,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1094088850, 0, 0,
  0, 2309317394, 0, 2844222226, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2309317396, 0, 2844222228, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2837526136
]⟩

private def group16_seed45 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001607475727, group16_pathWords45, 2, [1, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group16_pathWords45.checked 19001607475727 = true from checked_of_cells (cells := group16_pathCells45) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells46 : List (Option (WordWitness 10)) := [
  none, some w632, some w1, some w241, none, some w231, some w59, some w148, some w1380, some w11, none, none,
  none, some w240, none, none, none, none, none, none, none, none, none, none,
  none, some w63, none, none, none, some w0, none, none, none, none, some w125, some w2157,
  some w145, some w19636, some w122, some w135, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w225, none, none, none,
  none, none, none, none, none, none, none, some w331, none, none, none, none,
  none, none, none, none, none, none, some w567, none, none, none, none, none,
  none, none, none, none, none, some w909, none, none, none, none, none, none,
  none, none, none, none, none, some w4135, some w4562, some w291, some w2492, some w987, some w3161, some w188,
  some w353, some w41, none, none, some w17, some w3823, some w2491, none, some w3160, none, some w363, none,
  none, none, none, some w134, none, some w1321, some w424, some w3404, some w16, some w3070, none, none,
  none, none, some w4772, some w22, some w7359, some w3845, some w1325, some w165, none, none, none, none,
  none, some w87, some w21, some w1872, some w160, some w475, none, none, none, none, none, none,
  some w5008, some w3406, none, none, none, none, none, none, none, none, none, some w5022,
  some w3168, some w19153, none, none, none, none, none, none, none, none, some w5038, some w2990,
  none, none, none, none, none, none, none, none, none, some w5293, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w786,
  none, none, none, none, some w2017, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w6416
]
private def group16_pathWords46 : PathTable 10 := ⟨#[
  0, 156138763825, 251665994785, 299196965665, 0, 444690940465, 517983327265, 581519448625, 654818563105,
  728121033265, 0, 0, 0, 299196965650, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 444690940435, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 389104939300, 444682287700,
  517985415460, 581482748500, 654820651300, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517985280310, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591183090535, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662836426360, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 709778171785,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11147827761, 15659927841, 18630611505, 24319058721, 27793183777, 32374088481, 36946990113,
  40926290721, 45507564577, 0, 0, 15729124674, 18699810354, 24319058706, 0, 32374088466,
  0, 40926290706, 0, 0, 0, 0, 18630611475, 0, 27793183779,
  32374080019, 36345385491, 40926265875, 44400415251, 0, 0, 0, 0, 24319058724,
  27793174820, 32374088484, 36949078308, 40926290724, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36343288389, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32374080054, 36948943158, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36948943719, 41427276647, 44395735431, 0,
  0, 0, 0, 0, 0, 0, 0, 41427285624, 44361135736,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44361279369, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164413217, 0, 0, 0,
  0, 2587251745, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2589339940
]⟩

private def group16_seed46 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001607475735, group16_pathWords46, 3, [0, 3, 8]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group16_pathWords46.checked 19001607475735 = true from checked_of_cells (cells := group16_pathCells46) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells47 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w6196, none, none, none, some w464, none, none,
  some w26, some w2, none, some w788, none, some w453, none, some w50, none, none, none, some w3551,
  none, some w731, none, some w279, none, some w56, none, none, none, none, some w27, some w30635,
  none, some w4645, some w550, some w4660, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w31511, none, some w2618,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w134, none, some w1354, none, some w3404, none, some w3070, none, none,
  none, none, none, some w82, none, some w997, none, some w7423, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w90, none, some w29488, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w114,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w9097, none, some w23859, none, some w24480,
  none, some w12686, none, none, none, none, none, some w8396, none, some w6403, none, some w9159,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w6405, none, some w1738, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1141
]
private def group16_pathWords47 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 444682446145, 0, 0, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 0, 444690940210, 0, 581519358610,
  0, 728121033010, 0, 0, 0, 279869613475, 0, 444690940195, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 436529104660,
  0, 581526168340, 654820651540, 710406644500, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 589008552310, 0, 700776387670, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 18630611475, 0, 27793183763,
  0, 36345385491, 0, 44400415251, 0, 0, 0, 0, 0,
  27793175060, 0, 36345360916, 0, 44400415252, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 36946711638, 0, 44360177782, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1168738067, 0,
  1705608979, 0, 2309318419, 0, 2775025955, 0, 0, 0, 0,
  0, 1737040660, 0, 2271585044, 0, 2737407764, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2300777558, 0, 2837648470, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2736019064
]⟩

private def group16_seed47 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001607504399, group16_pathWords47, 2, [2, 3, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group16_pathWords47.checked 19001607504399 = true from checked_of_cells (cells := group16_pathCells47) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells48 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w231, none, some w148, none, some w11, none, none,
  none, some w2, none, none, none, some w745, none, none, none, none, none, none,
  none, some w63, none, none, none, some w0, none, none, none, none, some w7, some w13324,
  none, some w13393, some w122, some w135, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w3564, none, some w789,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w3732, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w291, none, some w987, none, some w7913,
  none, some w41, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w22, none, some w502, none, some w4014, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w23, none, some w1390, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w37,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w786,
  none, some w149, none, some w2659, none, some w7288, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472, none, some w3808, none, some w17834,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2658, none, some w17829, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w25293
]
private def group16_pathWords48 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690940465, 0, 581519448625, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 591146739010,
  0, 0, 0, 0, 0, 0, 0, 444690940435, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 436635898660,
  0, 591185515300, 654820651300, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 580150436950, 0, 728115651670, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700472181400, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611505, 0, 27793183777, 0, 36345385521,
  0, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  27793174820, 0, 36345360676, 0, 45402388052, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 36946650198, 0, 45507224662, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164413217, 0, 1737073441, 0,
  2271585057, 0, 2775025953, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073444, 0, 2271585060, 0, 2774995748, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2266178646, 0, 2772578678, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2772578680
]⟩

private def group16_seed48 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001607504407, group16_pathWords48, 2, [0, 3, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group16_pathWords48.checked 19001607504407 = true from checked_of_cells (cells := group16_pathCells48) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells49 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w231, none, some w107, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, some w63, none, none, none, some w0, none, none, none, none, some w7, some w3184,
  none, some w3087, some w122, some w135, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w3314, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w3967, some w3820, some w2248, some w14, some w2388, some w1466, some w2446,
  some w353, some w41, none, none, some w17, some w2247, some w15, some w2495, none, some w2543, some w363, none,
  none, none, none, some w134, none, some w1321, some w424, some w3404, some w16, some w3070, none, none,
  none, none, some w3827, some w22, some w6123, some w502, some w4006, some w2083, none, none, none, none,
  none, some w87, some w21, none, none, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w523, none, none, none, none, none, none, none, some w3671,
  some w35, none, none, none, none, none, none, none, none, none, some w4005, some w37,
  none, none, none, none, none, none, none, none, none, some w4622, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w786,
  none, some w149, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472
]
private def group16_pathWords49 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690940465, 0, 591152960545, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 444690940435, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 436635906340,
  0, 591185522980, 654820651300, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591183090550, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9758672689, 14908281889, 18699809569, 23211909921, 27289744161, 32374080049, 36949095201,
  40926290721, 45507564577, 0, 0, 15729124674, 18699809554, 23211909906, 27289744146, 0,
  36949095186, 40926290706, 0, 0, 0, 0, 18630611475, 0, 27793183779,
  32374080019, 36345385491, 40926265875, 44400415251, 0, 0, 0, 0, 24319045924,
  27793174820, 32365427284, 36345360676, 41429709092, 45400421972, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 0, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36948943159, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41427276664, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44361136009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164413217, 0, 1737073441, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073444
]⟩

private def group16_seed49 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001607602711, group16_pathWords49, 3, [0, 3, 5]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group16_pathWords49.checked 19001607602711 = true from checked_of_cells (cells := group16_pathCells49) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells50 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w84, none, some w31512, none, some w464, none, none,
  some w26, some w2, none, some w83, none, some w11726, none, some w50, none, none, none, some w3551,
  none, some w731, none, some w13394, none, some w56, none, none, none, none, some w27, some w2157,
  none, some w4645, some w550, some w4660, none, none, none, none, none, some w31, none, some w694,
  none, none, none, none, none, none, none, none, some w34, some w31333, some w19755, some w1254,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w82, none, some w997, none, some w7423, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w90, none, some w2082, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w114,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w8396, none, some w6403, none, some w25050,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w6405, none, some w1738, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w5789
]
private def group16_pathWords50 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 434991899425, 0, 589008561985, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 0, 434991899410, 0, 591185527090,
  0, 728121033010, 0, 0, 0, 279869613475, 0, 444690940195, 0,
  591185527075, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444682287700,
  0, 581526168340, 654820651540, 710406644500, 0, 0, 0, 0, 0,
  444690800965, 0, 591147386725, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 580914420310, 654782380630, 700391650390, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  27793175060, 0, 36345360916, 0, 44400415252, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 36946711638, 0, 43798525014, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737040660, 0, 2271585044, 0, 2735904884, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2300777558, 0, 2837648470, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2837648504
]⟩

private def group16_seed50 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001607733775, group16_pathWords50, 2, [3, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group16_pathWords50.checked 19001607733775 = true from checked_of_cells (cells := group16_pathCells50) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells51 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w84, none, some w2699, none, some w11, none, none,
  none, some w2, none, some w83, none, none, none, none, none, none, none, none,
  none, some w63, none, some w572, none, some w0, none, none, none, none, some w7, some w2157,
  none, some w31506, some w122, some w135, none, none, none, none, none, some w4, none, some w127,
  none, none, none, none, none, none, none, none, some w5, some w31505, some w2095, some w1254,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w25873, some w26054, some w291, some w202, some w987, some w1466, some w8559,
  some w4805, some w41, none, none, some w17, some w51, some w203, some w692, none, none, some w5029, none,
  none, none, none, some w134, some w6104, some w1311, some w424, some w27684, some w16, some w29503, none, none,
  none, none, some w73, some w22, some w6123, some w502, some w1325, some w474, none, none, none, none,
  none, some w87, some w21, some w1066, some w896, some w2217, none, none, none, none, none, none,
  some w96, some w23, some w11482, some w2082, none, none, none, none, none, none, none, some w27894,
  some w35, none, none, none, none, none, none, none, none, none, some w28269, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472, none, some w3808, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1140
]
private def group16_pathWords51 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434991899425, 0, 591185527345, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 444690940435, 0,
  591185527315, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444682287700,
  0, 588967990900, 654820651300, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 588967990390, 654783363670, 700391650390, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11147696689, 15657830689, 18630611505, 22675039009, 27793183777, 32374080049, 36949095457,
  40924193569, 45507564577, 0, 0, 15729124674, 18630613554, 22675038994, 27186993714, 0,
  0, 40924193554, 0, 0, 0, 0, 18630611475, 24319050259, 27186991635,
  32374080019, 36311831059, 40926265875, 44366860819, 0, 0, 0, 0, 23211909924,
  27793174820, 32365427284, 36345360676, 40926290724, 43798525524, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946724709, 41390589797, 43774478149, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40923970134, 43798525014, 0, 0,
  0, 0, 0, 0, 0, 36810499399, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 39212176504, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073444, 0, 2271585060, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309170262
]⟩

private def group16_seed51 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001607733783, group16_pathWords51, 3, [3, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group16_pathWords51.checked 19001607733783 = true from checked_of_cells (cells := group16_pathCells51) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells52 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w231, none, some w148, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, some w63, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, none, some w122, some w135, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w4135, some w414, some w274, some w14, some w302, some w1466, some w7913,
  some w353, some w41, none, none, some w17, some w273, some w15, some w303, none, none, some w363, none,
  none, none, none, some w134, none, some w1321, some w424, some w3404, some w16, some w333, none, none,
  none, none, some w432, some w22, some w6123, some w502, some w4367, some w474, none, none, none, none,
  none, some w87, some w21, none, none, some w588, none, none, none, none, none, none,
  some w96, some w23, some w1250, some w2899, none, none, none, none, none, none, none, some w286,
  some w35, none, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w786,
  none, some w149, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w7260
]
private def group16_pathWords52 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690940465, 0, 581519448625, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 444690940435, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 654820651300, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11147827761, 15729120289, 18648507169, 23211909921, 27238441761, 32374080049, 36345385521,
  40926290721, 45507564577, 0, 0, 15729124674, 18648507154, 23211909906, 27238441746, 0,
  0, 40926290706, 0, 0, 0, 0, 18630611475, 0, 27793183779,
  32374080019, 36345385491, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 32365427284, 36345360676, 40925540644, 43798525524, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 0, 43774478181, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390589302, 43774478166, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164413217, 0, 1737073441, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1733964068
]⟩

private def group16_seed52 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001607995927, group16_pathWords52, 3, [0, 3, 5]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group16_pathWords52.checked 19001607995927 = true from checked_of_cells (cells := group16_pathCells52) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells53 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w6196, none, none, none, some w464, none, none,
  some w26, some w2, none, some w788, some w1111, some w453, none, some w50, none, none, none, some w30193,
  none, some w731, none, some w279, none, some w56, none, none, none, none, some w27, some w2157,
  some w30947, some w4645, some w550, some w4660, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, some w31775, some w5095,
  none, none, none, none, none, none, none, some w39, none, some w3095, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w11260, none, some w1343, none, none, none, some w88,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w82, none, none, none, some w7423, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w5291, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w6837, none, some w312,
  none, none, none, some w25307, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w8396, none, none, none, some w7284,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1738
]
private def group16_pathWords53 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 444682446145, 0, 0, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 0, 444690940210, 508217039410, 581519358610,
  0, 728121033010, 0, 0, 0, 281444460835, 0, 444690940195, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444682287700,
  508319406100, 581526168340, 654820651540, 710406644500, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 628043815030, 709763438710, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700776007015, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 17590278706, 0, 27793183762, 0,
  0, 0, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  27793175060, 0, 0, 0, 44400415252, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 43798500438, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1164411186, 0, 1737073426,
  0, 0, 0, 2775023922, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737040660, 0, 0, 0, 2736289364, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2837648470
]⟩

private def group16_seed53 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001609568783, group16_pathWords53, 2, [1, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group16_pathWords53.checked 19001609568783 = true from checked_of_cells (cells := group16_pathCells53) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells54 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w231, some w2555, some w148, some w1561, some w11, none, none,
  none, some w2, none, none, none, none, some w1396, none, none, none, none, some w30200,
  none, some w63, some w1528, none, none, some w0, none, none, none, none, some w7, some w2157,
  some w19555, none, some w122, some w2368, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w19827, none,
  none, none, none, none, none, none, none, some w6, none, some w1610, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w3007, none, none, none, none, none, none,
  none, none, none, none, none, none, some w4562, some w291, none, none, some w1466, none,
  none, some w41, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w134, none, none, some w424, none, none, some w3070, none, none,
  none, none, none, none, some w18447, none, none, some w19156, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2398, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w11040, some w786,
  none, none, some w10010, none, none, some w7288, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3950, none, none, some w14585, none,
  none, some w25298, none, none, none, none, none, none, some w3807, none, none, some w25306,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w351
]
private def group16_pathWords54 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690940465, 508217764225, 581519448625, 662268372865,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  662255920450, 0, 0, 0, 0, 286057199635, 0, 444690940435, 508217624995,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444682287700,
  508326056740, 0, 654820651300, 726438278740, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662836549750, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728017028455, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700490077225,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15659927841, 18630611505, 0, 0, 32374080049, 0,
  0, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 18630611475, 0, 0,
  32374080019, 0, 0, 44400415251, 0, 0, 0, 0, 0,
  0, 31770378532, 0, 0, 44400382756, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 45501007207, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 843409281, 1164413217, 0, 0, 2023380001,
  0, 0, 2775025953, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1164411171, 0,
  0, 1985647123, 0, 0, 2772604947, 0, 0, 0, 0,
  0, 0, 1985622308, 0, 0, 2775023908, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2735883623
]⟩

private def group16_seed54 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001609568791, group16_pathWords54, 2, [0, 2, 3, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group16_pathWords54.checked 19001609568791 = true from checked_of_cells (cells := group16_pathCells54) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells55 : List (Option (WordWitness 10)) := [
  none, some w1678, none, some w3, none, some w6196, none, none, none, some w2098, none, none,
  some w26, some w2, none, some w788, none, some w453, some w354, some w50, none, none, none, some w30186,
  none, some w731, none, some w279, none, some w56, none, none, none, none, some w27, some w2157,
  some w10414, some w4645, some w10454, some w4660, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, some w19825, some w5095,
  none, none, none, none, none, none, none, some w39, none, some w408, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w1662, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w51, none, some w10151, none, none, none, some w771,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w10146, none, none, none, some w10339, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w679, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1498, none, some w12519,
  none, none, none, some w11200, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w8396, none, none, none, some w17838,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1738
]
private def group16_pathWords55 : PathTable 10 := ⟨#[
  0, 178837218625, 0, 298089816865, 0, 444682446145, 0, 0, 0,
  726445548865, 0, 0, 251665994770, 298089816850, 0, 444690940210, 0, 581519358610,
  662372242450, 728121033010, 0, 0, 0, 279871580035, 0, 444690940195, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444682287700,
  508326064660, 581526168340, 662875681300, 710406644500, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662835443830, 709763438710, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 702351229225,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 18630613554, 0, 27786892306, 0,
  0, 0, 43896951826, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  27289727508, 0, 0, 0, 44400390676, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 45503091798, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1164411666, 0, 1705607954,
  0, 0, 0, 2775024402, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737040660, 0, 0, 0, 2775024404, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2837648470
]⟩

private def group16_seed55 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001615860239, group16_pathWords55, 2, [1, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group16_pathWords55.checked 19001615860239 = true from checked_of_cells (cells := group16_pathCells55) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells56 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w231, none, some w148, some w38, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, some w63, none, none, none, some w0, none, none, none, none, some w7, some w2157,
  some w384, none, some w210, some w907, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w690, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w25880, some w4562, some w291, some w14, some w7329, some w4342, some w7913,
  some w4007, some w283, none, none, some w17, some w51, some w15, none, some w4785, none, some w4819, none,
  none, none, none, some w134, none, some w1321, some w424, some w3404, some w16, some w3070, none, none,
  none, none, some w73, some w5252, some w12916, some w502, some w11535, some w5586, none, none, none, none,
  none, some w87, some w21, none, none, some w1851, none, none, none, none, none, none,
  some w96, some w23, some w7409, some w192, none, none, none, none, none, none, none, some w115,
  some w170, some w619, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w29516, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, none, none, some w193, some w6077, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w11141, some w11201,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w25310
]
private def group16_pathWords56 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690940465, 0, 581519448625, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 444690940435, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444682287700,
  508326064420, 0, 662875681060, 726406821460, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662836426870, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11179292721, 15659927841, 18630611505, 23211909921, 27786892321, 31770379041, 36345385521,
  41429730081, 43896951841, 0, 0, 15729124674, 18630613554, 23211909906, 0, 31770379026,
  0, 41429730066, 0, 0, 0, 0, 18630611475, 0, 27793183779,
  32374080019, 36345385491, 40926265875, 44400415251, 0, 0, 0, 0, 23211909924,
  27289727268, 31770379044, 36345360676, 41429730084, 44400390436, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 0, 45400426341, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41427286134, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44400390441, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 0,
  0, 2557891617, 2775024417, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2453173844, 2775024420, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2775024425
]⟩

private def group16_seed56 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001615860247, group16_pathWords56, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 32
  validPaths := (show group16_pathWords56.checked 19001615860247 = true from checked_of_cells (cells := group16_pathCells56) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells57 : List (Option (WordWitness 10)) := [
  none, some w65, some w30128, some w3, none, some w30705, some w132, none, some w31776, some w464, none, none,
  some w26, some w2, some w4399, some w788, some w131, some w453, some w9487, some w50, none, none, none, some w19366,
  some w2687, some w30704, some w8685, some w279, some w8077, some w56, none, none, none, none, some w27, some w2157,
  some w19553, some w4645, some w550, some w4660, none, none, none, none, none, some w31, none, none,
  some w650, some w4866, none, none, none, none, none, none, some w34, none, some w19727, some w5095,
  none, none, none, none, none, none, none, some w39, some w9471, some w1679, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w32686, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1742, some w3404, none, some w3070, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w904,
  none, some w838, none, none, none, none, none, none, none, none, none, some w114,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w14585, some w24217,
  none, some w17832, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w4118, none, some w936, none, none, none, none, none, none,
  none, none, none, some w1141
]
private def group16_pathWords57 : PathTable 10 := ⟨#[
  0, 153168078145, 217337722945, 298089816865, 0, 444602159665, 508224447265, 0, 628043970625,
  700776408385, 0, 0, 251665994770, 298089816850, 371384728210, 444690940210, 508224447250, 581519358610,
  662875685170, 728121033010, 0, 0, 0, 311223292435, 371384723875, 444602159635, 508326068515,
  581519354275, 662875685155, 728121032995, 0, 0, 0, 0, 371390558740, 444682287700,
  508319312260, 581526168340, 654820651540, 710406644500, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 662265169765, 726438020965, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 627394824310, 709763438710, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 653927884135, 700391638375, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 710406312745,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  31764025875, 36345385491, 0, 44400415251, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36812440935, 0, 45402375527, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1985647123, 2220528147, 0, 2772996627, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2300659047, 0, 2736866663,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2736019064
]⟩

private def group16_seed57 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001624248847, group16_pathWords57, 2, [2, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group16_pathWords57.checked 19001624248847 = true from checked_of_cells (cells := group16_pathCells57) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells58 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w3180, some w231, some w132, some w148, some w6218, some w11, none, none,
  none, some w2, none, none, some w131, none, none, none, none, none, none, some w19366,
  none, some w63, some w4025, none, some w4038, some w0, none, none, none, none, some w7, some w2157,
  some w19553, none, some w122, some w135, none, none, none, none, none, some w4, none, none,
  some w196, none, none, none, none, none, none, none, some w5, none, some w19727, none,
  none, none, none, none, none, none, none, some w6, some w4420, some w1679, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, some w5232, none, none, none, some w7347, none,
  some w353, some w41, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w424, none, some w16, some w5587, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w35, some w4823, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, some w23439, none,
  none, none, some w6849, none, some w5218, some w12685, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w14585, none,
  some w4546, some w17832, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1307, some w351, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w25312
]
private def group16_pathWords58 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371384818225, 444690940465, 508224447265, 581519448625, 662875685425,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  0, 0, 0, 0, 0, 311223292435, 0, 444690940435, 508326068755,
  0, 662875685395, 728121033235, 0, 0, 0, 0, 371390558500, 444682287700,
  508319312260, 0, 654820651300, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 627394824310, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 653943612775, 700391638375, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15659926561, 0, 0, 0, 31770379297, 0,
  40926290721, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  32374080019, 0, 40926265875, 44400394771, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 41390589287, 43798512999, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 978618657, 0, 0, 0, 2017829665,
  0, 2554700577, 2775024673, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1985647123, 0, 2557891619, 2772996627, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586985831, 2735883623,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2775024681
]⟩

private def group16_seed58 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001624248855, group16_pathWords58, 2, [0, 2, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group16_pathWords58.checked 19001624248855 = true from checked_of_cells (cells := group16_pathCells58) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells59 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w6196, none, none, none, some w464, none, none,
  some w26, some w2, none, some w788, none, some w453, none, some w50, none, none, none, some w3551,
  none, some w731, none, some w279, none, some w56, none, none, none, none, some w27, some w30723,
  some w699, some w4645, some w550, some w4660, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, some w813, some w5097,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w950, some w51, none, some w1343, none, none, none, some w88,
  none, none, none, some w134, none, some w15037, none, none, none, some w3070, none, none,
  none, none, none, some w9234, none, none, none, some w7423, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2081, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w3644, some w2064, none, some w9988,
  none, none, none, some w3816, none, none, none, some w6384, none, some w9987, none, none,
  none, some w5511, none, none, none, none, none, some w23847, none, none, none, some w25320,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1738
]
private def group16_pathWords59 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 444682446145, 0, 0, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 0, 444690940210, 0, 581519358610,
  0, 728121033010, 0, 0, 0, 279869613475, 0, 444690940195, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444624085780,
  508292641300, 581526168340, 654820651540, 710406644500, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662265157750, 726438008950, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 13226113170, 18630613554, 0, 27793183762, 0,
  0, 0, 45507564562, 0, 0, 0, 18630611475, 0, 27789005331,
  0, 0, 0, 44400415251, 0, 0, 0, 0, 0,
  27788980756, 0, 0, 0, 44400415252, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 43789867126, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 983061522, 1166648082, 0, 1736811282,
  0, 0, 0, 2844082482, 0, 0, 0, 1164413219, 0,
  1736786211, 0, 0, 0, 2844082467, 0, 0, 0, 0,
  0, 1703486228, 0, 0, 0, 2777228052, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2837648470
]⟩

private def group16_seed59 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001641026063, group16_pathWords59, 2, [1, 2, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group16_pathWords59.checked 19001641026063 = true from checked_of_cells (cells := group16_pathCells59) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells60 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w231, some w3429, some w148, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, some w63, some w2690, none, none, some w0, none, none, none, none, some w7, some w2157,
  some w30958, none, some w122, some w135, none, none, none, none, none, some w4, some w198, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w4135, some w489, some w342, some w14, some w987, some w7886, some w7913,
  some w353, some w41, none, none, some w17, some w349, some w15, none, none, none, some w363, none,
  none, none, none, some w134, none, some w3275, some w424, some w3404, some w16, some w392, none, none,
  none, none, some w510, some w22, some w3278, some w502, some w3543, some w474, none, none, none, none,
  none, some w671, some w21, none, none, some w588, none, none, none, none, none, none,
  some w96, some w23, none, none, none, none, none, none, none, none, none, some w115,
  some w35, some w1054, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w786,
  none, none, some w6398, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w3807
]
private def group16_pathWords60 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690940465, 509115449905, 581519448625, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 444690940435, 509115449875,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444682287700,
  509106797140, 0, 654820651300, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11147827761, 15729054753, 18631729953, 23211909921, 27793183777, 31819715617, 36345385521,
  40926290721, 45507564577, 0, 0, 15729124674, 18631729938, 23211909906, 0, 0,
  0, 40926290706, 0, 0, 0, 0, 18630611475, 0, 28079112723,
  32374080019, 36345385491, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27793174820, 32318828836, 36345360676, 40908763428, 43798525524, 0, 0, 0, 0,
  0, 28078969413, 32373936709, 0, 0, 43774478181, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774137991, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164413217, 0, 0, 2019926817,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1985622308
]⟩

private def group16_seed60 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001674580503, group16_pathWords60, 3, [0, 3, 6]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group16_pathWords60.checked 19001674580503 = true from checked_of_cells (cells := group16_pathCells60) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells61 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w231, none, some w148, none, some w11, none, none,
  none, some w2, none, some w19499, none, none, none, some w1103, none, none, none, some w30197,
  none, some w63, none, some w874, none, some w0, none, none, none, none, some w7, some w2157,
  none, some w10424, some w122, some w10469, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w19905,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w794, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, some w4562, some w291, none, none, none, some w7913,
  none, some w41, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w134, none, none, none, some w3404, none, some w3070, none, none,
  none, none, none, none, none, some w502, none, some w29520, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w37,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w23440, some w786,
  none, none, none, some w2659, none, some w7288, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2800, none, none, none, some w1223,
  none, some w10075, none, none, none, none, none, none, none, some w3808, none, some w7822,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group16_pathWords61 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690940465, 0, 581519448625, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 444681397570, 0, 0,
  0, 700507972930, 0, 0, 0, 283896145315, 0, 444690940435, 0,
  581519415715, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444682287700,
  0, 581526164260, 654820651300, 710406640420, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 709780150390, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726170621560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15659927841, 18630611505, 0, 0, 0, 36345385521,
  0, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 18630611475, 0, 0,
  0, 36345385491, 0, 44400415251, 0, 0, 0, 0, 0,
  0, 0, 36345360676, 0, 44400415012, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 978745489, 1164413217, 0, 0, 0,
  2271585057, 0, 2775025953, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1164413203, 0,
  0, 0, 2271560211, 0, 2775025939, 0, 0, 0, 0,
  0, 0, 0, 2271585060, 0, 2775025956, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group16_seed61 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001875907095, group16_pathWords61, 2, [0, 2, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group16_pathWords61.checked 19001875907095 = true from checked_of_cells (cells := group16_pathCells61) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells62 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, some w4634, none, some w31423, some w3720, some w117, none, none,
  some w26, some w2, some w285, some w10401, none, some w31422, some w3719, some w579, none, none, none, none,
  none, some w63, none, none, none, some w0, none, none, none, none, some w27, none,
  none, some w10425, some w550, some w10470, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, none, some w3574,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w987, some w8513, some w3841,
  some w353, some w3687, none, none, some w613, some w121, some w15, some w1343, some w18484, some w3989, some w363, some w3857,
  none, none, none, none, none, some w1354, some w424, none, some w16, some w93, none, none,
  none, none, some w656, some w82, some w18446, some w997, some w3286, some w15420, none, none, none, none,
  none, some w773, some w86, none, none, none, none, none, none, none, none, none,
  some w832, some w90, none, some w19149, none, none, none, none, none, none, none, some w870,
  some w113, some w795, none, none, none, none, none, none, none, none, some w972, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w312,
  none, none, none, some w11202, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2383
]
private def group16_pathWords62 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 444683932705, 0, 581526172225, 654820651585,
  702637560865, 0, 0, 251665994770, 298089816850, 371390558530, 444683932690, 0, 581526171970,
  654820651330, 702637560850, 0, 0, 0, 0, 0, 444690940435, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 581526172180, 654820651540, 710406648340, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 709778184310, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27793183777, 32367072289, 36345385761,
  40926290721, 44400415521, 0, 0, 15442793490, 18630611730, 23211909906, 27793183762, 32367072274,
  36345385746, 40926290706, 44400415506, 0, 0, 0, 0, 0, 27793183763,
  32374080019, 0, 40926265875, 45507564563, 0, 0, 0, 0, 23211880980,
  27793175060, 31770358292, 36345360916, 40926290708, 44400415508, 0, 0, 0, 0,
  0, 27792712005, 32373940549, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32366531670, 36946711638, 0, 44360243318, 0, 0,
  0, 0, 0, 0, 0, 36828169575, 41391572327, 45418104167, 0,
  0, 0, 0, 0, 0, 0, 0, 39494899320, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1737073426,
  0, 0, 0, 2775025970, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2838631510
]⟩

private def group16_seed62 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19002144342559, group16_pathWords62, 3, [1, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group16_pathWords62.checked 19002144342559 = true from checked_of_cells (cells := group16_pathCells62) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells63 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w120, none, some w31424, some w423, some w13, none, none,
  none, some w2, none, some w119, none, none, none, some w12, none, none, none, none,
  none, some w63, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w3566, some w122, some w3575, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w3574,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w116, none, none, none, some w3841,
  some w80, some w3687, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w502, some w1325, some w5294, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2525,
  none, none, none, some w250, some w193, some w10076, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w3808, some w10042, some w17842,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1991, some w427, none, none, none, none, none, none, none, none,
  none, some w1549
]
private def group16_pathWords63 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 444690940705, 0, 581526172705, 654820652065,
  728121033505, 0, 0, 0, 298089816850, 0, 444690940690, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 444690940435, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 581526171940, 654820651300, 710406648100, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 709778184310, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611745, 0, 0, 0, 36345385761,
  40926266145, 44400415521, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 36345360676, 40926290724, 44400415524, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164413233, 0, 0, 0,
  2271560481, 2557891617, 2775025969, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271585060, 2557893172, 2775025972, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2468632184,
  2737067640, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2739234697
]⟩

private def group16_seed63 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19002144342583, group16_pathWords63, 2, [0, 3, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group16_pathWords63.checked 19002144342583 = true from checked_of_cells (cells := group16_pathCells63) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

def batch31 : Array (CliqueBoxSeed 10 3 7 8 (by decide)) :=
  #[group16_seed0, group16_seed1, group16_seed2, group16_seed3, group16_seed4, group16_seed5, group16_seed6, group16_seed7, group16_seed8, group16_seed9, group16_seed10, group16_seed11, group16_seed12, group16_seed13, group16_seed14, group16_seed15, group16_seed16, group16_seed17, group16_seed18, group16_seed19, group16_seed20, group16_seed21, group16_seed22, group16_seed23, group16_seed24, group16_seed25, group16_seed26, group16_seed27, group16_seed28, group16_seed29, group16_seed30, group16_seed31, group16_seed32, group16_seed33, group16_seed34, group16_seed35, group16_seed36, group16_seed37, group16_seed38, group16_seed39, group16_seed40, group16_seed41, group16_seed42, group16_seed43, group16_seed44, group16_seed45, group16_seed46, group16_seed47, group16_seed48, group16_seed49, group16_seed50, group16_seed51, group16_seed52, group16_seed53, group16_seed54, group16_seed55, group16_seed56, group16_seed57, group16_seed58, group16_seed59, group16_seed60, group16_seed61, group16_seed62, group16_seed63]

end RamseyC11.CliqueProfiles.Ear3Length8
end
